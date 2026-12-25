(** * The counter counts

    [counter_counts]: an execution of a program with ticks, from its
    start, spends no more ticks than its budget.  The program as written
    is asked to be one that can be instrumented, in the sense of
    [EraseGlobals.v].  The program with ticks is not asked to be safe.

    With [bounded_ticks_bound_steps_holds] of [TickBound.v] it bounds the
    steps of the program with ticks.

    How.  The simulation of [EraseSound.v] is gone through again, with
    what is known of the counter.  Outside a tick nothing writes a block
    the injection leaves out, and the counter's is the one it leaves
    out.  Inside a tick the temporary holds what was read, the test has
    shown it is not zero, and the store writes one less.  So what the
    counter holds and the ticks spent add up to the budget.

    - [counter_is m v]: the counter holds [v] in memory [m].
    - [tick_data]: what is known of the tick's temporary, by the steps
      left in the tick.
    - [count_step]: a step that spends a tick takes one from a counter
      that is not zero, and any other step leaves it.

    Needs CompCert only. *)

From compcert Require Import Coqlib Maps Integers Floats AST Ctypes Cop Values
  Memory Events Globalenvs Smallstep Behaviors Clight Clightdefs.
From Stdlib Require Import List Lia ZArith.
From fvzlib.proofs.lib Require Import Executions Ticks TickStatements TickBound.
From fvzlib.proofs.lib Require Import EraseGlobals EraseExprs EraseFrames EraseSound.
Import ListNotations.

Local Abbreviation tick_read := (Sset _fvz_t (Evar _fvz_ticks tulong)).
Local Abbreviation tick_test :=
  (Sifthenelse
     (Ebinop Oeq (Etempvar _fvz_t tulong) (Econst_long (Int64.repr 0) tulong)
        tint)
     (Sgoto _fvz_exhausted) Sskip).
Local Abbreviation tick_write :=
  (Sassign (Evar _fvz_ticks tulong)
     (Ebinop Osub (Etempvar _fvz_t tulong) (Econst_long (Int64.repr 1) tulong)
        tulong)).
Local Abbreviation tick_rest := (Ssequence tick_test tick_write).
Local Abbreviation tick_whole := (Ssequence tick_read tick_rest).

Lemma tick_spend_is : tick_spend = tick_write.
Proof. reflexivity. Qed.

Definition mem_of (S : state) : mem :=
  match S with
  | State _ _ _ _ _ m => m
  | Callstate _ _ _ m => m
  | Returnstate _ _ m => m
  end.

Lemma sub_one v :
  v <> Int64.zero ->
  Int64.unsigned (Int64.sub v (Int64.repr 1)) = Int64.unsigned v - 1.
Proof.
  intros N. unfold Int64.sub.
  replace (Int64.unsigned (Int64.repr 1)) with 1 by reflexivity.
  apply Int64.unsigned_repr.
  pose proof (Int64.unsigned_range_2 v).
  assert (Int64.unsigned v <> 0).
  { intros E. apply N. rewrite <- (Int64.repr_unsigned v). rewrite E.
    reflexivity. }
  lia.
Qed.

(** ** What leaves unmapped memory as it was *)

Lemma free_list_unmapped j l :
  (forall b lo hi, In (b, lo, hi) l -> j b <> None) ->
  forall m m1, Mem.free_list m l = Some m1 ->
               Mem.unchanged_on (loc_unmapped j) m m1.
Proof.
  induction l as [| [[b lo] hi] l IH]; simpl; intros A m m1 F.
  - inv F. apply Mem.unchanged_on_refl.
  - destruct (Mem.free m b lo hi) as [m0 |] eqn:E; [| discriminate].
    eapply Mem.unchanged_on_trans.
    + eapply Mem.free_unchanged_on; [exact E |].
      intros i _ U. exact (A b lo hi (or_introl eq_refl) U).
    + eapply IH; eauto.
Qed.

Lemma env_blocks_mapped (ge : genv) j e te :
  env_erased j e te ->
  forall b lo hi, In (b, lo, hi) (blocks_of_env ge e) -> j b <> None.
Proof.
  intros He b lo hi Hin. unfold blocks_of_env in Hin.
  apply in_map_iff in Hin. destruct Hin as ([id [b0 ty]] & E & Hin).
  simpl in E. inv E. apply PTree.elements_complete in Hin.
  specialize (He id). rewrite Hin in He. destruct He as (b' & _ & J).
  congruence.
Qed.

Lemma assign_loc_unmapped (ce : composite_env) j ty m b ofs bf v m2 :
  assign_loc ce ty m b ofs bf v m2 -> j b <> None ->
  Mem.unchanged_on (loc_unmapped j) m m2.
Proof.
  intros A J. inv A.
  - unfold Mem.storev in *. destruct zle; [| discriminate].
    eapply Mem.store_unchanged_on; eauto.
  - eapply Mem.storebytes_unchanged_on; eauto.
  - match goal with B : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv B end.
    unfold Mem.storev in *. destruct zle; [| discriminate].
    eapply Mem.store_unchanged_on; eauto.
Qed.

Lemma alloc_variables_unchanged (ge : genv) P e m l e2 m2 :
  alloc_variables ge e m l e2 m2 -> Mem.unchanged_on P m m2.
Proof.
  induction 1; [apply Mem.unchanged_on_refl |].
  eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; eauto | eauto].
Qed.

Section COUNT.

Variable budget : int64.
Variable p : Clight.program.

Hypothesis fresh : ~ In _fvz_ticks (map fst (Ctypes.prog_defs p)).
Hypothesis private : ~ In _fvz_ticks (Ctypes.prog_public p).
Hypothesis no_address : counter_not_in_data p.
Hypothesis funs_ok :
  forall id f, In (id, Gfun (Internal f)) (Ctypes.prog_defs p) -> fun_ok f.

Let tp : Clight.program := instrument_program budget p.
Let ge : genv := Clight.globalenv tp.
Let oge : genv := Clight.globalenv p.

(** The counter holds [v]. *)
Definition counter_is (m : mem) (v : int64) : Prop :=
  exists cb, Genv.find_symbol ge _fvz_ticks = Some cb /\
             Mem.load Mint64 m cb 0 = Some (Vlong v).

Lemma counter_kept j m m2 v :
  globals_kept budget p j -> Mem.unchanged_on (loc_unmapped j) m m2 ->
  counter_is m v -> counter_is m2 v.
Proof.
  intros K U (cb & S & Ld). exists cb. split; [exact S |].
  eapply Mem.load_unchanged_on; eauto.
  intros i _. unfold loc_unmapped. eapply gk_counter; eauto.
Qed.

Lemma start_counter m0 : Genv.init_mem tp = Some m0 -> counter_is m0 budget.
Proof.
  intros IM. destruct (counter_symbol budget p fresh) as (cb & CS & CD).
  exists cb. split; [exact CS |].
  apply Genv.find_var_info_iff in CD.
  exploit Genv.init_mem_characterization; eauto.
  intros (_ & _ & L & _). specialize (L eq_refl). simpl in L. exact (proj1 L).
Qed.

(** ** What a tick reads, tests and writes *)

Lemma counter_lvalue e le m cb loc ofs bf :
  e ! _fvz_ticks = None -> Genv.find_symbol ge _fvz_ticks = Some cb ->
  eval_lvalue ge e le m (Evar _fvz_ticks tulong) loc ofs bf ->
  loc = cb /\ ofs = Ptrofs.zero /\ bf = Full.
Proof.
  intros Ne S E. inv E; [congruence |].
  repeat split; auto.
  match goal with H : Genv.find_symbol _ _ = Some ?l |- ?l = cb =>
    assert (X : Some l = Some cb) by exact (eq_trans (eq_sym H) S);
    inv X; reflexivity end.
Qed.

Lemma read_counter e le m v x :
  e ! _fvz_ticks = None -> counter_is m v ->
  eval_expr ge e le m (Evar _fvz_ticks tulong) x -> x = Vlong v.
Proof.
  intros Ne (cb & S & Ld) E. inv E.
  match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
    destruct (counter_lvalue _ _ _ _ _ _ _ Ne S H) as (-> & -> & ->) end.
  match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H end;
    match goal with H : access_mode _ = _ |- _ => inv H end.
  simpl in *. rewrite Ptrofs.unsigned_zero in *.
  destruct (zle _ _); [congruence | discriminate].
Qed.

Lemma temp_value e le m v x :
  le ! _fvz_t = Some (Vlong v) ->
  eval_expr ge e le m (Etempvar _fvz_t tulong) x -> x = Vlong v.
Proof.
  intros T E. inv E; [congruence |].
  match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end.
Qed.

Lemma const_value e le m n x :
  eval_expr ge e le m (Econst_long n tulong) x -> x = Vlong n.
Proof.
  intros E. inv E; [reflexivity |].
  match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end.
Qed.

Lemma oeq_long (ce : composite_env) v w m :
  sem_binary_operation ce Oeq (Vlong v) tulong (Vlong w) tulong m =
  Some (Val.of_bool (Int64.eq v w)).
Proof. reflexivity. Qed.

Lemma osub_long (ce : composite_env) v w m :
  sem_binary_operation ce Osub (Vlong v) tulong (Vlong w) tulong m =
  Some (Vlong (Int64.sub v w)).
Proof. reflexivity. Qed.

Lemma test_value e le m v x b :
  le ! _fvz_t = Some (Vlong v) ->
  eval_expr ge e le m
    (Ebinop Oeq (Etempvar _fvz_t tulong) (Econst_long (Int64.repr 0) tulong)
       tint) x ->
  bool_val x tint m = Some b -> b = Int64.eq v Int64.zero.
Proof.
  intros T E B.
  inv E; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  repeat match goal with
         | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
             apply (temp_value _ _ _ _ _ T) in H; subst
         | H : eval_expr _ _ _ _ (Econst_long _ _) _ |- _ =>
             apply const_value in H; subst
         end.
  match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    rewrite oeq_long in H; inv H end.
  change (Int64.repr 0) with Int64.zero in B.
  destruct (Int64.eq v Int64.zero); vm_compute in B; inv B; reflexivity.
Qed.

Lemma spend_value e le m v x :
  le ! _fvz_t = Some (Vlong v) ->
  eval_expr ge e le m
    (Ebinop Osub (Etempvar _fvz_t tulong) (Econst_long (Int64.repr 1) tulong)
       tulong) x ->
  x = Vlong (Int64.sub v (Int64.repr 1)).
Proof.
  intros T E.
  inv E; [| match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  repeat match goal with
         | H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ =>
             apply (temp_value _ _ _ _ _ T) in H; subst
         | H : eval_expr _ _ _ _ (Econst_long _ _) _ |- _ =>
             apply const_value in H; subst
         end.
  match goal with H : sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    rewrite osub_long in H; inv H end.
  reflexivity.
Qed.

Lemma write_counter e le m cb loc ofs bf w x m2 :
  e ! _fvz_ticks = None -> Genv.find_symbol ge _fvz_ticks = Some cb ->
  eval_lvalue ge e le m (Evar _fvz_ticks tulong) loc ofs bf ->
  sem_cast (Vlong w) tulong tulong m = Some x ->
  assign_loc ge tulong m loc ofs bf x m2 ->
  Mem.load Mint64 m2 cb 0 = Some (Vlong w).
Proof.
  intros Ne S E C A.
  destruct (counter_lvalue _ _ _ _ _ _ _ Ne S E) as (-> & -> & ->).
  unfold sem_cast in C. simpl in C. inv C.
  inv A; match goal with H : access_mode _ = _ |- _ => inv H end.
  unfold Mem.storev in *. destruct zle; [| discriminate].
  rewrite Ptrofs.unsigned_zero in *.
  match goal with H : Mem.store _ _ _ _ _ = Some _ |- _ =>
    rewrite (Mem.load_store_same _ _ _ _ _ _ H) end.
  reflexivity.
Qed.

(** ** The invariant *)

(** What is known of the tick's temporary, by the steps left in the tick. *)
Definition tick_data (n : nat) (st : statement) (le : temp_env) (v : int64)
  : Prop :=
  match n with
  | 6%nat | 5%nat | 4%nat => le ! _fvz_t = Some (Vlong v)
  | 3%nat => st = Sskip -> le ! _fvz_t = Some (Vlong v) /\ v <> Int64.zero
  | 2%nat => le ! _fvz_t = Some (Vlong v) /\ v <> Int64.zero
  | _ => True
  end.

Definition counted (v : int64) (n : nat) (S : state) : Prop :=
  counter_is (mem_of S) v /\
  match S with
  | State _ st _ _ le _ => tick_data n st le v
  | _ => True
  end.

Lemma ok_not_spend s : ok s -> add_ticks s <> tick_spend.
Proof.
  intros O E. destruct s; simpl in O, E; try discriminate E.
  inv E. destruct O as [[C _] _]. vm_compute in C. discriminate C.
Qed.

(** A step outside a tick leaves the counter. *)
Lemma step_keeps S1 S2 t S1' v :
  match_states budget p 0 S1 S2 -> step2 ge S1 t S1' ->
  counter_is (mem_of S1) v -> counter_is (mem_of S1') v.
Proof.
  intros MS STEP C.
  inversion MS as [n f s st k kt e le m tk te tle m' j P Fo So Mc He Hle Ne Hm L
                  | fd vargs k m vargs' tk m' j Fok Ia Mc Hm L
                  | v0 k m v' tk m' j Iv Mc Hm L]; subst; simpl in C.
  - inv P. pose proof (gl_kept _ _ _ _ _ L) as K.
    destruct s; simpl in So; try contradiction; simpl add_ticks in STEP;
      inv STEP; try absurd_or; simpl; auto;
      (eapply counter_kept; [exact K | | exact C]).
    + eapply free_list_unmapped; eauto using env_blocks_mapped.
    + destruct So as [C1 C2].
      exploit lvalue_erased; eauto. intros (b' & ofs' & _ & I). inv I.
      eapply assign_loc_unmapped; eauto. congruence.
    + exploit exprlist_erased; eauto. intros (vargs' & _ & Ia).
      exploit outside_call_erased; eauto.
      intros (j' & vres' & m2' & _ & _ & _ & U & _). exact U.
    + eapply free_list_unmapped; eauto using env_blocks_mapped.
    + eapply free_list_unmapped; eauto using env_blocks_mapped.
  - pose proof (gl_kept _ _ _ _ _ L) as K.
    destruct fd as [f | ef targs tres cc]; simpl in STEP; inv STEP; simpl;
      (eapply counter_kept; [exact K | | exact C]).
    + match goal with FE : function_entry2 _ _ _ _ _ _ _ |- _ => inv FE end.
      eapply alloc_variables_unchanged; eauto.
    + exploit outside_call_erased; eauto.
      intros (j' & vres' & m2' & _ & _ & _ & U & _). exact U.
  - inv STEP. simpl. exact C.
Qed.

Ltac no_spend :=
  let E := fresh in intros (? & ? & ? & ? & ? & E); discriminate E.

(** Every step: a spending step takes one from a counter that is not
    zero, and any other step leaves it. *)
Lemma count_step n S1 S2 t S1' v :
  match_states budget p n S1 S2 -> counted v n S1 -> step2 ge S1 t S1' ->
  exists n' S2',
    match_states budget p n' S1' S2' /\
    ((spending S1 /\ v <> Int64.zero /\
      counted (Int64.sub v (Int64.repr 1)) n' S1') \/
     (~ spending S1 /\ counted v n' S1')).
Proof.
  intros MS [C D] STEP.
  destruct n as [| n].
  - (* outside a tick *)
    pose proof (step_keeps _ _ _ _ _ MS STEP C) as C'.
    inversion MS as [n f s st k kt e le m tk te tle m' j P Fo So Mc He Hle Ne
                       Hm L
                    | fd vargs k m vargs' tk m' j Fok Ia Mc Hm L
                    | v0 k m v' tk m' j Iv Mc Hm L]; subst.
    + inv P.
      exploit regular_sim; eauto. intros (n' & S2' & Hn' & _ & MS').
      exists n', S2'. split; [exact MS' |]. right. split.
      * intros (f0 & k0 & e0 & le0 & m0 & E). inv E.
        eapply ok_not_spend; eauto.
      * split; [exact C' |].
        destruct S1'; auto. destruct Hn' as [-> | ->]; exact I.
    + exploit step_sim; eauto. intros (n' & S2' & Hn' & _ & MS').
      exists n', S2'. split; [exact MS' |]. right. split; [no_spend |].
      split; [exact C' |]. destruct S1'; auto.
      destruct (Hn' eq_refl) as [-> | ->]; exact I.
    + exploit step_sim; eauto. intros (n' & S2' & Hn' & _ & MS').
      exists n', S2'. split; [exact MS' |]. right. split; [no_spend |].
      split; [exact C' |]. destruct S1'; auto.
      destruct (Hn' eq_refl) as [-> | ->]; exact I.
  - (* inside a tick *)
    inversion MS as [n0 f s st k kt e le m tk te tle m' j P Fo So Mc He Hle Ne
                       Hm L | |]; subst.
    exploit tick_sim; eauto. intros (_ & MS').
    exists n, (State f s tk te tle m'). split; [exact MS' |].
    simpl in C, D. destruct C as (cb & CS & Ld).
    inv P; inv STEP; try absurd_or;
      try match goal with H : is_call_cont (Kseq _ _) |- _ => elim H end;
      try match goal with
          | H : find_label _fvz_exhausted _ _ = Some _ |- _ =>
              rewrite (no_exhausted f Fo) in H; discriminate H
          end.
    + right. split; [no_spend |]. split; [exists cb; auto | exact I].
    + (* the counter is written *)
      destruct D as [T Nz].
      match goal with H : eval_expr _ _ _ _ _ _ |- _ =>
        apply (spend_value _ _ _ _ _ T) in H; subst end.
      left. split; [repeat eexists |]. split; [exact Nz |].
      split; [| exact I]. exists cb. split; [exact CS |].
      eapply write_counter; eauto.
    + right. split; [no_spend |]. split; [exists cb; auto |].
      exact (D eq_refl).
    + right. split; [no_spend |]. split; [exists cb; auto |].
      intros Est. destruct b; [discriminate Est |]. split; [exact D |].
      match goal with H : eval_expr _ _ _ _ _ _, B : bool_val _ _ _ = Some _
        |- _ => pose proof (test_value _ _ _ _ _ _ D H B) as Z end.
      intros ->. rewrite Int64.eq_true in Z. discriminate Z.
    + right. split; [no_spend |]. split; [exists cb; auto | exact D].
    + right. split; [no_spend |]. split; [exists cb; auto | exact D].
    + right. split; [no_spend |]. split; [exists cb; auto |].
      match goal with H : eval_expr _ _ _ _ _ _ |- _ =>
        apply (read_counter _ _ _ v _ Ne) in H;
          [subst | exists cb; auto] end.
      simpl. apply PTree.gss.
    + right. split; [no_spend |]. split; [exists cb; auto | exact I].
    + right. split; [no_spend |]. split; [exists cb; auto | exact I].
Qed.

(** Ticks spent are no more than what the counter holds. *)
Lemma run_counts S1 n c S' :
  run ge (function_entry2 ge) S1 n c S' ->
  forall i S2 v, match_states budget p i S1 S2 -> counted v i S1 ->
                 Z.of_nat c <= Int64.unsigned v.
Proof.
  induction 1 as [s | s t s1 n c s' Sp ST R IH | s t s1 n c s' Nsp ST R IH];
    intros i S2 v MS C.
  - simpl. apply Int64.unsigned_range.
  - destruct (count_step _ _ _ _ _ _ MS C ST)
      as (n' & S2' & MS' & [(_ & Nz & C') | (Nsp & _)]); [| contradiction].
    specialize (IH _ _ _ MS' C'). rewrite sub_one in IH by exact Nz. lia.
  - destruct (count_step _ _ _ _ _ _ MS C ST)
      as (n' & S2' & MS' & [(Sp & _) | (_ & C')]); [contradiction |].
    exact (IH _ _ _ MS' C').
Qed.

Theorem ticks_within_budget s0 n c s :
  initial_state tp s0 -> run ge (function_entry2 ge) s0 n c s ->
  Z.of_nat c <= Int64.unsigned budget.
Proof.
  intros I R. exploit (initial_sim budget p); eauto. intros (S2 & _ & MS).
  eapply run_counts; [exact R | exact MS |].
  inversion I as [b fd m0 ge0 IM FS FP TY]; subst.
  split; [simpl; apply start_counter; exact IM | exact Logic.I].
Qed.

End COUNT.

(** The counter counts, for a program that can be instrumented. *)
Theorem counter_counts budget p :
  can_be_instrumented p ->
  forall s0 n c s,
    initial_state (instrument_program budget p) s0 ->
    run (globalenv (instrument_program budget p))
        (function_entry2 (globalenv (instrument_program budget p)))
        s0 n c s ->
    Z.of_nat c <= Int64.unsigned budget.
Proof.
  intros C. pose proof (instrumentable_functions p C) as Fok.
  destruct C as ((Fresh & New) & Priv & NoAddr & NoJ).
  apply ticks_within_budget; auto.
Qed.
