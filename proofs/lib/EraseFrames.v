(** * Erasing the ticks: statements, and entering and leaving a function

    Part of the proof that erasing the ticks keeps behavior.  See
    [EraseGlobals.v].

    - [ok]: a statement with no jump and no label, whose expressions are
      all [clean].  [uses_ok] gets it from the project's two conditions.
    - [fun_ok]: a function with such a body and no variable named as the
      counter is.  [instrumentable_functions]: a program that can be
      instrumented has only such functions.
    - What [add_ticks] does to the cases of a [switch].
    - Temporaries, with the tick's own left out.
    - [alloc_variables_erased], [blocks_of_env_erased],
      [free_list_erased]: local variables made and freed.

    Needs CompCert only. *)

From compcert Require Import Coqlib Maps Integers Floats AST Ctypes Cop Values
  Memory Events Globalenvs Clight Clightdefs.
From Stdlib Require Import List Lia.
From fvzlib.proofs.lib Require Import Ticks TickStatements TickBound.
From fvzlib.proofs.lib Require Import EraseGlobals EraseExprs.
Import ListNotations.

(** ** Statements the proof covers

    No jump, no label, and every expression clean. *)
Fixpoint ok (s : statement) : Prop :=
  match s with
  | Sskip | Sbreak | Scontinue => True
  | Sassign a1 a2 => clean a1 /\ clean a2
  | Sset _ a => clean a
  | Scall _ a args => clean a /\ Forall clean args
  | Sbuiltin _ _ _ args => Forall clean args
  | Ssequence a b => ok a /\ ok b
  | Sifthenelse c a b => clean c /\ ok a /\ ok b
  | Sloop a b => ok a /\ ok b
  | Sreturn None => True
  | Sreturn (Some a) => clean a
  | Sswitch a cases => clean a /\ ok_cases cases
  | Slabel _ _ | Sgoto _ => False
  end
with ok_cases (cases : labeled_statements) : Prop :=
  match cases with
  | LSnil => True
  | LScons _ s rest => ok s /\ ok_cases rest
  end.

Lemma existsb_clean args :
  existsb (expr_uses _fvz_ticks) args = false ->
  existsb (expr_uses _fvz_t) args = false -> Forall clean args.
Proof.
  induction args as [| a l IH]; simpl; intros A B; constructor;
    apply orb_false_elim in A; apply orb_false_elim in B.
  - split; tauto.
  - apply IH; tauto.
Qed.

Ltac split_uses :=
  repeat match goal with
  | H : (_ || _)%bool = false |- _ => apply orb_false_elim in H; destruct H
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
  end.

(** The project's conditions give [ok]. *)
Lemma uses_ok :
  (forall s, stmt_uses _fvz_ticks s = false -> stmt_uses _fvz_t s = false ->
             plain s = true -> ok s) /\
  (forall cases, cases_use _fvz_ticks cases = false ->
                 cases_use _fvz_t cases = false ->
                 plain_cases cases = true -> ok_cases cases).
Proof.
  apply stmt_cases_ind; intros; simpl in *; try discriminate; split_uses;
    try match goal with o : option expr |- _ => destruct o end;
    repeat split; unfold clean; auto using existsb_clean.
Qed.

Lemma ok_seq_of cases : ok_cases cases -> ok (seq_of_labeled_statement cases).
Proof. induction cases; simpl; intuition. Qed.

Lemma tail_ok found cases :
  tail_of found cases -> ok_cases cases -> ok_cases found.
Proof. induction 1; simpl; intuition. Qed.

Lemma ok_select n cases : ok_cases cases -> ok_cases (select_switch n cases).
Proof. apply tail_ok. apply select_switch_tail. Qed.

(** Adding ticks and choosing the case of a switch commute. *)
Lemma add_ticks_seq_of cases :
  seq_of_labeled_statement (add_ticks_cases cases)
  = add_ticks (seq_of_labeled_statement cases).
Proof. induction cases; simpl; congruence. Qed.

Lemma add_ticks_default cases :
  select_switch_default (add_ticks_cases cases)
  = add_ticks_cases (select_switch_default cases).
Proof. induction cases as [| o s rest IH]; simpl; auto. destruct o; auto. Qed.

Lemma add_ticks_case n cases :
  select_switch_case n (add_ticks_cases cases)
  = option_map add_ticks_cases (select_switch_case n cases).
Proof.
  induction cases as [| o s rest IH]; simpl; auto.
  destruct o; auto. destruct (zeq z n); auto.
Qed.

Lemma add_ticks_select n cases :
  select_switch n (add_ticks_cases cases)
  = add_ticks_cases (select_switch n cases).
Proof.
  unfold select_switch. rewrite add_ticks_case, add_ticks_default.
  destruct (select_switch_case n cases); reflexivity.
Qed.

(** A function the proof covers: no variable has the counter's name, and
    its body is [ok]. *)
Definition fun_ok (f : function) : Prop :=
  ~ In _fvz_ticks (var_names (fn_vars f)) /\ ok (fn_body f).

(** ** The relations grow with the injection *)

Lemma env_erased_incr j j' e te :
  inject_incr j j' -> env_erased j e te -> env_erased j' e te.
Proof.
  intros I H id. specialize (H id). destruct (e ! id) as [[b ty] |]; auto.
  destruct H as (b' & T & J). exists b'. split; auto.
Qed.

Lemma temps_erased_incr j j' le tle :
  inject_incr j j' -> temps_erased j le tle -> temps_erased j' le tle.
Proof.
  intros I H id v Hid G. destruct (H id v Hid G) as (v' & T & V).
  exists v'. split; auto. eapply val_inject_incr; eauto.
Qed.

(** ** Temporaries *)

Lemma temps_erased_set j le tle id v v' :
  temps_erased j le tle -> Val.inject j v v' ->
  temps_erased j (PTree.set id v le) (PTree.set id v' tle).
Proof.
  intros T I x w Hx H. rewrite PTree.gsspec in *. destruct (peq x id).
  - inv H. exists v'. auto.
  - apply T; auto.
Qed.

Lemma temps_erased_opt j le tle optid v v' :
  temps_erased j le tle -> Val.inject j v v' ->
  temps_erased j (set_opttemp optid v le) (set_opttemp optid v' tle).
Proof. destruct optid; simpl; auto using temps_erased_set. Qed.

(** The tick's own temporary is no one else's. *)
Lemma temps_erased_tick j le tle v :
  temps_erased j le tle -> temps_erased j (PTree.set _fvz_t v le) tle.
Proof.
  intros T x w Hx H. rewrite PTree.gso in H by exact Hx. apply T; auto.
Qed.

Lemma undef_temps_undef temps id v :
  (create_undef_temps temps) ! id = Some v -> v = Vundef.
Proof.
  induction temps as [| [x ty] l IH]; simpl.
  - rewrite PTree.gempty. discriminate.
  - rewrite PTree.gsspec. destruct (peq id x); [congruence | exact IH].
Qed.

Lemma undef_temps_erased j temps :
  temps_erased j (create_undef_temps ((_fvz_t, tulong) :: temps))
                 (create_undef_temps temps).
Proof.
  intros id v Hid H. simpl in H. rewrite PTree.gso in H by exact Hid.
  exists v. split; auto. rewrite (undef_temps_undef _ _ _ H). constructor.
Qed.

Lemma bind_temps_erased j : forall params vargs vargs' le0 tle0 le,
  temps_erased j le0 tle0 -> Val.inject_list j vargs vargs' ->
  bind_parameter_temps params vargs le0 = Some le ->
  exists tle, bind_parameter_temps params vargs' tle0 = Some tle /\
              temps_erased j le tle.
Proof.
  induction params as [| [x ty] l IH]; intros vargs vargs' le0 tle0 le T I B;
    simpl in B.
  - destruct vargs; inv B. inv I. exists tle0. split; auto.
  - destruct vargs as [| v vl]; [discriminate |]. inv I. simpl.
    eapply IH; eauto. apply temps_erased_set; auto.
Qed.

(** ** Leaving a function: the local variables are freed *)

Definition blocks_erased (j : meminj) (x y : block * Z * Z) : Prop :=
  match x, y with
  | (b, lo, hi), (b', lo', hi') => j b = Some (b', 0) /\ lo' = lo /\ hi' = hi
  end.

Lemma free_list_erased j l l' :
  list_forall2 (blocks_erased j) l l' ->
  forall m m' m1, Mem.inject j m m' -> Mem.free_list m l = Some m1 ->
  exists m1', Mem.free_list m' l' = Some m1' /\ Mem.inject j m1 m1'.
Proof.
  induction 1 as [| x l y l' Hxy F IH]; intros m m' m1 Hm FL; simpl in FL.
  - inv FL. exists m'. split; auto.
  - destruct x as [[b lo] hi]. destruct y as [[b' lo'] hi'].
    destruct Hxy as (J & -> & ->).
    destruct (Mem.free m b lo hi) as [ma |] eqn:FR; [| discriminate].
    assert (RP : Mem.range_perm m' b' lo hi Cur Freeable).
    { intros o Ho. replace o with (o + 0) by lia.
      eapply Mem.perm_inject; eauto. eapply Mem.free_range_perm; eauto. }
    destruct (Mem.range_perm_free _ _ _ _ RP) as (ma' & FR').
    assert (Hma : Mem.inject j ma ma').
    { eapply Mem.free_right_inject;
        [eapply Mem.free_left_inject; eauto | exact FR' |].
      intros b1 delta ofs k pm J1 P1 R.
      destruct (eq_block b1 b) as [-> | NE].
      - rewrite J in J1. inv J1.
        apply (Mem.perm_free_2 _ _ _ _ _ FR ofs k pm); [lia | exact P1].
      - assert (P0 : Mem.perm m b1 ofs Max Nonempty).
        { eapply Mem.perm_free_3; [exact FR |]. eapply Mem.perm_max.
          eapply Mem.perm_implies; [exact P1 | constructor]. }
        assert (Pb : Mem.perm m b (ofs + delta) Max Nonempty).
        { eapply Mem.perm_cur_max. eapply Mem.perm_implies;
            [eapply Mem.free_range_perm; [exact FR | lia] | constructor]. }
        destruct (Mem.mi_no_overlap _ _ _ Hm _ _ _ _ _ _ _ _ NE J1 J P0 Pb)
          as [X | X]; [congruence | lia]. }
    destruct (IH _ _ _ Hma FL) as (m1' & FL' & I).
    exists m1'. split; auto. simpl. rewrite FR'. exact FL'.
Qed.

Lemma free_list_nextblock : forall l m m1,
  Mem.free_list m l = Some m1 -> Mem.nextblock m1 = Mem.nextblock m.
Proof.
  induction l as [| [[b lo] hi] l IH]; simpl; intros m m1 H.
  - inv H. reflexivity.
  - destruct (Mem.free m b lo hi) as [ma |] eqn:F; [| discriminate].
    rewrite (IH _ _ H). eapply Mem.nextblock_free; eauto.
Qed.

Lemma alloc_variables_none ge0 id : forall e m vars e2 m2,
  alloc_variables ge0 e m vars e2 m2 -> e ! id = None ->
  ~ In id (var_names vars) -> e2 ! id = None.
Proof.
  induction 1; intros N NI; auto.
  apply IHalloc_variables.
  - rewrite PTree.gso; auto. intros ->. apply NI. left. reflexivity.
  - intros X. apply NI. right. exact X.
Qed.

Section FRAMES.

Variable budget : int64.
Variable p : Clight.program.

Let tp : Clight.program := instrument_program budget p.
Let ge : genv := Clight.globalenv tp.
Let oge : genv := Clight.globalenv p.

Lemma blocks_of_env_erased j e te :
  env_erased j e te ->
  list_forall2 (blocks_erased j) (blocks_of_env ge e) (blocks_of_env oge te).
Proof.
  intros He.
  assert (F : list_forall2
            (fun x y : ident * (block * type) =>
               fst x = fst y /\
               (snd (snd y) = snd (snd x) /\
                j (fst (snd x)) = Some (fst (snd y), 0)))
            (PTree.elements e) (PTree.elements te)).
  { apply PTree.elements_canonical_order
      with (R := fun x y : block * type =>
                   snd y = snd x /\ j (fst x) = Some (fst y, 0)).
    - intros i [b ty] G. pose proof (He i) as X. rewrite G in X.
      destruct X as (b' & T & J). exists (b', ty). auto.
    - intros i [b' ty] G. pose proof (He i) as X.
      destruct (e ! i) as [[b t] |] eqn:E.
      + destruct X as (b2 & T & J). rewrite T in G. inv G. exists (b, ty). auto.
      + congruence. }
  unfold blocks_of_env.
  revert F. generalize (PTree.elements e) (PTree.elements te).
  induction 1 as [| [i [b ty]] l [i' [b' ty']] l' (_ & Ety & J) F IH];
    simpl; constructor; auto.
  simpl in Ety, J. subst ty'. unfold blocks_erased. auto.
Qed.

(** ** Entering a function: the local variables are allocated *)

Lemma alloc_variables_erased :
  forall e m vars e2 m2, alloc_variables ge e m vars e2 m2 ->
  forall j te m',
  env_erased j e te -> Mem.inject j m m' -> globals_live budget p j m m' ->
  exists j' te2 m2',
    alloc_variables oge te m' vars te2 m2' /\ env_erased j' e2 te2 /\
    Mem.inject j' m2 m2' /\ inject_incr j j' /\
    globals_live budget p j' m2 m2'.
Proof.
  induction 1; intros j te tm He Hm L.
  - exists j, te, tm. split; [constructor |]. split; [exact He |].
    split; [exact Hm |]. split; [apply inject_incr_refl | exact L].
  - exploit Mem.alloc_parallel_inject;
      [exact Hm | exact H | apply Z.le_refl | apply Z.le_refl |].
    intros (j1 & tm1 & tb1 & A' & Hm1 & Hincr & Hb & Hoth).
    assert (L1 : globals_live budget p j1 m1 tm1).
    { constructor.
      - eapply globals_kept_incr; [exact L | exact Hincr |].
        intros b b' d J0 J1.
        destruct (eq_block b b1) as [-> | NE].
        + rewrite Hb in J1. inv J1.
          split; eapply Mem.fresh_block_alloc; eauto.
        + rewrite Hoth in J1 by exact NE. congruence.
      - pose proof (gl_src _ _ _ _ _ L) as G1.
        rewrite (Mem.nextblock_alloc _ _ _ _ _ H). unfold Ple in *. lia.
      - pose proof (gl_tgt _ _ _ _ _ L) as G1.
        rewrite (Mem.nextblock_alloc _ _ _ _ _ A'). unfold Ple in *. lia. }
    destruct (IHalloc_variables j1 (PTree.set id (tb1, ty) te) tm1)
      as (j' & te2 & m2' & A2 & He2 & Hm2 & Hincr2 & L2); auto.
    { intros x. rewrite !PTree.gsspec. destruct (peq x id).
      - exists tb1. auto.
      - specialize (He x). destruct (e ! x) as [[b t] |]; auto.
        destruct He as (b' & T & J). exists b'. split; auto. }
    exists j', te2, m2'. split; [econstructor; eauto |]. split; [exact He2 |].
    split; [exact Hm2 |]. split; [eapply inject_incr_trans; eauto | exact L2].
Qed.

End FRAMES.

(** A program that can be instrumented has only functions the proof
    covers. *)
Lemma instrumentable_functions p :
  can_be_instrumented p ->
  forall id f, In (id, Gfun (Internal f)) (Ctypes.prog_defs p) -> fun_ok f.
Proof.
  intros ((Fresh & New) & Priv & NoAddr & NoJ) id f Hin.
  destruct (New id f Hin) as ((_ & Nv & _ & U1) & (_ & _ & _ & U2) & _).
  split; [exact Nv |]. apply (proj1 uses_ok); auto. eapply NoJ; eauto.
Qed.
