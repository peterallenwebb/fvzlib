(** * Erasing the ticks: the two programs' globals, memories and outside calls

    [instrument_program] of [TickStatements.v] adds one global variable,
    the counter, and a tick at the start of every function and of every
    turn of every loop.  This file and the three after it prove that
    erasing them again keeps behavior: the second theorem of ledger entry
    T0002.  The theorem is in [EraseSound.v].

    The proof is a simulation.  The source is the program with ticks and
    the target is the program as written.  Their memories are related by
    an injection that leaves the counter's block out and maps every other
    block to its own image.

    This file has the side conditions, and the parts of the proof that
    are about the whole program:

    - [counter_not_in_data], [no_jumps], [can_be_instrumented]: what is
      asked of the program as written.
    - [globals_kept j]: what an injection must say of global names and
      definitions.  [globals_live] adds that the globals are in memory.
    - [start_erased]: if the program with ticks has a start-up memory,
      the program as written has one, and the two are related.
    - [outside_call_erased]: a call of an outside function by the
      program with ticks is matched by the same call, with the same
      events, in the program as written.

    Needs CompCert only.  CompCert's proof that unused globals can be
    removed was read as a model.  None of its text is here. *)

From compcert Require Import Coqlib Maps Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Behaviors Clight.
From Stdlib Require Import List Lia.
From fvzlib.proofs.lib Require Import Executions Ticks TickStatements TickBound.
Import ListNotations.

(** ** Maps made from lists of definitions *)

Section OF_LIST.
Context {A : Type}.

Definition add_def (m : PTree.t A) (kv : ident * A) : PTree.t A :=
  PTree.set (fst kv) (snd kv) m.

Lemma fold_add_get (l : list (ident * A)) :
  forall (m : PTree.t A) id,
  (fold_left add_def l m) ! id =
  match (fold_left add_def l (PTree.empty A)) ! id with
  | Some x => Some x
  | None => m ! id
  end.
Proof.
  induction l as [| [k v] l IH]; intros m id; simpl.
  - rewrite ?PTree.gempty. reflexivity.
  - rewrite (IH (add_def m (k, v))), (IH (add_def (PTree.empty A) (k, v))).
    destruct ((fold_left add_def l (PTree.empty A)) ! id); auto.
    unfold add_def; simpl. rewrite !PTree.gsspec.
    destruct (peq id k); rewrite ?PTree.gempty; reflexivity.
Qed.

Lemma of_list_fold (l : list (ident * A)) :
  PTree_Properties.of_list l = fold_left add_def l (PTree.empty A).
Proof. reflexivity. Qed.

Lemma of_list_cons k (v : A) l id :
  (PTree_Properties.of_list ((k, v) :: l)) ! id =
  match (PTree_Properties.of_list l) ! id with
  | Some x => Some x
  | None => if peq id k then Some v else None
  end.
Proof.
  rewrite !of_list_fold.
  change (fold_left add_def ((k, v) :: l) (PTree.empty A))
    with (fold_left add_def l (PTree.set k v (PTree.empty A))).
  rewrite (fold_add_get l (PTree.set k v (PTree.empty A))).
  destruct ((fold_left add_def l (PTree.empty A)) ! id); auto.
  rewrite PTree.gsspec, PTree.gempty. reflexivity.
Qed.

End OF_LIST.

Lemma fold_add_map {A B : Type} (f : A -> B) (l : list (ident * A)) :
  forall (m : PTree.t A) (m' : PTree.t B),
  (forall id, m' ! id = option_map f (m ! id)) ->
  forall id,
  (fold_left add_def (map (fun d => (fst d, f (snd d))) l) m') ! id =
  option_map f ((fold_left add_def l m) ! id).
Proof.
  induction l as [| [k v] l IH]; intros m m' H id; simpl.
  - apply H.
  - apply IH. intros id'. unfold add_def; simpl. rewrite !PTree.gsspec.
    destruct (peq id' k); auto.
Qed.

Lemma of_list_map {A B : Type} (f : A -> B) (l : list (ident * A)) id :
  (PTree_Properties.of_list (map (fun d => (fst d, f (snd d))) l)) ! id =
  option_map f ((PTree_Properties.of_list l) ! id).
Proof.
  rewrite !of_list_fold.
  apply fold_add_map. intros id'. rewrite !PTree.gempty. reflexivity.
Qed.

(** ** The side conditions *)

(** No initial value of a global variable holds the address of the
    counter's name. *)
Definition counter_not_in_data (p : Clight.program) : Prop :=
  forall id v ofs, In (id, Gvar v) (Ctypes.prog_defs p) ->
                   ~ In (Init_addrof _fvz_ticks ofs) (gvar_init v).

(** No function of the program has a jump or a label. *)
Definition no_jumps (p : Clight.program) : Prop :=
  forall id f, In (id, Gfun (Internal f)) (Ctypes.prog_defs p) ->
               TickBound.plain (fn_body f) = true.

(** What the theorems about erasure ask of a program.  The first part is
    the condition of [TickStatements.v].  The second: the counter's name
    is not among the names the program makes public.  A program can list
    a name it does not define, and outside functions can see public
    names.  The third is needed for the theorem to hold at all:
    [EraseNeedsData.v] has a program that fails it and that the theorem
    is false of. *)
Definition can_be_instrumented (p : Clight.program) : Prop :=
  names_are_new p /\
  ~ In _fvz_ticks (Ctypes.prog_public p) /\
  counter_not_in_data p /\
  no_jumps p.

Section ERASE.

Variable budget : int64.
Variable p : Clight.program.

Hypothesis fresh : ~ In _fvz_ticks (map fst (Ctypes.prog_defs p)).
Hypothesis private : ~ In _fvz_ticks (Ctypes.prog_public p).
Hypothesis no_address : counter_not_in_data p.

Let tp : Clight.program := instrument_program budget p.

(** The global environment of the program with ticks, and of the program
    as written. *)
Let ge : Genv.t Clight.fundef type := Genv.globalenv tp.
Let oge : Genv.t Clight.fundef type := Genv.globalenv p.

(** ** Definitions by name *)

Lemma defmap_cons id :
  (prog_defmap tp) ! id =
  match option_map instrument_globdef ((prog_defmap p) ! id) with
  | Some x => Some x
  | None => if peq id _fvz_ticks then Some (Gvar (counter budget)) else None
  end.
Proof.
  unfold prog_defmap.
  change (AST.prog_defs (program_of_program tp))
    with ((_fvz_ticks, Gvar (counter budget))
          :: map (fun d => (fst d, instrument_globdef (snd d)))
                 (AST.prog_defs (program_of_program p))).
  rewrite of_list_cons, of_list_map. reflexivity.
Qed.

Lemma defmap_other id :
  id <> _fvz_ticks ->
  (prog_defmap tp) ! id = option_map instrument_globdef ((prog_defmap p) ! id).
Proof.
  intros Hid. rewrite defmap_cons.
  destruct ((prog_defmap p) ! id); simpl; auto.
  destruct (peq id _fvz_ticks) as [e | e]; [elim Hid; exact e | reflexivity].
Qed.

Lemma defmap_fresh : (prog_defmap p) ! _fvz_ticks = None.
Proof.
  destruct ((prog_defmap p) ! _fvz_ticks) eqn:E; auto.
  exfalso. apply fresh. apply in_prog_defmap in E.
  change _fvz_ticks with (fst (_fvz_ticks, g)). apply in_map. exact E.
Qed.

Lemma defmap_counter :
  (prog_defmap tp) ! _fvz_ticks = Some (Gvar (counter budget)).
Proof.
  rewrite defmap_cons, defmap_fresh. simpl.
  destruct (peq _fvz_ticks _fvz_ticks) as [e | e]; [reflexivity | elim e; reflexivity].
Qed.

(** A name of the program with ticks other than the counter is a name of
    the program as written, with the definition that instrumenting it
    gives. *)
Lemma defs_by_name id b g :
  id <> _fvz_ticks ->
  Genv.find_symbol ge id = Some b -> Genv.find_def ge b = Some g ->
  exists b' g', Genv.find_symbol oge id = Some b' /\
                Genv.find_def oge b' = Some g' /\
                g = instrument_globdef g'.
Proof.
  intros Hid Hs Hd.
  assert (M : (prog_defmap tp) ! id = Some g).
  { apply Genv.find_def_symbol. exists b. auto. }
  rewrite defmap_other in M by auto.
  destruct ((prog_defmap p) ! id) as [g' |] eqn:E; inv M.
  apply Genv.find_def_symbol in E. destruct E as (b' & Hs' & Hd').
  exists b', g'. auto.
Qed.

(** Every name of the program with ticks has a definition. *)
Lemma symbol_defined (q : Clight.program) id b :
  Genv.find_symbol (Genv.globalenv q) id = Some b ->
  exists g, Genv.find_def (Genv.globalenv q) b = Some g.
Proof.
  intros Hs.
  destruct (prog_defmap_dom q id) as (g & Hg).
  { eapply Genv.find_symbol_inversion; eauto. }
  apply Genv.find_def_symbol in Hg. destruct Hg as (b' & Hs' & Hd).
  exists g. congruence.
Qed.

Lemma symbol_kept id b :
  id <> _fvz_ticks -> Genv.find_symbol ge id = Some b ->
  exists b', Genv.find_symbol oge id = Some b'.
Proof.
  intros Hid Hs. destruct (symbol_defined tp _ _ Hs) as (g & Hd).
  destruct (defs_by_name _ _ _ Hid Hs Hd) as (b' & g' & ? & _). eauto.
Qed.

Lemma symbol_back id b' :
  Genv.find_symbol oge id = Some b' ->
  id <> _fvz_ticks /\ exists b, Genv.find_symbol ge id = Some b.
Proof.
  intros Hs. destruct (symbol_defined p _ _ Hs) as (g' & Hd).
  assert (M : (prog_defmap p) ! id = Some g').
  { apply Genv.find_def_symbol. exists b'. auto. }
  assert (Hid : id <> _fvz_ticks).
  { intros ->. rewrite defmap_fresh in M. discriminate. }
  split; auto.
  assert (M' : (prog_defmap tp) ! id = Some (instrument_globdef g')).
  { rewrite defmap_other by auto. rewrite M. reflexivity. }
  apply Genv.find_def_symbol in M'. destruct M' as (b & ? & _). eauto.
Qed.

Lemma counter_symbol :
  exists cb, Genv.find_symbol ge _fvz_ticks = Some cb /\
             Genv.find_def ge cb = Some (Gvar (counter budget)).
Proof.
  apply Genv.find_def_symbol. exact defmap_counter.
Qed.

Lemma counter_not_original : Genv.find_symbol oge _fvz_ticks = None.
Proof.
  destruct (Genv.find_symbol oge _fvz_ticks) eqn:E; auto.
  apply symbol_back in E. destruct E as (E & _). congruence.
Qed.

(** ** The injection at the start

    A block of the program with ticks goes to the block of the same name
    in the program as written.  The counter has no such block. *)
Definition init_meminj : meminj :=
  fun b =>
    match Genv.invert_symbol ge b with
    | Some id =>
        match Genv.find_symbol oge id with
        | Some b' => Some (b', 0)
        | None => None
        end
    | None => None
    end.

Lemma init_meminj_eq id b b' :
  Genv.find_symbol ge id = Some b -> Genv.find_symbol oge id = Some b' ->
  init_meminj b = Some (b', 0).
Proof.
  intros. unfold init_meminj.
  erewrite Genv.find_invert_symbol by eauto. rewrite H0. reflexivity.
Qed.

Lemma init_meminj_invert b b' delta :
  init_meminj b = Some (b', delta) ->
  delta = 0 /\ exists id, id <> _fvz_ticks /\
                          Genv.find_symbol ge id = Some b /\
                          Genv.find_symbol oge id = Some b'.
Proof.
  unfold init_meminj. intros H.
  destruct (Genv.invert_symbol ge b) as [id |] eqn:S; try discriminate.
  destruct (Genv.find_symbol oge id) as [b'' |] eqn:F; inv H.
  split; auto. exists id. split; [| split]; auto.
  - eapply symbol_back; eauto.
  - apply Genv.invert_find_symbol; auto.
Qed.

(** ** What an injection must keep of the globals *)

Record globals_kept (j : meminj) : Prop := {
  (* a name other than the counter: the same name, mapped *)
  gk_symbol : forall id b,
    id <> _fvz_ticks -> Genv.find_symbol ge id = Some b ->
    exists b', Genv.find_symbol oge id = Some b' /\ j b = Some (b', 0);
  (* the counter is left out *)
  gk_counter : forall cb,
    Genv.find_symbol ge _fvz_ticks = Some cb -> j cb = None;
  (* a mapped definition is the instrumented form of its image *)
  gk_def : forall b b' delta g,
    j b = Some (b', delta) -> Genv.find_def ge b = Some g ->
    delta = 0 /\ exists g', Genv.find_def oge b' = Some g' /\
                            g = instrument_globdef g';
  (* a block mapped onto a definition is a definition *)
  gk_image : forall b b' delta g',
    j b = Some (b', delta) -> Genv.find_def oge b' = Some g' ->
    exists g, Genv.find_def ge b = Some g
}.

Lemma init_meminj_keeps : globals_kept init_meminj.
Proof.
  constructor.
  - intros id b Hid Hs. destruct (symbol_kept _ _ Hid Hs) as (b' & Hs').
    exists b'. split; auto. eapply init_meminj_eq; eauto.
  - intros cb Hs. unfold init_meminj.
    erewrite Genv.find_invert_symbol by eauto.
    rewrite counter_not_original. reflexivity.
  - intros b b' delta g Hj Hd.
    apply init_meminj_invert in Hj. destruct Hj as (-> & id & Hid & Hs & Hs').
    split; auto.
    destruct (defs_by_name _ _ _ Hid Hs Hd) as (b2 & g' & Hs2 & Hd2 & ->).
    exists g'. split; auto. congruence.
  - intros b b' delta g' Hj Hd.
    apply init_meminj_invert in Hj. destruct Hj as (-> & id & Hid & Hs & Hs').
    eapply symbol_defined; eauto.
Qed.

(** ** Start-up memories

    If the program with ticks has a start-up memory, so has the program
    as written, and the first injects into the second. *)

Lemma instrumented_var id v :
  In (id, Gvar v) (Ctypes.prog_defs p) -> In (id, Gvar v) (Ctypes.prog_defs tp).
Proof.
  intros H. unfold tp, instrument_program; simpl. right.
  change (id, Gvar v)
    with ((fun d : ident * globdef Clight.fundef type =>
             (fst d, instrument_globdef (snd d))) (id, Gvar v)).
  apply in_map. exact H.
Qed.

Lemma original_starts m :
  Genv.init_mem tp = Some m -> exists m', Genv.init_mem p = Some m'.
Proof.
  intros Hm. apply Genv.init_mem_exists. intros id v Hin.
  exploit Genv.init_mem_inversion;
    [exact Hm | exact (instrumented_var _ _ Hin) |]. intros (Hal & Hsym).
  split; auto.
  intros i o Hi. destruct (Hsym i o Hi) as (b & Hb).
  apply (symbol_kept i b); auto.
  intros ->. exact (no_address _ _ _ Hin Hi).
Qed.

Lemma init_bytes_inject il :
  (forall ofs, ~ In (Init_addrof _fvz_ticks ofs) il) ->
  list_forall2 (memval_inject init_meminj)
    (Genv.bytes_of_init_data_list ge il) (Genv.bytes_of_init_data_list oge il).
Proof.
  induction il as [| d il IH]; simpl; intros Hno.
  - constructor.
  - apply list_forall2_app.
    + destruct d; simpl; try apply inj_bytes_inject.
      * induction (Z.to_nat z); simpl; constructor; auto; constructor.
      * destruct (Genv.find_symbol ge i) as [b |] eqn:S.
        -- assert (Hi : i <> _fvz_ticks).
           { intros ->. apply (Hno i0). left. reflexivity. }
           destruct (gk_symbol _ init_meminj_keeps i b Hi S) as (b' & S' & J).
           rewrite S'. apply inj_value_inject.
           econstructor; eauto. symmetry. apply Ptrofs.add_zero.
        -- destruct (Genv.find_symbol oge i) as [b' |] eqn:S'.
           ++ apply symbol_back in S'. destruct S' as (_ & b & S'). congruence.
           ++ apply repeat_Undef_inject_self.
    + apply IH. intros ofs H. apply (Hno ofs). right. exact H.
Qed.

Lemma init_meminj_defs b b' delta :
  init_meminj b = Some (b', delta) ->
  delta = 0 /\ exists id g',
    Genv.find_symbol ge id = Some b /\ Genv.find_symbol oge id = Some b' /\
    Genv.find_def ge b = Some (instrument_globdef g') /\
    Genv.find_def oge b' = Some g'.
Proof.
  intros Hj. destruct (init_meminj_invert _ _ _ Hj) as (-> & id & Hid & Hs & Hs').
  split; auto.
  destruct (symbol_defined tp _ _ Hs) as (g & Hd).
  destruct (defs_by_name _ _ _ Hid Hs Hd) as (b2 & g' & Hs2 & Hd2 & ->).
  assert (b2 = b') by congruence. subst b2.
  exists id, g'. auto.
Qed.

Lemma getN_forall2 (P : memval -> memval -> Prop) c1 c2 i :
  forall n q, list_forall2 P (Mem.getN n q c1) (Mem.getN n q c2) ->
  q <= i < q + Z.of_nat n -> P (ZMap.get i c1) (ZMap.get i c2).
Proof.
  induction n as [| n IH]; intros q H Hi.
  - simpl in Hi. lia.
  - simpl Mem.getN in H. inv H. destruct (zeq i q) as [-> | Hne]; auto.
    apply (IH (q + 1)); auto. rewrite Nat2Z.inj_succ in Hi. lia.
Qed.

Lemma var_of_original b' v :
  Genv.find_def oge b' = Some (Gvar v) ->
  forall ofs, ~ In (Init_addrof _fvz_ticks ofs) (gvar_init v).
Proof.
  intros Hd ofs. destruct (Genv.find_def_inversion p b' Hd) as (id & Hin).
  exact (no_address id v ofs Hin).
Qed.

Local Transparent Mem.loadbytes.

Section MEMORIES.

Variables m m' : mem.
Hypothesis start : Genv.init_mem tp = Some m.
Hypothesis start' : Genv.init_mem p = Some m'.

Lemma init_mem_inj : Mem.mem_inj init_meminj m m'.
Proof.
  pose proof (Genv.init_mem_characterization_gen tp start) as G.
  pose proof (Genv.init_mem_characterization_gen p start') as G'.
  constructor.
  - intros b b' delta ofs k pm Hj Hp.
    destruct (init_meminj_defs _ _ _ Hj) as (-> & id & g' & Hs & Hs' & Hd & Hd').
    specialize (G _ _ Hd). specialize (G' _ _ Hd').
    rewrite Z.add_0_r.
    destruct g' as [f | v]; simpl in G.
    + destruct G as (_ & Q). destruct G' as (P' & _).
      destruct (Q _ _ _ Hp) as (-> & ->). apply Mem.perm_cur. exact P'.
    + destruct G as (_ & Q & _). destruct G' as (P' & _).
      destruct (Q _ _ _ Hp) as (Hr & Ho).
      apply Mem.perm_cur. eapply Mem.perm_implies; [apply P'; lia | exact Ho].
  - intros b b' delta x y pm Hj.
    destruct (init_meminj_invert _ _ _ Hj) as (-> & _). intros.
    apply Z.divide_0_r.
  - intros b ofs b' delta Hj Hp.
    destruct (init_meminj_defs _ _ _ Hj) as (-> & id & g' & Hs & Hs' & Hd & Hd').
    pose proof (G _ _ Hd) as I. pose proof (G' _ _ Hd') as I'.
    rewrite Z.add_0_r.
    destruct g' as [f | v]; simpl in I.
    + destruct I as (_ & Q). destruct (Q _ _ _ Hp) as (_ & E). discriminate E.
    + destruct I as (_ & Q & _ & L). destruct I' as (_ & _ & _ & L').
      destruct (Q _ _ _ Hp) as (Hr & Ho).
      assert (NV : gvar_volatile v = false).
      { unfold Genv.perm_globvar in Ho. destruct (gvar_volatile v); auto. inv Ho. }
      specialize (L NV). specialize (L' NV).
      revert L. unfold Mem.loadbytes.
      destruct Mem.range_perm_dec; intros L; [injection L as L | discriminate L].
      revert L'. unfold Mem.loadbytes.
      destruct Mem.range_perm_dec; intros L'; [injection L' as L' | discriminate L'].
      apply getN_forall2
        with (q := 0) (n := Z.to_nat (init_data_list_size (gvar_init v))).
      * rewrite L, L'. apply init_bytes_inject. eapply var_of_original; eauto.
      * rewrite Z2Nat.id by (apply Z.ge_le; apply init_data_list_size_pos). lia.
Qed.

Lemma init_mem_inject : Mem.inject init_meminj m m'.
Proof.
  pose proof (Genv.init_mem_characterization_gen tp start) as G.
  pose proof (Genv.init_mem_characterization_gen p start') as G'.
  constructor.
  - exact init_mem_inj.
  - intros b Hv. destruct (init_meminj b) as [[b' delta] |] eqn:Hj; auto.
    elim Hv. destruct (init_meminj_invert _ _ _ Hj) as (_ & id & _ & Hs & _).
    eapply Genv.find_symbol_not_fresh; eauto.
  - intros b b' delta Hj.
    destruct (init_meminj_invert _ _ _ Hj) as (_ & id & _ & _ & Hs').
    eapply Genv.find_symbol_not_fresh; eauto.
  - intros b1 b1' d1 b2 b2' d2 o1 o2 Hne J1 J2 _ _.
    destruct (init_meminj_invert _ _ _ J1) as (_ & id1 & _ & S1 & S1').
    destruct (init_meminj_invert _ _ _ J2) as (_ & id2 & _ & S2 & S2').
    left. destruct (ident_eq id1 id2) as [-> | Hid]; [congruence |].
    eapply Genv.global_addresses_distinct; eauto.
  - intros b b' delta ofs Hj _.
    destruct (init_meminj_invert _ _ _ Hj) as (-> & _).
    split; [lia |]. generalize (Ptrofs.unsigned_range_2 ofs). lia.
  - intros b ofs b' delta k pm Hj Hp.
    destruct (init_meminj_defs _ _ _ Hj) as (-> & id & g' & Hs & Hs' & Hd & Hd').
    specialize (G _ _ Hd). specialize (G' _ _ Hd').
    rewrite Z.add_0_r in Hp. left.
    destruct g' as [f | v]; simpl in G.
    + destruct G as (P & _). destruct G' as (_ & Q').
      destruct (Q' _ _ _ Hp) as (-> & ->). apply Mem.perm_cur. exact P.
    + destruct G as (P & _). destruct G' as (_ & Q' & _).
      destruct (Q' _ _ _ Hp) as (Hr & Ho).
      apply Mem.perm_cur. eapply Mem.perm_implies; [apply P; lia | exact Ho].
  - intros b b' delta ofs Hj _ _.
    destruct (init_meminj_invert _ _ _ Hj) as (-> & _). reflexivity.
Qed.

End MEMORIES.

(** ** What is kept as the two programs run

    The injection grows.  It keeps the globals as long as every global
    block stays valid on both sides. *)

Record globals_live (j : meminj) (m m' : mem) : Prop := {
  gl_kept : globals_kept j;
  gl_src : Ple (Genv.genv_next ge) (Mem.nextblock m);
  gl_tgt : Ple (Genv.genv_next oge) (Mem.nextblock m')
}.

Theorem start_erased m :
  Genv.init_mem tp = Some m ->
  exists m', Genv.init_mem p = Some m' /\
             Mem.inject init_meminj m m' /\
             globals_live init_meminj m m'.
Proof.
  intros Hm. destruct (original_starts m Hm) as (m' & Hm').
  exists m'. split; [exact Hm' |]. split; [exact (init_mem_inject m m' Hm Hm') |].
  constructor.
  - exact init_meminj_keeps.
  - unfold ge. erewrite Genv.init_mem_genv_next by eassumption. apply Ple_refl.
  - unfold oge. erewrite Genv.init_mem_genv_next by eassumption. apply Ple_refl.
Qed.

Lemma def_valid (q : Clight.program) b g mq :
  Genv.find_def (Genv.globalenv q) b = Some g ->
  Ple (Genv.genv_next (Genv.globalenv q)) (Mem.nextblock mq) ->
  Mem.valid_block mq b.
Proof.
  intros Hd Hle. unfold Genv.find_def in Hd.
  apply Genv.genv_defs_range in Hd.
  unfold Mem.valid_block, Plt, Ple in *. lia.
Qed.

Lemma symbol_valid (q : Clight.program) id b mq :
  Genv.find_symbol (Genv.globalenv q) id = Some b ->
  Ple (Genv.genv_next (Genv.globalenv q)) (Mem.nextblock mq) ->
  Mem.valid_block mq b.
Proof.
  intros Hs Hle. unfold Genv.find_symbol in Hs.
  apply Genv.genv_symb_range in Hs.
  unfold Mem.valid_block, Plt, Ple in *. lia.
Qed.

Lemma globals_kept_incr j j' m m' :
  globals_live j m m' -> inject_incr j j' -> inject_separated j j' m m' ->
  globals_kept j'.
Proof.
  intros [K Hs Ht] Hincr Hsep. constructor.
  - intros id b Hid S. destruct (gk_symbol _ K _ _ Hid S) as (b' & S' & J).
    exists b'. split; auto.
  - intros cb S. destruct (j' cb) as [[b' d] |] eqn:J'; auto.
    destruct (Hsep _ _ _ (gk_counter _ K _ S) J') as (Hv & _).
    elim Hv. exact (symbol_valid tp _ _ _ S Hs).
  - intros b b' delta g J' D.
    destruct (j b) as [[b0 d0] |] eqn:J.
    + rewrite (Hincr _ _ _ J) in J'. inv J'. eapply gk_def; eauto.
    + destruct (Hsep _ _ _ J J') as (Hv & _). elim Hv.
      exact (def_valid tp _ _ _ D Hs).
  - intros b b' delta g' J' D'.
    destruct (j b) as [[b0 d0] |] eqn:J.
    + rewrite (Hincr _ _ _ J) in J'. inv J'. eapply gk_image; eauto.
    + destruct (Hsep _ _ _ J J') as (_ & Hv). elim Hv.
      exact (def_valid p _ _ _ D' Ht).
Qed.

(** ** Calls of outside functions *)

Lemma public_same id :
  Genv.public_symbol oge id = Genv.public_symbol ge id.
Proof.
  assert (E : Genv.genv_public ge = Genv.genv_public oge).
  { unfold ge, oge. rewrite !Genv.globalenv_public. reflexivity. }
  assert (P : ~ In _fvz_ticks (Genv.genv_public oge)).
  { unfold oge. rewrite Genv.globalenv_public. exact private. }
  unfold Genv.public_symbol. rewrite E.
  destruct (peq id _fvz_ticks) as [-> | Hid].
  - rewrite counter_not_original. destruct counter_symbol as (cb & Hc & _).
    rewrite Hc. destruct In_dec as [i | n]; simpl; [elim (P i) | reflexivity].
  - destruct (Genv.find_symbol ge id) as [b |] eqn:S.
    + destruct (symbol_kept _ _ Hid S) as (b' & ->). reflexivity.
    + destruct (Genv.find_symbol oge id) as [b' |] eqn:S'; auto.
      apply symbol_back in S'. destruct S' as (_ & b & S'). congruence.
Qed.

Lemma symbols_inject_kept j : globals_kept j -> symbols_inject j ge oge.
Proof.
  intros K. split; [| split; [| split]].
  - intros id. simpl. apply public_same.
  - intros id b1 b2 delta Hj Hs. simpl in Hs |- *.
    destruct (peq id _fvz_ticks) as [-> | Hid].
    + rewrite (gk_counter _ K _ Hs) in Hj. discriminate.
    + destruct (gk_symbol _ K _ _ Hid Hs) as (b' & Hs' & Hj').
      rewrite Hj in Hj'. inv Hj'. auto.
  - intros id b1 Hpub Hs. simpl in Hpub, Hs |- *.
    assert (Hid : id <> _fvz_ticks).
    { intros ->. rewrite <- public_same in Hpub.
      unfold Genv.public_symbol in Hpub.
      rewrite counter_not_original in Hpub. discriminate. }
    destruct (gk_symbol _ K _ _ Hid Hs) as (b' & Hs' & Hj'). exists b'. auto.
  - intros b1 b2 delta Hj. simpl.
    unfold Genv.block_is_volatile, Genv.find_var_info.
    destruct (Genv.find_def ge b1) as [g |] eqn:D.
    + destruct (gk_def _ K _ _ _ _ Hj D) as (_ & g' & D' & ->). rewrite D'.
      destruct g'; reflexivity.
    + destruct (Genv.find_def oge b2) as [g' |] eqn:D'; auto.
      destruct (gk_image _ K _ _ _ _ Hj D') as (g & D2). congruence.
Qed.

(** A call of an outside function by the program with ticks is matched by
    the same call in the program as written: the same events, results
    that inject, and nothing unmapped is changed.  The counter is
    unmapped, so the call leaves it as it was. *)
Theorem outside_call_erased ef j m m' vargs vargs' t vres m2 :
  globals_live j m m' ->
  external_call ef ge vargs m t vres m2 ->
  Mem.inject j m m' -> Val.inject_list j vargs vargs' ->
  exists j' vres' m2',
    external_call ef oge vargs' m' t vres' m2' /\
    Val.inject j' vres vres' /\
    Mem.inject j' m2 m2' /\
    Mem.unchanged_on (loc_unmapped j) m m2 /\
    inject_incr j j' /\
    inject_separated j j' m m' /\
    globals_live j' m2 m2'.
Proof.
  intros L Hc Hm Ha.
  exploit external_call_mem_inject_gen;
    [exact (symbols_inject_kept _ (gl_kept _ _ _ L)) | exact Hc | exact Hm
     | exact Ha |].
  intros (j' & vres' & m2' & Hc' & Hr & Hm' & Hun & _ & Hincr & Hsep).
  exists j', vres', m2'.
  split; [exact Hc' |]. split; [exact Hr |]. split; [exact Hm' |].
  split; [exact Hun |]. split; [exact Hincr |]. split; [exact Hsep |].
  constructor.
  - eapply globals_kept_incr; eauto.
  - eapply Ple_trans; [exact (gl_src _ _ _ L) |].
    eapply external_call_nextblock; eauto.
  - eapply Ple_trans; [exact (gl_tgt _ _ _ L) |].
    eapply external_call_nextblock; eauto.
Qed.

End ERASE.
