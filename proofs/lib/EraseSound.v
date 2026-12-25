(** * Erasing the ticks keeps behavior

    The second theorem of ledger entry T0002, proven.

    [erasure_preserves_behavior]: take a program that can be
    instrumented, in the sense of [EraseGlobals.v], and instrument it
    with any budget.  If the program with ticks never goes wrong, every
    behavior of the program as written is a behavior of the program with
    ticks.  [erased_never_goes_wrong]: so the program as written never
    goes wrong.

    The semantics is the one VST's soundness theorem speaks of, in which
    parameters are temporaries.

    How.  Every step of the program with ticks is one step of the
    program as written, or a step inside a tick, which the program as
    written does not take.  [phase] says where in a tick the program with
    ticks is, with the number of steps left in the tick.  That number is
    the index of the simulation.  A tick that finds its counter at zero
    is at a jump to a label no function has, and has no step.
    CompCert's theorems then turn the simulation round, as in
    [JumpsSound.v]: Clight is determinate, so a simulation in this
    direction gives one in the other.

    - [match_cont], [match_states]: the relation between the two
      programs' states.
    - [tick_sim], [regular_sim], [step_sim]: a step inside a tick, a
      step outside one, and any step.
    - [erased_forward]: the simulation.

    What is not covered.  A program with a jump or a label.  A program
    in which a client sets the counter again between calls: that
    assignment is instrumentation too, and [instrument_program] does not
    add it.

    The statement stood in [TickStatements.v] until 2026-12-24 with one
    side condition, and was false: see [EraseNeedsData.v].

    Needs CompCert only.  CompCert's proof for its pass that puts local
    variables in temporaries was read as a model.  None of its text is
    here. *)

From compcert Require Import Coqlib Maps Integers Floats AST Ctypes Cop Values
  Memory Events Globalenvs Smallstep Behaviors Clight Clightdefs.
From Stdlib Require Import List Lia Wf_nat.
From fvzlib.proofs.lib Require Import Executions Ticks TickStatements
  TickBound ClightDeterminate.
From fvzlib.proofs.lib Require Import EraseGlobals EraseExprs EraseFrames.
Import ListNotations.

(** The pieces of a tick. *)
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

Lemma tick_is : tick = tick_whole.
Proof. reflexivity. Qed.

(** Where the program with ticks is, when a tick stands before [rest]
    with continuation [k].  The number is the steps left in the tick. *)
Inductive phase (rest : statement) (k : cont) : nat -> statement -> cont -> Prop :=
| ph_none : phase rest k 0 rest k
| ph_done : phase rest k 1 Sskip (Kseq rest k)
| ph_write : phase rest k 2 tick_write (Kseq rest k)
| ph_tested : phase rest k 3 Sskip (Kseq tick_write (Kseq rest k))
| ph_stuck : phase rest k 3 (Sgoto _fvz_exhausted) (Kseq tick_write (Kseq rest k))
| ph_test : phase rest k 4 tick_test (Kseq tick_write (Kseq rest k))
| ph_rest : phase rest k 5 tick_rest (Kseq rest k)
| ph_read_done : phase rest k 6 Sskip (Kseq tick_rest (Kseq rest k))
| ph_read : phase rest k 7 tick_read (Kseq tick_rest (Kseq rest k))
| ph_tick : phase rest k 8 tick_whole (Kseq rest k)
| ph_start : phase rest k 9 (Ssequence tick_whole rest) k.

Lemma ok_plain :
  (forall s, ok s -> plain s = true) /\
  (forall cases, ok_cases cases -> plain_cases cases = true).
Proof.
  apply stmt_cases_ind; simpl; intros; auto; try contradiction;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    rewrite ?andb_true_iff; repeat split; auto.
Qed.

Lemma no_exhausted f :
  fun_ok f ->
  forall k, find_label _fvz_exhausted (fn_body (instrument_function f)) k = None.
Proof.
  intros [_ B] k.
  change (fn_body (instrument_function f))
    with (Ssequence tick_whole (add_ticks (fn_body f))).
  simpl.
  apply (proj1 find_label_exhausted). apply (proj1 add_ticks_ticked).
  apply (proj1 ok_plain). exact B.
Qed.

Lemma type_of_instrumented fd :
  type_of_fundef (instrument_fundef fd) = type_of_fundef fd.
Proof. destruct fd; reflexivity. Qed.

Lemma switch_arg_inject j v v' ty n :
  Val.inject j v v' -> sem_switch_arg v ty = Some n ->
  sem_switch_arg v' ty = Some n.
Proof.
  unfold sem_switch_arg. intros I.
  destruct (classify_switch ty); destruct v; try discriminate; inv I; auto.
Qed.

Lemma storev_unmapped j chunk m b ofs v m2 m' :
  Mem.inject j m m' -> Mem.storev chunk m (Vptr b ofs) v = Some m2 ->
  j b = None -> Mem.inject j m2 m'.
Proof.
  unfold Mem.storev. destruct zle; intros I S J; [| discriminate].
  eapply Mem.store_unmapped_inject; eauto.
Qed.

(** A rule for [skip], [break] or [continue] that inversion offers for
    another statement. *)
Ltac absurd_or :=
  match goal with
  | H : _ = Sskip \/ _ = Scontinue |- _ => destruct H as [H | H]; discriminate H
  | H : _ = Sskip \/ _ = Sbreak |- _ => destruct H as [H | H]; discriminate H
  end.

Section SIM.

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

Inductive match_cont (j : meminj) : cont -> cont -> Prop :=
| mc_stop : match_cont j Kstop Kstop
| mc_seq s k tk :
    ok s -> match_cont j k tk ->
    match_cont j (Kseq (add_ticks s) k) (Kseq s tk)
| mc_loop1 s1 s2 k tk :
    ok s1 -> ok s2 -> match_cont j k tk ->
    match_cont j (Kloop1 (Ssequence tick_whole (add_ticks s1)) (add_ticks s2) k)
                 (Kloop1 s1 s2 tk)
| mc_loop2 s1 s2 k tk :
    ok s1 -> ok s2 -> match_cont j k tk ->
    match_cont j (Kloop2 (Ssequence tick_whole (add_ticks s1)) (add_ticks s2) k)
                 (Kloop2 s1 s2 tk)
| mc_switch k tk :
    match_cont j k tk -> match_cont j (Kswitch k) (Kswitch tk)
| mc_call optid f e le k te tle tk :
    fun_ok f -> env_erased j e te -> temps_erased j le tle ->
    e ! _fvz_ticks = None -> match_cont j k tk ->
    match_cont j (Kcall optid (instrument_function f) e le k)
                 (Kcall optid f te tle tk).

Local Hint Constructors match_cont : core.

Lemma match_cont_incr j j' k tk :
  inject_incr j j' -> match_cont j k tk -> match_cont j' k tk.
Proof.
  intros I M. induction M;
    econstructor; eauto using env_erased_incr, temps_erased_incr.
Qed.

Lemma match_call_cont j k tk :
  match_cont j k tk -> match_cont j (call_cont k) (call_cont tk).
Proof. induction 1; simpl; auto. Qed.

Lemma match_is_call_cont j k tk :
  match_cont j k tk -> is_call_cont k -> is_call_cont tk.
Proof. destruct 1; simpl; auto. Qed.

Inductive match_states : nat -> state -> state -> Prop :=
| ms_state n f s st k kt e le m tk te tle m' j :
    phase (add_ticks s) k n st kt ->
    fun_ok f -> ok s -> match_cont j k tk ->
    env_erased j e te -> temps_erased j le tle -> e ! _fvz_ticks = None ->
    Mem.inject j m m' -> globals_live budget p j m m' ->
    match_states n (State (instrument_function f) st kt e le m)
                   (State f s tk te tle m')
| ms_call fd vargs k m vargs' tk m' j :
    (forall f, fd = Internal f -> fun_ok f) ->
    Val.inject_list j vargs vargs' -> match_cont j k tk ->
    Mem.inject j m m' -> globals_live budget p j m m' ->
    match_states 0 (Callstate (instrument_fundef fd) vargs k m)
                   (Callstate fd vargs' tk m')
| ms_return v k m v' tk m' j :
    Val.inject j v v' -> match_cont j k tk ->
    Mem.inject j m m' -> globals_live budget p j m m' ->
    match_states 0 (Returnstate v k m) (Returnstate v' tk m').

Lemma ms_regular f s st k e le m tk te tle m' j :
  st = add_ticks s ->
  fun_ok f -> ok s -> match_cont j k tk ->
  env_erased j e te -> temps_erased j le tle -> e ! _fvz_ticks = None ->
  Mem.inject j m m' -> globals_live budget p j m m' ->
  match_states 0 (State (instrument_function f) st k e le m)
                 (State f s tk te tle m').
Proof. intros ->. intros. econstructor; eauto. constructor. Qed.

Lemma live_next j m m' m2 m2' :
  globals_live budget p j m m' ->
  Mem.nextblock m2 = Mem.nextblock m -> Mem.nextblock m2' = Mem.nextblock m' ->
  globals_live budget p j m2 m2'.
Proof.
  intros [K A B] E E'.
  constructor; [exact K | rewrite E; exact A | rewrite E'; exact B].
Qed.

Lemma frees_erased j e te m m' m1 :
  env_erased j e te -> Mem.inject j m m' -> globals_live budget p j m m' ->
  Mem.free_list m (blocks_of_env ge e) = Some m1 ->
  exists m1', Mem.free_list m' (blocks_of_env oge te) = Some m1' /\
              Mem.inject j m1 m1' /\ globals_live budget p j m1 m1'.
Proof.
  intros He Hm L F.
  destruct (free_list_erased j _ _ (blocks_of_env_erased budget p j e te He)
              _ _ _ Hm F) as (m1' & F' & I).
  exists m1'. split; [exact F' |]. split; [exact I |].
  eapply live_next; eauto using free_list_nextblock.
Qed.

Lemma funct_ptr_erased j b b' delta fd :
  globals_kept budget p j -> j b = Some (b', delta) ->
  Genv.find_funct_ptr ge b = Some fd ->
  delta = 0 /\ exists fd0,
    Genv.find_funct_ptr oge b' = Some fd0 /\ fd = instrument_fundef fd0 /\
    (forall f, fd0 = Internal f -> fun_ok f).
Proof.
  intros K J F. apply Genv.find_funct_ptr_iff in F.
  destruct (gk_def _ _ _ K _ _ _ _ J F) as (-> & g' & D' & E).
  split; auto. destruct g' as [fd0 | v]; simpl in E; [| discriminate]. inv E.
  exists fd0. split; [apply Genv.find_funct_ptr_iff; exact D' |]. split; auto.
  intros f ->. destruct (Genv.find_def_inversion p b' D') as (id & Hin).
  eapply funs_ok; eauto.
Qed.

Lemma funct_erased j vf vf' fd :
  globals_kept budget p j -> Val.inject j vf vf' ->
  Genv.find_funct ge vf = Some fd ->
  exists fd0, Genv.find_funct oge vf' = Some fd0 /\
              fd = instrument_fundef fd0 /\
              (forall f, fd0 = Internal f -> fun_ok f).
Proof.
  intros K I F. destruct (Genv.find_funct_inv _ _ F) as (b & ->).
  rewrite Genv.find_funct_find_funct_ptr in F. inv I.
  match goal with J : j b = Some _ |- _ =>
    destruct (funct_ptr_erased _ _ _ _ _ K J F) as (-> & fd0 & F' & E & O) end.
  exists fd0. split; [| auto].
  replace (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0)) with Ptrofs.zero
    by (symmetry; apply Ptrofs.add_zero).
  rewrite Genv.find_funct_find_funct_ptr. exact F'.
Qed.

(** The store of a tick goes to the counter, which is not mapped. *)
Lemma tick_write_inject j e le m m' loc ofs bf v m2 :
  globals_kept budget p j -> e ! _fvz_ticks = None -> Mem.inject j m m' ->
  eval_lvalue ge e le m (Evar _fvz_ticks tulong) loc ofs bf ->
  assign_loc ge tulong m loc ofs bf v m2 ->
  Mem.inject j m2 m'.
Proof.
  intros K Ne Hm EL A. inv EL; [congruence |].
  assert (J : j loc = None) by (eapply gk_counter; eauto).
  inv A.
  - eapply storev_unmapped; eauto.
  - match goal with H : access_mode tulong = By_copy |- _ =>
      vm_compute in H; discriminate H end.
Qed.

(** ** A step inside a tick *)

Lemma tick_sim f s st kt k n e le m tk te tle m' j t S1' :
  phase (add_ticks s) k (S n) st kt ->
  fun_ok f -> ok s -> match_cont j k tk ->
  env_erased j e te -> temps_erased j le tle -> e ! _fvz_ticks = None ->
  Mem.inject j m m' -> globals_live budget p j m m' ->
  step2 ge (State (instrument_function f) st kt e le m) t S1' ->
  t = E0 /\ match_states n S1' (State f s tk te tle m').
Proof.
  intros P Fo So Mc He Hle Ne Hm L STEP.
  pose proof (gl_kept _ _ _ _ _ L) as K.
  inv P; inv STEP; try absurd_or;
    try match goal with H : is_call_cont (Kseq _ _) |- _ => elim H end;
    try match goal with
        | H : find_label _fvz_exhausted _ _ = Some _ |- _ =>
            rewrite (no_exhausted f Fo) in H; discriminate H
        end;
    (split; [reflexivity |]).
  - (* the tick is done *)
    econstructor; eauto. constructor.
  - (* the counter is written *)
    econstructor; eauto.
    + constructor.
    + eapply tick_write_inject; eauto.
    + eapply live_next; eauto using assign_loc_nextblock.
  - (* the test came out false *)
    econstructor; eauto. constructor.
  - (* the test *)
    destruct b; econstructor; eauto; constructor.
  - econstructor; eauto. constructor.
  - econstructor; eauto. constructor.
  - (* the counter is read *)
    econstructor; eauto using temps_erased_tick. constructor.
  - econstructor; eauto. constructor.
  - econstructor; eauto. constructor.
Qed.

(** ** A step outside a tick *)

Lemma regular_sim f s k e le m tk te tle m' j t S1' :
  fun_ok f -> ok s -> match_cont j k tk ->
  env_erased j e te -> temps_erased j le tle -> e ! _fvz_ticks = None ->
  Mem.inject j m m' -> globals_live budget p j m m' ->
  step2 ge (State (instrument_function f) (add_ticks s) k e le m) t S1' ->
  exists n' S2',
    (n' = 0 \/ n' = 9)%nat /\
    step2 oge (State f s tk te tle m') t S2' /\ match_states n' S1' S2'.
Proof.
  intros Fo So Mc He Hle Ne Hm L STEP.
  pose proof (gl_kept _ _ _ _ _ L) as K.
  destruct s; simpl in So; try contradiction; simpl add_ticks in STEP.
  - (* skip *)
    inv STEP; try absurd_or.
    + inv Mc. eexists 0%nat, _; (split; [left; reflexivity |]).
      split; [apply step_skip_seq |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
    + inv Mc. eexists 0%nat, _; (split; [left; reflexivity |]).
      split; [apply step_skip_or_continue_loop1; auto |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
    + inv Mc. eexists 0%nat, _; (split; [left; reflexivity |]).
      split; [apply step_skip_loop2 |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
    + match goal with F : Mem.free_list _ _ = Some _ |- _ =>
        destruct (frees_erased _ _ _ _ _ _ He Hm L F) as (m1' & F' & I & L')
      end.
      eexists 0%nat, _; (split; [left; reflexivity |]).
      split; [apply step_skip_call;
              [eapply match_is_call_cont; eauto | exact F'] |].
      econstructor; eauto.
    + inv Mc. eexists 0%nat, _; (split; [left; reflexivity |]).
      split; [apply step_skip_break_switch; auto |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
  - (* assign *)
    inv STEP; try absurd_or. destruct So as [C1 C2].
    exploit lvalue_erased; eauto. intros (b' & ofs' & EL' & Ip).
    exploit expr_erased; eauto. intros (v2' & EE' & Iv2).
    exploit sem_cast_inject; eauto. intros (v' & SC' & Iv).
    exploit assign_loc_erased; eauto. intros (m2' & AL' & Hm2).
    eexists 0%nat, _; (split; [left; reflexivity |]).
    split; [eapply step_assign; eauto |].
    apply ms_regular with (j := j); try reflexivity; simpl; auto.
    eapply live_next; eauto using assign_loc_nextblock.
  - (* set *)
    inv STEP; try absurd_or. exploit expr_erased; eauto. intros (v' & EE' & Iv).
    eexists 0%nat, _; (split; [left; reflexivity |]).
    split; [eapply step_set; eauto |].
    apply ms_regular with (j := j); try reflexivity; simpl; auto using temps_erased_set.
  - (* call *)
    inv STEP; try absurd_or. destruct So as [Ca Cl].
    exploit expr_erased; eauto. intros (vf' & EE' & Ivf).
    exploit exprlist_erased; eauto. intros (vargs' & EL' & Iargs).
    exploit funct_erased; eauto. intros (fd0 & FF & -> & Fok).
    eexists 0%nat, _; (split; [left; reflexivity |]). split.
    + eapply step_call; eauto.
      rewrite <- type_of_instrumented. eassumption.
    + econstructor; eauto.
  - (* builtin *)
    inv STEP; try absurd_or. exploit exprlist_erased; eauto. intros (vargs' & EL' & Iargs).
    exploit outside_call_erased; eauto.
    intros (j' & vres' & m2' & EC' & Ir & Hm2 & _ & Hincr & _ & L2).
    eexists 0%nat, _; (split; [left; reflexivity |]).
    split; [eapply step_builtin; eauto |].
    apply ms_regular with (j := j'); try reflexivity; simpl;
      eauto using match_cont_incr, env_erased_incr, temps_erased_opt,
                  temps_erased_incr.
  - (* sequence *)
    inv STEP; try absurd_or. destruct So as [O1 O2]. eexists 0%nat, _; (split; [left; reflexivity |]).
    split; [apply step_seq |].
    apply ms_regular with (j := j); try reflexivity; simpl; auto.
  - (* if *)
    inv STEP; try absurd_or. destruct So as (Cc & O1 & O2).
    exploit expr_erased; eauto. intros (v1' & EE' & Iv).
    exploit bool_val_inject; eauto. intros BV'.
    eexists 0%nat, _; (split; [left; reflexivity |]).
    split; [eapply step_ifthenelse; eauto |].
    apply ms_regular with (j := j); auto; destruct b; auto.
  - (* loop *)
    inv STEP; try absurd_or. destruct So as [O1 O2]. eexists 9%nat, _; (split; [right; reflexivity |]).
    split; [apply step_loop |].
    eapply ms_state with (s := s1); [apply ph_start | ..]; eauto.
  - (* break *)
    inv STEP; try absurd_or; inv Mc; eexists 0%nat, _; (split; [left; reflexivity |]).
    + split; [apply step_break_seq |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
    + split; [apply step_break_loop1 |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
    + split; [apply step_break_loop2 |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
    + split; [apply step_skip_break_switch; auto |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
  - (* continue *)
    inv STEP; try absurd_or; inv Mc; eexists 0%nat, _; (split; [left; reflexivity |]).
    + split; [apply step_continue_seq |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
    + split; [apply step_skip_or_continue_loop1; auto |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
    + split; [apply step_continue_switch |].
      apply ms_regular with (j := j); try reflexivity; simpl; auto.
  - (* return *)
    inv STEP; try absurd_or.
    + match goal with F : Mem.free_list _ _ = Some _ |- _ =>
        destruct (frees_erased _ _ _ _ _ _ He Hm L F) as (m1' & F' & I & L')
      end.
      eexists 0%nat, _; (split; [left; reflexivity |]).
      split; [eapply step_return_0; eauto |].
      econstructor; eauto using match_call_cont.
    + simpl in So.
      exploit expr_erased; eauto. intros (v0' & EE' & Iv).
      exploit sem_cast_inject; eauto. intros (v'' & SC' & Iv').
      match goal with F : Mem.free_list _ _ = Some _ |- _ =>
        destruct (frees_erased _ _ _ _ _ _ He Hm L F) as (m1' & F' & I & L')
      end.
      eexists 0%nat, _; (split; [left; reflexivity |]).
      split; [eapply step_return_1; eauto |].
      econstructor; eauto using match_call_cont.
  - (* switch *)
    inv STEP; try absurd_or. destruct So as [Ca Cc].
    exploit expr_erased; eauto. intros (v' & EE' & Iv).
    eexists 0%nat, _; (split; [left; reflexivity |]).
    split; [eapply step_switch;
            eauto using switch_arg_inject |].
    apply ms_regular with (j := j); auto.
    + rewrite add_ticks_select, add_ticks_seq_of. reflexivity.
    + apply ok_seq_of. apply ok_select. exact Cc.
Qed.

(** ** Every step *)

Lemma empty_erased j : env_erased j empty_env empty_env.
Proof. intros id. unfold empty_env. rewrite !PTree.gempty. reflexivity. Qed.

Lemma step_sim S1 t S1' :
  step2 ge S1 t S1' -> forall n S2, match_states n S1 S2 ->
  exists n' S2',
    (n = 0 -> n' = 0 \/ n' = 9)%nat /\
    (step2 oge S2 t S2' \/ (S2' = S2 /\ t = E0 /\ (n' < n)%nat)) /\
    match_states n' S1' S2'.
Proof.
  intros STEP n S2 MS.
  destruct MS as [n f s st k kt e le m tk te tle m' j P Fo So Mc He Hle Ne Hm L
                 | fd vargs k m vargs' tk m' j Fok Ia Mc Hm L
                 | v k m v' tk m' j Iv Mc Hm L].
  - destruct n as [| n].
    + inv P.
      destruct (regular_sim _ _ _ _ _ _ _ _ _ _ _ _ _ Fo So Mc He Hle Ne Hm L
                  STEP) as (n' & S2' & Hn' & PL & MS').
      exists n', S2'. split; [intros _; exact Hn' |].
      split; [left; exact PL | exact MS'].
    + destruct (tick_sim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P Fo So Mc He Hle Ne
                  Hm L STEP) as (-> & MS').
      exists n, (State f s tk te tle m').
      split; [intros X; discriminate X |].
      split; [right; split; [reflexivity | split; [reflexivity | lia]] |
             exact MS'].
  - (* a call *)
    destruct fd as [f | ef targs tres cc]; simpl in STEP; inv STEP.
    + (* of a function of the program *)
      pose proof (Fok f eq_refl) as [Nv Ob].
      match goal with FE : function_entry2 _ _ _ _ _ _ _ |- _ => inv FE end.
      match goal with AV : alloc_variables _ _ _ _ _ _ |- _ =>
        assert (Ne : e ! _fvz_ticks = None)
          by (eapply alloc_variables_none;
                [exact AV | apply PTree.gempty | exact Nv]);
        destruct (alloc_variables_erased budget p _ _ _ _ _ AV j empty_env m'
                    (empty_erased j) Hm L)
          as (j' & te & m1' & AV' & He' & Hm' & Hincr & L')
      end.
      match goal with BT : bind_parameter_temps _ _ _ = Some _ |- _ =>
        destruct (bind_temps_erased j' _ _ vargs' _ _ _
                    (undef_temps_erased j' (fn_temps f))
                    (val_inject_list_incr _ _ _ _ Hincr Ia) BT)
          as (tle & BT' & Hle')
      end.
      eexists 9%nat, _. split; [intros _; right; reflexivity |]. split.
      * left. eapply step_internal_function.
        econstructor; [assumption | assumption | | exact AV' | exact BT'].
        intros x y Hx Hy.
        match goal with D : list_disjoint _ _ |- _ =>
          apply D; [exact Hx | right; exact Hy] end.
      * eapply ms_state with (s := fn_body f) (j := j'); [apply ph_start | ..];
          eauto using match_cont_incr.
    + (* of an outside function *)
      exploit outside_call_erased; eauto.
      intros (j' & vres' & m2' & EC' & Ir & Hm2 & _ & Hincr & _ & L2).
      eexists 0%nat, _. split; [intros _; left; reflexivity |].
      split; [left; eapply step_external_function; eauto |].
      econstructor; eauto using match_cont_incr.
  - (* a return *)
    inv STEP. inv Mc. eexists 0%nat, _. split; [intros _; left; reflexivity |].
    split; [left; apply step_returnstate |].
    apply ms_regular with (j := j); try reflexivity; simpl;
      auto using temps_erased_opt.
Qed.

(** ** The start and the end *)

Lemma initial_sim S1 :
  initial_state tp S1 ->
  exists S2, initial_state p S2 /\ match_states 0 S1 S2.
Proof.
  intros I. inversion I as [b fd m0 ge0 IM FS FP TY]; subst.
  exploit start_erased; eauto. intros (m0' & IM' & Hm & L).
  pose proof (gl_kept _ _ _ _ _ L) as K.
  assert (NE : prog_main tp <> _fvz_ticks).
  { intros E. destruct (counter_symbol budget p fresh) as (cb & CS & CD).
    unfold ge0 in FS, FP. rewrite E in FS.
    assert (X : Some b = Some cb) by exact (eq_trans (eq_sym FS) CS). inv X.
    apply Genv.find_funct_ptr_iff in FP.
    assert (Y : Some (Gfun fd) = Some (Gvar (counter budget)))
      by exact (eq_trans (eq_sym FP) CD).
    discriminate Y. }
  destruct (gk_symbol _ _ _ K _ _ NE FS) as (b' & FS' & J).
  destruct (funct_ptr_erased _ _ _ _ _ K J FP) as (_ & fd0 & FP' & -> & O).
  exists (Callstate fd0 nil Kstop m0'). split.
  - econstructor; eauto. rewrite <- type_of_instrumented. exact TY.
  - econstructor; eauto.
Qed.

Lemma final_sim n S1 S2 r :
  match_states n S1 S2 -> final_state S1 r -> final_state S2 r.
Proof.
  intros MS F. inv F. inv MS.
  match goal with I : Val.inject _ (Vint r) _ |- _ => inv I end.
  match goal with M : match_cont _ Kstop _ |- _ => inv M end.
  constructor.
Qed.

Theorem erased_forward : forward_simulation (semantics2 tp) (semantics2 p).
Proof.
  apply Forward_simulation with (order := lt) (match_states := match_states).
  constructor.
  - apply lt_wf.
  - intros S1 I. destruct (initial_sim S1 I) as (S2 & I2 & MS).
    exists 0%nat, S2. auto.
  - intros i S1 S2 r MS F. exact (final_sim i S1 S2 r MS F).
  - intros S1 t S1' STEP i S2 MS.
    destruct (step_sim S1 t S1' STEP i S2 MS)
      as (i' & S2' & _ & [A | (E1 & E2 & A)] & B); exists i', S2'.
    + split; [left; apply plus_one; exact A | exact B].
    + subst. split; [right; split; [apply star_refl | exact A] | exact B].
  - intros id. simpl. apply public_same; assumption.
Qed.

(** If the program with ticks never goes wrong, then whatever the program
    as written does, the program with ticks does. *)
Theorem erased_behavior :
  never_goes_wrong tp ->
  forall beh,
    program_behaves (semantics2 p) beh -> program_behaves (semantics2 tp) beh.
Proof.
  intros N. apply backward_simulation_same_safe_behavior; [| exact N].
  apply forward_to_backward_simulation.
  - exact erased_forward.
  - apply clight_receptive.
  - apply clight_determinate.
Qed.

End SIM.

(** ** The theorem *)

(** If the program with ticks never goes wrong, then whatever the program
    as written does, the program with ticks does. *)
Theorem erasure_preserves_behavior budget p :
  can_be_instrumented p ->
  never_goes_wrong (instrument_program budget p) ->
  forall beh,
    program_behaves (semantics2 p) beh ->
    program_behaves (semantics2 (instrument_program budget p)) beh.
Proof.
  intros C. pose proof (instrumentable_functions p C) as Fok.
  destruct C as ((Fresh & New) & Priv & NoAddr & NoJ).
  apply erased_behavior; auto.
Qed.

(** So the program as written never goes wrong either. *)
Corollary erased_never_goes_wrong budget p :
  can_be_instrumented p ->
  never_goes_wrong (instrument_program budget p) -> never_goes_wrong p.
Proof.
  intros C N beh B. apply N. eapply erasure_preserves_behavior; eauto.
Qed.
