(** * Memory stays within a pointer's reach in a verified program

    [proofs/lib/Reach.v] shows that every memory a program reaches is
    within a pointer's reach, under a hypothesis about every outside
    function and every call of one: [outside_calls_within_reach].

    For a program that VST has verified, and that has no builtin
    statement, the hypothesis can be much less.  VST's proof knows of
    every state the program reaches that it is safe, and of a safe
    state at a call of an outside function that either VST's semantics
    runs the call as a step, or the precondition of the call holds.
    And a call is of a function the program declares: [Declared.v].
    So it is enough to ask

    - of the functions the program declares whose calls VST's semantics
      runs as a step, that they keep memory within reach:
      [declared_inline_within_reach]; and
    - of the other outside functions, the same of the calls whose
      precondition holds: [pre_reach] below.

    [verified_within_reach] is the theorem.  The proof walks the steps
    as [Reach.v] does, with VST's safety beside it.

    [reachable_osafe], on the way: every state such a program reaches
    is safe.  [within_reach_of_sound] is the same theorem for whoever
    has that the states are safe and tidy by another way:
    [DeclaredSound.v] has it without the hypothesis that an inline call
    has one result.

    [declared_reach_of_builtins], at the end.  The functions whose
    calls VST runs as a step are CompCert's builtins, its own [memcpy],
    two kinds of annotation, and debugging information.  CompCert
    defines what each does but a builtin.  So the first condition comes
    down to the builtins the program declares, by name:
    [builtins_within_reach].

    **Why by name.**  CompCert gives a builtin of a name it does not
    know the same relation as a function outside the program of that
    name.  A hypothesis about every builtin, or about every builtin
    CompCert does not know, would speak of every outside function too.
    The first form of this file had such a hypothesis, and said of it
    what was not so. *)

From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Behaviors Clight Maps Clightdefs.
Require Import VST.sepcomp.extspec VST.sepcomp.step_lemmas VST.sepcomp.semantics.
Require Import VST.veric.juicy_extspec VST.veric.juicy_mem VST.veric.compspecs
  VST.veric.semax_prog VST.veric.SequentialClight VST.veric.Clight_lemmas.
Require VST.veric.NullExtension VST.veric.Clight_core VST.veric.semax.
Require Import VST.msl.msl_standard.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Reach.
From fvzlib.proofs.lib Require Import OutsideSound Declared.
Import ListNotations.
Import VST.veric.compcert_rmaps.R.

(** A function the program declares, whose calls VST's semantics runs
    as a step, keeps memory within reach. *)
Definition declared_inline_within_reach (p : Clight.program) : Prop :=
  forall id ef targs tres cc,
    In (id, Gfun (External ef targs tres cc)) (prog_defs p) ->
    ef_inline ef && Core.ef_deterministic ef = true ->
    forall (ge : Senv.t) args m t v m',
      external_call ef ge args m t v m' ->
      Reach.within_reach m -> Reach.within_reach m'.

Section REACH.
Hypothesis Jsub : more_permission_same_call.
Hypothesis det : inline_calls_deterministic.
Context {CS : compspecs} {Espec : OracleKind}.
Variables (prog : Clight.program) (V : mpred.varspecs) (G : mpred.funspecs)
  (m0 : mem) (fmain : function) (z0 : OK_ty).
Hypothesis verified : @semax_prog Espec CS prog z0 V G.
Hypothesis init : Genv.init_mem prog = Some m0.
Hypothesis exit_allowed : postcondition_allows_exit Espec tint.
Hypothesis exit_any :
  forall v z jm, ext_spec_exit (@JE_spec OK_ty OK_spec) v z jm.
Hypothesis frame : extspec_frame OK_spec.

Let ge := globalenv prog.
Let symbols := semax.genv_symb_injective
                 (Build_genv (Genv.globalenv prog) (prog_comp_env prog)).

Hypothesis pre_typed :
  forall ef w tys args z jm,
    ext_spec_pre (@JE_spec OK_ty OK_spec) ef w symbols tys args z jm ->
    Val.has_type_list args (map proj_xtype (sig_args (ef_sig ef))).
Hypothesis outside : outside_functions_meet prog.
Hypothesis main_def :
  (prog_defmap prog) ! (prog_main prog) = Some (Gfun (Internal fmain)).

Hypothesis small : Reach.variables_within_reach prog = true.
Hypothesis clean : no_builtin_statement prog = true.
Hypothesis inline_reach : declared_inline_within_reach prog.

(** A call of an outside function whose precondition holds keeps memory
    within reach. *)
Hypothesis pre_reach :
  forall ef (w : ext_spec_type OK_spec ef) args z jm0,
    ext_spec_pre (@JE_spec OK_ty OK_spec) ef w symbols
      (map proj_xtype (sig_args (ef_sig ef))) args z jm0 ->
    forall t v m', external_call ef ge args (m_dry jm0) t v m' ->
    Reach.within_reach (m_dry jm0) -> Reach.within_reach m'.

(** A step from a safe and tidy state keeps what [Reach.v] keeps. *)
Lemma step_inv s t s' :
  step2 ge s t s' ->
  (exists q m, s = Core.CC_core_to_CC_state q m /\ osafe prog q m) ->
  tidy prog s ->
  Reach.inv prog s -> Reach.inv prog s'.
Proof.
  intros H (q & m & E & Hq) T Inv. subst s.
  pose proof (@osafe_cases _ _ _ _ Hq) as Cases.
  destruct q as [f st k e le | fd args k | v k];
    unfold Reach.inv, Reach.mem_of in *; simpl in *; destruct Inv as [W F].
  - (* a statement *)
    inv H; simpl; split; auto;
      try (match goal with
           | X : assign_loc _ _ _ _ _ _ _ ?m1 |- Reach.within_reach ?m1 =>
               exact (Reach.assign_loc_reach _ _ _ _ _ _ _ _ X W)
           end);
      try (eapply Reach.free_list_reach; eassumption);
      try (match goal with
           | X : Genv.find_funct _ _ = Some _ |- _ =>
               apply Genv.find_funct_inversion in X; destruct X as (id & I)
           end; eapply Reach.def_ok; eauto).
    (* what is left is a builtin statement, and the program has none *)
    destruct T as (T & _). discriminate T.
  - (* a call *)
    inv H; simpl; split; auto.
    + match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => inv X end.
      eapply Reach.alloc_variables_reach; eassumption.
    + (* of an outside function, which the program declares *)
      destruct T as ((id & Decl) & _).
      destruct Cases as [(v0 & D) | [(q' & m2 & St) | X]].
      * discriminate D.
      * inv St. eapply inline_reach; eauto.
      * destruct X as (ef' & targs' & tres' & cc & args' & k' & w & z & jm0
                       & D & -> & P).
        inv D. eapply pre_reach; eauto.
  - (* a return *)
    inv H; simpl; split; auto.
Qed.

(** The state a program starts in is safe, and so is every state it
    reaches. *)
Lemma initial_osafe s0 :
  initial_state prog s0 ->
  exists q m, s0 = Core.CC_core_to_CC_state q m /\ osafe prog q m.
Proof.
  intros I.
  assert (X : exists b q,
            Genv.find_symbol (Genv.globalenv prog) (prog_main prog) = Some b /\
            Core.cl_initial_core ge (Vptr b Ptrofs.zero) nil = Some q /\
            osafe prog q m0)
    by (eapply vst_safe_outside; eauto).
  destruct X as (b & q & Hb & Hq & Hsafe).
  assert (Hf : Genv.find_funct_ptr ge b = Some (Internal fmain)).
  { pose proof main_def as MD. apply Genv.find_def_symbol in MD.
    destruct MD as (b' & Hb' & Hd).
    unfold ge. simpl. rewrite Hb in Hb'. inv Hb'.
    apply Genv.find_funct_ptr_iff. exact Hd. }
  assert (Eq : q = Core.Callstate (Internal fmain) nil Kstop).
  { unfold Core.cl_initial_core in Hq.
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence].
    rewrite Hf in Hq. congruence. }
  subst q.
  inversion I as [b0 f m1 ge0 Hm Hs Hfp Hty]. subst s0.
  assert (m1 = m0) by congruence. subst m1.
  exists (Core.Callstate (Internal fmain) nil Kstop), m0.
  split; [| exact Hsafe]. simpl.
  subst ge0.
  assert (b0 = b) by congruence. subst b0.
  change (Genv.find_funct_ptr (Genv.globalenv prog) b = Some (Internal fmain))
    in Hf.
  assert (f = Internal fmain) by congruence. subst f. reflexivity.
Qed.

Lemma reachable_osafe s :
  reachable prog s ->
  exists q m, s = Core.CC_core_to_CC_state q m /\ osafe prog q m.
Proof.
  intros (s0 & t & I & St).
  apply initial_osafe in I. revert I.
  induction St; intros S0; [exact S0 |].
  apply IHSt.
  destruct S0 as (q1 & m1 & -> & Hq1). eapply osafe_step; eauto.
Qed.

(** Where every state the program reaches is safe and tidy, every
    memory it reaches is within reach.  That the states are so is had
    in two ways: [reachable_osafe] and [Declared.tidy_reachable] here,
    under the hypothesis that an inline call has one result; and
    [DeclaredSound.reachable_sound], which asks one result only of what
    the program declares. *)
Theorem within_reach_of_sound :
  (forall s, reachable prog s ->
     (exists q m, s = Core.CC_core_to_CC_state q m /\ osafe prog q m) /\
     tidy prog s) ->
  forall s, reachable prog s -> Reach.within_reach (Reach.mem_of s).
Proof.
  intros Sound s (s0 & t & I & St).
  assert (Inv0 : Reach.inv prog s0) by (eapply Reach.inv_initial; eauto).
  assert (R0 : reachable prog s0)
    by (exists s0, E0; split; [exact I | apply star_refl]).
  clear I.
  assert (Reach.inv prog s) as (W & _); [| exact W].
  revert R0 Inv0. induction St; intros R0 Inv0; [exact Inv0 |].
  apply IHSt.
  - eapply reachable_step; [exact R0 |].
    eapply star_step; [eassumption | apply star_refl | symmetry; apply E0_right].
  - destruct (Sound _ R0) as (S1 & T1). eapply step_inv; eauto.
Qed.

Theorem verified_within_reach s :
  reachable prog s -> Reach.within_reach (Reach.mem_of s).
Proof.
  apply within_reach_of_sound. intros s1 R1. split.
  - apply reachable_osafe. exact R1.
  - apply (tidy_reachable prog clean). exact R1.
Qed.

End REACH.

(** ** What is left of the hypothesis

    The builtins a program declares, by name, keep memory within reach.
    The relation is CompCert's for a builtin of that name: what
    CompCert defines if it knows the name, and else the open relation
    of that name. *)
Definition builtins_within_reach (names : list String.string) : Prop :=
  forall name sg, In name names ->
  forall (ge : Senv.t) args m t v m',
    builtin_or_external_sem name sg ge args m t v m' ->
    Reach.within_reach m -> Reach.within_reach m'.

Lemma declared_reach_of_builtins (p : Clight.program) :
  builtins_within_reach (builtin_names (prog_defs p)) ->
  declared_inline_within_reach p.
Proof.
  intros B id ef targs tres cc I Hinl ge args m t v m' EC W.
  destruct ef; simpl in Hinl; try discriminate Hinl; simpl in EC.
  - (* a builtin the program declares *)
    eapply B; [eapply builtin_declared; exact I | exact EC | exact W].
  - (* CompCert's memcpy *)
    inv EC. intros b0 ofs0 k0 p0 P. eapply W.
    eapply Mem.perm_storebytes_2; eauto.
  - inv EC. exact W.
  - inv EC. exact W.
  - inv EC. exact W.
Qed.
