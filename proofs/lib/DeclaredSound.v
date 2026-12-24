(** * VST's safety follows CompCert's steps, with "one result" asked
      only of what the program declares

    [Soundness.inline_calls_deterministic] says that every call VST's
    semantics runs as a step has one result.
    [spikes/outsidebytes/InlineDet.v] shows that
    this says of every function outside the program, by whatever name
    CompCert does not know as a builtin, that a call of it has one
    result.  That is not so of a function whose answer depends on the
    outside world.

    The hypothesis is used at one place: where VST's semantics runs a
    call as a step, CompCert's step has to be the same step.  A program
    with no builtin statement makes such a call only of a function it
    declares: [Declared.v].  So it is enough to ask "one result" of the
    functions the program declares whose calls VST runs as a step.

    This file proves again, with that in place of the hypothesis, the
    two lemmas that use it and the theorem that rests on them:
    [step2_after_core_step_tidy], [osafe_step_tidy] and
    [verified_program_never_goes_wrong_declared].  The proofs are those
    of [proofs/lib/Soundness.v] and of [OutsideSound.v], with the state
    known to be tidy.

    [declared_one_result_of_builtins], at the end: of the declared
    functions, CompCert defines all but the builtins.  So what is left
    is about the builtins the program declares, by name. *)
From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Behaviors Clight Maps Clightdefs.
Require Import VST.sepcomp.extspec VST.sepcomp.step_lemmas VST.sepcomp.semantics.
Require Import VST.veric.juicy_extspec VST.veric.juicy_mem VST.veric.compspecs
  VST.veric.semax_prog VST.veric.SequentialClight VST.veric.Clight_lemmas.
Require VST.veric.NullExtension VST.veric.Clight_core VST.veric.semax.
Require Import VST.msl.msl_standard.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Import OutsideSound Declared.
Import ListNotations.
Import VST.veric.compcert_rmaps.R.

(** A call of the function has one result. *)
Definition ef_one_result (ef : external_function) : Prop :=
  forall (ge : Senv.t) args m t1 t2 v1 v2 m1 m2,
    external_call ef ge args m t1 v1 m1 ->
    external_call ef ge args m t2 v2 m2 ->
    (v1, m1) = (v2, m2).

(** The functions the program declares, whose calls VST's semantics
    runs as a step, have one result. *)
Definition declared_inline_one_result (p : Clight.program) : Prop :=
  forall id ef targs tres cc,
    In (id, Gfun (External ef targs tres cc)) (prog_defs p) ->
    ef_inline ef && Core.ef_deterministic ef = true ->
    ef_one_result ef.

Section TIDY.
Variable p : Clight.program.
Hypothesis clean : no_builtin_statement p = true.
Hypothesis one : declared_inline_one_result p.

(** [Soundness.step2_after_core_step], at a tidy state. *)
Lemma step2_after_core_step_tidy q m q1 m1 t s' :
  tidy p (Core.CC_core_to_CC_state q m) ->
  Core.step (globalenv p) q m q1 m1 ->
  Clight.step2 (globalenv p) (Core.CC_core_to_CC_state q m) t s' ->
  s' = Core.CC_core_to_CC_state q1 m1.
Proof.
  intros T Hc Hs. unfold step2 in Hs.
  inv Hc; simpl in Hs; inv Hs; simpl; same; try reflexivity.
  all: try (match goal with H : _ \/ _ |- _ => destruct H; discriminate end).
  all: try contradiction.
  - (* a builtin statement: a tidy state has none *)
    simpl in T. destruct T as (T & _). discriminate T.
  - match goal with
    | H1 : function_entry2 _ _ _ _ _ _ _, H2 : function_entry2 _ _ _ _ _ _ _ |- _ =>
        inv H1; inv H2
    end.
    match goal with
    | H1 : alloc_variables _ _ _ _ _ _, H2 : alloc_variables _ _ _ _ _ _ |- _ =>
        pose proof (alloc_variables_fun H1 H2) as E; inv E
    end.
    same. reflexivity.
  - (* a call VST runs as a step: of a function the program declares *)
    simpl in T. destruct T as ((id & Decl) & _).
    match goal with
    | I : ef_inline ?ef && _ = true,
      H1 : external_call ?ef _ _ _ _ _ _, H2 : external_call ?ef _ _ _ _ _ _ |- _ =>
        pose proof (one _ _ _ _ _ Decl I _ _ _ _ _ _ _ _ _ H1 H2) as E; inv E
    end.
    reflexivity.
Qed.

End TIDY.

Section JOIN.
Hypothesis Jsub : more_permission_same_call.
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

Hypothesis clean : no_builtin_statement prog = true.
Hypothesis one : declared_inline_one_result prog.

(** [OutsideSound.osafe_step], at a tidy state. *)
Lemma osafe_step_tidy q m t s' :
  osafe prog q m -> tidy prog (Core.CC_core_to_CC_state q m) ->
  step2 ge (Core.CC_core_to_CC_state q m) t s' ->
  exists q' m', s' = Core.CC_core_to_CC_state q' m' /\ osafe prog q' m'.
Proof.
  intros H T Hs.
  destruct (Core.CC_core_CC_state_4 s') as (q' & m' & ->).
  exists q', m'. split; auto. intros n.
  destruct (H (S n)) as (z & Hz). inv Hz.
  - pose proof (step2_after_core_step_tidy prog one _ _ _ _ _ _ T H1 Hs) as E.
    apply Core.CC_core_to_CC_state_inj in E. inv E. exists z. assumption.
  - match goal with
    | A : at_external _ _ _ = Some _ |- _ => rename A into At
    end.
    match goal with
    | P : ext_spec_pre dry_of _ _ _ _ _ _ _ |- _ => rename P into Pre
    end.
    match goal with
    | K : forall ret m' z' n', _ |- _ => rename K into Kont
    end.
    simpl in At. destruct q as [| f args0 k |]; simpl in At; try discriminate.
    destruct f as [| ef targs tres cc]; try discriminate.
    destruct (ef_inline ef) eqn:Ei; [discriminate |]. inv At.
    destruct x as (jm0 & w). destruct Pre as (Em & P'). simpl in Em, P'.
    subst m. simpl in Hs. inv Hs.
    destruct (outside _ _ _ _ _ P') as (_ & Post).
    match goal with
    | X : external_call _ _ _ _ _ _ _ |- _ => rename X into Call
    end.
    assert (Ty : Builtins0.val_opt_has_rettype (Some vres) (sig_res (ef_sig e)))
      by (unfold Builtins0.val_opt_has_rettype;
          eapply external_call_well_typed_gen; exact Call).
    destruct (Post _ _ _ Call) as (Ev & Q).
    assert (Pd : ext_spec_post dry_of e (jm0, w)
                   (semax.genv_symb_injective
                      (Build_genv (Genv.globalenv prog) (prog_comp_env prog)))
                   (sig_res (ef_sig e)) (Some vres) z m'0)
      by (simpl; split; [exact Ev | exact Q]).
    destruct (Kont (Some vres) m'0 z n (pre_typed _ _ _ _ _ _ P') Ty
                (Nat.le_refl n) I Pd) as (c' & A' & Sf).
    simpl in A'. inv A'.
    match goal with
    | E : Returnstate _ _ _ = Core.CC_core_to_CC_state ?q _ |- _ =>
        destruct q; simpl in E; inv E
    end.
    exists z. exact Sf.
  - match goal with
    | A : halted _ ?q _ |- _ =>
        simpl in A; destruct q; simpl in A; try congruence
    end.
    match goal with c : cont |- _ => destruct c; try congruence end.
    simpl in Hs. inv Hs.
Qed.

(** A state the proof can go on from: safe, and tidy. *)
Definition sound (s : Clight.state) : Prop :=
  (exists q m, s = Core.CC_core_to_CC_state q m /\ osafe prog q m) /\
  tidy prog s.

Lemma sound_step s t s' : step2 ge s t s' -> sound s -> sound s'.
Proof.
  intros Hs ((q & m & -> & Hq) & T). split.
  - eapply osafe_step_tidy; eauto.
  - eapply (tidy_step prog clean); eauto.
Qed.

Lemma sound_star s t s' : star step2 ge s t s' -> sound s -> sound s'.
Proof.
  induction 1; intros S0; [exact S0 |].
  apply IHstar. eapply sound_step; eauto.
Qed.

Hypothesis main_def :
  (prog_defmap prog) ! (prog_main prog) = Some (Gfun (Internal fmain)).

(** The state a program starts in is sound, and so is every state it
    reaches. *)
Lemma initial_sound s0 : initial_state prog s0 -> sound s0.
Proof.
  intros I. split; [| apply tidy_initial; exact I].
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

Lemma reachable_sound s : reachable prog s -> sound s.
Proof.
  intros (s0 & t & I & St). eapply sound_star; [exact St |].
  apply initial_sound. exact I.
Qed.

Hypothesis main_type : type_of_function fmain = Tfunction nil tint cc_default.
Hypothesis main_plain : plain (fn_body fmain) = true.
Hypothesis main_returns : returns (fn_body fmain) = true.

(** [OutsideSound.verified_program_with_outside_calls_never_goes_wrong],
    with "one result" asked only of what the program declares. *)
Theorem verified_program_never_goes_wrong_declared :
  never_goes_wrong prog.
Proof.
  assert (main_int : fn_return fmain = tint).
  { unfold type_of_function in main_type. congruence. }
  intros beh Hbeh. inv Hbeh.
  - (* the program starts *)
    match goal with X : Smallstep.initial_state _ _ |- _ =>
      pose proof (initial_sound _ X) as S0; rename X into I0 end.
    assert (Es : s = Callstate (Internal fmain) nil Kstop m0).
    { destruct S0 as ((q & m & E & Hq) & _).
      inversion I0 as [b0 f m1 ge0 Hm Hs Hfp Hty]. subst s.
      assert (m1 = m0) by congruence. subst m1.
      pose proof main_def as MD. apply Genv.find_def_symbol in MD.
      destruct MD as (b' & Hb' & Hd). subst ge0.
      assert (b0 = b') by congruence. subst b0.
      apply Genv.find_funct_ptr_iff in Hd.
      assert (f = Internal fmain) by congruence. subst f. reflexivity. }
    subst s.
    destruct beh; simpl; auto.
    match goal with X : state_behaves _ _ _ |- _ => inv X end.
    match goal with
    | Hstar : Star _ _ _ ?s, Hno : Nostep _ ?s,
      Hnf : forall r, ~ Smallstep.final_state _ ?s r |- _ =>
        pose proof (sound_star _ _ _ Hstar S0) as ((q' & m' & E' & Hq') & _);
        subst;
        destruct (@osafe_cases _ _ _ _ Hq')
          as [(v & ->) | [(q1 & m2 & Hstep) | Hext]];
        [ destruct (main_returns_an_int fmain main_int main_plain main_returns
                      _ _ _ _ _ _ Hstar) as (i & ->);
          eelim Hnf; constructor
        | pose proof (Core.cl_corestep_not_at_external _ _ _ _ _ Hstep) as Hat;
          destruct (Core.cl_step_equiv _ _ _ _ _ Hat Hstep) as (t' & Ht');
          eelim Hno; exact Ht'
        | destruct Hext as (ef & targs & tres & cc & args & k & w & z & jm0
                            & -> & -> & P);
          destruct (outside _ _ _ _ _ P) as ((t' & v' & m'' & X) & _);
          eelim Hno; simpl; apply step_external_function; exact X ]
    end.
  - (* the program cannot fail to start *)
    match goal with X : forall s, ~ _ |- _ => eelim X end.
    destruct (@vst_safe_outside Jsub _ _ _ _ _ _ _ verified init exit_allowed
                exit_any frame) as (b & q & Hb & Hq & Hsafe).
    pose proof main_def as MD. apply Genv.find_def_symbol in MD.
    destruct MD as (b' & Hb' & Hd).
    econstructor; [exact init | exact Hb' | |].
    + apply Genv.find_funct_ptr_iff. exact Hd.
    + simpl. exact main_type.
Qed.

End JOIN.

(** ** What is left of the hypothesis

    The builtins a program declares, by name, have one result.  The
    relation is CompCert's for a builtin of that name. *)
Definition builtins_one_result (names : list String.string) : Prop :=
  forall name sg, In name names ->
  forall (ge : Senv.t) args m t1 t2 v1 v2 m1 m2,
    builtin_or_external_sem name sg ge args m t1 v1 m1 ->
    builtin_or_external_sem name sg ge args m t2 v2 m2 ->
    (v1, m1) = (v2, m2).

Lemma declared_one_result_of_builtins (p : Clight.program) :
  builtins_one_result (builtin_names (prog_defs p)) ->
  declared_inline_one_result p.
Proof.
  intros B id ef targs tres cc I Hinl ge args m t1 t2 v1 v2 m1 m2 E1 E2.
  destruct ef; simpl in Hinl; try discriminate Hinl; simpl in E1, E2.
  - (* a builtin the program declares *)
    eapply B; [eapply builtin_declared; exact I | exact E1 | exact E2].
  - (* CompCert's memcpy *)
    inv E1. inv E2. congruence.
  - inv E1. inv E2. reflexivity.
  - inv E1. inv E2. reflexivity.
  - inv E1. inv E2. reflexivity.
Qed.
