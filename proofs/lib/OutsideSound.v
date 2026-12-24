(** * A verified program with calls of outside functions never goes wrong

    [proofs/lib/Soundness.v] takes a program VST has verified to the
    statement that it never goes wrong.  It does so for VST's empty
    specification of outside functions, under which a verified program
    reaches no outside call at all: [spikes/outsidecall/NoOutside.v].

    This file does the same for any specification of outside functions,
    and so for one made from contracts, which is how VST lets a contract
    for an outside function be used.  The result is
    [verified_program_with_outside_calls_never_goes_wrong].

    It takes one hypothesis that [Soundness.v] does not:
    [outside_functions_meet].  It says of every outside function the
    program can call that CompCert's relation for it has a result
    whenever the precondition holds, and that every result it can have
    meets the postcondition.

    That hypothesis is where an assumed contract shows.  It is in the
    statement of the theorem, and whoever uses the theorem has to
    discharge it or carry it.

    The precondition and the postcondition in it are VST's, about VST's
    own model of memory with its permissions.  They are not restated as
    a claim about bytes.  VST's theorem asks for such a restatement, a
    "dry" specification, and for a proof that the one follows from the
    other.  Here the dry specification is made to say exactly what VST's
    says, [dry_of], so that proof is immediate: [dry_of_fits].  What it
    takes to have a claim about bytes in its place is in
    [spikes/outsidebytes].

    This file was [spikes/outsidecall/OutsideSound.v] until 2026-12-24.
    Needs VST's model, not its tactics. *)

From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Behaviors Clight Maps Clightdefs.
Require Import VST.sepcomp.extspec VST.sepcomp.step_lemmas VST.sepcomp.semantics.
Require Import VST.veric.juicy_extspec VST.veric.juicy_mem VST.veric.compspecs
  VST.veric.semax_prog VST.veric.SequentialClight VST.veric.Clight_lemmas.
Require VST.veric.NullExtension VST.veric.Clight_core VST.veric.semax.
Require Import VST.msl.msl_standard.
From fvzlib.proofs.lib Require Import Executions Soundness.
Import ListNotations.
Import VST.veric.compcert_rmaps.R.

(** ** A dry specification that says what the juicy one says *)

Section DRY.
Context {Espec : OracleKind}.

Let J : external_specification juicy_mem external_function OK_ty :=
  @JE_spec OK_ty OK_spec.

(** [jm] is the memory VST builds after an outside call: the permissions
    and the ghost state of [jm0], the memory before the call, laid over
    the bytes the call left.  The three conditions are those of VST's
    [juicy_dry_ext_spec], word for word. *)
Definition rebuilt (jm0 jm : juicy_mem) (z : OK_ty) : Prop :=
  (level jm <= level jm0)%nat /\
  resource_at (m_phi jm) =
    resource_fmap (approx (level jm)) (approx (level jm))
      oo juicy_mem_lemmas.rebuild_juicy_mem_fmap jm0 (m_dry jm) /\
  ghost_of (m_phi jm) =
    Some (ghost_PCM.ext_ghost z, compcert_rmaps.RML.R.NoneP)
      :: ghost_fmap (approx (level jm)) (approx (level jm))
           (tl (ghost_of (m_phi jm0))).

(** The witness of a call is the witness VST's specification takes,
    together with the memory before the call as VST saw it. *)
Definition dry_of : external_specification mem external_function OK_ty :=
  Build_external_specification mem external_function OK_ty
    (fun ef => (juicy_mem * ext_spec_type J ef)%type)
    (fun ef w ge_s tys args z m =>
       m = m_dry (fst w) /\
       ext_spec_pre J ef (snd w) ge_s tys args z (fst w))
    (fun ef w ge_s ot v z m' =>
       mem_evolve (m_dry (fst w)) m' /\
       forall jm, rebuilt (fst w) jm z -> m_dry jm = m' ->
                  ext_spec_post J ef (snd w) ge_s ot v z jm)
    (fun v z m => True).

Definition dessicate_of (ef : external_function) (jm : juicy_mem)
    (t : ext_spec_type OK_spec ef) : ext_spec_type dry_of ef :=
  (jm, t).

Hypothesis exit_any : forall v z jm, ext_spec_exit J v z jm.

(** What VST's theorem asks of a dry specification. *)
Lemma dry_of_fits :
  juicy_dry_ext_spec _ J dry_of dessicate_of /\
  ext_spec_mem_evolve _ dry_of /\
  (forall v z m m', ext_spec_exit dry_of v z m -> mem_sub m m' ->
                    ext_spec_exit dry_of v z m').
Proof.
  split; [| split].
  - split; [| split].
    + intros e t t' b tl vl x jm E P. subst t'. simpl. auto.
    + intros ef t t' b ot v x jm0 jm (tl & vl & x0 & E & P) Lv R Gh (_ & Post).
      subst t'. simpl in Post. apply Post; [| reflexivity].
      split; [exact Lv | split; [exact R | exact Gh]].
    + intros v x jm. simpl. split; auto.
  - intros ef w b tl vl ot v z m z' m' (E & _) (Ev & _). subst m. exact Ev.
  - intros. exact I.
Qed.

End DRY.

(** ** A specification made from contracts

    VST makes a specification of outside functions from a list of
    contracts.  A precondition of it says that the arguments have the
    types of the function's signature, whatever the contracts are. *)
Lemma add_funspecs_pre_typed {Z} (JE : juicy_ext_spec Z) extlink fs :
  (forall ef w ge_s tys args z jm,
     ext_spec_pre JE ef w ge_s tys args z jm ->
     Val.has_type_list args (map proj_xtype (sig_args (ef_sig ef)))) ->
  forall ef w ge_s tys args z jm,
    ext_spec_pre (semax_ext.add_funspecs_rec extlink Z JE fs) ef w ge_s tys
      args z jm ->
    Val.has_type_list args (map proj_xtype (sig_args (ef_sig ef))).
Proof.
  intros Base. induction fs as [| [i f] fs IH]; simpl; [exact Base |].
  intros ef w ge_s tys args z jm.
  destruct f as [[params ret] cc A P Q NEP NEQ]. simpl in *.
  unfold semax_ext.funspec2pre.
  destruct (semax_ext.oi_eq_dec _ _); [intros (? & _); assumption | apply IH].
Qed.

(** ** The join *)

Section JOIN.
Hypothesis Jsub : more_permission_same_call.
Hypothesis det : inline_calls_deterministic.
Context {CS : compspecs} {Espec : OracleKind}.
Variables (prog : Clight.program) (V : mpred.varspecs) (G : mpred.funspecs)
  (m0 : mem) (fmain : function) (z0 : OK_ty).
Hypothesis verified : @semax_prog Espec CS prog z0 V G.
Hypothesis init : Genv.init_mem prog = Some m0.

(** What VST's theorem takes of the specification of outside functions,
    and does not prove of an arbitrary one. *)
Hypothesis exit_allowed : postcondition_allows_exit Espec tint.
Hypothesis exit_any :
  forall v z jm, ext_spec_exit (@JE_spec OK_ty OK_spec) v z jm.
Hypothesis frame : extspec_frame OK_spec.

Let ge := globalenv prog.
Let symbols := semax.genv_symb_injective
                 (Build_genv (Genv.globalenv prog) (prog_comp_env prog)).

(** A precondition says that the arguments have the types of the
    function's signature. *)
Hypothesis pre_typed :
  forall ef w tys args z jm,
    ext_spec_pre (@JE_spec OK_ty OK_spec) ef w symbols tys args z jm ->
    Val.has_type_list args (map proj_xtype (sig_args (ef_sig ef))).

(** The hypothesis about the outside functions.  Wherever VST's
    precondition for a call holds, of the memory [jm0] as VST sees it:
    CompCert's relation for the function has a result; and every result
    it has changes permissions only as VST allows, and meets VST's
    postcondition in every memory VST can build over the bytes it left.
    What VST allows is [mem_evolve]: a place may go from no permission
    to full permission, or from full to none, and is otherwise as it
    was.  (Until 2026-12-22 this comment said "changes no permission",
    which the definition never asked.) *)
Definition outside_functions_meet : Prop :=
  forall ef (w : ext_spec_type OK_spec ef) args z jm0,
    ext_spec_pre (@JE_spec OK_ty OK_spec) ef w symbols
      (map proj_xtype (sig_args (ef_sig ef))) args z jm0 ->
    (exists t v m', external_call ef ge args (m_dry jm0) t v m') /\
    (forall t v m', external_call ef ge args (m_dry jm0) t v m' ->
       mem_evolve (m_dry jm0) m' /\
       forall jm, rebuilt jm0 jm z -> m_dry jm = m' ->
         ext_spec_post (@JE_spec OK_ty OK_spec) ef w symbols
           (sig_res (ef_sig ef)) (Some v) z jm).

Hypothesis outside : outside_functions_meet.

(** What VST's theorem concludes of a state: safe for any number of
    steps, each number with some state of the outside world. *)
Definition osafe (q : Core.CC_core) (m : mem) : Prop :=
  forall n, exists z,
    @dry_safeN _ _ _ OK_ty (semax.genv_symb_injective)
      (Core.cl_core_sem ge) dry_of
      (Build_genv (Genv.globalenv prog) (prog_comp_env prog)) n z q m.

(** VST's theorem, applied. *)
Lemma vst_safe_outside :
  exists b q,
    Genv.find_symbol (Genv.globalenv prog) (prog_main prog) = Some b /\
    Core.cl_initial_core ge (Vptr b Ptrofs.zero) nil = Some q /\
    osafe q m0.
Proof.
  destruct (dry_of_fits exit_any) as (JDE & DME & Esub).
  destruct (@whole_program_sequential_safety_ext CS Espec z0 exit_allowed Jsub
              frame dry_of dessicate_of JDE DME Esub prog V G m0 verified init)
    as (b & q & Hb & Hq & Hs).
  exists b, q. split; [exact Hb |]. split.
  - simpl in Hq. tauto.
  - intros n. exists z0. apply Hs.
Qed.

(** A safe state has finished, or can step, or is at an outside call
    whose precondition holds. *)
Lemma osafe_cases q m :
  osafe q m ->
  (exists v, q = Core.Returnstate v Kstop) \/
  (exists q' m', Core.step ge q m q' m') \/
  (exists ef targs tres cc args k (w : ext_spec_type OK_spec ef) z jm0,
     q = Core.Callstate (External ef targs tres cc) args k /\
     m = m_dry jm0 /\
     ext_spec_pre (@JE_spec OK_ty OK_spec) ef w symbols
       (map proj_xtype (sig_args (ef_sig ef))) args z jm0).
Proof.
  intros H. destruct (H 1%nat) as (z & Hz). inv Hz.
  - right. left. eauto.
  - right. right.
    match goal with
    | A : at_external _ ?q _ = Some _, P : ext_spec_pre dry_of _ ?x _ _ _ _ _ |- _ =>
        simpl in A; destruct q as [| f args0 k |]; simpl in A; try discriminate;
        destruct f as [| ef targs tres cc]; try discriminate;
        destruct (ef_inline ef) eqn:Ei; [discriminate |]; inv A;
        destruct x as (jm0 & w); destruct P as (Em & P'); simpl in Em, P'
    end.
    do 9 eexists. split; [reflexivity | split; eassumption].
  - left.
    match goal with
    | A : halted _ ?q _ |- _ =>
        simpl in A; destruct q; simpl in A; try congruence
    end.
    match goal with c : cont |- _ => destruct c; try congruence end. eauto.
Qed.

(** Safety follows CompCert's steps.  At an outside call this is where
    the hypothesis is used: CompCert's result meets the postcondition,
    so VST's safety goes on from it. *)
Lemma osafe_step q m t s' :
  osafe q m -> step2 ge (Core.CC_core_to_CC_state q m) t s' ->
  exists q' m', s' = Core.CC_core_to_CC_state q' m' /\ osafe q' m'.
Proof.
  intros H Hs.
  destruct (Core.CC_core_CC_state_4 s') as (q' & m' & ->).
  exists q', m'. split; auto. intros n.
  destruct (H (S n)) as (z & Hz). inv Hz.
  - pose proof (step2_after_core_step det _ _ _ _ _ _ _ H1 Hs) as E.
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

Lemma osafe_star s t s' :
  star step2 ge s t s' ->
  forall q m, s = Core.CC_core_to_CC_state q m -> osafe q m ->
  exists q' m', s' = Core.CC_core_to_CC_state q' m' /\ osafe q' m'.
Proof.
  induction 1; intros q m E Hq; subst.
  - eauto.
  - destruct (osafe_step _ _ _ _ Hq H) as (q1 & m1 & -> & H1). eauto.
Qed.

Hypothesis main_def :
  (prog_defmap prog) ! (prog_main prog) = Some (Gfun (Internal fmain)).
Hypothesis main_type : type_of_function fmain = Tfunction nil tint cc_default.
Hypothesis main_plain : plain (fn_body fmain) = true.
Hypothesis main_returns : returns (fn_body fmain) = true.

(** A program that VST has verified, against whatever specification of
    outside functions, never goes wrong, if the outside functions meet
    that specification. *)
Theorem verified_program_with_outside_calls_never_goes_wrong :
  never_goes_wrong prog.
Proof.
  destruct vst_safe_outside as (b & q & Hb & Hq & Hsafe).
  assert (Hf : Genv.find_funct_ptr ge b = Some (Internal fmain)).
  { apply Genv.find_def_symbol in main_def.
    destruct main_def as (b' & Hb' & Hd).
    unfold ge. simpl. rewrite Hb in Hb'. inv Hb'.
    apply Genv.find_funct_ptr_iff. exact Hd. }
  assert (Eq : q = Core.Callstate (Internal fmain) nil Kstop).
  { unfold Core.cl_initial_core in Hq.
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence].
    rewrite Hf in Hq. congruence. }
  subst q.
  assert (main_int : fn_return fmain = tint).
  { unfold type_of_function in main_type. congruence. }
  intros beh Hbeh. inv Hbeh.
  - (* the program starts *)
    inv H. rewrite init in H1. inv H1.
    assert (b0 = b) by (unfold ge0 in *; congruence). subst b0.
    assert (f = Internal fmain).
    { change (Genv.find_funct_ptr (Genv.globalenv prog) b = Some (Internal fmain)) in Hf.
      unfold ge0 in H3. rewrite Hf in H3. congruence. }
    subst f.
    destruct beh; simpl; auto.
    inv H0.
    match goal with
    | Hstar : Star _ _ _ ?s, Hno : Nostep _ ?s,
      Hnf : forall r, ~ Smallstep.final_state _ ?s r |- _ =>
        destruct (osafe_star _ _ _ Hstar
                    (Core.Callstate (Internal fmain) nil Kstop) _ eq_refl Hsafe)
          as (q' & m' & -> & Hq');
        destruct (osafe_cases _ _ Hq')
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
    eelim H. econstructor; eauto.
Qed.

End JOIN.
