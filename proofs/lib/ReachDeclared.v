(** [ReachSound.verified_within_reach], with "one result" asked only of
    the functions the program declares.

    [verified_within_reach] takes [inline_calls_deterministic], which
    speaks of every function CompCert may expand inline, declared by the
    program or not.  Here that is replaced by
    [declared_inline_one_result], as [DeclaredSound] does for "never goes
    wrong".  Nothing new is proven: it joins
    [DeclaredSound.reachable_sound] to [ReachSound.within_reach_of_sound].

    Written 2026-12-25, on the recommendation of a review that found
    the account given of [verified_within_reach] to say this of it. *)
From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Behaviors Clight Maps Clightdefs.
Require Import VST.sepcomp.extspec VST.sepcomp.step_lemmas VST.sepcomp.semantics.
Require Import VST.veric.juicy_extspec VST.veric.juicy_mem VST.veric.compspecs
  VST.veric.semax_prog VST.veric.SequentialClight VST.veric.Clight_lemmas.
Require VST.veric.NullExtension VST.veric.Clight_core VST.veric.semax.
Require Import VST.msl.msl_standard.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Reach.
From fvzlib.proofs.lib Require Import OutsideSound Declared DeclaredSound
  ReachSound.
Import ListNotations.

Section REACH_DECLARED.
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
Hypothesis main_def :
  (prog_defmap prog) ! (prog_main prog) = Some (Gfun (Internal fmain)).

Hypothesis small : Reach.variables_within_reach prog = true.
Hypothesis clean : no_builtin_statement prog = true.
Hypothesis one : declared_inline_one_result prog.
Hypothesis inline_reach : declared_inline_within_reach prog.
Hypothesis pre_reach :
  forall ef (w : ext_spec_type OK_spec ef) args z jm0,
    ext_spec_pre (@JE_spec OK_ty OK_spec) ef w symbols
      (map proj_xtype (sig_args (ef_sig ef))) args z jm0 ->
    forall t v m', external_call ef ge args (m_dry jm0) t v m' ->
    Reach.within_reach (m_dry jm0) -> Reach.within_reach m'.

Theorem verified_within_reach_declared s :
  reachable prog s -> Reach.within_reach (Reach.mem_of s).
Proof.
  eapply within_reach_of_sound; eauto.
  intros s1 R1.
  eapply (reachable_sound Jsub); eauto.
Qed.

End REACH_DECLARED.
