(** * With the empty specification, no outside call is ever reached

    [proofs/lib/Soundness.v] takes a program VST has verified to the
    statement that it never goes wrong.  It applies VST's theorem with
    VST's empty specification of outside functions, under which no
    outside function can be called: its precondition for every one of
    them is false.

    This file says what that means for a program verified that way:
    [no_outside_call].  Whatever state the program reaches, in CompCert's
    semantics, it is not a call of an outside function, unless the
    function is one CompCert may expand inline.

    So a program that does call [memcpy] cannot be verified that way,
    under any contracts.  That is why the contract assumed for [memcpy]
    cannot be carried through as the project has carried contracts so
    far.  It holds under the two hypotheses of [Soundness.v].

    Needs VST's model, not its tactics. *)

From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Behaviors Clight Maps Clightdefs.
Require Import VST.sepcomp.extspec VST.sepcomp.step_lemmas VST.sepcomp.semantics.
Require Import VST.veric.juicy_extspec VST.veric.juicy_mem VST.veric.compspecs
  VST.veric.semax_prog VST.veric.SequentialClight VST.veric.Clight_lemmas.
Require VST.veric.NullExtension VST.veric.Clight_core VST.veric.semax.
From fvzlib.proofs.lib Require Import Executions Soundness.
Import ListNotations.

Section NULL.
Hypothesis Jsub : more_permission_same_call.
Hypothesis det : inline_calls_deterministic.
Context {CS : compspecs}.
Variables (prog : Clight.program) (V : mpred.varspecs) (G : mpred.funspecs)
  (m0 : mem).
Hypothesis verified : @semax_prog NullExtension.Espec CS prog tt V G.
Hypothesis init : Genv.init_mem prog = Some m0.

Lemma vsafe_not_outside q m :
  vsafe prog q m -> Core.cl_at_external q = None.
Proof.
  intros H. specialize (H 1%nat). inv H.
  - exact (Core.cl_corestep_not_at_external _ _ _ _ _ H1).
  - contradiction.
  - simpl in H0. destruct q; simpl in *; try congruence.
Qed.

Theorem no_outside_call s :
  reachable prog s ->
  match s with
  | Clight.Callstate (External ef _ _ _) _ _ _ => ef_inline ef = true
  | _ => True
  end.
Proof.
  intros (s0 & t & I & S).
  destruct (vst_safe Jsub prog V G m0 verified init) as (b & q & Hb & Hq & Hsafe).
  inv I.
  rewrite init in H. inv H.
  assert (b0 = b) by (unfold ge in *; congruence). subst b0.
  assert (Eq : q = Core.Callstate f nil Kstop).
  { unfold Core.cl_initial_core in Hq.
    destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| congruence].
    assert (Hf : Genv.find_funct_ptr (globalenv prog) b = Some f) by exact H1.
    rewrite Hf in Hq. congruence. }
  subst q.
  destruct (vsafe_star det prog _ _ _ S (Core.Callstate f nil Kstop) _ eq_refl Hsafe)
    as (q' & m' & -> & Hq').
  pose proof (vsafe_not_outside _ _ Hq') as N.
  destruct q'; simpl; auto.
  destruct f0; auto.
  simpl in N. destruct (ef_inline e); [reflexivity | discriminate].
Qed.
End NULL.
