(** * What the hypothesis that an inline call has one result asks

    [Soundness.inline_calls_deterministic] says that a call VST's
    semantics runs as a step has one result.  Those calls are of five
    kinds: CompCert's builtins, its own [memcpy], two kinds of
    annotation, and debugging information.  CompCert defines what each
    does, but for a builtin of a name it does not know.

    **For such a name the relation is the one CompCert gives a function
    outside the program of that name.**  So the hypothesis is the same
    as this: every function of a name CompCert does not know as a
    builtin has one result at every call, whether it is called as a
    builtin or as an outside function.  [inline_det_iff].

    That is more than the hypothesis seems to say.  It says of
    [memcpy], of [zcalloc] and of every other outside function that a
    call has one result.  It was not seen until 2026-12-23.

    Needs CompCert and [proofs/lib/Soundness.v] only. *)
From compcert Require Import Coqlib Integers AST Values Memory Events
  Globalenvs Builtins.
From fvzlib.proofs.lib Require Import Executions Soundness.

Definition unknown_names_deterministic : Prop :=
  forall name sg, lookup_builtin_function name sg = None ->
  forall (ge : Senv.t) args m t1 t2 v1 v2 m1 m2,
    external_functions_sem name sg ge args m t1 v1 m1 ->
    external_functions_sem name sg ge args m t2 v2 m2 ->
    (v1, m1) = (v2, m2).

Lemma inline_det_of_unknown :
  unknown_names_deterministic -> inline_calls_deterministic.
Proof.
  intros U ef Hinl ge args m t1 t2 v1 v2 m1 m2 E1 E2.
  destruct ef; simpl in Hinl; try discriminate Hinl; simpl in E1, E2.
  - (* a builtin *)
    unfold builtin_or_external_sem in E1, E2.
    destruct (lookup_builtin_function name sg) eqn:L.
    + inv E1. inv E2. congruence.
    + eapply U; eauto.
  - (* CompCert's memcpy *)
    inv E1. inv E2. congruence.
  - inv E1. inv E2. reflexivity.
  - inv E1. inv E2. reflexivity.
  - inv E1. inv E2. reflexivity.
Qed.

Lemma unknown_of_inline_det :
  inline_calls_deterministic -> unknown_names_deterministic.
Proof.
  intros D name sg L ge args m t1 t2 v1 v2 m1 m2 E1 E2.
  apply (D (EF_builtin name sg) eq_refl ge args m t1 t2 v1 v2 m1 m2);
    simpl; unfold builtin_or_external_sem; rewrite L; assumption.
Qed.

Theorem inline_det_iff :
  inline_calls_deterministic <-> unknown_names_deterministic.
Proof. split; [apply unknown_of_inline_det | apply inline_det_of_unknown]. Qed.

(** So it says of an outside function, by whatever name CompCert does
    not know as a builtin, that a call of it has one result. *)
Corollary outside_function_has_one_result :
  inline_calls_deterministic ->
  forall name sg, lookup_builtin_function name sg = None ->
  forall (ge : Senv.t) args m t1 t2 v1 v2 m1 m2,
    external_call (EF_external name sg) ge args m t1 v1 m1 ->
    external_call (EF_external name sg) ge args m t2 v2 m2 ->
    (v1, m1) = (v2, m2).
Proof.
  intros D name sg L. exact (unknown_of_inline_det D name sg L).
Qed.
