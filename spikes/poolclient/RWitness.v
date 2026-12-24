(** * The three hypotheses in bytes can hold together

    [RBytes.v] assumes three things of outside functions, in CompCert's
    words: [memcpy] and [memset] do what their models do, and [report]
    changes no memory.  CompCert's relation for outside functions is a
    parameter, so none of the three can be proven of it.

    [a_semantics_exists]: there is a family of relations, one for each
    name and signature, of which all three hold, each with CompCert's
    ten properties, each keeping memory within reach, and each with
    one result for a call.  Of an allocator nothing is assumed, so
    nothing has to be shown.

    The relations for [memcpy] and [memset] are the tree's.  The one
    for [report] is [RCanHold.report_rel]. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Events.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import inflate_clight.
Require Import InitContracts.
Require Import SizedModel MemsetModel MemcpyModel CanHold.
Require fvzlib.proofs.lib.Reach.
Require prog_clight PoolSize Base PoolContracts.
Require Import ZWhole ZClient RStatement RCanHold.

Lemma report_rel_reach : keeps_reach report_rel.
Proof. intros ge args m t v m' (st & b & ofs & n & x & _ & _ & _ & ->) W. exact W. Qed.

Lemma report_rel_one : one_result report_rel.
Proof.
  intros ge args m t1 t2 v1 v2 m1 m2
    (st & b & ofs & n & x & _ & _ & -> & ->)
    (st' & b' & ofs' & n' & x' & _ & _ & -> & ->).
  reflexivity.
Qed.

Lemma report_rel_behaves : does_as report_rel model_report.
Proof.
  intros ge args m (v & m' & st & b & ofs & n & -> & _). split.
  - exists [Event_syscall "report" [EVint st; EVlong n] (EVint Int.zero)], Vundef, m.
    exists st, b, ofs, n, Int.zero. auto.
  - intros t v0 m0 (st0 & b0 & ofs0 & n0 & x & E & _ & _ & ->).
    exists st0, b0, ofs0, n0. auto.
Qed.

Definition r_semantics (name : String.string) (sg : signature) : extcall_sem :=
  if external_function_eq (EF_external name sg) memcpy_ef then memcpy_sem
  else if external_function_eq (EF_external name sg) memset_ef then memset_sem
  else if external_function_eq (EF_external name sg) report_ef then report_rel
  else none_sem.

Theorem a_semantics_exists :
  exists sems : String.string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (sems name sg) sg) /\
    (forall name sg, keeps_reach (sems name sg)) /\
    (forall name sg, one_result (sems name sg)) /\
    does_as (sems "memcpy"%string (ef_sig memcpy_ef)) model_memcpy /\
    does_as (sems "memset"%string (ef_sig memset_ef)) model_memset /\
    does_as (sems "report"%string (ef_sig report_ef)) model_report.
Proof.
  exists r_semantics.
  split.
  { intros name sg. unfold r_semantics.
    destruct (external_function_eq (EF_external name sg) memcpy_ef) as [E | _];
      [inversion E; apply memcpy_sem_ok |].
    destruct (external_function_eq (EF_external name sg) memset_ef) as [E | _];
      [inversion E; apply memset_sem_ok |].
    destruct (external_function_eq (EF_external name sg) report_ef) as [E | _];
      [inversion E; apply report_rel_ok |].
    apply none_sem_ok. }
  split.
  { intros name sg. unfold r_semantics.
    destruct (external_function_eq (EF_external name sg) memcpy_ef);
      [apply memcpy_sem_reach |].
    destruct (external_function_eq (EF_external name sg) memset_ef);
      [apply memset_sem_reach |].
    destruct (external_function_eq (EF_external name sg) report_ef);
      [apply report_rel_reach |].
    intros ge args m t v m' []. }
  split.
  { intros name sg. unfold r_semantics.
    destruct (external_function_eq (EF_external name sg) memcpy_ef);
      [apply memcpy_sem_one |].
    destruct (external_function_eq (EF_external name sg) memset_ef);
      [apply memset_sem_one |].
    destruct (external_function_eq (EF_external name sg) report_ef);
      [apply report_rel_one |].
    intros ge args m t1 t2 v1 v2 m1 m2 []. }
  unfold r_semantics, does_as.
  split; [| split]; intros ge args m H;
    repeat match goal with
    | |- context [external_function_eq ?a ?b] =>
        destruct (external_function_eq a b) as [E | N];
        [try discriminate E | try (exfalso; apply N; reflexivity)]
    end.
  - apply memcpy_sem_behaves; exact H.
  - apply memset_sem_behaves; exact H.
  - apply report_rel_behaves; exact H.
Qed.
