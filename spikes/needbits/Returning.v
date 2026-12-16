(** * More steps: a body that returns, and a switch on a computed value

    What the two proofs of this spike use beyond [Steps.v] of
    [spikes/inflatestep]. *)

Require Import VST.floyd.proofauto.

(** ** A loop that runs once, whatever its body does

    The rule of [Steps.v] is for a body that only ends.  Most of the
    macros of [inflate.c] hold a copy of the code at [inf_leave], which
    returns.  Here the body may end, break, continue or return.  Ending,
    breaking and continuing all go on after the loop, as they do in a
    loop that is written [do { ... } while (0)]. *)
Lemma semax_once_any {Espec : OracleKind} {CS : compspecs} Delta P body R :
  semax Delta P body (loop1_ret_assert (RA_normal R) R) ->
  semax Delta P (Sloop body Sbreak) R.
Proof.
  intros B. destruct R as [Rn Rb Rc Rr].
  apply semax_loop with (Q' := Rn).
  - exact B.
  - eapply semax_pre; [ | apply semax_break ].
    unfold loop2_ret_assert. simpl RA_break. apply andp_left2.
    apply derives_refl.
Qed.

(** ** A switch on a computed value

    VST's tactic for a switch takes one whose value is held in a
    variable.  [inflate] also switches on two bits of the bit buffer.
    VST's rule for a switch covers that: the value is given here, and the
    cases are laid out as the tactic lays them. *)
Ltac switch_on n :=
  eapply (semax_switch_PQR n);
  [ reflexivity
  | entailer!
  | entailer!;
    repeat match goal with |- Vint _ = Vint _ => f_equal end;
    apply Int.same_if_eq; vm_compute; reflexivity
  | unfold select_switch at 1; unfold select_switch_default at 1;
    process_cases Unsigned ].

(** ** A pointer to bytes, moved on by one *)
Lemma byte_next {CS : compspecs} p : isptr p ->
  force_val (sem_binary_operation' Oadd (tptr tuchar) tint p (Vint (Int.repr 1)))
  = offset_val 1 p.
Proof. intros. destruct p; try contradiction. reflexivity. Qed.
