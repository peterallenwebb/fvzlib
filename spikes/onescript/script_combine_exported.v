(** The script for [adler32_combine], which calls the internal function.

    This file is not compiled by itself.  [form.py] puts it after a file
    that says what the form is, by setting [TICKS], [VPROG], [GPROG],
    [FUNCTION] and [SPEC].

    A call is where the forms differ most.  With ticks the callee is
    given what is left of the budget and gives back what it spent, so the
    witness of the call, what it returns, and the witness of the
    postcondition each have one part more. *)

Ltac tick := tick_form TICKS.
Ltac spent u := spent_form TICKS u.
Ltac cost_only tac := cost_only_form TICKS tac.
Ltac call w left := call_form TICKS w left.
Ltac result := result_form TICKS.

Lemma body_adler32_combine : semax_body VPROG GPROG FUNCTION SPEC.
Proof.
  start_form TICKS.
  unfold adler32_combine_cost, combine_internal_cost in *.
  tick.
  call (adler1, adler2, len2) (t - 1).
  result.
  unfold combine_internal_cost in *.
  forward.
  Exists r. spent (used + 1).
  unfold ticks.
  entailer!; cost_only ltac:(apply derives_refl'; do 3 f_equal; lia).
Qed.
