(** * [inflate] at its end state

    The function is [inflate] with its jumps removed and its structure
    copies split, as [spikes/structcopies] makes it.  The contract is
    [inflate_done_spec]: the mode is DONE.

    The proof goes from the start, through the call of
    [inflateStateCheck] and the checks of the two buffers, into the loop
    of the function, through the [switch] over the mode, and through the
    copy of the code at [inf_leave] that stands in the case of DONE, to
    its return.

    That the two transformations keep the behaviour of the function is
    not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts.
Require Import inflate_clight.

Lemma body_inflate_done :
  semax_body Vprog Gprog f_inflate_split inflate_done_spec.
Proof.
  start_function.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  forward_call (strm, shs, state, zalloc, zfree, inp, 16208).
  branch; [ contradiction | ].
  step.
  forward.
  rewrite (not_null outp) by assumption.
  branch; [ contradiction | ].
  step.
  branch; [ null_absurd | ].
  step.
  branch; [ contradiction | ].
  step. step. step.
  branch; [ lia | ].
  loop_once (do 6 forward).
  step. step. step.
  match goal with
  | |- semax _ ?P (Sloop _ _) _ =>
      forward_loop P continue: (PROP (False) LOCAL () SEP ())
        break: (PROP (False) LOCAL () SEP ())
  | |- semax _ ?P (Ssequence (Sloop _ _) _) _ =>
      forward_loop P continue: (PROP (False) LOCAL () SEP ())
        break: (PROP (False) LOCAL () SEP ())
  end.
  - entailer!.
  - step.
    forward_if.
    all: try other_case.
    forget_other_cases.
    (* the case of the end state: the code at the label, copied here *)
    step.
    loop_once (do 6 forward).
    step.
    branch; [ absurd | ].
    step.
    branch; [ absurd | ].
    step.
    branch; [ absurd | ].
    step.
    branch; [ absurd | ].
    step. step. step. step.
    rewrite !Int.sub_idem.
    step. step. step. step. step. step.
    step.
    change (Int.unsigned Int.zero) with 0. rewrite !Int64.add_zero.
    (* the test on the wrap field: both ways the check is not updated *)
    join.
    { forward. holds _t'103 (Vint (Int.repr 0)) ltac:(reflexivity).
      apply ENTAIL_refl. }
    { forward. apply ENTAIL_refl. }
    branch; [ absurd | ].
    (* the data type: the bits held, and 64 if the block was the last *)
    step.
    join.
    { forward.
      holds _t'104
        (Vint (Int.repr (if Int.eq (Int.repr last) Int.zero then 0 else 64)))
        ltac:(rewrite Int.eq_false by assumption; reflexivity).
      apply ENTAIL_refl. }
    { forward.
      holds _t'104
        (Vint (Int.repr (if Int.eq (Int.repr last) Int.zero then 0 else 64)))
        ltac:(match goal with H : Int.repr last = Int.zero |- _ => rewrite H end;
              rewrite Int.eq_true; reflexivity).
      apply ENTAIL_refl. }
    step.
    join; [ absurd | forward; apply ENTAIL_refl | ].
    step.
    join; [ absurd | | ].
    { forward. forward. holds _t'106 (Vint (Int.repr 0)) ltac:(reflexivity).
      apply ENTAIL_refl. }
    join; [ absurd | forward; apply ENTAIL_refl | ].
    step.
    forward.
    { entailer!. destruct (Int.eq (Int.repr last) Int.zero);
        rewrite Int.signed_repr by rep_lia; rep_lia. }
    rewrite !Int.add_zero, add_repr.
    (* a buffer error is not reported, since the answer is not Z_OK *)
    join; [ | absurd | ].
    { forward. holds _t'108 (Vint (Int.repr 1)) ltac:(reflexivity).
      apply ENTAIL_refl. }
    join; [ forward; apply ENTAIL_refl | absurd | ].
    join; [ | absurd | ].
    { forward. holds _t'110 (Vint (Int.repr 0)) ltac:(reflexivity).
      apply ENTAIL_refl. }
    branch; [ absurd | ].
    forward. cancel.
Qed.
