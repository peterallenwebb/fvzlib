(** * [inflate] after the last block of a raw stream

    The function is [inflate] with its jumps removed and its structure
    copies split.  The contract is [inflate_last_spec]: the mode is
    TYPE, the last block has been read, and the stream has no check.

    The proof goes round the loop of the function twice.

    - The first time the mode is TYPEDO.  The case drops the bits beyond
      a whole byte, sets the mode to CHECK, and leaves the [switch] by a
      [break].
    - The second time the mode is CHECK.  That case runs on into the
      case of LENGTH, and that one into the case of DONE, where the copy
      of the code at [inf_leave] returns.

    The loop is unrolled once by VST's rule for that, with the state
    between the two times written out.  No invariant is given.

    That the two transformations keep the behaviour of the function is
    not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts.
Require Import inflate_clight.

Lemma body_inflate_last :
  semax_body Vprog Gprog f_inflate_split inflate_last_spec.
Proof.
  start_function.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  forward_call (strm, shs, state, zalloc, zfree, inp, 16191).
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
  branch; [ | absurd ].
  step.
  loop_once (do 6 forward).
  step. step. step.
  (* the bits beyond a whole byte *)
  assert (L7 : 0 <= Z.land bits 7 <= 7 /\ Z.land bits 7 <= bits).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by lia.
    change (2 ^ 3) with 8. change (Z.ones 3) with 7.
    assert (0 <= bits mod 8 < 8) by (apply Z.mod_pos_bound; lia).
    assert (bits mod 8 <= bits) by (apply Z.mod_le; lia).
    lia. }
  (* what the loop does not touch the first time round is put aside *)
  freeze FR := - (field_at _ _ [StructField _mode] _ _)
                 (field_at _ _ [StructField _last] _ _).
  apply semax_seq with FF; [ | apply semax_ff ].
  (* the state after the first time round *)
  let A := constr:(
     (PROP ()
      LOCAL (temp _hold (Vlong (Int64.repr (Z.shiftr hold (Z.land bits 7))));
             temp _bits (Vint (Int.repr (bits - Z.land bits 7)));
             temp _have (Vint (Int.repr n)); temp _next inp;
             temp _left (Vint (Int.repr m)); temp _put outp;
             temp _in (Vint (Int.repr n)); temp _out (Vint (Int.repr m));
             temp _ret (Vint (Int.repr 0)); temp _state state;
             temp _strm strm; temp _flush (Vint (Int.repr flush));
             lvar _hbuf (tarray tuchar 4) v_hbuf;
             lvar _last (Tstruct __1195 noattr) v_last;
             lvar _here (Tstruct __1195 noattr) v_here)
      SEP (FRZL FR;
           field_at shs tstate [StructField _mode] (Vint (Int.repr 16206)) state;
           field_at shs tstate [StructField _last] (Vint (Int.repr last)) state))%assert)
  in apply semax_loop_unroll1 with (P' := A) (Q := A).
  - (* the first time round: the mode says a block is to be read *)
    abbreviate_semax.
    forward. step.
    forward_if.
    all: try other_case.
    forget_other_cases.
    step.
    branch; [ | absurd ].
    loop_once (step; step).
    rewrite bits_dropped, hold_dropped by lia.
    step.
    forward. entailer!.
  - (* nothing is done between the two times round *)
    forward. entailer!.
  - (* the second time round: the mode says the check is to be read *)
    abbreviate_semax.
    match goal with
    | |- semax _ ?P (Sloop _ _) _ =>
        forward_loop P continue: (PROP (False) LOCAL () SEP ())
          break: (PROP (False) LOCAL () SEP ())
    end.
    + entailer!.
    + step.
      forward_if.
      all: try other_case.
      forget_other_cases.
      thaw FR.
      (* the case of the check: there is none in a raw stream *)
      step.
      branch; [ absurd | ].
      step.
      (* it runs on into the case of the length: none either *)
      step.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      branch; [ absurd | ].
      step.
      (* it runs on into the case of the end state *)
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
      join; [ absurd | forward; apply ENTAIL_refl | ].
      branch; [ absurd | ].
      step.
      join; [ | absurd | ].
      { forward. apply ENTAIL_refl. }
      step.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      join; [ absurd | | ].
      { forward. forward. holds _t'106 (Vint (Int.repr 0)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      forward.
      rewrite add_two_zeros.
      join; [ | absurd | ].
      { forward. holds _t'108 (Vint (Int.repr 1)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      join; [ forward; apply ENTAIL_refl | absurd | ].
      join; [ | absurd | ].
      { forward. holds _t'110 (Vint (Int.repr 0)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      branch; [ absurd | ].
      forward.
      cancel.
    + (* the loop is never left by its end *)
      Intros. contradiction.
Qed.
