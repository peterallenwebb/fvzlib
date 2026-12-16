(** * [inflate] reads the header of a stored block

    The function is [inflate] with its jumps removed and its structure
    copies split.

    The contract: the mode is TYPE, the last block has not been seen, no
    bits are held, there is no window, and one byte of input is
    available.  The byte is 0: a block that is not the last, of the
    stored type.  The argument [flush] is not [Z_FINISH], which is 4.

    The function reads the byte, clears the last-block flag, sets the
    mode to STORED, which is 16193, and answers [Z_OK].  One byte of
    input is counted as used.  No bits are held afterwards.

    The proof goes round the loop of the function twice.

    - The first time the mode is TYPEDO.  NEEDBITS(3) pulls the byte:
      its [while] loop is passed once with the read, and left on its
      second test.  The flag is stored, a bit is dropped, and the inner
      [switch] on the two bits of the type takes the case of a stored
      block.  Two more bits are dropped, and a [break] leaves the outer
      [switch].
    - The second time the mode is STORED.  The bits are aligned to a
      byte.  NEEDBITS(32) finds no byte, and the copy of the code at
      [inf_leave] in it returns.

    Both loops are unrolled by VST's rule for that.  No invariant is
    given, and no state between is written down.

    The contract is ours, and no one has read it.  That the two
    transformations keep the behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import inflate_clight.

Definition inflate_stored_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, nb : Z, rest : list val,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z,
       wrap : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          0 < nb; Zlength rest = nb - 1; 0 < m <= Int.max_unsigned;
          Int.min_signed <= flush <= Int.max_signed; flush <> 4)
    PARAMS (strm; Vint (Int.repr flush))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 1)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at_ shs tstream [StructField _data_type] strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16191)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nb) (Vint (Int.repr 0) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] (offset_val 1 inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + 1))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr 0)) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16193)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nb) (Vint (Int.repr 0) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp).

Lemma body_inflate_stored :
  semax_body Vprog Gprog f_inflate_split inflate_stored_spec.
Proof.
  start_function.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  assert_PROP (field_compatible (tarray tuchar nb) [] inp) as Fin by entailer!.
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
  apply semax_seq with FF; [ | apply semax_ff ].
  eapply semax_loop_unroll1.
  - (* the first time round: the header of the block is read *)
    abbreviate_semax.
    forward. step.
    forward_if.
    all: try other_case.
    forget_other_cases.
    step.
    branch; [ absurd | ].
    (* NEEDBITS(3): one byte is pulled *)
    assert_PROP (inp = field_address (tarray tuchar nb) [ArraySubsc 0] inp) as A0.
    { entailer!. rewrite field_address_offset by auto with field_compatible.
      simpl. rewrite isptr_offset_val_zero; auto. }
    repeat apply seq_assoc1. eapply semax_seq.
    { apply semax_once_any. abbreviate_semax.
      eapply semax_loop_unroll1.
      - abbreviate_semax.
        branch; [ | absurd ].
        apply semax_once_any. abbreviate_semax.
        branch; [ absurd | ].
        step. step. step. step. step. step.
        rewrite (byte_next inp) by assumption.
        holds _bits (Vint (Int.repr 8)) ltac:(closed).
        holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
        holds _have (Vint (Int.repr 0)) ltac:(closed).
        apply ENTAIL_refl.
      - forward. apply ENTAIL_refl.
      - abbreviate_semax.
        (* the second time the test fails, and the loop is left *)
        apply semax_loop_unroll1 with (P' := FF) (Q := FF);
          [ | apply semax_ff | apply semax_ff ].
        abbreviate_semax.
        branch; [ absurd | ].
        forward.
        apply ENTAIL_refl. }
    abbreviate_semax.
    (* the last-block flag, and the type of the block *)
    step.
    match goal with
    | |- context [field_at shs tstate [StructField _last] ?v state] =>
        replace v with (Vint (Int.repr 0)) by closed
    end.
    loop_once (step; step).
    holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
    holds _bits (Vint (Int.repr 7)) ltac:(closed).
    repeat apply seq_assoc1. eapply semax_seq'; [ switch_on 0 | ].
    all: try other_case.
    { (* a stored block *)
      step. forward. apply ENTAIL_refl. }
    abbreviate_semax.
    loop_once (step; step).
    holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
    holds _bits (Vint (Int.repr 5)) ltac:(closed).
    forward. apply ENTAIL_refl.
  - (* nothing is done between the two times round *)
    forward. apply ENTAIL_refl.
  - (* the second time round: the mode says a stored block *)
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
      loop_once (step; step).
      holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
      holds _bits (Vint (Int.repr 0)) ltac:(closed).
      (* NEEDBITS(32): no byte is left, and the function leaves *)
      repeat apply seq_assoc1. apply semax_seq with FF; [ | apply semax_ff ].
      apply semax_once_any. abbreviate_semax.
      match goal with |- semax _ ?P _ _ => forward_while P end;
        [ entailer! | entailer! | | lia ].
      apply semax_once_any. abbreviate_semax.
      branch; [ | absurd ].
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
      holds _in (Vint (Int.repr 1)) ltac:(closed).
      rewrite !Int.sub_idem.
      step. step. step. step. step. step.
      step.
      change (Int.unsigned (Int.repr 1)) with 1. rewrite add64_repr.
      change (Int.unsigned Int.zero) with 0. rewrite !Int64.add_zero.
      join.
      { forward. holds _t'103 (Vint (Int.repr 0)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      { forward. apply ENTAIL_refl. }
      branch; [ absurd | ].
      step.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      join; [ absurd | | ].
      { forward. forward. holds _t'106 (Vint (Int.repr 0)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      forward.
      rewrite !Int.add_zero.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      join; [ absurd | | ].
      { forward.
        holds _t'109 (Vint (Int.repr 0))
          ltac:(rewrite Int.eq_false
                  by (intro EQ; apply repr_inj_signed in EQ;
                      [ contradiction | rep_lia | rep_lia ]);
                reflexivity).
        apply ENTAIL_refl. }
      join; [ absurd | forward; apply ENTAIL_refl | ].
      branch; [ absurd | ].
      forward.
      cancel.
    + Intros. contradiction.
Qed.
