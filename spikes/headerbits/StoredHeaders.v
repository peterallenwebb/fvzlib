(** * [inflate] reads any header of a stored block

    The function is [inflate] with its jumps removed and its structure
    copies split.

    The contract is that of [StoredHeader.v] in [spikes/needbits], with
    the byte no longer fixed at 0.  The mode is TYPE, the last block has
    not been seen, no bits are held, there is no window, and one byte of
    input is available.  The byte is any of the 64 whose type bits are
    00: a stored block, the last or not.  The argument [flush] is not
    [Z_FINISH], which is 4.

    The function reads the byte, sets the last-block flag to bit 0 of
    the byte, sets the mode to STORED, which is 16193, and answers
    [Z_OK].  One byte of input is counted as used.  No bits are held
    afterwards.  The data type is 64 if the flag is set, and 0 if not.

    The proof is the one of [StoredHeader.v], with three changes.

    - What the bit buffer holds is said by the facts of [Bits.v], where
      that proof computed.
    - The inner [switch] is given its value, 0, with a proof from the
      precondition, where that proof computed it.
    - The test of the last-block flag in the code at [inf_leave] has two
      branches that can be taken.  Both are, and they end in one state.

    The contract is ours, and no one has read it.  That the two
    transformations keep the behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits.
Require Import inflate_clight.

Definition inflate_stored_any_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, nb : Z, rest : list val,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z,
       wrap : Z, b : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          0 < nb; Zlength rest = nb - 1; 0 < m <= Int.max_unsigned;
          Int.min_signed <= flush <= Int.max_signed; flush <> 4;
          0 <= b < 256; stored_header b)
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
         data_at shi (tarray tuchar nb) (Vint (Int.repr b) :: rest) inp;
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
         field_at shs tstream [StructField _data_type] (Vint (Int.repr (64 * Z.land b 1))) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16193)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (Z.land b 1))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nb) (Vint (Int.repr b) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp).

Lemma body_inflate_stored_any :
  semax_body Vprog Gprog f_inflate_split inflate_stored_any_spec.
Proof.
  start_function.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  assert_PROP (field_compatible (tarray tuchar nb) [] inp) as Fin by entailer!.
  unfold stored_header in *.
  assert (0 <= Z.shiftr b 1 <= b) as B1 by (apply shiftr_bounds; lia).
  assert (0 <= Z.shiftr b 3 <= b) as B3 by (apply shiftr_bounds; lia).
  assert (0 <= Z.land b 1 <= 1) as L1 by (apply land_1_bounds; lia).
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
    (* NEEDBITS(3): one byte is pulled, and the buffer holds it *)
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
        step. step. step.
        forward; [ entailer!; rep_lia | ].
        step. step.
        rewrite (byte_next inp) by assumption.
        holds _bits (Vint (Int.repr 8)) ltac:(closed).
        holds _hold (Vlong (Int64.repr b))
          ltac:(f_equal; rewrite byte_pulled, Z.shiftl_0_r by lia; reflexivity).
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
    (* the last-block flag is bit 0, and the type of the block is 0 *)
    step.
    match goal with
    | |- context [field_at shs tstate [StructField _last] ?v state] =>
        replace v with (Vint (Int.repr (Z.land b 1)))
          by (f_equal; fold_unsigned; rewrite low_bits by rep_lia; reflexivity)
    end.
    loop_once (step; step).
    holds _hold (Vlong (Int64.repr (Z.shiftr b 1)))
      ltac:(f_equal; rewrite bits_shifted by rep_lia; reflexivity).
    holds _bits (Vint (Int.repr 7)) ltac:(closed).
    repeat apply seq_assoc1. eapply semax_seq';
      [ switch_by 0
          ltac:(f_equal; fold_unsigned; rewrite low_bits by rep_lia;
                f_equal; assumption) | ].
    all: try other_case.
    { (* a stored block *)
      step. forward. apply ENTAIL_refl. }
    abbreviate_semax.
    loop_once (step; step).
    holds _hold (Vlong (Int64.repr (Z.shiftr b 3)))
      ltac:(f_equal; rewrite bits_shifted by rep_lia;
            rewrite Z.shiftr_shiftr by lia; reflexivity).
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
      holds _hold (Vlong (Int64.repr 0))
        ltac:(f_equal;
              replace (Int.and (Int.repr 5) (Int.repr 7)) with (Int.repr 5)
                by closed;
              rewrite bits_shifted by rep_lia;
              rewrite Z.shiftr_shiftr by lia;
              f_equal; symmetry; apply byte_gone; lia).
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
      (* the last-block flag may be set or not: both branches are taken *)
      join.
      { forward.
        match goal with
        | |- context [temp ?x (Vint (Int.repr 64))] =>
            change (temp x (Vint (Int.repr 64)))
              with (temp x (Vint (Int.repr (64 * 1))))
        end.
        replace (64 * 1) with (64 * Z.land b 1) by lia.
        apply ENTAIL_refl. }
      { forward.
        assert (Z.land b 1 = 0) as L0
          by (apply repr_inj_unsigned; [ rep_lia | rep_lia | assumption ]).
        change (temp _t'104 (Vint (Int.repr 0)))
          with (temp _t'104 (Vint (Int.repr (64 * 0)))).
        replace (64 * 0) with (64 * Z.land b 1) by lia.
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
      rewrite add_two_zeros, Z.add_0_l.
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
