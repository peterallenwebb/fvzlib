(** * [inflate] reads the lengths of a stored block

    The function is [inflate] with its jumps removed and its structure
    copies split.

    The contract: the mode is TYPE, the last block has not been seen, no
    bits are held, there is no window, and five bytes of input are
    available.  The first is any header of a stored block.  The next two
    are a length that is not 0, least significant byte first, and the
    last two are its one's complement.  The argument [flush] is not
    [Z_FINISH], which is 4, and not [Z_TREES], which is 6.

    The function reads the five bytes, sets the last-block flag to bit 0
    of the first, stores the length, sets the mode to COPY, which is
    16195, and answers [Z_OK].  No bits are held afterwards.  Nothing is
    copied, since no input is left.

    The proof goes round the loop of the function twice.  The first time
    is as in [StoredHeaders.v] of [spikes/headerbits].  The second time
    the mode is STORED:

    - The bits are aligned to a byte.
    - NEEDBITS(32) pulls four bytes.  Its [while] loop is given an
      invariant, by [needbits_by]: after [j] bytes, [4 - j] are left, and
      the buffer holds [8 * j] bits, which are [pulled l0 l1 n0 n1 j].
    - The two halves of the 32 bits are checked against each other, the
      length is stored, and the buffer is emptied.
    - The cases of COPY_ and COPY follow.  The length is not 0 and no
      input is left, so nothing can be copied, and the copy of the code
      at [inf_leave] there returns.

    The contract is ours, and no one has read it.  That the two
    transformations keep the behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import inflate_clight.

(* A branch that the values rule out, by computing or by arithmetic. *)
Ltac ruled_out := first [ absurd | int_absurd ].

Definition inflate_lengths_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, nb : Z, rest : list val,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z,
       wrap : Z, b : Z, l0 : Z, l1 : Z, n0 : Z, n1 : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          0 < nb; Zlength rest = nb - 5; 0 < m <= Int.max_unsigned;
          Int.min_signed <= flush <= Int.max_signed; flush <> 4; flush <> 6;
          0 <= b < 256; stored_header b;
          0 <= l0 < 256; 0 <= l1 < 256; 0 <= n0 < 256; 0 <= n1 < 256;
          (l0 + 256 * l1 + (n0 + 256 * n1) = 65535)%Z; (0 < l0 + 256 * l1)%Z)
    PARAMS (strm; Vint (Int.repr flush))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 5)) strm;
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
         field_at_ shs tstate [StructField _length] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nb) (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
            :: Vint (Int.repr n0) :: Vint (Int.repr n1) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] (offset_val 5 inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + 5))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr (64 * Z.land b 1))) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16195)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (Z.land b 1))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _length]
           (Vint (Int.repr (l0 + 256 * l1)%Z)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nb) (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
            :: Vint (Int.repr n0) :: Vint (Int.repr n1) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp).


Lemma body_inflate_lengths :
  semax_body Vprog Gprog f_inflate_split inflate_lengths_spec.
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
        holds _have (Vint (Int.repr 4)) ltac:(closed).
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
      (* NEEDBITS(32): four bytes are pulled, by an invariant *)
      pose (k := 0).
      change (temp _have (Vint (Int.repr 4)))
        with (temp _have (Vint (Int.repr (4 - k)))).
      change (temp _next (offset_val 1 inp))
        with (temp _next (offset_val (1 + k) inp)).
      change (temp _hold (Vlong (Int64.repr 0)))
        with (temp _hold (Vlong (Int64.repr (pulled l0 l1 n0 n1 k)))).
      change (temp _bits (Vint (Int.repr 0)))
        with (temp _bits (Vint (Int.repr (8 * k)))).
      needbits_by k 4.
      { (* the state before the loop is the invariant at 0 *)
        Exists k. entailer!. }
      { (* the body of the loop keeps the invariant *)
        clear k. Intros j.
        branch.
        - (* fewer than 32 bits are held: one more byte is pulled *)
          assert (0 <= j < 4) as J by lia.
          pose proof (len_byte l0 l1 n0 n1 j ltac:(lia) ltac:(lia) ltac:(lia)
                        ltac:(lia) J) as Bj.
          pose proof (content_at b l0 l1 n0 n1 rest j J) as Cj.
          assert (5 <= nb) as Nb by (pose proof (Zlength_nonneg rest); lia).
          repeat apply seq_assoc1. eapply semax_seq.
          { apply semax_once_any. abbreviate_semax.
            branch; [ ruled_out | ].
            assert (offset_val (1 + j) inp
                    = field_address (tarray tuchar nb) [ArraySubsc (1 + j)] inp)
              as Aj.
            { rewrite field_address_offset by auto with field_compatible.
              simpl. f_equal. lia. }
            step. step. step.
            forward;
              [ entailer!;
                match goal with
                | |- is_int _ _ ?z =>
                    replace z with (Vint (Int.repr (Znth j (lens l0 l1 n0 n1))))
                      by (symmetry; exact Cj)
                end;
                cbv beta iota delta [is_int];
                rewrite Int.unsigned_repr by rep_lia;
                rep_lia
              | ].
            match goal with
            | |- context [Znth (1 + j) ?l] =>
                replace (Znth (1 + j) l)
                  with (Vint (Int.repr (Znth j (lens l0 l1 n0 n1))))
                  by (symmetry; exact Cj)
            end.
            step.
            step.
            holds _have (Vint (Int.repr (4 - (j + 1))))
              ltac:(f_equal; rewrite sub_repr; f_equal; lia).
            rewrite (byte_next (offset_val (1 + j) inp))
              by (apply isptr_offset_val'; assumption).
            rewrite offset_offset_val.
            replace (1 + j + 1) with (1 + (j + 1)) by lia.
            holds _hold (Vlong (Int64.repr (pulled l0 l1 n0 n1 (j + 1))))
              ltac:(f_equal; rewrite byte_pulled by lia; f_equal; symmetry;
                    apply pulled_next; lia).
            holds _bits (Vint (Int.repr (8 * (j + 1))))
              ltac:(f_equal; rewrite add_repr; f_equal; lia).
            apply ENTAIL_refl. }
          abbreviate_semax.
          forward.
          Exists (j + 1). entailer!.
        - (* 32 bits are held: the loop is left *)
          assert (j = 4) as J4 by lia.
          subst j.
          forward.
          entailer!. }
      abbreviate_semax. Intros.
      change (4 - 4) with 0. change (1 + 4) with 5. change (8 * 4) with 32.
      change (pulled l0 l1 n0 n1 4)
        with (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1).
      (* the check of the lengths *)
      branch;
        [ exfalso;
          match goal with
          | H : _ <> _ |- _ => apply H; apply lengths_agree; lia
          end
        | ].
      (* the length is stored, and the buffer is emptied *)
      step.
      match goal with
      | |- context [field_at shs tstate [StructField _length] ?v state] =>
          replace v with (Vint (Int.repr (l0 + 256 * l1)))
            by (f_equal; fold_unsigned; symmetry; apply length_low; lia)
      end.
      loop_once (step; step).
      step.
      branch; [ ruled_out | ].
      (* the case of COPY_ follows, and then the case of COPY *)
      step.
      step.
      branch; [ | ruled_out ].
      branch; [ | ruled_out ].
      step.
      branch; [ ruled_out | ].
      branch; [ | ruled_out ].
      (* nothing can be copied: the function leaves *)
      loop_once (do 6 forward).
      step.
      branch; [ ruled_out | ].
      step.
      branch; [ ruled_out | ].
      step.
      branch; [ ruled_out | ].
      step.
      branch; [ ruled_out | ].
      step. step. step. step.
      holds _in (Vint (Int.repr 5)) ltac:(closed).
      rewrite !Int.sub_idem.
      step. step. step. step. step. step.
      step.
      change (Int.unsigned (Int.repr 5)) with 5. rewrite add64_repr.
      change (Int.unsigned Int.zero) with 0. rewrite !Int64.add_zero.
      join.
      { forward. holds _t'103 (Vint (Int.repr 0)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      { forward. apply ENTAIL_refl. }
      branch; [ ruled_out | ].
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
      branch; [ ruled_out | ].
      forward.
      cancel.
    + Intros. contradiction.
Qed.
