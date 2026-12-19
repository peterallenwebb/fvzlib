(** * [inflate] rejects a stored block whose lengths do not agree

    The function is [inflate] with its jumps removed and its structure
    copies split.

    The contract: the mode is TYPE, the last block has not been seen, no
    bits are held, there is no window, and at least five bytes of input
    are available.  The first is any header of a stored block, last or
    not.  The next two are a number, least significant byte first, and
    the two after are another, and the two numbers do not add up to
    65535: the second is not the one's complement of the first.  The
    argument [flush] is any.

    The function reads the five bytes, sets the last-block flag to bit 0
    of the first, stores a pointer to a message in the stream, sets the
    mode to BAD, which is 16209, and answers [Z_DATA_ERROR], which is
    -3.  The 32 bits of the four bytes are left in the bit buffer.
    Nothing is written to the output.

    The message is a string of the program,
    "invalid stored block lengths".  The contract says the stream's
    field [msg] points at that string: it names the program's global
    [___stringlit_13] by [gv], which VST gives for the globals of the
    program.

    The proof goes round the loop of the function three times.  The
    first time is as in [StoredHeaders.v] of [spikes/headerbits].  The
    second is as in [StoredLengths.v] of [spikes/lengths], up to the
    check of the lengths, which now fails: the message is stored and
    the mode set to BAD.  The third time the mode is BAD: the answer is
    set, and the copy of the code at [inf_leave] there returns.

    The contract is ours, and no one has read it.  That the two
    transformations keep the behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import inflate_clight.

(* A branch that the values rule out, by computing or by arithmetic. *)
Ltac ruled_out := first [ absurd | int_absurd ].

(** The check that the function makes, read the other way from
    [lengths_agree] of [spikes/lengths]: if the two halves of the 32
    bits pass the check, the two numbers add up to 65535. *)
Lemma lengths_equal l0 l1 n0 n1 :
  0 <= l0 < 256 -> 0 <= l1 < 256 -> 0 <= n0 < 256 -> 0 <= n1 < 256 ->
  Int64.and (Int64.repr (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1))
            (Int64.repr 65535)
  = Int64.xor
      (Int64.shru (Int64.repr (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1))
                  (Int64.repr (Int.unsigned (Int.repr 16))))
      (Int64.repr 65535) ->
  l0 + 256 * l1 + (n0 + 256 * n1) = 65535.
Proof.
  intros R0 R1 R2 R3 E.
  replace (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1)
    with ((l0 + 256 * l1) + 65536 * (n0 + 256 * n1)) in E by lia.
  rewrite and64_repr, low_16 in E by lia.
  rewrite bits_shifted in E by rep_lia.
  rewrite high_16 in E by lia. rewrite xor64_repr in E.
  rewrite complement in E by lia.
  apply (f_equal Int64.unsigned) in E.
  rewrite !Int64.unsigned_repr in E by rep_lia. lia.
Qed.

Definition inflate_bad_lengths_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, rest : list val,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z,
       wrap : Z, b : Z, l0 : Z, l1 : Z, n0 : Z, n1 : Z, gv : globals
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          5 + Zlength rest <= Int.max_unsigned;
          0 < m <= Int.max_unsigned;
          Int.min_signed <= flush <= Int.max_signed;
          0 <= b < 256; stored_header b;
          0 <= l0 < 256; 0 <= l1 < 256; 0 <= n0 < 256; 0 <= n1 < 256;
          (l0 + 256 * l1 + (n0 + 256 * n1) <> 65535)%Z)
    PARAMS (strm; Vint (Int.repr flush))
    GLOBALS (gv)
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in]
           (Vint (Int.repr (5 + Zlength rest))) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at_ shs tstream [StructField _data_type] strm;
         field_at_ shs tstream [StructField _msg] strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16191)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar (5 + Zlength rest)) (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
            :: Vint (Int.repr n0) :: Vint (Int.repr n1) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (-3)))
    SEP (field_at shs tstream [StructField _next_in] (offset_val 5 inp) strm;
         field_at shs tstream [StructField _avail_in]
           (Vint (Int.repr (Zlength rest))) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + 5))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type]
           (Vint (Int.repr (32 + 64 * Z.land b 1))) strm;
         field_at shs tstream [StructField _msg] (gv ___stringlit_13) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16209)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (Z.land b 1))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold]
           (Vlong (Int64.repr (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1)%Z))
           state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 32)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar (5 + Zlength rest)) (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
            :: Vint (Int.repr n0) :: Vint (Int.repr n1) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp).

Lemma body_inflate_bad_lengths :
  semax_body Vprog Gprog f_inflate_split inflate_bad_lengths_spec.
Proof.
  start_function.
  remember (5 + Zlength rest) as nb eqn:ENB in *.
  assert (Zlength rest = nb - 5) as ZR by lia.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  assert_PROP (field_compatible (tarray tuchar nb) [] inp) as Fin by entailer!.
  unfold stored_header in *.
  assert (0 <= Z.shiftr b 1 <= b) as B1 by (apply shiftr_bounds; lia).
  assert (0 <= Z.shiftr b 3 <= b) as B3 by (apply shiftr_bounds; lia).
  assert (0 <= Z.land b 1 <= 1) as L1 by (apply land_1_bounds; lia).
  assert (5 <= nb) as Nb5 by (pose proof (Zlength_nonneg rest); lia).
  forward_call (strm, shs, state, zalloc, zfree, inp, 16191).
  branch; [ contradiction | ].
  step.
  forward.
  rewrite (not_null outp) by assumption.
  branch; [ contradiction | ].
  step.
  branch; [ null_absurd | ].
  step.
  branch; [ ruled_out | ].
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
        branch; [ ruled_out | ].
        step. step. step.
        forward; [ entailer!; rep_lia | ].
        step. step.
        rewrite (byte_next inp) by assumption.
        holds _bits (Vint (Int.repr 8)) ltac:(closed).
        holds _hold (Vlong (Int64.repr b))
          ltac:(f_equal; rewrite byte_pulled, Z.shiftl_0_r by lia; reflexivity).
        holds _have (Vint (Int.repr (nb - 1)))
          ltac:(f_equal; rewrite sub_repr; reflexivity).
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
  - forward. apply ENTAIL_refl.
  - (* the second time round: the lengths do not agree *)
    abbreviate_semax.
    eapply semax_loop_unroll1.
    + abbreviate_semax.
      forward. step.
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
      holds _have (Vint (Int.repr (nb - 1 - k)))
        ltac:(f_equal; f_equal; unfold k; lia).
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
            holds _have (Vint (Int.repr (nb - 1 - (j + 1))))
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
      replace (nb - 1 - 4) with (nb - 5) by lia.
      change (1 + 4) with 5. change (8 * 4) with 32.
      change (pulled l0 l1 n0 n1 4)
        with (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1).
      branch;
        [ | exfalso;
            match goal with
            | H : Int64.eq _ _ = true |- _ =>
                apply Int64.same_if_eq in H;
                apply lengths_equal in H; [ contradiction | lia | lia | lia | lia ]
            end ].
      (* the lengths do not agree: the message is stored, and the mode
         is set to BAD *)
      step.
      step.
      forward. apply ENTAIL_refl.
    + forward. apply ENTAIL_refl.
    + (* the third time round: the mode is BAD *)
      abbreviate_semax.
      match goal with
      | |- semax _ ?P (Sloop _ _) _ =>
          forward_loop P continue: (PROP (False) LOCAL () SEP ())
            break: (PROP (False) LOCAL () SEP ())
      end.
      { entailer!. }
      { step.
        forward_if.
        all: try other_case.
        forget_other_cases.
        (* the answer is [Z_DATA_ERROR], and the function leaves *)
        step.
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
        holds _in (Vint (Int.repr 5))
          ltac:(f_equal; rewrite sub_repr; f_equal; lia).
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
        rewrite add_two_zeros.
        (* input was used.  [flush] may be [Z_FINISH] or not: either way
           the answer is not [Z_OK], and stays as it is *)
        join; [ ruled_out | forward; apply ENTAIL_refl | ].
        join; [ absurd | forward; apply ENTAIL_refl | ].
        join.
        { forward. holds _t'110 (Vint (Int.repr 0)) ltac:(reflexivity).
          apply ENTAIL_refl. }
        { forward. apply ENTAIL_refl. }
        branch; [ ruled_out | ].
        forward.
        try subst nb.
        replace (5 + Zlength rest - 5) with (Zlength rest) by lia.
        cancel. }
      { (* the loop is never left by its end *)
        Intros. contradiction. }
Qed.
