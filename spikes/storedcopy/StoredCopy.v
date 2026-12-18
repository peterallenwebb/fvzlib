(** * [inflate] copies a stored block to the output

    The function is [inflate] with its jumps removed and its structure
    copies split.

    The contract is for one call that decodes a whole stream.  The
    stream is raw, and it is one stored block, the last: a header whose
    bit 0 is set, a length [n] that is not 0, least significant byte
    first, its one's complement, and [n] bytes of data.  There is room
    for at least [n] bytes of output.  The mode is TYPE, no bits are
    held, there is no window, and the argument [flush] is [Z_FINISH],
    which is 4.

    The function reads the [5 + n] bytes, writes the [n] bytes of data
    to the output, sets the mode to DONE, which is 16208, and answers
    [Z_STREAM_END], which is 1.

    The copy is a call of [memcpy].  Its contract is in [Memcpy.v] and
    is assumed: the proof here is against the list [Gprog_copy] of
    contracts, and nothing proves that [memcpy] meets the one given for
    it.  [Print Assumptions] does not show this.

    The proof goes round the loop of the function five times.

    - The first time is as in [StoredHeaders.v] of [spikes/headerbits]:
      the header is read.
    - The second time is as in [StoredLengths.v] of [spikes/lengths], up
      to the case of COPY.  There the input array is split after its
      five bytes and the output array after [n], [memcpy] is called, and
      the arrays are put together again.
    - The third time the mode is COPY and nothing is left: the mode is
      set to TYPE.
    - The fourth time the last block has been read: the mode is set to
      CHECK.
    - The fifth time the cases of CHECK, LENGTH and DONE run on into
      each other, and the copy of the code at [inf_leave] there returns.
      Output has been written, but the stream is finished and [flush] is
      [Z_FINISH], so [updatewindow] is not called.

    The contract is ours, and no one has read it.  That the two
    transformations keep the behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy.
Require Import inflate_clight.

(* A branch that the values rule out, by computing or by arithmetic. *)
Ltac ruled_out := first [ absurd | int_absurd ].

Definition inflate_stored_copy_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       inp : val, shi : share, data : list Z, n : Z,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z,
       b : Z, l0 : Z, l1 : Z, n0 : Z, n1 : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          0 <= b < 256; stored_header b; Z.land b 1 = 1;
          0 <= l0 < 256; 0 <= l1 < 256; 0 <= n0 < 256; 0 <= n1 < 256;
          (l0 + 256 * l1 + (n0 + 256 * n1) = 65535)%Z;
          (n = l0 + 256 * l1)%Z; 0 < n; Zlength data = n;
          n <= m <= Int.max_unsigned)
    PARAMS (strm; Vint (Int.repr 4))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr (5 + n))) strm;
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
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at_ shs tstate [StructField _length] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar (5 + n))
           (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
            :: Vint (Int.repr n0) :: Vint (Int.repr n1)
            :: map Vint (map Int.repr data)) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 1))
    SEP (field_at shs tstream [StructField _next_in] (offset_val (5 + n) inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + (5 + n)))) strm;
         field_at shs tstream [StructField _next_out] (offset_val n outp) strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr (m - n))) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr (tout + n))) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr 64)) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16208)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr 1)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr (total + n))) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _length] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar (5 + n))
           (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
            :: Vint (Int.repr n0) :: Vint (Int.repr n1)
            :: map Vint (map Int.repr data)) inp;
         data_at sho (tarray tuchar m)
           (map Vint (map Int.repr data) ++ Zrepeat Vundef (m - n)) outp).

Lemma body_inflate_stored_copy :
  semax_body Vprog Gprog_copy f_inflate_split inflate_stored_copy_spec.
Proof.
  start_function.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  assert_PROP (field_compatible (tarray tuchar (5 + n)) [] inp) as Fin by entailer!.
  assert_PROP (field_compatible (tarray tuchar m) [] outp) as Fout by entailer!.
  unfold stored_header in *.
  assert (0 <= Z.shiftr b 1 <= b) as B1 by (apply shiftr_bounds; lia).
  assert (0 <= Z.shiftr b 3 <= b) as B3 by (apply shiftr_bounds; lia).
  assert (n <= 65535) as N16 by lia.
  match goal with H : n = _ |- _ => rename H into N end.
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
    assert_PROP (inp = field_address (tarray tuchar (5 + n)) [ArraySubsc 0] inp) as A0.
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
        holds _have (Vint (Int.repr (4 + n)))
          ltac:(f_equal; rewrite sub_repr; f_equal; lia).
        apply ENTAIL_refl.
      - forward. apply ENTAIL_refl.
      - abbreviate_semax.
        apply semax_loop_unroll1 with (P' := FF) (Q := FF);
          [ | apply semax_ff | apply semax_ff ].
        abbreviate_semax.
        branch; [ absurd | ].
        forward.
        apply ENTAIL_refl. }
    abbreviate_semax.
    (* the last-block flag is bit 0, which is set *)
    step.
    match goal with
    | |- context [field_at shs tstate [StructField _last] ?v state] =>
        replace v with (Vint (Int.repr 1))
          by (f_equal; fold_unsigned; rewrite low_bits by rep_lia;
              f_equal; symmetry; assumption)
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
    { step. forward. apply ENTAIL_refl. }
    abbreviate_semax.
    loop_once (step; step).
    holds _hold (Vlong (Int64.repr (Z.shiftr b 3)))
      ltac:(f_equal; rewrite bits_shifted by rep_lia;
            rewrite Z.shiftr_shiftr by lia; reflexivity).
    holds _bits (Vint (Int.repr 5)) ltac:(closed).
    forward. apply ENTAIL_refl.
  - forward. apply ENTAIL_refl.
  - (* the second time round: the lengths are read, and the data is copied *)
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
      pose (k := 0).
      holds _have (Vint (Int.repr (4 + n - k)))
        ltac:(f_equal; f_equal; unfold k; lia).
      change (temp _next (offset_val 1 inp))
        with (temp _next (offset_val (1 + k) inp)).
      change (temp _hold (Vlong (Int64.repr 0)))
        with (temp _hold (Vlong (Int64.repr (pulled l0 l1 n0 n1 k)))).
      change (temp _bits (Vint (Int.repr 0)))
        with (temp _bits (Vint (Int.repr (8 * k)))).
      needbits_by k 4.
      { Exists k. entailer!. }
      { clear k. Intros j.
        branch.
        - assert (0 <= j < 4) as J by lia.
          pose proof (len_byte l0 l1 n0 n1 j ltac:(lia) ltac:(lia) ltac:(lia)
                        ltac:(lia) J) as Bj.
          pose proof (content_at b l0 l1 n0 n1 (map Vint (map Int.repr data)) j J)
            as Cj.
          repeat apply seq_assoc1. eapply semax_seq.
          { apply semax_once_any. abbreviate_semax.
            branch; [ ruled_out | ].
            assert (offset_val (1 + j) inp
                    = field_address (tarray tuchar (5 + n)) [ArraySubsc (1 + j)] inp)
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
            holds _have (Vint (Int.repr (4 + n - (j + 1))))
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
        - assert (j = 4) as J4 by lia.
          subst j.
          forward.
          entailer!. }
      abbreviate_semax. Intros.
      replace (4 + n - 4) with n by lia.
      change (1 + 4) with 5. change (8 * 4) with 32.
      change (pulled l0 l1 n0 n1 4)
        with (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1).
      branch;
        [ exfalso;
          match goal with
          | H : _ <> _ |- _ => apply H; apply lengths_agree; lia
          end
        | ].
      step.
      match goal with
      | |- context [field_at shs tstate [StructField _length] ?v state] =>
          replace v with (Vint (Int.repr n))
            by (f_equal; fold_unsigned; rewrite N; symmetry; apply length_low; lia)
      end.
      loop_once (step; step).
      step.
      branch; [ ruled_out | ].
      (* the case of COPY_ follows, and then the case of COPY *)
      step.
      step.
      branch; [ | ruled_out ].
      branch; [ ruled_out | ].
      branch; [ ruled_out | ].
      branch; [ ruled_out | ].
      (* the length is not 0, and no more than what is there and what there
         is room for.  The input is split after its five bytes, and the
         output after [n]: [memcpy] is given the two pieces of [n] bytes *)
      rewrite (input_split shi n)
        by (assumption || lia || (rewrite !Zlength_map; assumption)).
      rewrite (output_split sho m n outp) by (assumption || lia).
      Intros.
      forward_call (shi, sho, outp, offset_val 5 inp, n, map Int.repr data).
      (* what is left, and where the next bytes are *)
      step. step. step. step.
      step. step.
      holds _have (Vint (Int.repr 0))
        ltac:(f_equal; rewrite Int.sub_idem; reflexivity).
      rewrite (bytes_next (offset_val 5 inp) n)
        by (first [ apply isptr_offset_val'; assumption | rep_lia ]).
      rewrite offset_offset_val.
      holds _left (Vint (Int.repr (m - n)))
        ltac:(f_equal; rewrite sub_repr; reflexivity).
      rewrite (bytes_next outp n) by (assumption || rep_lia).
      match goal with
      | |- context [field_at shs tstate [StructField _length] ?v state] =>
          replace v with (Vint (Int.repr 0))
            by (f_equal; rewrite Int.sub_idem; reflexivity)
      end.
      (* the two arrays are put together again *)
      gather_SEP (data_at shi (tarray tuchar 5) _ inp)
                 (data_at shi (tarray tuchar n) _ (offset_val 5 inp)).
      rewrite <- (input_split shi n)
        by (assumption || lia || (rewrite !Zlength_map; assumption)).
      gather_SEP (data_at sho (tarray tuchar n) _ outp)
                 (data_at_ sho (tarray tuchar (m - n)) (offset_val n outp)).
      rewrite (output_joined sho m n)
        by (assumption || lia || (rewrite !Zlength_map; assumption)).
      forward. apply ENTAIL_refl.
    + forward. apply ENTAIL_refl.
    + abbreviate_semax.
      eapply semax_loop_unroll1.
      { (* the third time round: nothing is left to copy *)
        abbreviate_semax.
        forward. step.
        forward_if.
        all: try other_case.
        forget_other_cases.
        step.
        branch; [ ruled_out | ].
        step.
        forward. apply ENTAIL_refl. }
      { forward. apply ENTAIL_refl. }
      abbreviate_semax.
      eapply semax_loop_unroll1.
      { (* the fourth time round: the last block has been read *)
        abbreviate_semax.
        forward. step.
        forward_if.
        all: try other_case.
        forget_other_cases.
        (* [flush] is not [Z_BLOCK] and not [Z_TREES] *)
        join; [ absurd
              | forward; holds _t'53 (Vint (Int.repr 0)) ltac:(reflexivity);
                apply ENTAIL_refl
              | ].
        branch; [ ruled_out | ].
        step.
        (* the case of TYPEDO follows: the last block has been seen *)
        branch; [ | ruled_out ].
        loop_once (step; step).
        holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
        holds _bits (Vint (Int.repr 0)) ltac:(closed).
        step.
        forward. apply ENTAIL_refl. }
      { forward. apply ENTAIL_refl. }
      abbreviate_semax.
      match goal with
      | |- semax _ ?P (Sloop _ _) _ =>
          forward_loop P continue: (PROP (False) LOCAL () SEP ())
            break: (PROP (False) LOCAL () SEP ())
      end.
      { entailer!. }
      { (* the fifth time round: no check, no length, the end state *)
        step.
        forward_if.
        all: try other_case.
        forget_other_cases.
        step.
        branch; [ absurd | ].
        step.
        step.
        join; [ absurd | forward; apply ENTAIL_refl | ].
        branch; [ absurd | ].
        step.
        step.
        loop_once (do 6 forward).
        (* there is no window; output has been written; the mode is before
           BAD, but not before CHECK, and [flush] is [Z_FINISH]:
           [updatewindow] is not called *)
        step.
        branch; [ ruled_out | ].
        step.
        branch; [ | ruled_out ].
        step. step.
        branch; [ | ruled_out ].
        step.
        branch; [ ruled_out | ].
        step. step. step.
        branch; [ ruled_out | ].
        (* the totals *)
        step. step. step. step.
        holds _in (Vint (Int.repr (5 + n)))
          ltac:(f_equal; rewrite sub_repr; f_equal; lia).
        holds _out (Vint (Int.repr n))
          ltac:(f_equal; rewrite sub_repr; f_equal; lia).
        step. step. step. step. step. step.
        step.
        rewrite (Int.unsigned_repr (5 + n)) by rep_lia.
        rewrite (Int.unsigned_repr n) by rep_lia.
        rewrite !add64_repr.
        (* a raw stream has no check to update *)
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
        (* input was used, [flush] is [Z_FINISH], and the answer is not
           [Z_OK]: it is not made a buffer error *)
        join; [ ruled_out | forward; apply ENTAIL_refl | ].
        join; [ absurd | | ].
        { forward. holds _t'109 (Vint (Int.repr 1)) ltac:(reflexivity).
          apply ENTAIL_refl. }
        join; [ | absurd | ].
        { forward. holds _t'110 (Vint (Int.repr 0)) ltac:(reflexivity).
          apply ENTAIL_refl. }
        branch; [ absurd | ].
        forward.
        cancel. }
      { (* the loop is never left by its end *)
        Intros. contradiction. }
Qed.
