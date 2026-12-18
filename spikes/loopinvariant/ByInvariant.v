(** * The loop of [inflate], given an invariant

    The function is [inflate] with its jumps removed and its structure
    copies split.  The contract is [inflate_stored_copy_spec] of
    [spikes/storedcopy], unchanged: one call decodes a raw stream that
    is one stored block, the last, and writes its data.

    The proof there goes round the loop of the function five times, by
    unrolling it.  Here the loop is given an invariant, and its body is
    proven once.

    On this path the loop comes back to its head at five places, which
    are numbered:

    - 0: a header is to be read.  The mode is TYPEDO.
    - 1: the header has been read, and the lengths are to be.  The mode
      is STORED.
    - 2: the data has been copied.  The mode is COPY, and the stored
      length is 0.
    - 3: the block is done.  The mode is TYPE.
    - 4: the last block is done.  The mode is CHECK.

    The invariant says: for some place from 0 to 4, the mode, the
    last-block flag, the bit buffer, the counts, the pointers, the
    stored length and the output are what they are at that place.
    What differs from place to place is given by the definitions below,
    each by cases on the place.  The rest of the state is the same at
    every place.  The temporaries that the function uses within one
    case are left out: at the head of the loop they hold leftovers.

    The body is proven by cases on the place.  In each case the steps
    are those of [StoredCopy.v] for that time round.  At its end the
    state is shown to be the invariant at the next place.  At place 4
    the function returns.

    The invariant is for this path.  It is not an invariant for every
    call of [inflate].  The contract for [memcpy] is assumed, as in
    [spikes/storedcopy].  That the two transformations keep the
    behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy.
Require Import inflate_clight.

(** ** What differs from place to place *)

(* The mode: TYPEDO, STORED, COPY, TYPE, CHECK. *)
Definition mode_at (ph : Z) : Z :=
  match ph with 0 => 16192 | 1 => 16193 | 2 => 16195 | 3 => 16191 | _ => 16206 end.
(* The last-block flag: set once the header is read. *)
Definition last_at (ph : Z) : Z := match ph with 0 => 0 | _ => 1 end.
(* The bit buffer: after the header, the five bits of the byte that
   are left. *)
Definition hold_at (b ph : Z) : Z := match ph with 1 => Z.shiftr b 3 | _ => 0 end.
Definition bits_at (ph : Z) : Z := match ph with 1 => 5 | _ => 0 end.
(* The bytes of input left, and where the next one is. *)
Definition have_at (n ph : Z) : Z :=
  match ph with 0 => 5 + n | 1 => 4 + n | _ => 0 end.
Definition next_at (n : Z) (inp : val) (ph : Z) : val :=
  match ph with 0 => inp | 1 => offset_val 1 inp | _ => offset_val (5 + n) inp end.
(* The room for output left, and where the next byte goes. *)
Definition left_at (n m ph : Z) : Z := match ph with 0 | 1 => m | _ => m - n end.
Definition put_at (n : Z) (outp : val) (ph : Z) : val :=
  match ph with 0 | 1 => outp | _ => offset_val n outp end.
(* The stored length: not yet written at places 0 and 1, and 0 once the
   data is copied. *)
Definition length_at (shs : share) (state : val) (ph : Z) : mpred :=
  match ph with
  | 0 | 1 => field_at_ shs tstate [StructField _length] state
  | _ => field_at shs tstate [StructField _length] (Vint (Int.repr 0)) state
  end.
(* The output: nothing known of it at places 0 and 1, and the data once
   it is copied. *)
Definition output_at (sho : share) (n m : Z) (data : list Z) (outp : val)
    (ph : Z) : mpred :=
  match ph with
  | 0 | 1 => data_at_ sho (tarray tuchar m) outp
  | _ => data_at sho (tarray tuchar m)
           (map Vint (map Int.repr data) ++ Zrepeat Vundef (m - n)) outp
  end.

(** ** Tactics *)

(* Put the values of a place that is a number in the place of the
   definitions. *)
Ltac at_place :=
  cbv beta iota delta [mode_at last_at hold_at bits_at have_at next_at left_at
                       put_at length_at output_at].
(* The start of the body: the mode is read, and the switch leaves one
   case. *)
Ltac round_start :=
  first [ step; forward_if | forward; step; forward_if ];
  try other_case.
(* The end of a case: the state is the invariant at place [k]. *)
Ltac next_place k := Exists k; at_place; entailer!.

(** ** The contract of [spikes/storedcopy], proven again *)
Lemma body_inflate_stored_copy_by_invariant :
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
  (* the invariant: the state at the head of the loop, at some place *)
  forward_loop
    (EX ph : Z,
     PROP (0 <= ph <= 4)
     LOCAL (temp _hold (Vlong (Int64.repr (hold_at b ph)));
            temp _bits (Vint (Int.repr (bits_at ph)));
            temp _have (Vint (Int.repr (have_at n ph)));
            temp _next (next_at n inp ph);
            temp _left (Vint (Int.repr (left_at n m ph)));
            temp _put (put_at n outp ph);
            temp _in (Vint (Int.repr (5 + n))); temp _out (Vint (Int.repr m));
            temp _ret (Vint (Int.repr 0)); temp _state state;
            temp _strm strm; temp _flush (Vint (Int.repr 4));
            lvar _hbuf (tarray tuchar 4) v_hbuf;
            lvar _last (Tstruct __1195 noattr) v_last;
            lvar _here (Tstruct __1195 noattr) v_here)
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
          field_at shs tstate [StructField _mode] (Vint (Int.repr (mode_at ph))) state;
          field_at shs tstate [StructField _last] (Vint (Int.repr (last_at ph))) state;
          field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
          field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
          field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
          field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
          field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
          length_at shs state ph;
          func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
          data_at_ Tsh (tarray tuchar 4) v_hbuf;
          data_at_ Tsh (Tstruct __1195 noattr) v_last;
          data_at_ Tsh (Tstruct __1195 noattr) v_here;
          data_at shi (tarray tuchar (5 + n))
            (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
             :: Vint (Int.repr n0) :: Vint (Int.repr n1)
             :: map Vint (map Int.repr data)) inp;
          output_at sho n m data outp ph))%assert
    break: (PROP (False) LOCAL () SEP ()).
  - (* before the loop the state is the invariant at place 0 *)
    Exists 0. at_place. entailer!.
  - (* the body keeps the invariant, or returns *)
    Intros ph.
    assert (ph = 0 \/ ph = 1 \/ ph = 2 \/ ph = 3 \/ ph = 4) as PH by lia.
    destruct PH as [-> | [-> | [-> | [-> | ->]]]]; at_place.
    { (* place 0: the header is read *)
      round_start.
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
      forward. next_place 1. }
    { (* place 1: the lengths are read, and the data is copied *)
      round_start.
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
      holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
      forward. next_place 2. }
    { (* place 2: nothing is left to copy *)
      round_start.
      forget_other_cases.
      step.
      branch; [ ruled_out | ].
      step.
      forward. next_place 3. }
    { (* place 3: the last block has been read *)
      round_start.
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
      forward. next_place 4. }
    { (* place 4: no check, no length, the end state: the function
         returns *)
      round_start.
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
  - (* the loop is never left by its end *)
    Intros. contradiction.
Qed.
