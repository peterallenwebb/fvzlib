Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import WrongLengths.
Require Import Pieces State.

(** * The case STORED, where the two lengths do not agree

    As in the other lemma for this case, up to the test.  Here the
    second length is not the complement of the first: the case stores
    the message, sets the mode to BAD, and leaves the [switch].  The 32
    bits stay in the bit buffer.  The lemma owns the field [msg] of the
    stream, which the other does not need. *)
Lemma stored_disagree {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         shi stream pos b l0 l1 n0 n1 last have left put lenv msgv OUT R,
  writable_share shs -> readable_share shi ->
  isptr inp -> field_compatible (tarray tuchar nin) [] inp ->
  Zlength stream = nin -> 0 <= pos -> pos + 4 <= nin ->
  nin <= Int.max_unsigned -> have = nin - pos ->
  0 <= b < 256 ->
  0 <= l0 < 256 -> 0 <= l1 < 256 -> 0 <= n0 < 256 -> 0 <= n1 < 256 ->
  (forall j, 0 <= j < 4 -> Znth (pos + j) stream = Znth j [l0; l1; n0; n1]) ->
  l0 + 256 * l1 + (n0 + 256 * n1) <> 65535 ->
  semax Delta_inflate
    (loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16193 last (Z.shiftr b 3) 5 have (offset_val pos inp) left put lenv
       (data_at shi (tarray tuchar nin) (vals stream) inp) OUT
       (field_at shs tstream [StructField _msg] msgv strm))
    case_stored
    {| RA_normal := FF;
       RA_break :=
         loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16209 last (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1) 32
           (have - 4) (offset_val (pos + 4) inp) left put lenv
           (data_at shi (tarray tuchar nin) (vals stream) inp) OUT
           (field_at shs tstream [StructField _msg] (gv ___stringlit_13) strm);
       RA_continue := FF;
       RA_return := R |}.
Proof.
  intros until R.
  intros Wshs Rshi Pin Fin LEN POS0 POS4 NIN HAVE Bb L0b L1b N0b N1b Hlen SUM.
  assert (0 <= Z.shiftr b 3 <= b) as B3 by (apply shiftr_bounds; lia).
  unfold loop_at, case_stored.
  abbreviate_semax.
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
  holds _have (Vint (Int.repr (have - k)))
    ltac:(f_equal; f_equal; unfold k; lia).
  replace (offset_val pos inp) with (offset_val (pos + k) inp)
    by (f_equal; unfold k; lia).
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
      unfold lens in Bj.
      pose proof (Hlen j J) as Cj.
      repeat apply seq_assoc1. eapply semax_seq.
      { apply semax_once_any. abbreviate_semax.
        branch; [ dead | ].
        assert (offset_val (pos + j) inp
                = field_address (tarray tuchar nin)
                    [ArraySubsc (pos + j)] inp) as Aj.
        { rewrite field_address_offset by auto with field_compatible.
          simpl. f_equal. lia. }
        step. step. step.
        forward; [ entailer!; try rewrite Cj; rep_lia | ].
        rewrite Cj.
        step.
        step.
        holds _have (Vint (Int.repr (have - (j + 1))))
          ltac:(f_equal; rewrite sub_repr; f_equal; lia).
        rewrite (byte_next (offset_val (pos + j) inp))
          by (apply isptr_offset_val'; assumption).
        rewrite offset_offset_val.
        replace (pos + j + 1) with (pos + (j + 1)) by lia.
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
  change (8 * 4) with 32.
  change (pulled l0 l1 n0 n1 4)
    with (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1).
  branch;
    [ | exfalso;
        match goal with
        | H : Int64.eq _ _ = true |- _ =>
            apply Int64.same_if_eq in H;
            apply lengths_equal in H; [ contradiction | lia | lia | lia | lia ]
        end ].
  step.
  step.
  forward. entailer!.
Qed.
