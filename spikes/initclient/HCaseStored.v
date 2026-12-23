(** Copied on 2026-12-22 from [spikes/pieces/CaseStored.v], with one change:
    the state is held with a share of its own, [sht], beside the
    stream's, [shs].  The contract proven from these pieces is
    [inflate_raw_stored_spec] of [InitContracts.v].  The comment that
    follows is the original's. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces HState.

(** * The case STORED, where the two lengths agree

    Five bits of the header byte [b] are held.  The next four bytes of
    input are the two lengths, and the second is the complement of the
    first.  The case drops the five bits, reads the four bytes, stores
    the length, empties the bit buffer, sets the mode to COPY_, and runs
    on into that case. *)
Lemma stored_agree {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         shi stream pos b l0 l1 n0 n1 last have left put lenv OUT MORE R,
  writable_share shs -> writable_share sht -> readable_share shi ->
  isptr inp -> field_compatible (tarray tuchar nin) [] inp ->
  Zlength stream = nin -> 0 <= pos -> pos + 4 <= nin ->
  nin <= Int.max_unsigned -> have = nin - pos ->
  0 <= b < 256 ->
  0 <= l0 < 256 -> 0 <= l1 < 256 -> 0 <= n0 < 256 -> 0 <= n1 < 256 ->
  (forall j, 0 <= j < 4 -> Znth (pos + j) stream = Znth j [l0; l1; n0; n1]) ->
  l0 + 256 * l1 + (n0 + 256 * n1) = 65535 ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16193 last (Z.shiftr b 3) 5 have (offset_val pos inp) left put lenv
       (data_at shi (tarray tuchar nin) (vals stream) inp) OUT MORE)
    case_stored
    {| RA_normal :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16194 last 0 0 (have - 4) (offset_val (pos + 4) inp) left put
           (Vint (Int.repr (l0 + 256 * l1)))
           (data_at shi (tarray tuchar nin) (vals stream) inp) OUT MORE;
       RA_break := FF;
       RA_continue := FF;
       RA_return := R |}.
Proof.
  intros until R.
  intros Wshs Wsht Rshi Pin Fin LEN POS0 POS4 NIN HAVE Bb L0b L1b N0b N1b Hlen SUM.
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
    [ exfalso;
      match goal with
      | H : _ <> _ |- _ => apply H; apply lengths_agree; lia
      end
    | ].
  step.
  match goal with
  | |- context [field_at sht tstate [StructField _length] ?v state] =>
      replace v with (Vint (Int.repr (l0 + 256 * l1)))
        by (f_equal; fold_unsigned; symmetry; apply length_low; lia)
  end.
  loop_once (step; step).
  step.
  try (holds _hold (Vlong (Int64.repr 0)) ltac:(closed)).
  try (holds _bits (Vint (Int.repr 0)) ltac:(closed)).
  forward_if; [ dead | ].
  forward. entailer!.
Qed.
