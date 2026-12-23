(** Copied on 2026-12-22 from [spikes/pieces/CaseTypedo.v], with one change:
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

(** * The case TYPEDO *)

(** The case is reached with the mode TYPEDO, or from the case TYPE
    with the mode still TYPE: [mode] is either.

    The last block has not been seen, no bits are held, and the next
    byte of input, [b], is the header of a stored block.  The case reads
    it, sets the last-block flag from it and the mode to STORED, keeps
    its five bits that are left, and ends by a [break]. *)
Lemma typedo_header {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         shi stream pos b mode have left put lenv OUT MORE R,
  writable_share shs -> writable_share sht -> readable_share shi ->
  isptr inp -> field_compatible (tarray tuchar nin) [] inp ->
  Zlength stream = nin -> 0 <= pos < nin -> nin <= Int.max_unsigned ->
  have = nin - pos ->
  0 <= b < 256 -> stored_header b ->
  Znth pos stream = b ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 mode 0 0 0 have (offset_val pos inp) left put lenv
       (data_at shi (tarray tuchar nin) (vals stream) inp) OUT MORE)
    case_typedo
    {| RA_normal := FF;
       RA_break :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16193 (Z.land b 1) (Z.shiftr b 3) 5 (have - 1)
           (offset_val (pos + 1) inp) left put lenv
           (data_at shi (tarray tuchar nin) (vals stream) inp) OUT MORE;
       RA_continue := FF;
       RA_return := R |}.
Proof.
  intros until R.
  intros Wshs Wsht Rshi Pin Fin LEN POS NIN HAVE Bb SHb Hb.
  unfold stored_header in SHb.
  assert (0 <= Z.shiftr b 1 <= b) as B1 by (apply shiftr_bounds; lia).
  assert (0 <= Z.shiftr b 3 <= b) as B3 by (apply shiftr_bounds; lia).
  assert (0 <= Z.land b 1 <= 1) as LB by (apply land_1_bounds; lia).
  unfold loop_at, case_typedo.
  abbreviate_semax.
  step.
  branch; [ absurd | ].
  assert (offset_val pos inp
          = field_address (tarray tuchar nin) [ArraySubsc pos] inp) as A0.
  { rewrite field_address_offset by auto with field_compatible.
    simpl. f_equal. lia. }
  repeat apply seq_assoc1. eapply semax_seq.
  { apply semax_once_any. abbreviate_semax.
    eapply semax_loop_unroll1.
    - abbreviate_semax.
      branch; [ | absurd ].
      apply semax_once_any. abbreviate_semax.
      branch; [ dead | ].
      step. step. step.
      forward;
        [ entailer!; try rewrite Hb;
          try (rewrite Int.unsigned_repr by rep_lia); rep_lia
        | ].
      rewrite Hb.
      step. step.
      rewrite (byte_next (offset_val pos inp))
        by (apply isptr_offset_val'; assumption).
      rewrite offset_offset_val.
      holds _bits (Vint (Int.repr 8)) ltac:(closed).
      holds _hold (Vlong (Int64.repr b))
        ltac:(f_equal; rewrite byte_pulled, Z.shiftl_0_r by lia; reflexivity).
      holds _have (Vint (Int.repr (have - 1)))
        ltac:(f_equal; rewrite sub_repr; reflexivity).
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
  step.
  match goal with
  | |- context [field_at sht tstate [StructField _last] ?v state] =>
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
  { step. forward. apply ENTAIL_refl. }
  abbreviate_semax.
  loop_once (step; step).
  holds _hold (Vlong (Int64.repr (Z.shiftr b 3)))
    ltac:(f_equal; rewrite bits_shifted by rep_lia;
          rewrite Z.shiftr_shiftr by lia; reflexivity).
  holds _bits (Vint (Int.repr 5)) ltac:(closed).
  forward.
  entailer!.
Qed.

(** The last block has been seen, and no bits are held.  The case sets
    the mode to CHECK and ends by a [break]. *)
Lemma typedo_last {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         mode have next left put lenv IN OUT MORE R,
  writable_share shs -> writable_share sht ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 mode 1 0 0 have next left put lenv IN OUT MORE)
    case_typedo
    {| RA_normal := FF;
       RA_break :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16206 1 0 0 have next left put lenv IN OUT MORE;
       RA_continue := FF;
       RA_return := R |}.
Proof.
  intros.
  unfold loop_at, case_typedo.
  abbreviate_semax.
  step.
  branch; [ | absurd ].
  loop_once (step; step).
  holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
  holds _bits (Vint (Int.repr 0)) ltac:(closed).
  step.
  forward.
  entailer!.
Qed.
