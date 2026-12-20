(** * The second contract: once round the loop from place 1

    The case STORED reads the lengths, which do not agree, and sets the
    mode to BAD: the loop is at place 2. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State.
Require Import CaseStoredBad.
Require Import WrongSpec.

Lemma wrong_place_1 {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho rest b l0 l1 n0 n1 R,
  writable_share shs -> readable_share shi ->
  nin = 5 + Zlength rest -> nin <= Int.max_unsigned ->
  0 < m <= Int.max_unsigned ->
  0 <= b < 256 -> stored_header b ->
  0 <= l0 < 256 -> 0 <= l1 < 256 -> 0 <= n0 < 256 -> 0 <= n1 < 256 ->
  l0 + 256 * l1 + (n0 + 256 * n1) <> 65535 ->
  isptr inp -> isptr outp ->
  field_compatible (tarray tuchar nin) [] inp ->
  semax Delta_inflate
    (w_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho rest b l0 l1 n0 n1 1)
    loop_body
    {| RA_normal := w_inv strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho rest b l0 l1 n0 n1;
       RA_break := FF;
       RA_continue := FF;
       RA_return := R |}.
Proof.
  intros *.
  intros Wshs Rshi NIN NMAX MB Bb SHb L0b L1b N0b N1b SUM Pin Pout Fin.
  assert (0 <= Z.land b 1 <= 1) as LB by (apply land_1_bounds; lia).
  assert (5 <= nin) as N5 by (pose proof (Zlength_nonneg rest); lia).
  assert (Zlength (b :: l0 :: l1 :: n0 :: n1 :: rest) = nin) as LENS
    by (do 5 rewrite Zlength_cons; lia).
  assert (forall j, 0 <= j < 4 ->
            Znth (1 + j) (b :: l0 :: l1 :: n0 :: n1 :: rest) = Znth j [l0; l1; n0; n1]) as Hlen1.
  { intros j J.
    assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [-> | [-> | [-> | ->]]]
      by lia; reflexivity. }
  unfold w_at. at_w. unfold w_inv, w_post, loop_body.
  abbreviate_semax.
  enter 16193.
  rewrite run_stored.
  eapply (use_piece _ _ _ _ _ _ _ _ _ _
            (stored_disagree strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
               shi (b :: l0 :: l1 :: n0 :: n1 :: rest) 1 b l0 l1 n0 n1 (Z.land b 1) (nin - 1) m outp
               Vundef Vundef (data_at_ sho (tarray tuchar m) outp) (RA_return (switch_ret_assert POSTCONDITION))
               Wshs Rshi Pin Fin LENS ltac:(lia) ltac:(lia) ltac:(lia)
               ltac:(lia) ltac:(lia) L0b L1b N0b N1b Hlen1 SUM)).
  - unfold loop_at. entailer!.
  - unfold loop_at.
    Exists 2. at_w.
    replace (nin - 1 - 4) with (nin - 5) by lia. change (1 + 4) with 5.
    entailer!.
  - no_way.
  - same_return.
  - apply semax_ff.
Qed.
