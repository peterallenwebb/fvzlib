(** * The second contract: once round the loop from place 2

    The case BAD sets the answer, and the cleanup code returns what the
    contract says. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State.
Require Import Cleanup.
Require Import WrongSpec.

Lemma wrong_place_2 {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho rest b l0 l1 n0 n1,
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
         v_hbuf v_last v_here gv shi sho rest b l0 l1 n0 n1 2)
    loop_body
    (frame_ret_assert
       (function_body_ret_assert tint (w_post strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho rest b l0 l1 n0 n1))
       (stackframe_of f_inflate_split)).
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
  enter 16209.
  rewrite run_bad, bad_is.
  apply seq_assoc1.
  unfold set_bad.
  forward.
  eapply (use_returning_piece _ _ _ _ _ _ _ _ _
            (cleanup_returns strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
               (-3) 16209 (Z.land b 1) (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1) 32 (nin - 5)
               (offset_val 5 inp) m outp Vundef
               (data_at shi (tarray tuchar nin) (vals (b :: l0 :: l1 :: n0 :: n1 :: rest)) inp) (data_at_ sho (tarray tuchar m) outp)
               (w_msg shs strm gv 2)
               Wshs ltac:(right; split; reflexivity) ltac:(lia)
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
               ltac:(apply isptr_offset_val'; assumption)
               ltac:(assumption))).
  - unfold loop_at. at_w. entailer!.
  - reflexivity.
  - unfold returned. at_w.
    replace (nin - (nin - 5)) with 5 by lia.
    rewrite Z.sub_diag, !Z.add_0_r.
    (* the same PROP and RETURN on both sides: compare the SEPs *)
    apply andp_derives; [ apply derives_refl | ].
    apply andp_derives; [ apply derives_refl | ].
    unfold SEPx; intros rho.
    cbn [fold_right_sepcon].
    cancel.
Qed.
