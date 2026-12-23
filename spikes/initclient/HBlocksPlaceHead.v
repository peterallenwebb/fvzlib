(** * Once round the loop from the mode that init leaves

    The state is as at the first place of the invariant, but for the
    mode, which is HEAD.  The case HEAD sets it to TYPEDO and ends by a
    [break], and the round ends at the first place. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks StoredBlocks.
Require Import inflate_clight.
Require Import Pieces HState.
Require Import HCaseHead.
Require Import HBlocksInv.

(** The state when the loop is first entered with the mode HEAD. *)
Definition b_head (strm : val) (shs sht : share) (state zalloc zfree inp : val)
    (nin : Z) (outp : val) (m tin tout total : Z)
    (v_hbuf v_last v_here : val) (gv : globals) (shi sho : share)
    (bs : list block) : environ -> mpred :=
  loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
    v_hbuf v_last v_here gv
    0 16180 0 0 0 nin inp m outp Vundef
    (data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp)
    (data_at_ sho (tarray tuchar m) outp) emp.

Lemma blocks_place_head {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout Ret,
  writable_share shs -> writable_share sht -> readable_share shi -> writable_share sho ->
  stored_blocks bs ->
  nin = Zlength (stream_of bs) -> nout = Zlength (data_of bs) ->
  nin <= Int.max_unsigned -> nout <= m <= Int.max_unsigned ->
  isptr inp -> isptr outp ->
  semax Delta_inflate
    (b_head strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs)
    loop_body
    {| RA_normal := b_inv strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout;
       RA_break := FF;
       RA_continue := FF;
       RA_return := Ret |}.
Proof.
  intros *.
  intros Wshs Wsht Rshi Wsho SB NIN NOUT NMAX MB Pin Pout.
  destruct (stored_blocks_first bs SB) as (b0 & d0 & post0 & BS0).
  unfold b_head, loop_at, b_inv, loop_body.
  abbreviate_semax.
  enter 16180.
  rewrite run_head.
  eapply (use_piece _ _ _ _ _ _ _ _ _ _
            (head_raw strm shs sht state zalloc zfree inp nin outp m tin tout total
               v_hbuf v_last v_here gv
               0 0 0 0 nin inp m outp Vundef
               (data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp)
               (data_at_ sho (tarray tuchar m) outp) emp
               (RA_return (switch_ret_assert POSTCONDITION))
               Wshs Wsht)).
  - unfold loop_at. entailer!.
  - unfold loop_at.
    Exists (@nil block) b0 d0 post0 0. at_place.
    change (Zlength (stream_of [])) with 0.
    change (Zlength (data_of [])) with 0.
    change (data_of []) with (@nil Z). cbn [map app].
    rewrite ?Z.sub_0_r.
    try rewrite (data_at__tarray sho tuchar m).
    change (default_val tuchar) with Vundef.
    rewrite ?isptr_offset_val_zero by assumption.
    entailer!.
  - no_way.
  - same_return.
  - apply semax_ff.
Qed.
