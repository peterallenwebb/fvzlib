(** Copied on 2026-12-22 from [spikes/pieces/BlocksPlace3.v], with one change:
    the state is held with a share of its own, [sht], beside the
    stream's, [shs].  The contract proven from these pieces is
    [inflate_raw_stored_spec] of [InitContracts.v].  The comment that
    follows is the original's. *)

(** * The stored-blocks contract: once round the loop from place 3 *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks StoredBlocks.
Require Import inflate_clight.
Require Import Pieces HState.
Require Import HCaseType HCaseTypedo HCaseStored HCaseCopy HCaseCheck HCleanup.
Require Import HBlocksInv.

Lemma blocks_place_3 {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout pre b d post Ret,
  writable_share shs -> writable_share sht -> readable_share shi -> writable_share sho ->
  stored_blocks bs ->
  nin = Zlength (stream_of bs) -> nout = Zlength (data_of bs) ->
  nin <= Int.max_unsigned -> nout <= m <= Int.max_unsigned ->
  isptr inp -> isptr outp ->
  field_compatible (tarray tuchar nin) [] inp ->
  field_compatible (tarray tuchar m) [] outp ->
  bs = pre ++ (b, d) :: post ->
  (3 = 0 -> pre = []) -> (3 = 4 -> post = []) ->
  semax Delta_inflate
    (b_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout pre b d post 3)
    loop_body
    {| RA_normal := b_inv strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout;
       RA_break := FF;
       RA_continue := FF;
       RA_return := Ret |}.
Proof.
  intros *.
  intros Wshs Wsht Rshi Wsho SB NIN NOUT NMAX MB Pin Pout Fin Fout BS P0 P4.
  destruct (stored_blocks_first bs SB) as (b0 & d0 & post0 & BS0).
  assert (0 < nin /\ 0 < nout) as (Npos & Mpos).
  { destruct (at_block bs [] b0 d0 post0 nin nout SB BS0 NIN NOUT)
      as ((_ & _ & D0) & _ & _ & _ & _ & R00 & RD00 & E1 & E2).
    change (Zlength (stream_of [])) with 0 in E1.
    change (Zlength (data_of [])) with 0 in E2. lia. }
  unfold b_at. at_place.
  (* what is known of this block, and names for the lengths *)
  destruct (at_block bs pre b d post nin nout SB BS NIN NOUT)
    as ((Bb & SHb & Dn) & LAST1 & LAST0 & I0 & O0 & R0 & RD0 & ENIN & ENOUT).
  unfold stored_header in SHb.
  assert (0 <= Z.shiftr b 1 <= b) as B1 by (apply shiftr_bounds; lia).
  assert (0 <= Z.shiftr b 3 <= b) as B3 by (apply shiftr_bounds; lia).
  assert (0 <= Z.land b 1 <= 1) as LB by (apply land_1_bounds; lia).
  pose proof (header_byte_at bs pre b d post BS) as Hb.
  pose proof (length_byte_at bs pre b d post) as Hlen.
  specialize (fun j => Hlen j BS).
  destruct (lens_of_facts (Zlength d) Dn) as (L0b & L1b & N0b & N1b & SUM & N).
  unfold lens_of in Hlen.
  remember (Zlength (stream_of pre)) as I eqn:EI in *.
  remember (Zlength (data_of pre)) as O eqn:EO in *.
  remember (Zlength d) as n eqn:EN in *.
  remember (Zlength (stream_of post)) as R eqn:ER in *.
  remember (Zlength (data_of post)) as RD eqn:ERD in *.
  remember (n mod 256) as l0 eqn:El0 in *.
  remember (n / 256) as l1 eqn:El1 in *.
  remember (255 - l0) as n0 eqn:En0 in *.
  remember (255 - l1) as n1 eqn:En1 in *.
  unfold b_inv, b_post, loop_body.
  abbreviate_semax.
  (* place 3: the case TYPE runs on into TYPEDO.  Was the block the
     last? *)
  enter 16191.
  rewrite run_type.
  eapply (use_piece _ _ _ _ _ _ _ _ _ _
            (type_runs_on strm shs sht state zalloc zfree inp nin outp m tin tout total
     v_hbuf v_last v_here gv
               (Z.land b 1) 0 0 (nin - I - 5 - n)
               (offset_val (I + 5 + n) inp) (m - O - n)
               (offset_val (O + n) outp) (Vint (Int.repr 0))
               (data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp) (data_at sho (tarray tuchar m)
         ((vals (data_of pre) ++ vals d)
          ++ Zrepeat Vundef (m - O - n)) outp) emp (RA_return (switch_ret_assert POSTCONDITION)))).
  - unfold loop_at. entailer!.
  - no_way.
  - no_way.
  - same_return.
  - rewrite run_typedo.
    destruct (Z.eq_dec (Z.land b 1) 0) as [Z0 | NZ].
    + (* another block follows: its header is read, and the loop is
         at place 1 with it *)
      destruct post as [| [b' d'] post'];
        [ exfalso; assert (Z.land b 1 = 1) by (apply LAST1; reflexivity);
          lia | ].
      assert (bs = (pre ++ [(b, d)]) ++ (b', d') :: post') as BS'
        by (rewrite <- app_assoc; exact BS).
      destruct (at_block bs (pre ++ [(b, d)]) b' d' post' nin nout
                  SB BS' NIN NOUT)
        as ((Bb' & SHb' & Dn') & _ & _ & _ & _ & R0' & RD0' & ENIN'
            & ENOUT').
      pose proof (header_byte_at bs (pre ++ [(b, d)]) b' d' post' BS')
        as Hb'.
      rewrite (stream_snoc pre b d) in Hb', ENIN'.
      rewrite <- EI, <- EN in Hb', ENIN'.
      rewrite Z0.
      eapply (use_piece _ _ _ _ _ _ _ _ _ _
                (typedo_header strm shs sht state zalloc zfree inp nin outp m tin tout total
     v_hbuf v_last v_here gv
                   shi (stream_of bs) (I + 5 + n) b' 16191
                   (nin - I - 5 - n) (m - O - n)
                   (offset_val (O + n) outp) (Vint (Int.repr 0))
                   (data_at sho (tarray tuchar m)
         ((vals (data_of pre) ++ vals d)
          ++ Zrepeat Vundef (m - O - n)) outp) emp (RA_return (switch_ret_assert POSTCONDITION))
                   Wshs Wsht Rshi Pin Fin ltac:(symmetry; exact NIN)
                   ltac:(lia) ltac:(lia) ltac:(lia) Bb' SHb'
                   ltac:(exact Hb'))).
      * apply ENTAIL_refl.
      * unfold loop_at.
        replace (nin - I - 5 - n - 1) with (nin - (I + 5 + n) - 1) by lia.
        replace (m - O - n) with (m - (O + n)) by lia.
        Exists (pre ++ [(b, d)]) b' d' post' 1. at_place.
        rewrite !data_snoc, !Zlength_app, !map_app, stream_snoc.
        rewrite <- ?EI, <- ?EO, <- ?EN.
        entailer!.
      * no_way.
      * same_return.
      * apply semax_ff.
    + (* the block was the last *)
      assert (Z.land b 1 = 1) as LB1 by lia.
      rewrite LB1.
      eapply (use_piece _ _ _ _ _ _ _ _ _ _
                (typedo_last strm shs sht state zalloc zfree inp nin outp m tin tout total
     v_hbuf v_last v_here gv
                   16191 (nin - I - 5 - n) (offset_val (I + 5 + n) inp)
                   (m - O - n) (offset_val (O + n) outp)
                   (Vint (Int.repr 0)) (data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp) (data_at sho (tarray tuchar m)
         ((vals (data_of pre) ++ vals d)
          ++ Zrepeat Vundef (m - O - n)) outp) emp (RA_return (switch_ret_assert POSTCONDITION)) Wshs Wsht)).
      * apply ENTAIL_refl.
      * assert (post = []) as Epost.
        { destruct post; [ reflexivity | ].
          exfalso. apply NZ. apply LAST0. discriminate. }
        unfold loop_at.
        Exists pre b d post 4. at_place. rewrite <- ?EI, <- ?EO, <- ?EN.
        rewrite LB1.
        entailer!.
      * no_way.
      * same_return.
      * apply semax_ff.
Qed.
