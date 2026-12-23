(** Copied on 2026-12-22 from [spikes/pieces/BlocksPlace1.v], with one change:
    the state is held with a share of its own, [sht], beside the
    stream's, [shs].  The contract proven from these pieces is
    [inflate_raw_stored_spec] of [InitContracts.v].  The comment that
    follows is the original's. *)

(** * The stored-blocks contract: once round the loop from place 1 *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks StoredBlocks.
Require Import inflate_clight.
Require Import Pieces HState.
Require Import HCaseType HCaseTypedo HCaseStored HCaseCopy HCaseCheck HCleanup.
Require Import HBlocksInv.

Lemma blocks_place_1 {Espec : OracleKind} :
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
  (1 = 0 -> pre = []) -> (1 = 4 -> post = []) ->
  semax Delta_inflate
    (b_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout pre b d post 1)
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
  (* place 1: the case STORED reads the lengths, COPY_ sets the mode,
     and COPY copies the data *)
  assert (forall j, 0 <= j < 4 ->
            Znth (I + 1 + j) (stream_of bs) = Znth j [l0; l1; n0; n1])
    as Hlen1
    by (intros j J; transitivity (Znth j (lens l0 l1 n0 n1));
        [ rewrite <- (Hlen j J); f_equal; lia | reflexivity ]).
  enter 16193.
  rewrite run_stored.
  eapply (use_piece _ _ _ _ _ _ _ _ _ _
            (stored_agree strm shs sht state zalloc zfree inp nin outp m tin tout total
     v_hbuf v_last v_here gv
               shi (stream_of bs) (I + 1) b l0 l1 n0 n1 (Z.land b 1)
               (nin - I - 1) (m - O) (offset_val O outp) Vundef
               (data_at sho (tarray tuchar m)
         (vals (data_of pre) ++ Zrepeat Vundef (m - O)) outp) emp (RA_return (switch_ret_assert POSTCONDITION))
               Wshs Wsht Rshi Pin Fin ltac:(symmetry; exact NIN) ltac:(lia)
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
               L0b L1b N0b N1b Hlen1 SUM)).
  - unfold loop_at. entailer!.
  - no_way.
  - no_way.
  - same_return.
  - replace (I + 1 + 4) with (I + 5) by lia.
    replace (nin - I - 1 - 4) with (nin - I - 5) by lia.
    rewrite <- N.
    rewrite run_copy_.
    eapply use_piece;
      [ eapply copy_runs_on | apply ENTAIL_refl | no_way | no_way
      | same_return | ];
      [ assumption | assumption | ].
    rewrite run_copy.
    eapply (use_piece _ _ _ _ _ _ _ _ _ _
              (copy_some strm shs sht state zalloc zfree inp nin outp m tin tout total
     v_hbuf v_last v_here gv
                 shi sho d n (Z.land b 1) (nin - I - 5)
                 (offset_val (I + 5) inp) (m - O) (offset_val O outp)
                 ((data_at shi (tarray tuchar (I + 5))
          (vals (stream_of pre ++ b :: lens_of n)) inp
        * data_at shi (tarray tuchar R) (vals (stream_of post))
            (offset_val (I + 5 + n) inp))
       * (data_at sho (tarray tuchar O) (vals (data_of pre)) outp
          * data_at sho (tarray tuchar (m - O - n))
              (Zrepeat Vundef (m - O - n))
              (offset_val (O + n) outp)))%logic (RA_return (switch_ret_assert POSTCONDITION))
                 Wshs Wsht Rshi Wsho
                 ltac:(apply isptr_offset_val'; assumption)
                 ltac:(apply isptr_offset_val'; assumption)
                 ltac:(symmetry; exact EN) ltac:(lia) ltac:(lia)
                 ltac:(lia) ltac:(lia) ltac:(lia))).
    + unfold loop_at.
      rewrite (input_split3 shi nin bs pre b d post I n R inp)
        by assumption.
      rewrite (output_split3 sho m O n (vals (data_of pre)) outp)
        by (first [ assumption | lia
                  | rewrite Zlength_vals; symmetry; assumption ]).
      entailer!.
    + unfold loop_at.
      rewrite !offset_offset_val.
      Exists pre b d post 2. at_place. rewrite <- ?EI, <- ?EO, <- ?EN.
      rewrite (input_split3 shi nin bs pre b d post I n R inp)
        by assumption.
      rewrite <- (output_joined3 sho m O n (vals (data_of pre)) (vals d)
                    outp)
        by (first [ assumption | lia
                  | rewrite Zlength_vals; symmetry; assumption ]).
      entailer!.
    + no_way.
    + same_return.
    + apply semax_ff.
Qed.
