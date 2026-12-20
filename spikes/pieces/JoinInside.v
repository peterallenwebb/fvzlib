(** * The contract for several stored blocks, with the places inside

    The contract of [spikes/storedblocks], proven from the lemmas for
    the cases.  The start of the proof, up to the cases on the place, is
    the one there.  Each of the five places of the loop is proven inside
    this one proof, by the lemmas for the cases it runs.

    [JoinBlocks] proves the same contract with each place a lemma of
    its own.  This file is kept for the comparison: it is the larger
    check. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks StoredBlocks.
Require Import inflate_clight.
Require Import Pieces State.
Require Import CaseType CaseTypedo CaseStored CaseCopy CaseCheck Cleanup.

Lemma body_inflate_stored_blocks_in_pieces :
  semax_body Vprog Gprog_copy f_inflate_split inflate_stored_blocks_spec.
Proof.
  start_function.
  (* a name for the globals, which the pieces have *)
  apply with_gvars; intros gv.
  match goal with H : writable_share shs |- _ => rename H into Wshs end.
  match goal with H : readable_share shi |- _ => rename H into Rshi end.
  match goal with H : writable_share sho |- _ => rename H into Wsho end.
  match goal with H : stored_blocks bs |- _ => rename H into SB end.
  match goal with H : nin = _ |- _ => rename H into NIN end.
  match goal with H : nout = _ |- _ => rename H into NOUT end.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  assert_PROP (field_compatible (tarray tuchar nin) [] inp) as Fin by entailer!.
  assert_PROP (field_compatible (tarray tuchar m) [] outp) as Fout by entailer!.
  destruct (stored_blocks_first bs SB) as (b0 & d0 & post0 & BS0).
  assert (0 < nin /\ 0 < nout) as (Npos & Mpos).
  { destruct (at_block bs [] b0 d0 post0 nin nout SB BS0 NIN NOUT)
      as ((_ & _ & D0) & _ & _ & _ & _ & R00 & RD00 & E1 & E2).
    change (Zlength (stream_of [])) with 0 in E1.
    change (Zlength (data_of [])) with 0 in E2. lia. }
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
  (* the invariant: the stream split around one block, and the state at
     one of the five places with that block *)
  forward_loop
    (EX pre : list block, EX b : Z, EX d : list Z, EX post : list block,
     EX ph : Z,
     PROP (bs = pre ++ (b, d) :: post; 0 <= ph <= 4;
           ph = 0 -> pre = []; ph = 4 -> post = [])
     LOCAL (gvars gv; temp _hold (Vlong (Int64.repr (hold_at b ph)));
            temp _bits (Vint (Int.repr (bits_at ph)));
            temp _have
              (Vint (Int.repr
                 (have_at nin (Zlength (stream_of pre)) (Zlength d) ph)));
            temp _next (next_at (Zlength (stream_of pre)) (Zlength d) inp ph);
            temp _left
              (Vint (Int.repr
                 (left_at m (Zlength (data_of pre)) (Zlength d) ph)));
            temp _put (put_at (Zlength (data_of pre)) (Zlength d) outp ph);
            temp _in (Vint (Int.repr nin)); temp _out (Vint (Int.repr m));
            temp _ret (Vint (Int.repr 0)); temp _state state;
            temp _strm strm; temp _flush (Vint (Int.repr 4));
            lvar _hbuf (tarray tuchar 4) v_hbuf;
            lvar _last (Tstruct __1195 noattr) v_last;
            lvar _here (Tstruct __1195 noattr) v_here)
     SEP (
field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr nin)) strm;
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
          field_at shs tstate [StructField _last] (Vint (Int.repr (last_at b ph))) state;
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
          data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp;
          output_at sho m (Zlength (data_of pre)) (Zlength d) (data_of pre) d
            outp ph))%assert
    break: (PROP (False) LOCAL () SEP ()).
  - (* before the loop: the first block, at place 0 *)
    Exists (@nil block) b0 d0 post0 0. at_place. entailer!.
  - (* the body keeps the invariant, or returns *)
    Intros pre b d post ph.
    match goal with H : bs = _ |- _ => rename H into BS end.
    match goal with H : ph = 0 -> _ |- _ => rename H into P0 end.
    match goal with H : ph = 4 -> _ |- _ => rename H into P4 end.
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
    assert (ph = 0 \/ ph = 1 \/ ph = 2 \/ ph = 3 \/ ph = 4) as PH by lia.
    destruct PH as [-> | [-> | [-> | [-> | ->]]]]; at_place.
    { (* place 0: the case TYPEDO reads the header of the first block *)
      assert (pre = []) as Epre by (apply P0; reflexivity). subst pre.
      change (Zlength (stream_of [])) with 0 in EI.
      change (Zlength (data_of [])) with 0 in EO. subst I O.
      enter 16192.
      rewrite run_typedo.
      eapply (use_piece _ _ _ _ _ _ _ _ _ _
                (typedo_header strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
                   shi (stream_of bs) 0 b 16192 nin m outp Vundef
                   (data_at_ sho (tarray tuchar m) outp) emp (RA_return (switch_ret_assert POSTCONDITION))
                   Wshs Rshi Pin Fin ltac:(symmetry; exact NIN) ltac:(lia)
                   ltac:(lia) ltac:(lia) ltac:(lia) SHb ltac:(exact Hb))).
      - unfold loop_at.
        rewrite isptr_offset_val_zero by assumption.
        entailer!.
      - unfold loop_at.
        Exists (@nil block) b d post 1. at_place.
        change (Zlength (stream_of [])) with 0.
        change (Zlength (data_of [])) with 0.
        change (data_of []) with (@nil Z). cbn [map app].
        rewrite !Z.sub_0_r. change (0 + 1) with 1.
        rewrite (data_at__tarray sho tuchar m).
        change (default_val tuchar) with Vundef.
        entailer!.
      - no_way.
      - same_return.
      - apply semax_ff. }
    { (* place 1: the case STORED reads the lengths, COPY_ sets the mode,
         and COPY copies the data *)
      assert (forall j, 0 <= j < 4 ->
                Znth (I + 1 + j) (stream_of bs) = Znth j [l0; l1; n0; n1])
        as Hlen1
        by (intros j J; transitivity (Znth j (lens l0 l1 n0 n1));
            [ rewrite <- (Hlen j J); f_equal; lia | reflexivity ]).
      enter 16193.
      rewrite run_stored.
      eapply (use_piece _ _ _ _ _ _ _ _ _ _
                (stored_agree strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
                   shi (stream_of bs) (I + 1) b l0 l1 n0 n1 (Z.land b 1)
                   (nin - I - 1) (m - O) (offset_val O outp) Vundef
                   (data_at sho (tarray tuchar m)
             (vals (data_of pre) ++ Zrepeat Vundef (m - O)) outp) emp (RA_return (switch_ret_assert POSTCONDITION))
                   Wshs Rshi Pin Fin ltac:(symmetry; exact NIN) ltac:(lia)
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
          [ assumption | ].
        rewrite run_copy.
        eapply (use_piece _ _ _ _ _ _ _ _ _ _
                  (copy_some strm shs state zalloc zfree inp nin outp m tin tout total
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
                     Wshs Rshi Wsho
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
        + apply semax_ff. }
    { (* place 2: the case COPY, with nothing left to copy *)
      enter 16195.
      rewrite run_copy.
      eapply (use_piece _ _ _ _ _ _ _ _ _ _
                (copy_none strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
                   (Z.land b 1) 0 0 (nin - I - 5 - n)
                   (offset_val (I + 5 + n) inp) (m - O - n)
                   (offset_val (O + n) outp)
                   (data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp) (data_at sho (tarray tuchar m)
             ((vals (data_of pre) ++ vals d)
              ++ Zrepeat Vundef (m - O - n)) outp) emp (RA_return (switch_ret_assert POSTCONDITION)) Wshs)).
      - unfold loop_at. entailer!.
      - unfold loop_at.
        Exists pre b d post 3. at_place. rewrite <- ?EI, <- ?EO, <- ?EN.
        entailer!.
      - no_way.
      - same_return.
      - apply semax_ff. }
    { (* place 3: the case TYPE runs on into TYPEDO.  Was the block the
         last? *)
      enter 16191.
      rewrite run_type.
      eapply (use_piece _ _ _ _ _ _ _ _ _ _
                (type_runs_on strm shs state zalloc zfree inp nin outp m tin tout total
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
                    (typedo_header strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
                       shi (stream_of bs) (I + 5 + n) b' 16191
                       (nin - I - 5 - n) (m - O - n)
                       (offset_val (O + n) outp) (Vint (Int.repr 0))
                       (data_at sho (tarray tuchar m)
             ((vals (data_of pre) ++ vals d)
              ++ Zrepeat Vundef (m - O - n)) outp) emp (RA_return (switch_ret_assert POSTCONDITION))
                       Wshs Rshi Pin Fin ltac:(symmetry; exact NIN)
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
                    (typedo_last strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
                       16191 (nin - I - 5 - n) (offset_val (I + 5 + n) inp)
                       (m - O - n) (offset_val (O + n) outp)
                       (Vint (Int.repr 0)) (data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp) (data_at sho (tarray tuchar m)
             ((vals (data_of pre) ++ vals d)
              ++ Zrepeat Vundef (m - O - n)) outp) emp (RA_return (switch_ret_assert POSTCONDITION)) Wshs)).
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
          * apply semax_ff. }
    { (* place 4: the cases CHECK and LENGTH run on into DONE, which sets
         the answer, and the cleanup code returns *)
      assert (post = []) as Epost by (apply P4; reflexivity). subst post.
      change (Zlength (stream_of [])) with 0 in ER.
      change (Zlength (data_of [])) with 0 in ERD. subst R RD.
      assert (Z.land b 1 = 1) as LB1 by (apply LAST1; reflexivity).
      replace (nin - I - 5 - n) with 0 by lia.
      replace (I + 5 + n) with nin by lia.
      replace (m - O - n) with (m - nout) by lia.
      replace (O + n) with nout by lia.
      rewrite LB1.
      replace (vals (data_of pre) ++ vals d) with (vals (data_of bs))
        by (rewrite BS, data_snoc, !map_app; reflexivity).
      enter 16206.
      rewrite run_check.
      eapply (use_piece _ _ _ _ _ _ _ _ _ _
                (check_runs_on strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
                   1 0 0 0 (offset_val nin inp) (m - nout)
                   (offset_val nout outp) (Vint (Int.repr 0))
                   (data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp) (data_at sho (tarray tuchar m)
             (vals (data_of bs) ++ Zrepeat Vundef (m - nout)) outp) emp (RA_return (switch_ret_assert POSTCONDITION)) Wshs)).
      - unfold loop_at. entailer!.
      - no_way.
      - no_way.
      - same_return.
      - rewrite run_length.
        eapply use_piece;
          [ eapply length_runs_on | apply ENTAIL_refl | no_way | no_way
          | same_return | ];
          [ assumption | ].
        rewrite run_done, done_is.
        apply seq_assoc1.
        unfold set_done, loop_at.
        forward.
        eapply (use_returning_piece _ _ _ _ _ _ _ _ _
                  (cleanup_returns strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
                     1 16208 1 0 0 0 (offset_val nin inp) (m - nout)
                     (offset_val nout outp) (Vint (Int.repr 0))
                     (data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp) (data_at sho (tarray tuchar m)
             (vals (data_of bs) ++ Zrepeat Vundef (m - nout)) outp) emp
                     Wshs ltac:(left; split; reflexivity)
                     ltac:(right; reflexivity) ltac:(lia) ltac:(lia)
                     ltac:(lia) ltac:(lia) ltac:(lia)
                     ltac:(apply isptr_offset_val'; assumption)
                     ltac:(apply isptr_offset_val'; assumption))).
        + unfold loop_at. entailer!.
        + reflexivity.
        + unfold returned.
          rewrite ?Z.sub_0_r.
          replace (m - (m - nout)) with nout by lia.
          change (0 + 64 * 1) with 64.
          (* the same PROP and RETURN on both sides: compare the SEPs *)
          apply andp_derives; [ apply derives_refl | ].
          apply andp_derives; [ apply derives_refl | ].
          unfold SEPx; intros rho.
          cbn [fold_right_sepcon].
          cancel. }
  - (* the loop is never left by its end *)
    Intros. contradiction.
Qed.
