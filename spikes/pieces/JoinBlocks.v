(** * The stored-blocks contract, proven from the lemmas for its places

    The code before the loop is gone through here.  Then the loop is
    given its invariant, and each place of it is a lemma. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks StoredBlocks.
Require Import inflate_clight.
Require Import Pieces State.
Require Import BlocksInv.
Require Import BlocksPlace0 BlocksPlace1 BlocksPlace2 BlocksPlace3 BlocksPlace4.

Lemma body_inflate_stored_blocks_by_places :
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
  - (* once round the loop, from each place *)
    Intros pre b d post ph.
    assert (ph = 0 \/ ph = 1 \/ ph = 2 \/ ph = 3 \/ ph = 4) as PH by lia.
    destruct PH as [-> | [-> | [-> | [-> | ->]]]]; whole_round.
    + eapply (use_whole _ _ _ _ _ _ _ _
                (blocks_place_0 strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout pre b d post (RA_return POSTCONDITION)
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])));
        [ same_normal | no_way | no_way | same_return ].
    + eapply (use_whole _ _ _ _ _ _ _ _
                (blocks_place_1 strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout pre b d post (RA_return POSTCONDITION)
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])));
        [ same_normal | no_way | no_way | same_return ].
    + eapply (use_whole _ _ _ _ _ _ _ _
                (blocks_place_2 strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout pre b d post (RA_return POSTCONDITION)
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])));
        [ same_normal | no_way | no_way | same_return ].
    + eapply (use_whole _ _ _ _ _ _ _ _
                (blocks_place_3 strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout pre b d post (RA_return POSTCONDITION)
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])));
        [ same_normal | no_way | no_way | same_return ].
    + eapply (use_returning_whole _ _ _ _ _ _
                (blocks_place_4 strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho bs nout pre b d post
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])
                 ltac:(first [ assumption | lia ])));
        reflexivity.
  - (* the loop is never left by its end *)
    Intros. contradiction.
Qed.
