(** * The second contract, proven from the lemmas for its places

    The code before the loop is gone through here.  Then the loop is
    given its invariant, and each place of it is a lemma. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State.
Require Import WrongSpec WrongPlace0 WrongPlace1 WrongPlace2.

Lemma body_inflate_wrong_lengths :
  semax_body Vprog Gprog_copy f_inflate_split inflate_wrong_lengths_spec.
Proof.
  start_function.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  assert_PROP (field_compatible (tarray tuchar nin) [] inp) as Fin by entailer!.
  assert (5 <= nin) as N5 by (pose proof (Zlength_nonneg rest); lia).
  forward_call (strm, shs, state, zalloc, zfree, inp, 16191).
  branch; [ contradiction | ].
  step.
  forward.
  rewrite (not_null outp) by assumption.
  branch; [ contradiction | ].
  step.
  branch; [ null_absurd | ].
  step.
  branch; [ dead | ].
  step. step. step.
  branch; [ | absurd ].
  step.
  loop_once (do 6 forward).
  step. step. step.
  apply semax_seq with FF; [ | apply semax_ff ].
  forward_loop
    (EX ph : Z,
     PROP (0 <= ph <= 2)
     LOCAL (gvars gv;
            temp _hold (Vlong (Int64.repr (w_hold b l0 l1 n0 n1 ph)));
            temp _bits (Vint (Int.repr (w_bits ph)));
            temp _have (Vint (Int.repr (nin - w_used ph)));
            temp _next (offset_val (w_used ph) inp);
            temp _left (Vint (Int.repr m)); temp _put outp;
            temp _in (Vint (Int.repr nin)); temp _out (Vint (Int.repr m));
            temp _ret (Vint (Int.repr 0)); temp _state state;
            temp _strm strm; temp _flush (Vint (Int.repr 4));
            lvar _hbuf (tarray tuchar 4) v_hbuf;
            lvar _last (Tstruct __1195 noattr) v_last;
            lvar _here (Tstruct __1195 noattr) v_here)
     SEP (field_at shs tstream [StructField _next_in] inp strm;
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
         field_at shs tstate [StructField _mode] (Vint (Int.repr (w_mode ph))) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (w_last b ph))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at_ shs tstate [StructField _length] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ Tsh (tarray tuchar 4) v_hbuf;
         data_at_ Tsh (Tstruct __1195 noattr) v_last;
         data_at_ Tsh (Tstruct __1195 noattr) v_here;
         (data_at shi (tarray tuchar nin) (vals (b :: l0 :: l1 :: n0 :: n1 :: rest)) inp);
         (data_at_ sho (tarray tuchar m) outp);
         w_msg shs strm gv ph))%assert
    break: (PROP (False) LOCAL () SEP ()).
  - (* before the loop: place 0 *)
    Exists 0. at_w.
    rewrite isptr_offset_val_zero by assumption. rewrite Z.sub_0_r.
    entailer!.
  - (* once round the loop, from each place *)
    Intros ph.
    assert (ph = 0 \/ ph = 1 \/ ph = 2) as PH by lia.
    destruct PH as [-> | [-> | ->]]; whole_round.
    + eapply (use_whole _ _ _ _ _ _ _ _
                (wrong_place_0 strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho rest b l0 l1 n0 n1 (RA_return POSTCONDITION)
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
                (wrong_place_1 strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho rest b l0 l1 n0 n1 (RA_return POSTCONDITION)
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
                (wrong_place_2 strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv shi sho rest b l0 l1 n0 n1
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
