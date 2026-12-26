(** * [inflate] takes up where a call left off: the proof

    The contract is [inflate_piece_spec].  The proof goes as far as the
    loop of the function with the state written by the bytes read
    before, whatever their number.  There it proves one statement,
    [Round]: from the head of the loop, in the mode STORED, with any
    number of the bytes given already pulled, the function reads the
    rest of the bytes given and returns as the contract says.

    - If the header was read by an earlier call, the state at the head
      of the loop is as [Round] asks.
    - If not, the loop is gone round once: the header is read, as in
      [StoredLengths.v] of [spikes/lengths].  The state is then as
      [Round] asks, with one byte pulled.

    [Round] itself pulls the bytes given by an invariant, and leaves in
    one of two ways.

    - The bytes given run out before all five are held.  The copy of
      the code at [inf_leave] in PULLBYTE returns, with the bytes held
      so far written back to the state.
    - All five are held.  The check of the lengths passes, the length
      is stored, the mode goes on to COPY, and the function leaves
      there, since no input is left to copy. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import inflate_clight.
Require Import Held PieceSpec.

(* A branch that the values rule out, by computing or by arithmetic. *)
Ltac ruled_out := first [ absurd | int_absurd ].

(* One statement, where the check of a shift is by a number of bits that
   has a variable in it. *)
Ltac side' :=
  entailer!; rewrite ?land_8k by lia;
  try (change (Int.unsigned Int.iwordsize) with 32);
  try (change (Int.unsigned Int64.iwordsize') with 64);
  rewrite ?Int.unsigned_repr by rep_lia;
  first [ lia | rep_lia | reflexivity ].
Ltac step' := first [ forward; [ ] | forward; [ solve [side'] | ] ].

(* The invariant of the loop of NEEDBITS, taken from the state, as
   [needbits_by] takes it, with a fact [low] about the count that the
   loop keeps, and one more fact for where the loop is left with bits
   enough. *)
Ltac needbits_from k n low extra :=
  repeat apply seq_assoc1;
  match goal with
  | |- semax _ (PROPx ?Ps (LOCALx ?Ls (SEPx ?Ss))) _ _ =>
      let F := eval pattern k in
                 (PROPx (low :: (0 <= k <= n) :: Ps) (LOCALx Ls (SEPx Ss))) in
      let F2 := eval pattern k in
                  (PROPx (extra :: low :: (0 <= k <= n) :: Ps)
                     (LOCALx Ls (SEPx Ss))) in
      match F with
      | ?G k =>
          match F2 with
          | ?G2 k =>
              let Inv := eval cbv beta in (EX j : Z, G j)%assert in
              let Done := eval cbv beta in (G2 n) in
              apply semax_seq with Done;
              [ apply semax_once_any; abbreviate_semax;
                forward_loop Inv break: Done
              | ]
          end
      end
  end.

(* A fact that a branch found is kept in the state that the branch
   ends in. *)
Lemma keep_fact {cs : compspecs} Delta (A : Prop) P L S : A ->
  ENTAIL Delta, PROPx P (LOCALx L (SEPx S))
  |-- PROPx (A :: P) (LOCALx L (SEPx S)).
Proof.
  intros a. apply andp_left2. rewrite <- insert_prop.
  apply andp_right; [ apply prop_right; exact a | apply derives_refl ].
Qed.

(* [last] is 0 or 1, and a test says which. *)
Ltac last_is last v :=
  first [ lia
        | apply repr_inj_unsigned; [ rep_lia | rep_lia | assumption ]
        | let Z0 := fresh in
          destruct (Z.eq_dec last v) as [ Z0 | Z0 ]; [ exact Z0 | ];
          exfalso;
          match goal with
          | H : _ <> _ |- _ => apply H; f_equal; lia
          end ].

(* The code at [inf_leave], from where no input is left, nothing has
   been written, and some input has been read.  It ends by the
   return. *)
Ltac leave new last flush :=
  loop_once (do 6 forward);
  step;
  branch; [ ruled_out | ];
  step;
  branch; [ ruled_out | ];
  step;
  branch; [ ruled_out | ];
  step;
  branch; [ ruled_out | ];
  step; step; step; step;
  holds _in (Vint (Int.repr (Zlength new)))
    ltac:(f_equal; rewrite sub_repr; f_equal; lia);
  rewrite !Int.sub_idem;
  step; step; step; step; step; step;
  step;
  rewrite (Int.unsigned_repr (Zlength new)) by rep_lia; rewrite add64_repr;
  change (Int.unsigned Int.zero) with 0; rewrite !Int64.add_zero;
  join;
  [ forward; holds _t'103 (Vint (Int.repr 0)) ltac:(reflexivity);
    apply ENTAIL_refl
  | forward; apply ENTAIL_refl
  | ];
  branch; [ ruled_out | ];
  step;
  (* the last-block flag may be set or not: both branches are taken *)
  join;
  [ forward;
    assert (last = 1) by last_is last 1;
    match goal with
    | |- context [temp ?x (Vint (Int.repr 64))] =>
        change (temp x (Vint (Int.repr 64)))
          with (temp x (Vint (Int.repr (64 * 1))))
    end;
    replace (64 * 1) with (64 * last) by lia;
    apply ENTAIL_refl
  | forward;
    assert (last = 0) by last_is last 0;
    change (temp _t'104 (Vint (Int.repr 0)))
      with (temp _t'104 (Vint (Int.repr (64 * 0))));
    replace (64 * 0) with (64 * last) by lia;
    apply ENTAIL_refl
  | ];
  step;
  join; [ ruled_out | forward; apply ENTAIL_refl | ];
  step;
  join; [ ruled_out | | ];
  [ forward; forward; holds _t'106 (Vint (Int.repr 0)) ltac:(reflexivity);
    apply ENTAIL_refl | ];
  join; [ ruled_out | forward; apply ENTAIL_refl | ];
  step;
  forward;
  rewrite add_two_zeros;
  join; [ ruled_out | forward; apply ENTAIL_refl | ];
  join; [ ruled_out | | ];
  [ forward;
    holds _t'109 (Vint (Int.repr 0))
      ltac:(rewrite Int.eq_false
              by (let EQ := fresh "EQ" in
                  intro EQ; apply repr_inj_signed in EQ;
                  [ contradiction | rep_lia | rep_lia ]);
            reflexivity);
    apply ENTAIL_refl | ];
  join; [ ruled_out | forward; apply ENTAIL_refl | ];
  branch; [ ruled_out | ];
  forward.

(* One statement, where the check of a shift is by the bits beyond a
   byte, of a count that is a variable. *)
Ltac side7 :=
  entailer!; rewrite ?and_repr;
  try (change (Int.unsigned Int.iwordsize) with 32);
  try (change (Int.unsigned Int64.iwordsize') with 64);
  rewrite ?Int.unsigned_repr by rep_lia;
  first [ lia | rep_lia | reflexivity ].
Ltac step7 := first [ forward; [ ] | forward; [ solve [side7] | ] ].

(* The bits beyond a byte are fewer than eight. *)
Lemma land_7 b : 0 <= b -> 0 <= Z.land b 7 <= 7.
Proof.
  intros. replace (Z.land b 7) with (b mod 8).
  { pose proof (Z.mod_pos_bound b 8 ltac:(lia)). lia. }
  change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity.
Qed.

(* The mode at the head of the loop: the function takes TYPE on to
   TYPEDO before the loop, and leaves any other mode. *)
Definition mode_in_loop (done : list Z) : Z :=
  if Z.eqb (Zlength done) 0 then 16192 else 16193.
Lemma loop_mode_type done :
  Zlength done < 5 -> mode_after done = 16191 -> mode_in_loop done = 16192.
Proof.
  unfold mode_after, mode_in_loop. intros L.
  destruct (Zlength done =? 0); [ reflexivity | ].
  destruct (Zlength done =? 5); discriminate.
Qed.
Lemma loop_mode_other done :
  Zlength done < 5 -> mode_after done <> 16191 ->
  mode_in_loop done = mode_after done.
Proof.
  unfold mode_after, mode_in_loop. intros L.
  destruct (Zlength done =? 0) eqn:E0; [ contradiction | ].
  destruct (Zlength done =? 5) eqn:E5; [ | reflexivity ].
  apply Z.eqb_eq in E5. lia.
Qed.

(* Just after the header, no byte of the lengths is held. *)
Lemma nothing_after_header (done new : list Z) :
  Zlength done = 0 -> 0 < Zlength new ->
  le_value (tl (done ++ sublist 0 1 new)) = 0.
Proof.
  intros D N. apply Zlength_nil_inv in D. subst done.
  rewrite (sublist_len_1 0) by lia. reflexivity.
Qed.

Lemma body_inflate_piece :
  semax_body Vprog Gprog f_inflate_split inflate_piece_spec.
Proof.
  start_function.
  match goal with H : Forall is_byte done |- _ => rename H into Bd end.
  match goal with H : Forall is_byte new |- _ => rename H into Bn end.
  match goal with H : _ -> lengths_ok _ |- _ => rename H into OK end.
  match goal with H : stored_header _ |- _ => rename H into Hdr end.
  unfold stored_header in Hdr.
  pose proof (Zlength_nonneg done) as Kd.
  assert (Z.eqb (Zlength done) 5 = false) as E5 by (apply Z.eqb_neq; lia).
  pose proof (mode_in_range done) as MR.
  pose proof (bytes_app done new Bd Bn) as Ball.
  assert (0 <= Znth 0 (done ++ new) < 256) as Bh
    by (apply byte_at; [ exact Ball | rewrite Zlength_app; lia ]).
  assert (0 <= Z.land (Znth 0 (done ++ new)) 1 <= 1) as L1
    by (apply land_1_bounds; lia).
  unfold between. rewrite E5.
  Intros.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  assert_PROP (field_compatible (tarray tuchar (Zlength new)) [] inp) as Fin
    by entailer!.
  forward_call (strm, shs, state, zalloc, zfree, inp, mode_after done).
  idtac "REACHED: after the check of the state".
  branch; [ contradiction | ].
  step.
  forward.
  rewrite (not_null outp) by assumption.
  branch; [ contradiction | ].
  step.
  branch; [ null_absurd | ].
  step.
  branch; [ contradiction | ].
  step. step. step.
  idtac "REACHED: the test of the mode before the loop".
  (* TYPE is taken on to TYPEDO; any other mode is left *)
  join.
  { forward.
    match goal with
    | |- context [field_at shs tstate [StructField _mode] ?v state] =>
        replace v with (Vint (Int.repr (mode_in_loop done)))
          by (f_equal; f_equal; apply loop_mode_type; [ lia | ];
              first [ assumption
                    | apply repr_inj_unsigned; [ rep_lia | rep_lia | assumption ] ])
    end.
    apply ENTAIL_refl. }
  { forward.
    match goal with
    | |- context [field_at shs tstate [StructField _mode] ?v state] =>
        replace v with (Vint (Int.repr (mode_in_loop done)))
          by (f_equal; f_equal; apply loop_mode_other; [ lia | ];
              first [ assumption
                    | let X := fresh in
                      intro X;
                      match goal with
                      | H : _ <> _ |- _ => apply H; f_equal; exact X
                      end ])
    end.
    apply ENTAIL_refl. }
  idtac "REACHED: after the test of the mode".
  loop_once (do 6 forward).
  step. step. step.
  apply semax_seq with FF; [ | apply semax_ff ].
  (* the state at the head of the loop, with what [Round] varies named *)
  pose (j0 := 0).
  pose (h0 := hold_after done).
  pose (b0 := bits_after done).
  pose (md := mode_in_loop done).
  pose (lf := last_after done).
  replace (temp _have (Vint (Int.repr (Zlength new))))
    with (temp _have (Vint (Int.repr (Zlength new - j0))))
    by (unfold j0; rewrite Z.sub_0_r; reflexivity).
  replace (temp _next inp) with (temp _next (offset_val j0 inp))
    by (unfold j0; rewrite isptr_offset_val_zero by assumption; reflexivity).
  change (temp _hold (Vlong (Int64.repr (hold_after done))))
    with (temp _hold (Vlong (Int64.repr h0))).
  change (temp _bits (Vint (Int.repr (bits_after done))))
    with (temp _bits (Vint (Int.repr b0))).
  match goal with
  | |- context [field_at shs tstate [StructField _mode] ?v state] =>
      change v with (Vint (Int.repr md))
  end.
  match goal with
  | |- context [field_at shs tstate [StructField _last] ?v state] =>
      change v with (Vint (Int.repr lf))
  end.
  idtac "REACHED: the head of the loop".
  match goal with
  | |- semax ?D ?P ?c ?R =>
      let F := eval pattern j0, h0, b0, md, lf in P in
      match F with
      | ?G j0 h0 b0 md lf =>
          assert (forall j h b : Z,
                    0 <= j <= Zlength new -> 1 <= Zlength done + j ->
                    0 <= b < 64 ->
                    b - Z.land b 7 = 8 * (Zlength done + j - 1) ->
                    Z.shiftr h (Z.land b 7)
                    = le_value (tl (done ++ sublist 0 j new)) ->
                    0 <= h <= Int64.max_unsigned ->
                    semax D
                      (G j h b 16193 (Z.land (Znth 0 (done ++ new)) 1)) c R)
            as Round
      end
  end.
  { (* [Round]: the rest of the bytes given are read, in the mode STORED *)
    clear j0 h0 b0 md lf.
    intros j1 h1 b1 Hj Hk Hb1 Hbits Hhold Hh. cbv beta.
    pose proof (land_7 b1 ltac:(lia)) as Low7.
    match goal with
    | |- semax _ ?P (Sloop _ _) _ =>
        forward_loop P continue: (PROP (False) LOCAL () SEP ())
          break: (PROP (False) LOCAL () SEP ())
    end.
    - entailer!.
    - (* once round the loop: the mode says a stored block *)
      step.
      forward_if.
      all: try other_case.
      forget_other_cases.
      idtac "REACHED: the case of STORED".
      (* the bits beyond a byte are dropped *)
      loop_once (step7; step7).
      holds _hold
        (Vlong (Int64.repr (le_value (tl (done ++ sublist 0 j1 new)))))
        ltac:(f_equal; rewrite hold_dropped by rep_lia;
              rewrite Hhold; reflexivity).
      holds _bits (Vint (Int.repr (8 * (Zlength done + j1 - 1))))
        ltac:(f_equal; rewrite bits_dropped by rep_lia;
              rewrite Hbits; reflexivity).
      idtac "REACHED: the loop of NEEDBITS".
      (* NEEDBITS(32): the bytes given are pulled, by an invariant *)
      needbits_from j1 (Zlength new) (1 <= Zlength done + j1)
        (Zlength done + Zlength new = 5).
      { (* the state before the loop is the invariant *)
        Exists j1. entailer!. }
      { (* the body of the loop keeps the invariant, or returns *)
        Intros j.
        idtac "REACHED: the body of the loop".
        branch.
        - (* fewer than 32 bits are held *)
          assert (Zlength done + j - 1 < 4) as J4 by lia.
          repeat apply seq_assoc1. eapply semax_seq.
          { apply semax_once_any. abbreviate_semax.
            branch.
            2: { (* a byte is pulled *)
              idtac "REACHED: a byte is pulled".
              assert (j < Zlength new) as Jlt
                by (first
                      [ lia
                      | destruct (Z.eq_dec j (Zlength new)) as [ EQ | NE ];
                        [ exfalso;
                          match goal with
                          | H : _ <> _ |- _ => apply H; f_equal; lia
                          end
                        | lia ] ]).
              pose proof (byte_at new j Bn ltac:(lia)) as Bj.
              assert (offset_val j inp
                      = field_address (tarray tuchar (Zlength new))
                          [ArraySubsc j] inp) as Aj.
              { rewrite field_address_offset by auto with field_compatible.
                simpl. f_equal. lia. }
              step. step. step.
              forward;
                [ entailer!;
                  first [ rep_lia
                        | cbv beta iota delta [is_int];
                          rewrite Int.unsigned_repr by rep_lia; rep_lia
                        | simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia ]
                | ].
              rewrite ?Znth_map by (rewrite ?Zlength_map; lia).
              step'.
              step'.
              holds _have (Vint (Int.repr (Zlength new - (j + 1))))
                ltac:(f_equal; rewrite sub_repr; f_equal; lia).
              rewrite (byte_next (offset_val j inp))
                by (apply isptr_offset_val'; assumption).
              rewrite offset_offset_val.
              holds _hold
                (Vlong (Int64.repr
                          (le_value (tl (done ++ sublist 0 (j + 1) new)))))
                ltac:(f_equal; rewrite byte_pulled by lia; f_equal;
                      apply le_value_next; lia).
              holds _bits (Vint (Int.repr (8 * (Zlength done + (j + 1) - 1))))
                ltac:(f_equal; rewrite add_repr; f_equal; lia).
              apply (keep_fact _ (j < Zlength new)). exact Jlt. }
            (* no byte is left: the function leaves, in the lengths *)
              idtac "REACHED: no byte is left".
              assert (j = Zlength new) as Jn
                by (first
                      [ lia
                      | match goal with
                        | H : Int.repr ?a = Int.repr ?b |- _ =>
                            assert (a = b)
                              by (apply repr_inj_unsigned;
                                  [ rep_lia | rep_lia | exact H ]);
                            lia
                        end ]).
              subst j.
              rewrite ?Z.sub_diag.
              rewrite (sublist_same 0 (Zlength new)) by lia.
              leave new (Z.land (Znth 0 (done ++ new)) 1) flush.
              idtac "REACHED: the return in the lengths".
              unfold between, mode_after, last_after, hold_after, bits_after.
              rewrite Zlength_app.
              replace (Zlength done + Zlength new =? 0) with false
                by (symmetry; apply Z.eqb_neq; lia).
              replace (Zlength done + Zlength new =? 5) with false
                by (symmetry; apply Z.eqb_neq; lia).
              solve [ cancel ]. }
          abbreviate_semax. Intros.
          forward.
          Exists (j + 1). entailer!.
        - (* 32 bits are held: the loop is left *)
          assert (j = Zlength new) as Jn by lia.
          subst j.
          forward.
          entailer!. }
      abbreviate_semax. Intros.
      idtac "REACHED: all five bytes are held".
      match goal with
      | H : Zlength done + Zlength new = 5 |- _ => rename H into Five
      end.
      assert (Zlength (tl (done ++ new)) = 4) as L4
        by (rewrite Zlength_tl, Zlength_app; rewrite ?Zlength_app; lia).
      pose proof (bytes_tl _ Ball) as Bls.
      pose proof (byte_at (tl (done ++ new)) 0 Bls ltac:(lia)) as B0.
      pose proof (byte_at (tl (done ++ new)) 1 Bls ltac:(lia)) as B1.
      pose proof (byte_at (tl (done ++ new)) 2 Bls ltac:(lia)) as B2.
      pose proof (byte_at (tl (done ++ new)) 3 Bls ltac:(lia)) as B3.
      destruct (OK Five) as [ Agree Pos ]. unfold len_of, nlen_of in Agree, Pos.
      rewrite ?Z.sub_diag.
      rewrite (sublist_same 0 (Zlength new)) by lia.
      replace (8 * (Zlength done + Zlength new - 1)) with 32 by lia.
      rewrite (le_value_four (tl (done ++ new)) L4).
      (* the check of the lengths *)
      branch;
        [ exfalso;
          match goal with
          | H : _ <> _ |- _ => apply H; apply lengths_agree; lia
          end
        | ].
      (* the length is stored, and the buffer is emptied *)
      step.
      match goal with
      | |- context [field_at shs tstate [StructField _length] ?v state] =>
          replace v
            with (Vint (Int.repr (Znth 0 (tl (done ++ new))
                                  + 256 * Znth 1 (tl (done ++ new)))))
            by (f_equal; fold_unsigned; symmetry; apply length_low; lia)
      end.
      loop_once (step; step).
      step.
      branch; [ ruled_out | ].
      (* the case of COPY_ follows, and then the case of COPY *)
      step.
      step.
      branch; [ | ruled_out ].
      branch; [ | ruled_out ].
      step.
      branch; [ ruled_out | ].
      branch; [ | ruled_out ].
      (* nothing can be copied: the function leaves, in the mode COPY *)
      idtac "REACHED: the leave in COPY".
      leave new (Z.land (Znth 0 (done ++ new)) 1) flush.
      idtac "REACHED: the return in COPY".
      unfold between, mode_after, last_after, hold_after, bits_after, len_of.
      rewrite Zlength_app.
      replace (Zlength done + Zlength new =? 0) with false
        by (symmetry; apply Z.eqb_neq; lia).
      replace (Zlength done + Zlength new =? 5) with true
        by (symmetry; apply Z.eqb_eq; lia).
      solve [ cancel ].
    - Intros. contradiction. }
  idtac "REACHED: Round is proven".
  destruct (Z.eq_dec (Zlength done) 0) as [ D0 | D0 ].
  - (* no byte of the block was read before: the header is read first *)
    assert (Z.eqb (Zlength done) 0 = true) as E0 by (apply Z.eqb_eq; exact D0).
    assert (md = 16192) as Emd
      by (unfold md, mode_in_loop; rewrite E0; reflexivity).
    assert (lf = 0) as Elf by (unfold lf, last_after; rewrite E0; reflexivity).
    assert (h0 = 0) as Eh by (unfold h0, hold_after; rewrite E0; reflexivity).
    assert (b0 = 0) as Eb by (unfold b0, bits_after; rewrite E0; reflexivity).
    assert (Znth 0 new = Znth 0 (done ++ new)) as Hn
      by (symmetry; apply first_new; exact D0).
    assert (0 <= Z.shiftr (Znth 0 (done ++ new)) 1 <= Znth 0 (done ++ new))
      as S1 by (apply shiftr_bounds; lia).
    assert (0 <= Z.shiftr (Znth 0 (done ++ new)) 3 <= Znth 0 (done ++ new))
      as S3 by (apply shiftr_bounds; lia).
    rewrite Emd, Elf, Eh, Eb.
    unfold j0. rewrite Z.sub_0_r.
    rewrite isptr_offset_val_zero by assumption.
    idtac "REACHED: the header is read first".
    eapply semax_loop_unroll1.
    + (* the first time round: the header of the block is read *)
      abbreviate_semax.
      forward. step.
      forward_if.
      all: try other_case.
      forget_other_cases.
      step.
      branch; [ absurd | ].
      idtac "REACHED: the case of TYPEDO".
      (* NEEDBITS(3): one byte is pulled, and the buffer holds it *)
      assert_PROP (inp = field_address (tarray tuchar (Zlength new))
                           [ArraySubsc 0] inp) as A0.
      { entailer!. rewrite field_address_offset by auto with field_compatible.
        simpl. rewrite isptr_offset_val_zero; auto. }
      repeat apply seq_assoc1. eapply semax_seq.
      { apply semax_once_any. abbreviate_semax.
        eapply semax_loop_unroll1.
        - abbreviate_semax.
          branch; [ | absurd ].
          apply semax_once_any. abbreviate_semax.
          branch; [ ruled_out | ].
          step. step. step.
          forward;
            [ entailer!;
              first [ rep_lia
                    | cbv beta iota delta [is_int];
                      rewrite Int.unsigned_repr by rep_lia; rep_lia
                    | simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia ]
            | ].
          rewrite ?Znth_map by (rewrite ?Zlength_map; lia).
          rewrite Hn.
          step. step.
          rewrite (byte_next inp) by assumption.
          holds _bits (Vint (Int.repr 8)) ltac:(closed).
          holds _hold (Vlong (Int64.repr (Znth 0 (done ++ new))))
            ltac:(f_equal; rewrite byte_pulled, Z.shiftl_0_r by lia;
                  reflexivity).
          holds _have (Vint (Int.repr (Zlength new - 1)))
            ltac:(f_equal; rewrite sub_repr; reflexivity).
          apply ENTAIL_refl.
        - forward. apply ENTAIL_refl.
        - abbreviate_semax.
          (* the second time the test fails, and the loop is left *)
          apply semax_loop_unroll1 with (P' := FF) (Q := FF);
            [ | apply semax_ff | apply semax_ff ].
          abbreviate_semax.
          branch; [ absurd | ].
          forward.
          apply ENTAIL_refl. }
      abbreviate_semax.
      idtac "REACHED: the header byte is held".
      (* the last-block flag is bit 0, and the type of the block is 0 *)
      step.
      match goal with
      | |- context [field_at shs tstate [StructField _last] ?v state] =>
          replace v with (Vint (Int.repr (Z.land (Znth 0 (done ++ new)) 1)))
            by (f_equal; fold_unsigned; rewrite low_bits by rep_lia;
                reflexivity)
      end.
      loop_once (step; step).
      holds _hold (Vlong (Int64.repr (Z.shiftr (Znth 0 (done ++ new)) 1)))
        ltac:(f_equal; rewrite bits_shifted by rep_lia; reflexivity).
      holds _bits (Vint (Int.repr 7)) ltac:(closed).
      repeat apply seq_assoc1. eapply semax_seq';
        [ switch_by 0
            ltac:(f_equal; fold_unsigned; rewrite low_bits by rep_lia;
                  f_equal; assumption) | ].
      all: try other_case.
      { (* a stored block *)
        step. forward. apply ENTAIL_refl. }
      abbreviate_semax.
      loop_once (step; step).
      holds _hold (Vlong (Int64.repr (Z.shiftr (Znth 0 (done ++ new)) 3)))
        ltac:(f_equal; rewrite bits_shifted by rep_lia;
              rewrite Z.shiftr_shiftr by lia; reflexivity).
      holds _bits (Vint (Int.repr 5)) ltac:(closed).
      forward. apply ENTAIL_refl.
    + (* nothing is done between the two times round *)
      forward. apply ENTAIL_refl.
    + (* the second time round is [Round], with one byte pulled *)
      abbreviate_semax.
      idtac "REACHED: the second time round".
      eapply semax_pre;
        [ | apply (Round 1 (Z.shiftr (Znth 0 (done ++ new)) 3) 5) ].
      * cbv beta. entailer!.
      * lia.
      * lia.
      * lia.
      * rewrite D0. reflexivity.
      * rewrite nothing_after_header by lia.
        change (Z.land 5 7) with 5. rewrite Z.shiftr_shiftr by lia.
        apply byte_gone. lia.
      * rep_lia.
  - (* the header was read by an earlier call *)
    assert (Z.eqb (Zlength done) 0 = false) as E0 by (apply Z.eqb_neq; lia).
    assert (md = 16193) as Emd
      by (unfold md, mode_in_loop; rewrite E0; reflexivity).
    assert (lf = Z.land (Znth 0 (done ++ new)) 1) as Elf
      by (unfold lf, last_after; rewrite E0; rewrite first_done by lia;
          reflexivity).
    assert (h0 = le_value (tl done)) as Eh
      by (unfold h0, hold_after; rewrite E0, E5; reflexivity).
    assert (b0 = 8 * (Zlength done - 1)) as Eb
      by (unfold b0, bits_after; rewrite E0, E5; reflexivity).
    rewrite Emd, Elf.
    idtac "REACHED: the header was read before".
    apply (Round j0 h0 b0); unfold j0; rewrite ?Eh, ?Eb.
    + lia.
    + lia.
    + lia.
    + rewrite land_8k by lia. lia.
    + rewrite land_8k by lia.
      rewrite Z.shiftr_0_r, sublist_nil, app_nil_r. reflexivity.
    + assert (0 <= le_value (tl done) < 4294967296)
        by (apply le_value_small;
            [ apply bytes_tl; exact Bd | rewrite Zlength_tl by lia; lia ]).
      rep_lia.
Qed.
