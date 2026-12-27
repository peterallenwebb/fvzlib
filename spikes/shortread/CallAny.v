(** * Any input: every call that goes on takes a byte or writes one

    [CallGives.v] bounds the calls for input that begins with a
    stream.  **Here the input is anything.**  Two facts about one
    call, whatever the bytes and whatever is kept:

    - a call that stops for want of room, and was given room, has
      written at least a byte;
    - a call that wants input has taken every byte it was given.

    So a caller that gives at least a byte while it has one, and room
    for at least a byte, makes at most as many calls as the bytes
    taken and the bytes written, and one.  The loop is written down:
    it stops at the end, a refusal or a request for a dictionary, and
    at a call that wants input when the caller has nothing left.

    Nothing here is trusted text, and nothing here is about zlib's
    C. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued Adler32 ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne CallEnds.
Import ListNotations.

(** ** The room of one call *)

Ltac room_leaf H Lw :=
  inversion H; subst; cbn [written fst snd];
  split; [exact Lw|]; split; [lia|]; first [discriminate | intros _; lia].

(** What the function with room writes is what its room goes down by,
    and it stops for want of room only with none left. *)
Lemma go_room_room how r : forall fuel p out pend far bits room
    stop k' bits' room',
  go_room how r fuel p out pend far bits room
  = Some (stop, k', bits', room') ->
  length (written k') + room' = length out + room /\ room' <= room /\
  (stop = RFull -> room' = 0).
Proof.
  induction fuel as [|f IH];
    intros p out pend far bits room stop k' bits' room' H;
    cbn [go_room] in H; cbv zeta in H;
    pose proof (Nat.le_min_l room (length pend)) as Kr;
    pose proof (Nat.le_min_r room (length pend)) as Kp;
    remember (Nat.min room (length pend)) as k eqn:Hk;
    assert (Lw : length (out ++ firstn k pend) + (room - k)
                 = length out + room)
      by (rewrite length_app, length_firstn; lia);
    (destruct (skipn k pend) as [|x pend1] eqn:Sk;
     [|apply (f_equal (@length Z)) in Sk; rewrite length_skipn in Sk;
       cbn [length] in Sk; room_leaf H Lw]);
    (destruct far;
     [destruct (room - k =? 0) eqn:R0;
      [apply Nat.eqb_eq in R0|]; room_leaf H Lw|]);
    (destruct (ended (p, out ++ firstn k pend)); [room_leaf H Lw|]);
    (destruct ((negb (reads_on r) || (stored_waits r && is_data p))
               && (room - k =? 0)) eqn:R0;
     [apply andb_prop in R0; destruct R0 as [_ R0];
      apply Nat.eqb_eq in R0; room_leaf H Lw|]);
    (destruct (item_z how (p, out ++ firstn k pend) bits)
       as [[[p1 out1] bits1]| |] eqn:It;
     [| room_leaf H Lw
      | destruct (far_waits r && (room - k =? 0)) eqn:R1;
        [apply andb_prop in R1; destruct R1 as [_ R1];
         apply Nat.eqb_eq in R1;
         destruct (far_back how (p, out ++ firstn k pend) bits)
           as [bits''|]|];
        room_leaf H Lw]).
  - discriminate.
  - destruct (IH _ _ _ _ _ _ _ _ _ _ H) as [A [B C]].
    split; [lia|]. split; [lia | exact C].
Qed.

(** The same of a call in the decided shape. *)
Lemma call_room how r exact c given room stop c' taken room' :
  call_slow how r exact c given room = Some (stop, c', taken, room') ->
  length (data_s c') + room' = length (data_s c) + room /\ room' <= room /\
  (stop = RFull -> room' = 0).
Proof.
  destruct c as [[k held] failed]. unfold call_slow, shaped_call.
  destruct failed.
  { intro H. inversion H; subst. split; [reflexivity|].
    split; [lia | discriminate]. }
  destruct (room_call how r k held given room)
    as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
  destruct k as [[[p out] pend] far]. unfold room_call in Un.
  apply go_room_room in Un. destruct Un as [A [B C]]. cbv zeta.
  destruct stop0; intro H; inversion H; subst; cbn [data_s written fst snd];
    cbn [written fst snd] in A;
    (split; [exact A|]); (split; [exact B|]);
    first [discriminate | exact C].
Qed.

Section Any.
  Variable how : checks.
  Variable r : rules.
  Variable exact : bool.

  Local Abbreviation call := (call_slow how r exact).
  Local Abbreviation W := (wrapped (C := shaped (K := kept_state))).

  (** The data written so far. *)
  Definition wdata (w : W) : list Z := data_s (snd w).
  Arguments wdata w /.

  Lemma check_part_any c got given room before stop (w' : W) taken room' :
    check_part data_s c got given room before
    = Some (stop, w', taken, room') ->
    snd w' = c /\ stop <> ZFull /\ well_placed (fst w').
  Proof.
    unfold check_part. destruct (fill 4 got given) as [got' n].
    destruct (length got' <? 4);
      [|destruct (msb_first got' =? update 1 (data_s c))%Z];
      intro H; inversion H; subst; cbn;
      (split; [reflexivity|]); (split; [discriminate | exact I]).
  Qed.

  Lemma id_part_any (c : shaped (K := kept_state)) got given room before
      stop (w' : W) taken room' :
    id_part c got given room before = Some (stop, w', taken, room') ->
    snd w' = c /\ stop <> ZFull /\ well_placed (fst w').
  Proof.
    unfold id_part. destruct (fill 4 got given) as [got' n].
    destruct (length got' <? 4);
      intro H; inversion H; subst; cbn;
      (split; [reflexivity|]); (split; [discriminate | exact I]).
  Qed.

  Lemma data_part_any c given room before stop (w' : W) taken room' :
    0 < room ->
    data_part call data_s c given room before
    = Some (stop, w', taken, room') ->
    length (data_s c) <= length (wdata w') /\
    (stop = ZFull -> length (data_s c) < length (wdata w')) /\
    well_placed (fst w').
  Proof.
    intro Pos. unfold data_part.
    destruct (call c given room) as [[[[st c1] tk] rm]|] eqn:Ec;
      [|discriminate].
    destruct (call_room _ _ _ _ _ _ _ _ _ _ Ec) as [A [B F]].
    destruct st.
    - intro H. apply check_part_any in H. destruct H as [E [NF Wp]].
      unfold wdata. rewrite E.
      split; [lia|]. split; [intro; contradiction | exact Wp].
    - intro H. inversion H; subst. cbn.
      split; [lia|]. split; [discriminate | exact I].
    - intro H. inversion H; subst. cbn.
      split; [lia|]. split; [discriminate | exact I].
    - intro H. inversion H; subst. cbn. specialize (F eq_refl).
      split; [lia|]. split; [intros _; lia | exact I].
  Qed.

  (** **One call, of any bytes, from any place.**  The data written
      does not go down.  A call that stops for want of room, given
      room, has written.  A call that wants input has taken every byte
      it was given, and takes no more than it was given. *)
  Theorem call_takes_or_writes p c given room stop (w' : W) taken room' :
    well_placed p -> 0 < room ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    well_placed (fst w') /\ taken <= length given /\
    length (data_s c) <= length (wdata w') /\
    (stop = ZFull -> length (data_s c) < length (wdata w')) /\
    (stop = ZWants -> taken = length given).
  Proof.
    intros Wp Pos H.
    assert (Tk : taken <= length given).
    { revert H. apply wrapped_takes; [| |exact Wp]; unfold call_slow; intros.
      - eapply takes_what_it_was_given; eassumption.
      - eapply wants_takes_all; eassumption. }
    assert (Wa : stop = ZWants -> taken = length given).
    { intros ->. revert H.
      apply wrapped_wants_takes_all; [| |exact Wp]; unfold call_slow; intros.
      - eapply takes_what_it_was_given; eassumption.
      - eapply wants_takes_all; eassumption. }
    assert (M : well_placed (fst w') /\
                length (data_s c) <= length (wdata w') /\
                (stop = ZFull -> length (data_s c) < length (wdata w'))).
    { destruct p as [got|got|id| |got| |]; cbn [wrapped_call] in H.
      - cbn [well_placed] in Wp. unfold head_part, fill in H.
        assert (S1 : forall st (w1 : W) t rm,
                   Some (ZWants, (ZHead (got ++ firstn (2 - length got) given),
                                  c),
                         length (firstn (2 - length got) given), room)
                   = Some (st, w1, t, rm) ->
                   length (got ++ firstn (2 - length got) given) < 2 ->
                   well_placed (fst w1) /\
                   length (data_s c) <= length (wdata w1) /\
                   (st = ZFull -> length (data_s c) < length (wdata w1))).
        { intros st w1 t rm E L. inversion E; subst. cbn.
          split; [exact L|]. split; [lia | discriminate]. }
        destruct (got ++ firstn (2 - length got) given)
          as [|cmf [|flg [|z l]]] eqn:Eg.
        + apply (S1 _ _ _ _ H). cbn. lia.
        + apply (S1 _ _ _ _ H). cbn. lia.
        + destruct (header_ok cmf flg).
          * destruct (fdict_set flg).
            -- apply id_part_any in H. destruct H as [E [NF Wp']].
               unfold wdata. rewrite E.
               split; [exact Wp'|]. split; [lia | intro; contradiction].
            -- apply (data_part_any _ _ _ _ _ _ _ _ Pos) in H.
               destruct H as [A [B Wp']].
               split; [exact Wp'|]. split; [exact A | exact B].
          * inversion H; subst. cbn.
            split; [exact I|]. split; [lia | discriminate].
        + exfalso. apply (f_equal (@length Z)) in Eg.
          rewrite length_app, length_firstn in Eg. cbn [length] in Eg. lia.
      - apply id_part_any in H. destruct H as [E [NF Wp']].
        unfold wdata. rewrite E.
        split; [exact Wp'|]. split; [lia | intro; contradiction].
      - inversion H; subst. cbn. split; [exact I|].
        split; [lia | discriminate].
      - apply (data_part_any _ _ _ _ _ _ _ _ Pos) in H.
        destruct H as [A [B Wp']].
        split; [exact Wp'|]. split; [exact A | exact B].
      - apply check_part_any in H. destruct H as [E [NF Wp']].
        unfold wdata. rewrite E.
        split; [exact Wp'|]. split; [lia | intro; contradiction].
      - inversion H; subst. cbn. split; [exact I|].
        split; [lia | discriminate].
      - inversion H; subst. cbn. split; [exact I|].
        split; [lia | discriminate]. }
    destruct M as [M1 [M2 M3]].
    split; [exact M1|]. split; [exact Tk|]. split; [exact M2|].
    split; [exact M3 | exact Wa].
  Qed.
End Any.

(** ** The caller's loop, for any input *)

Section Loop.
  Context {C : Type}.
  Variable call : C -> list Z -> nat -> option (rstop * C * nat * nat).
  Variable data_of : C -> list Z.

  (** As [zgives] of [CallGives.v], for input that may be no stream.
      The loop goes on after a call that stops for want of room, and
      after one that wants input while the caller has a byte left.  It
      stops at any other call.  It answers with the calls made, what
      is kept, and the bytes the caller has left. *)
  Fixpoint zany (gives : list (nat * nat)) (w : wrapped (C := C))
      (U : list Z) : nat * wrapped (C := C) * list Z :=
    match gives with
    | [] => (0, w, U)
    | (g, room) :: gives' =>
        match wrapped_call call data_of w (firstn g U) room with
        | Some (stop, w', taken, _) =>
            match stop, skipn taken U with
            | ZFull, U' | ZWants, (_ :: _) as U' =>
                let '(n, w2, U2) := zany gives' w' U' in (S n, w2, U2)
            | _, U' => (1, w', U')
            end
        | None => (1, w, U)
        end
    end.
End Loop.

Section Bound.
  Variable how : checks.
  Variable r : rules.
  Variable exact : bool.

  Local Abbreviation call := (call_slow how r exact).

  (** **The calls are at most the bytes taken, and the bytes written,
      and one.**  For any bytes, from any place, with at least a byte
      and room for at least a byte at every call. *)
  Theorem calls_within_taken_and_written : forall gives w U n w2 U2,
    well_placed (fst w) ->
    Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
    zany call data_s gives w U = (n, w2, U2) ->
    well_placed (fst w2) /\ length U2 <= length U /\
    length (wdata w) <= length (wdata w2) /\
    n + length U2 + length (wdata w)
    <= length U + length (wdata w2) + 1.
  Proof.
    induction gives as [|[g room] gives IH]; intros w U n w2 U2 Wp Pos H.
    { cbn in H. inversion H; subst. repeat split; [exact Wp|lia..]. }
    inversion Pos as [|? ? [Pg Pr] Pgives]; subst. cbn [fst snd] in *.
    cbn [zany] in H. destruct w as [p c]. cbn [fst] in Wp.
    destruct (wrapped_call call data_s (p, c) (firstn g U) room)
      as [[[[stop w'] taken] room']|] eqn:Ec.
    2:{ inversion H; subst. cbn [fst]. repeat split; [exact Wp|lia..]. }
    destruct (call_takes_or_writes how r exact _ _ _ _ _ _ _ _ Wp Pr Ec)
      as [Wp' [Tk [Mo [Fu Wa]]]].
    pose proof (length_firstn g U) as Lf.
    pose proof (length_skipn taken U) as Ls.
    unfold wdata in *. cbn [snd] in *.
    assert (Last : (1, w', skipn taken U) = (n, w2, U2) ->
                   well_placed (fst w2) /\ length U2 <= length U /\
                   length (data_s c) <= length (data_s (snd w2)) /\
                   n + length U2 + length (data_s c)
                   <= length U + length (data_s (snd w2)) + 1).
    { intro E. inversion E; subst. repeat split; [exact Wp'|lia..]. }
    assert (More : forall n1 w1 U1,
               zany call data_s gives w' (skipn taken U) = (n1, w1, U1) ->
               (S n1, w1, U1) = (n, w2, U2) ->
               1 <= taken + (length (data_s (snd w')) - length (data_s c)) ->
               well_placed (fst w2) /\ length U2 <= length U /\
               length (data_s c) <= length (data_s (snd w2)) /\
               n + length U2 + length (data_s c)
               <= length U + length (data_s (snd w2)) + 1).
    { intros n1 w1 U1 Z E Pr1. inversion E; subst.
      destruct (IH _ _ _ _ _ Wp' Pgives Z) as [A [B [D F]]].
      split; [exact A|]. lia. }
    destruct stop; try exact (Last H).
    - (* It wants input. *)
      specialize (Wa eq_refl).
      destruct (skipn taken U) as [|x U'] eqn:Eu; [exact (Last H)|].
      destruct (zany call data_s gives w' (x :: U')) as [[n1 w1] U1] eqn:Z.
      cbn [length] in Ls.
      apply (More _ _ _ eq_refl H). lia.
    - (* It stops for want of room. *)
      specialize (Fu eq_refl).
      destruct (zany call data_s gives w' (skipn taken U))
        as [[n1 w1] U1] eqn:Z.
      apply (More _ _ _ eq_refl H). lia.
  Qed.
End Bound.

(** ** The same of the fast function, which the trial runs *)

Section SameLoop.
  Context {C1 C2 : Type}.
  Variable call1 : C1 -> list Z -> nat -> option (rstop * C1 * nat * nat).
  Variable call2 : C2 -> list Z -> nat -> option (rstop * C2 * nat * nat).
  Variable data1 : C1 -> list Z.
  Variable data2 : C2 -> list Z.
  Variable f : C1 -> C2.
  Hypothesis call_same : forall c given room,
    call2 (f c) given room
    = option_map (fun '(s, c', t, rm) => (s, f c', t, rm))
        (call1 c given room).
  Hypothesis data_same : forall c, data2 (f c) = data1 c.

  Lemma zany_same gives : forall p c U,
    zany call2 data2 gives (p, f c) U
    = loop_same f (zany call1 data1 gives (p, c) U).
  Proof.
    induction gives as [|[g room] gives IH]; intros p c U; cbn [zany];
      [reflexivity|].
    rewrite (same_wrapped call1 call2 data1 data2 f call_same data_same).
    destruct (wrapped_call call1 data1 (p, c) (firstn g U) room)
      as [[[[s [p1 c1]] t] rm]|]; cbn [option_map answer_same];
      [|reflexivity].
    destruct s; try reflexivity.
    - destruct (skipn t U) as [|x U']; [reflexivity|]. rewrite IH.
      destruct (zany call1 data1 gives (p1, c1) (x :: U'))
        as [[n [p2 c2]] U2]; reflexivity.
    - rewrite IH.
      destruct (zany call1 data1 gives (p1, c1) (skipn t U))
        as [[n [p2 c2]] U2]; reflexivity.
  Qed.
End SameLoop.

(** **The function that the trial runs, from its start, on any
    bytes.**  With at least a byte and room for at least a byte at
    every call, the calls the loop makes are at most the bytes taken,
    and the bytes written, and one. *)
Theorem zlib_calls_within_taken_and_written_f exact gives U n w2 U2 :
  Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
  zany (call_fast zlib_checks as_zlib exact) data_f gives wrapped_start_f U
  = (n, w2, U2) ->
  length U2 <= length U /\
  n <= (length U - length U2) + length (data_f (snd w2)) + 1.
Proof.
  intros Pos H.
  change wrapped_start_f with (ZHead [], shaped_fast shaped_start) in H.
  rewrite (zany_same (call_slow zlib_checks as_zlib exact)
             (call_fast zlib_checks as_zlib exact) data_s data_f shaped_fast
             (call_fast_same zlib_checks as_zlib exact) data_f_same) in H.
  destruct (zany (call_slow zlib_checks as_zlib exact) data_s gives
              (ZHead [], shaped_start) U) as [[n1 [p1 c1]] U1] eqn:Z.
  cbn [loop_same] in H. inversion H; subst.
  destruct (calls_within_taken_and_written zlib_checks as_zlib exact gives
              (ZHead [], shaped_start) U n (p1, c1) U2
              ltac:(cbn; lia) Pos Z) as [_ [A [_ B]]].
  unfold wdata in B. cbn [snd] in B. cbn [snd]. rewrite data_f_same.
  change (length (data_s shaped_start)) with 0 in B. lia.
Qed.

(** ** Three runs

    Run by Rocq's kernel.  Each shows the calls made, where the
    wrapper is, the bytes left with the caller, and the bytes
    written. *)
Definition seen (x : nat * wrapped (C := shaped (K := fkept)) * list Z)
  : nat * zplace * list Z * nat :=
  (fst (fst x), fst (snd (fst x)), snd x,
   length (data_f (snd (snd (fst x))))).

(** A header and a block of a kind there is none of, a byte at a time:
    three calls, and a refusal. *)
Example no_stream_in_three_calls :
  seen (zany (call_fast zlib_checks as_zlib true) data_f (repeat (1, 1) 32)
          wrapped_start_f [120; 156; 7]%Z)
  = (3, ZBad, [], 0).
Proof. vm_compute. reflexivity. Qed.

(** The first five bytes of the stream of twenty-one letters, a byte
    at a time: five calls, one letter written, and the caller has
    nothing left to give. *)
Example a_stream_cut_short_in_five_calls :
  seen (zany (call_fast zlib_checks as_zlib true) data_f (repeat (1, 1) 32)
          wrapped_start_f (firstn 5 of_21_a))
  = (5, ZBody, [], 1).
Proof. vm_compute. reflexivity. Qed.

(** That stream with a wrong check value and a byte after it, two
    bytes at a time with room for three: ten calls, the letters
    written, a refusal, and the byte after left. *)
Example a_wrong_check_in_ten_calls :
  seen (zany (call_fast zlib_checks as_zlib true) data_f (repeat (2, 3) 32)
          wrapped_start_f
          [120; 156; 115; 196; 6; 0; 58; 188; 5; 87; 9]%Z)
  = (10, ZBad, [9]%Z, 21).
Proof. vm_compute. reflexivity. Qed.

(** ** The design's caller, word for word

    The caller of the design's obligation 14 stops at any return but
    [Z_OK].  zlib returns [Z_OK] from a call that goes on and has taken
    a byte or written one, and says that a call could do nothing where
    it has done neither.  [zok] is that caller: it goes on after a call
    that stops for want of room or of input **and has taken a byte or
    written one.** *)

Section LoopOk.
  Context {C : Type}.
  Variable call : C -> list Z -> nat -> option (rstop * C * nat * nat).
  Variable data_of : C -> list Z.

  Fixpoint zok (gives : list (nat * nat)) (w : wrapped (C := C))
      (U : list Z) : nat * wrapped (C := C) * list Z :=
    match gives with
    | [] => (0, w, U)
    | (g, room) :: gives' =>
        match wrapped_call call data_of w (firstn g U) room with
        | Some (stop, w', taken, _) =>
            let did := (0 <? taken)
                       || (length (data_of (snd w))
                           <? length (data_of (snd w'))) in
            match stop with
            | ZFull | ZWants =>
                if did then
                  let '(n, w2, U2) := zok gives' w' (skipn taken U) in
                  (S n, w2, U2)
                else (1, w', skipn taken U)
            | _ => (1, w', skipn taken U)
            end
        | None => (1, w, U)
        end
    end.
End LoopOk.

Section BoundOk.
  Variable how : checks.
  Variable r : rules.
  Variable exact : bool.

  Local Abbreviation call := (call_slow how r exact).

  (** **A call that goes on and could do nothing was given nothing.**
      Given room for a byte: a call that stops for want of room or of
      input, and has taken no byte and written none, was given no
      byte, and it wants input.  So the design's caller, which gives a
      byte while it has one, stops for such a call only when it has
      nothing left to give. *)
  Theorem nothing_done_only_with_nothing_given p c given room stop
      (w' : wrapped (C := shaped (K := kept_state))) taken room' :
    0 < room -> well_placed p ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    stop = ZFull \/ stop = ZWants ->
    taken = 0 -> length (wdata w') = length (data_s c) ->
    given = [] /\ stop = ZWants.
  Proof.
    intros Pos Wp H St T0 Same.
    destruct (call_takes_or_writes how r exact _ _ _ _ _ _ _ _ Wp Pos H)
      as [_ [_ [_ [Fu Wa]]]].
    destruct St as [-> | ->]; [specialize (Fu eq_refl); lia|].
    specialize (Wa eq_refl). split; [|reflexivity].
    destruct given; [reflexivity | cbn [length] in Wa; lia].
  Qed.

  (** **The second half of obligation 14, of the function:** for any
      bytes, from any place, the calls the design's caller makes are at
      most the bytes taken, and the bytes written, and one. *)
  Theorem ok_calls_within_taken_and_written : forall gives w U n w2 U2,
    well_placed (fst w) ->
    Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
    zok call data_s gives w U = (n, w2, U2) ->
    well_placed (fst w2) /\ length U2 <= length U /\
    length (wdata w) <= length (wdata w2) /\
    n + length U2 + length (wdata w) <= length U + length (wdata w2) + 1.
  Proof.
    induction gives as [|[g room] gives IH]; intros w U n w2 U2 Wp Pos H.
    { cbn in H. inversion H; subst. repeat split; [exact Wp|lia..]. }
    inversion Pos as [|? ? [Pg Pr] Pgives]; subst. cbn [fst snd] in *.
    cbn [zok] in H. destruct w as [p c]. cbn [fst] in Wp.
    destruct (wrapped_call call data_s (p, c) (firstn g U) room)
      as [[[[stop w'] taken] room']|] eqn:Ec.
    2:{ inversion H; subst. cbn [fst]. repeat split; [exact Wp|lia..]. }
    destruct (call_takes_or_writes how r exact _ _ _ _ _ _ _ _ Wp Pr Ec)
      as [Wp' [Tk [Mo [_ _]]]].
    pose proof (length_firstn g U) as Lf.
    pose proof (length_skipn taken U) as Ls.
    unfold wdata in *. cbn [snd] in *. cbv zeta in H.
    assert (Last : (1, w', skipn taken U) = (n, w2, U2) ->
                   well_placed (fst w2) /\ length U2 <= length U /\
                   length (data_s c) <= length (data_s (snd w2)) /\
                   n + length U2 + length (data_s c)
                   <= length U + length (data_s (snd w2)) + 1).
    { intro E. inversion E; subst. repeat split; [exact Wp'|lia..]. }
    assert (More :
              ((0 <? taken)
               || (length (data_s c) <? length (data_s (snd w'))) = true) ->
              (let '(n1, w1, U1) := zok call data_s gives w' (skipn taken U)
               in (S n1, w1, U1)) = (n, w2, U2) ->
              well_placed (fst w2) /\ length U2 <= length U /\
              length (data_s c) <= length (data_s (snd w2)) /\
              n + length U2 + length (data_s c)
              <= length U + length (data_s (snd w2)) + 1).
    { intros Did E.
      destruct (zok call data_s gives w' (skipn taken U))
        as [[n1 w1] U1] eqn:Z. inversion E; subst.
      destruct (IH _ _ _ _ _ Wp' Pgives Z) as [A [B [D F]]].
      split; [exact A|].
      apply orb_prop in Did.
      destruct Did as [Did|Did];
        [apply Nat.ltb_lt in Did | apply Nat.ltb_lt in Did]; lia. }
    destruct stop; try exact (Last H);
      (destruct ((0 <? taken)
                 || (length (data_s c) <? length (data_s (snd w')))) eqn:Did;
       [exact (More eq_refl H) | exact (Last H)]).
  Qed.
End BoundOk.

Section SameLoopOk.
  Context {C1 C2 : Type}.
  Variable call1 : C1 -> list Z -> nat -> option (rstop * C1 * nat * nat).
  Variable call2 : C2 -> list Z -> nat -> option (rstop * C2 * nat * nat).
  Variable data1 : C1 -> list Z.
  Variable data2 : C2 -> list Z.
  Variable f : C1 -> C2.
  Hypothesis call_same : forall c given room,
    call2 (f c) given room
    = option_map (fun '(s, c', t, rm) => (s, f c', t, rm))
        (call1 c given room).
  Hypothesis data_same : forall c, data2 (f c) = data1 c.

  Lemma zok_same gives : forall p c U,
    zok call2 data2 gives (p, f c) U
    = loop_same f (zok call1 data1 gives (p, c) U).
  Proof.
    induction gives as [|[g room] gives IH]; intros p c U; cbn [zok];
      [reflexivity|].
    rewrite (same_wrapped call1 call2 data1 data2 f call_same data_same).
    destruct (wrapped_call call1 data1 (p, c) (firstn g U) room)
      as [[[[s [p1 c1]] t] rm]|]; cbn [option_map answer_same];
      [|reflexivity].
    cbn [snd]. rewrite !data_same.
    destruct s; try reflexivity;
      (destruct ((0 <? t) || (length (data1 c) <? length (data1 c1)));
       [|reflexivity]);
      rewrite IH;
      destruct (zok call1 data1 gives (p1, c1) (skipn t U))
        as [[n [p2 c2]] U2]; reflexivity.
  Qed.
End SameLoopOk.

(** **The function that the trial runs, from its start, on any
    bytes.**  The calls the design's caller makes are at most the
    bytes taken, and the bytes written, and one. *)
Theorem zlib_ok_calls_within_taken_and_written_f exact gives U n w2 U2 :
  Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
  zok (call_fast zlib_checks as_zlib exact) data_f gives wrapped_start_f U
  = (n, w2, U2) ->
  length U2 <= length U /\
  n <= (length U - length U2) + length (data_f (snd w2)) + 1.
Proof.
  intros Pos H.
  change wrapped_start_f with (ZHead [], shaped_fast shaped_start) in H.
  rewrite (zok_same (call_slow zlib_checks as_zlib exact)
             (call_fast zlib_checks as_zlib exact) data_s data_f shaped_fast
             (call_fast_same zlib_checks as_zlib exact) data_f_same) in H.
  destruct (zok (call_slow zlib_checks as_zlib exact) data_s gives
              (ZHead [], shaped_start) U) as [[n1 [p1 c1]] U1] eqn:Z.
  cbn [loop_same] in H. inversion H; subst.
  destruct (ok_calls_within_taken_and_written zlib_checks as_zlib exact gives
              (ZHead [], shaped_start) U n (p1, c1) U2
              ltac:(cbn; lia) Pos Z) as [_ [A [_ B]]].
  unfold wdata in B. cbn [snd] in B. cbn [snd]. rewrite data_f_same.
  change (length (data_s shaped_start)) with 0 in B. lia.
Qed.

(** The stream cut short of the run above, by the design's caller: it
    makes the five calls, and one more with nothing, which can do
    nothing. *)
Example a_stream_cut_short_in_six_calls :
  seen (zok (call_fast zlib_checks as_zlib true) data_f (repeat (1, 1) 32)
          wrapped_start_f (firstn 5 of_21_a))
  = (6, ZBody, [], 1).
Proof. vm_compute. reflexivity. Qed.

(** **What the loop answers does not say why it stopped.**  Of the same
    five bytes: the first schedule runs out after a call that did
    something, and in the second the last call can do nothing.  The
    answers are the same.  So the bound above is a bound on the calls
    of any schedule, and not by itself that the caller comes to a
    stop.  From the collaborator's review. *)
Example a_schedule_that_ran_out_looks_the_same :
  let run gives :=
    seen (zok (call_fast zlib_checks as_zlib true) data_f gives
            wrapped_start_f (firstn 5 of_21_a)) in
  (run [(2, 1); (3, 1)], run [(5, 1); (1, 1)])
  = ((2, ZBody, [], 1), (2, ZBody, [], 1)).
Proof. vm_compute. reflexivity. Qed.
