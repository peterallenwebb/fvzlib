(** * A stream given whole comes to its end, in the decided shape

    [CallTook.v] proves that an end the calls report is right.  **Here
    that the calls come to it,** for a caller that has the whole stream
    in hand, as [uncompress] has: it gives the bytes it has, with room
    for at least one byte, and after a call that stops for want of room
    it gives the bytes that call did not take, with new room.

    Given a zlib stream with any bytes after it, the loop ends with a
    call that says the stream has ended.  It makes at most one call
    more than the data has bytes.  The data written is the stream's,
    and **the bytes left with the caller are exactly the bytes after
    the stream.**

    The progress is that of the function underneath, [call_on_way] of
    [RoomPieces.v], carried to the shape of [Call.v] and through the
    header and the check value of [ZCall.v].  Nothing here is trusted
    text, and nothing here is about zlib's C.  A stream that comes in
    pieces is not in this file. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued Adler32 ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd RoomProgress RoomPieces
  Fast FastRoom Call CallEnd ZCall ZCallOne Needs CallTook.
Import ListNotations.

(** ** The caller's loop *)

Section Loop.
  Context {C : Type}.
  Variable call : C -> list Z -> nat -> option (rstop * C * nat * nat).
  Variable data_of : C -> list Z.

  (** [rooms] is the room for each call, and bounds the calls.  [U] is
      the bytes the caller has.  After a call that stops for want of
      room, the next is given the bytes that call did not take.  A call
      that wants input, refuses, asks for a dictionary or does not
      answer ends the loop with nothing: the caller has no more to
      give.  It answers with the number of calls made, what is kept,
      and the bytes the last call did not take. *)
  Fixpoint zfeed (rooms : list nat) (w : wrapped (C := C)) (U : list Z)
    : option (nat * wrapped (C := C) * list Z) :=
    match rooms with
    | [] => None
    | room :: rooms' =>
        match wrapped_call call data_of w U room with
        | Some (ZDone, w', taken, _) => Some (1, w', skipn taken U)
        | Some (ZFull, w', taken, _) =>
            match zfeed rooms' w' (skipn taken U) with
            | Some (n, w2, U2) => Some (S n, w2, U2)
            | None => None
            end
        | _ => None
        end
    end.
End Loop.

Section Ends.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.
  Variable exact : bool.

  Local Abbreviation reads := (Resume.reads ended (item how)).
  Local Abbreviation call := (call_slow how r exact).

  Definition not_far (c : shaped (K := kept_state)) : Prop :=
    let '(k, _, _) := c in passed_far k = false.

  (** One call of the function for the data, on the way to the end of
      a Deflate stream that the caller has whole: it ends the stream,
      or stops for want of room having written more. *)
  Lemma shaped_on_way c Tb U room data used :
    took how c Tb -> not_far c ->
    inflate_as how (Tb ++ U) = Decoded data used ->
    0 < room ->
    exists stop c' taken room',
      call c U room = Some (stop, c', taken, room') /\
      (stop = RDone \/ stop = RFull) /\
      not_far c' /\
      (stop = RFull -> length (data_s c) < length (data_s c')) /\
      length (data_s c') <= length data.
  Proof.
    destruct c as [[k held] failed]. intros Tk Far D Pos.
    destruct Tk as [Ef [F Tk]]. subst failed. cbn [not_far] in Far.
    destruct (Tk Far) as [R _].
    assert (Hb : forallb is_byteb (Tb ++ U) = true).
    { unfold inflate_as in D.
      destruct (forallb is_byteb (Tb ++ U)); [reflexivity | discriminate]. }
    pose proof (whole_agrees how rd Hfollows Hun _ Hb) as W.
    rewrite D in W. destruct W as [rest0 [[R0 St] _]]. cbn [stopped] in St.
    rewrite bits_of_bytes_app in R0.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes U) Logic.I
                  (whole_bytes U) R) as R'.
    assert (G : good (place_of k, all_data k))
      by exact (reads_good good ended (item how)
                  (item_good how rd Hfollows Hun) (Block, []) _ _ _
                  Logic.I R).
    assert (X : reads (place_of k, all_data k) (held ++ bits_of_bytes U)
                  (End, data) rest0).
    { destruct (reads_either _ _ _ _ _ _ _ _ R' R0) as [X|X]; [exact X|].
      inversion X as [|? ? sa ba ? ? En' It' R2]; subst.
      - constructor.
      - rewrite St in En'. discriminate. }
    apply (reads_to_end_z how) in X; [|exact St].
    assert (OW : on_way how (place_of k) (all_data k)
                   (held ++ bits_of_bytes U) [] data).
    { split; [reflexivity|]. rewrite app_nil_r.
      split; [exact G | now exists rest0]. }
    destruct (call_on_way how rd Hfollows Hun r k held U room [] data Far OW)
      as [stop' [s' [held' [room' [Un [St' [_ [Far' [OW' [Len _]]]]]]]]]].
    pose proof (to_end_within how _ _ _ _ (proj2 OW')) as In.
    unfold all_data in In. rewrite length_app in In.
    assert (St2 : stop' = RDone \/ (stop' = RFull /\ room' = 0)).
    { destruct St' as [E|[E|[_ E]]]; [now left | now right|].
      exfalso. now apply E. }
    unfold call_slow, shaped_call. rewrite Un. cbv zeta.
    destruct St2 as [->|[-> ->]].
    - eexists RDone, _, _, _. split; [reflexivity|].
      split; [now left|]. split; [exact Far'|].
      split; [discriminate|]. cbn [data_s]. lia.
    - eexists RFull, _, _, _. split; [reflexivity|].
      split; [now right|]. split; [exact Far'|].
      split; [intros _; cbn [data_s]; lia|]. cbn [data_s]. lia.
  Qed.

  (** The data part of a call of the wrapper, the same way: it ends the
      zlib stream, the check value read in the same call, or it stops
      for want of room having written more. *)
  Lemma data_part_on_way c Tb U room before data used :
    took how c Tb -> not_far c ->
    inflate_as how (Tb ++ U) = Decoded data used ->
    4 <= length (skipn used (Tb ++ U)) ->
    msb_first (firstn 4 (skipn used (Tb ++ U))) = update 1 data ->
    0 < room ->
    (exists c' tk room',
       data_part call data_s c U room before
       = Some (ZDone, (ZEnd, c'), before + tk + 4, room') /\
       used = length Tb + tk /\ tk + 4 <= length U /\ data_s c' = data)
    \/
    (exists c' tk room',
       data_part call data_s c U room before
       = Some (ZFull, (ZBody, c'), before + tk, room') /\
       took how c' (Tb ++ firstn tk U) /\ not_far c' /\
       length (data_s c) < length (data_s c') /\
       length (data_s c') <= length data).
  Proof.
    intros Tk Far D L4 Ck Pos.
    destruct (shaped_on_way c Tb U room data used Tk Far D Pos)
      as [stop [c' [tk [room' [E [St [Far' [Gr Le]]]]]]]].
    assert (Hb : forallb is_byteb (Tb ++ U) = true).
    { unfold inflate_as in D.
      destruct (forallb is_byteb (Tb ++ U)); [reflexivity | discriminate]. }
    pose proof (takes_what_it_was_given _ _ _ _ _ _ _ _ _ _ E) as Tl.
    unfold data_part. rewrite E.
    destruct St as [->| ->].
    - left.
      pose proof (took_end how rd Hfollows Hcovers Hun r exact _ _ _ _ _ _ _
                    Tk E) as En.
      assert (Sp : (Tb ++ firstn tk U) ++ skipn tk U = Tb ++ U)
        by (now rewrite <- app_assoc, firstn_skipn).
      specialize (En (skipn tk U)). rewrite Sp in En.
      specialize (En Hb). rewrite D in En. inversion En as [[Ed Eu]].
      rewrite length_app, length_firstn in Eu.
      rewrite (Nat.min_l _ _ Tl) in Eu.
      assert (Sk : skipn used (Tb ++ U) = skipn tk U).
      { rewrite Eu, skipn_app.
        rewrite skipn_all2 by lia.
        replace (length Tb + tk - length Tb) with tk by lia. reflexivity. }
      rewrite Sk in L4, Ck.
      exists c', tk, room'. unfold check_part, fill. cbn [length Nat.sub app].
      assert (Ln : length (firstn 4 (skipn tk U)) = 4)
        by (rewrite length_firstn; lia).
      rewrite Ln. cbn [Nat.ltb Nat.leb].
      rewrite Ck, <- Ed, Z.eqb_refl.
      split; [reflexivity|].
      split; [first [exact Eu | rewrite length_app, length_firstn; lia]|].
      rewrite length_skipn in L4. split; [lia | reflexivity].
    - right. exists c', tk, room'. split; [reflexivity|].
      split; [|split; [exact Far' | split; [exact (Gr eq_refl) | exact Le]]].
      exact (took_kept how rd Hfollows Hcovers Hun r exact _ _ _ _ _ _ _ _
               Tk E ltac:(discriminate)).
  Qed.

  (** The loop, from the Deflate data on. *)
  Lemma body_feed : forall rooms c Tb U data used,
    took how c Tb -> not_far c ->
    inflate_as how (Tb ++ U) = Decoded data used ->
    4 <= length (skipn used (Tb ++ U)) ->
    msb_first (firstn 4 (skipn used (Tb ++ U))) = update 1 data ->
    Forall (fun room => 0 < room) rooms ->
    length data - length (data_s c) < length rooms ->
    exists n c',
      zfeed call data_s rooms (ZBody, c) U
      = Some (n, (ZEnd, c'), skipn (used + 4) (Tb ++ U)) /\
      n <= S (length data - length (data_s c)) /\ data_s c' = data.
  Proof.
    induction rooms as [|room rooms IH];
      intros c Tb U data used Tk Far D L4 Ck Pos Enough;
      [cbn in Enough; lia|].
    inversion Pos as [|? ? Proom Prooms]; subst.
    cbn [zfeed wrapped_call].
    destruct (data_part_on_way c Tb U room 0 data used Tk Far D L4 Ck Proom)
      as [[c' [tk [room' [E [Eu [Tl Ed]]]]]]
         |[c' [tk [room' [E [Tk' [Far' [Gr Le]]]]]]]];
      rewrite E.
    - exists 1, c'. split; [|split; [lia | exact Ed]].
      f_equal. f_equal. cbn [Nat.add]. rewrite Eu, skipn_app.
      rewrite (skipn_all2 Tb) by lia. cbn [app].
      now replace (length Tb + tk + 4 - length Tb) with (tk + 4) by lia.
    - cbn [Nat.add].
      assert (Sp : (Tb ++ firstn tk U) ++ skipn tk U = Tb ++ U)
        by (now rewrite <- app_assoc, firstn_skipn).
      cbn [length] in Enough.
      destruct (IH c' (Tb ++ firstn tk U) (skipn tk U) data used Tk' Far'
                  ltac:(now rewrite Sp) ltac:(now rewrite Sp)
                  ltac:(now rewrite Sp) Prooms ltac:(lia))
        as [n [c2 [Z [N Ed]]]].
      rewrite Z, Sp. exists (S n), c2. split; [reflexivity|].
      split; [lia | exact Ed].
  Qed.

  (** **A zlib stream given whole comes to its end.**  Bytes that the
      Milestone 2 decoder decodes as a zlib stream of [data], using
      [used] of them.  The caller gives them all, with room for at
      least one byte at every call, and after a call that stops for
      want of room gives what that call did not take.  Within one call
      more than [data] has bytes, a call says the stream has ended.
      The data written is [data], and the bytes left with the caller
      are those after the stream. *)
  Theorem whole_stream_comes_to_end bytes data used rooms :
    decode_zlib_as how bytes = Zlib_decoded data used ->
    Forall (fun room => 0 < room) rooms ->
    length data < length rooms ->
    exists n c',
      zfeed call data_s rooms (ZHead [], shaped_start) bytes
      = Some (n, (ZEnd, c'), skipn used bytes) /\
      n <= S (length data) /\ data_s c' = data.
  Proof.
    intros H Pos Enough. unfold decode_zlib_as in H.
    destruct (forallb is_byteb bytes) eqn:Hb; [|discriminate].
    destruct bytes as [|cmf [|flg rest]]; try discriminate.
    destruct (header_ok cmf flg) eqn:Hh; [|discriminate].
    destruct (fdict_set flg) eqn:Hd;
      [destruct (length rest <? 4); discriminate|].
    destruct (inflate_as how rest) as [data0 used0| |] eqn:D;
      try discriminate.
    destruct (length (skipn used0 rest) <? 4) eqn:L4; [discriminate|].
    apply Nat.ltb_ge in L4.
    destruct (msb_first (firstn 4 (skipn used0 rest)) =? update 1 data0)%Z
      eqn:Ck; [|discriminate].
    apply Z.eqb_eq in Ck. inversion H; subst data0 used. clear H.
    destruct rooms as [|room rooms]; [cbn in Enough; lia|].
    inversion Pos as [|? ? Proom Prooms]; subst.
    cbn [zfeed wrapped_call]. unfold head_part, fill.
    cbn [length Nat.sub firstn app skipn]. rewrite Hh, Hd.
    destruct (data_part_on_way shaped_start [] rest room 2 data used0
                (took_start how) eq_refl D L4 Ck Proom)
      as [[c' [tk [room' [E [Eu [Tl Ed]]]]]]
         |[c' [tk [room' [E [Tk' [Far' [Gr Le]]]]]]]];
      rewrite E.
    - exists 1, c'. split; [|split; [lia | exact Ed]].
      cbn [length Nat.add] in Eu. subst used0.
      reflexivity.
    - cbn [length] in Enough.
      replace (2 + tk) with (S (S tk)) by lia. cbn [skipn].
      destruct (body_feed rooms c' ([] ++ firstn tk rest) (skipn tk rest)
                  data used0 Tk' Far'
                  ltac:(cbn [app]; now rewrite firstn_skipn)
                  ltac:(cbn [app]; now rewrite firstn_skipn)
                  ltac:(cbn [app]; now rewrite firstn_skipn)
                  Prooms ltac:(lia))
        as [n [c2 [Z [N Ed]]]].
      rewrite Z. cbn [app]. rewrite firstn_skipn.
      exists (S n), c2. split; [|split; [lia | exact Ed]].
      reflexivity.
  Qed.
End Ends.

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

  Definition loop_same (a : nat * wrapped (C := C1) * list Z)
    : nat * wrapped (C := C2) * list Z :=
    let '(n, (p, c), U) := a in (n, (p, f c), U).

  Lemma zfeed_same rooms : forall p c U,
    zfeed call2 data2 rooms (p, f c) U
    = option_map loop_same (zfeed call1 data1 rooms (p, c) U).
  Proof.
    induction rooms as [|room rooms IH]; intros p c U; cbn [zfeed];
      [reflexivity|].
    rewrite (same_wrapped call1 call2 data1 data2 f call_same data_same).
    destruct (wrapped_call call1 data1 (p, c) U room)
      as [[[[s [p1 c1]] t] rm]|]; cbn [option_map answer_same];
      [|reflexivity].
    destruct s; try reflexivity.
    rewrite IH.
    destruct (zfeed call1 data1 rooms (p1, c1) (skipn t U))
      as [[[n [p2 c2]] U2]|]; reflexivity.
  Qed.
End SameLoop.

(** **The function that the trial runs.**  Bytes that the Milestone 2
    decoder decodes as a zlib stream of [data], using [used] of them,
    by zlib's reading of Deflate.  The caller's loop, with room for at
    least one byte at every call, ends the stream within one call more
    than [data] has bytes.  The data written is [data], and the bytes
    left with the caller are those after the stream. *)
Theorem zlib_whole_stream_comes_to_end_f exact bytes data used rooms :
  decode_zlib_as zlib_checks bytes = Zlib_decoded data used ->
  Forall (fun room => 0 < room) rooms ->
  length data < length rooms ->
  exists n c',
    zfeed (call_fast zlib_checks as_zlib exact) data_f rooms wrapped_start_f
      bytes
    = Some (n, (ZEnd, c'), skipn used bytes) /\
    n <= S (length data) /\ data_f c' = data.
Proof.
  intros H Pos Enough.
  destruct (whole_stream_comes_to_end zlib_checks zlib_1_4 zlib_checks_follow
              zlib_checks_cover zlib_unambiguous as_zlib exact bytes data used
              rooms H Pos Enough) as [n [c1 [Z [N Ed]]]].
  exists n, (shaped_fast c1).
  change wrapped_start_f with (ZHead [], shaped_fast shaped_start).
  rewrite (zfeed_same (call_slow zlib_checks as_zlib exact)
             (call_fast zlib_checks as_zlib exact) data_s data_f shaped_fast
             (call_fast_same zlib_checks as_zlib exact) data_f_same).
  rewrite Z. cbn [option_map loop_same].
  split; [reflexivity|]. split; [exact N | now rewrite data_f_same].
Qed.

(** The same by the specification's relation.  **A zlib stream, as
    [zlib_1_4_stream] of the trusted text says what one is, with any
    bytes after it:** the loop ends the stream within one call more
    than its data has bytes, the data written is the stream's, and the
    bytes left with the caller are exactly the bytes after the
    stream. *)
Corollary a_zlib_stream_comes_to_end exact stream data more rooms :
  zlib_1_4_stream stream data -> all_bytes more ->
  Forall (fun room => 0 < room) rooms ->
  length data < length rooms ->
  exists n c',
    zfeed (call_fast zlib_checks as_zlib exact) data_f rooms wrapped_start_f
      (stream ++ more)
    = Some (n, (ZEnd, c'), more) /\
    n <= S (length data) /\ data_f c' = data.
Proof.
  intros S M Pos Enough.
  pose proof (decode_zlib_as_complete zlib_checks zlib_1_4 stream data more
                zlib_checks_cover zlib_unambiguous S M) as D.
  destruct (zlib_whole_stream_comes_to_end_f exact _ _ _ rooms D Pos Enough)
    as [n [c' [Z [N Ed]]]].
  exists n, c'. split; [|split; assumption].
  rewrite Z, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(** ** A run

    Run by Rocq's kernel: a zlib stream of twenty-one letters "A", with
    two bytes after it, and room for one byte and then four at a time.
    The loop makes six calls, writes the letters, and leaves the two
    bytes. *)
Definition of_21_a : list Z := [120; 156; 115; 196; 6; 0; 58; 188; 5; 86]%Z.

Example twenty_one_letters_in_six_calls :
  option_map (fun x => (fst (fst x), fst (snd (fst x)), snd x,
                        data_f (snd (snd (fst x)))))
    (zfeed (call_fast zlib_checks as_zlib true) data_f [1; 4; 4; 4; 4; 4; 4]
       wrapped_start_f (of_21_a ++ [7; 7]%Z))
  = Some (6, ZEnd, [7; 7]%Z, repeat 65%Z 21).
Proof. vm_compute. reflexivity. Qed.
