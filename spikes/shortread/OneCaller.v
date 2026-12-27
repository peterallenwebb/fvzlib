(** * Both halves of obligation 14, of one caller

    [CallGives.v] proves that a zlib stream comes to its end for the
    loop [zgives], which goes on after any call that stops for want of
    room or of input.  [CallAny.v] proves the bound for any input for
    the loop [zok], the design's caller, which goes on only after a
    call that has taken a byte or written one.  Here the first is
    proven of [zok] too.  So both halves of the design's obligation 14
    are of one caller.

    - [decoded_ok]: where the Milestone 2 decoder decodes the bytes
      given, [zok] comes to the end of the stream within the bytes of
      the stream, and the bytes of data, and one call, with the data
      written and the bytes after the stream left with the caller.
    - [valid_stream_ok]: the same of a stream of the trusted text,
      [zlib_1_4_stream], with any bytes after it.

    The proofs are the collaborator's, from the review of the branch at
    766f394.  They stand on [step] and [took_within] of [CallGives.v]
    and [call_takes_or_writes] of [CallAny.v]. *)

From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued Adler32 ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne Needs CallTook CallRefuse CallEnds CallGives CallAny.
Import ListNotations.

Section OnStream.
  Local Abbreviation call := (call_slow zlib_checks as_zlib true).
  Variables cmf flg : Z.
  Variables rest data : list Z.
  Variable used : nat.
  Hypothesis Hh : header_ok cmf flg = true.
  Hypothesis Hd : fdict_set flg = false.
  Hypothesis D : inflate_as zlib_checks rest = Decoded data used.
  Hypothesis L4 : 4 <= length (skipn used rest).
  Hypothesis Ck : msb_first (firstn 4 (skipn used rest)) = update 1 data.

  Lemma still_input w U :
    inv zlib_checks cmf flg rest data used w U ->
    well_placed (fst w) /\ 0 < length U.
  Proof.
    destruct w as [[got|got|id| |got| |] c]; cbn [inv fst well_placed];
      try contradiction.
    - intros [_ [E L]]. apply (f_equal (@length Z)) in E.
      rewrite length_app in E. cbn [length] in E. lia.
    - intros (tb & T & F & E).
      pose proof (took_within zlib_checks zlib_1_4 zlib_checks_follow
                   zlib_checks_cover zlib_unambiguous c tb U data used T F
                   ltac:(now rewrite E)) as Wi.
      split; [exact I|]. rewrite length_skipn in L4.
      apply (f_equal (@length Z)) in E. rewrite length_app in E. lia.
    - intros [_ [E L]]. rewrite <- E, length_app in L4. split; [exact I|lia].
  Qed.

  Lemma ok_feed : forall gives w U,
    inv zlib_checks cmf flg rest data used w U ->
    Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
    CallGives.left rest data used w U < length gives ->
    exists n c',
      zok call data_s gives w U = (n, (ZEnd, c'), skipn (used + 4) rest) /\
      n <= S (CallGives.left rest data used w U) /\ data_s c' = data.
  Proof.
    induction gives as [|[g room] gives IH]; intros [p c] U V Pos Enough;
      [cbn in Enough; lia|].
    inversion Pos as [|? ? [Pg Pr] Pgives]; subst. cbn [fst snd] in *.
    cbn [zok].
    destruct (step zlib_checks zlib_1_4 zlib_checks_follow zlib_checks_cover
                zlib_unambiguous as_zlib true cmf flg rest data used Hh Hd D L4
                Ck g room _ _ V Pg Pr)
      as [[c' [tk [rm [Ec [Es Ed]]]]]
         |[stop [w' [tk [rm [Ec [St [V' Lt]]]]]]]];
      rewrite Ec; cbv beta iota.
    - exists 1, c'. rewrite Es. split; [reflexivity|]. split; [lia | exact Ed].
    - destruct (still_input _ _ V) as [Wp Lu].
      destruct (call_takes_or_writes zlib_checks as_zlib true p c _ _ _ _ _ _
                   Wp Pr Ec) as [_ [_ [_ [Full Wants]]]].
      assert (Did : (0 <? tk) ||
                    (length (data_s c) <? length (data_s (snd w'))) = true).
      { apply orb_true_iff. destruct St as [E|E].
        - right. apply Nat.ltb_lt. exact (Full E).
        - left. apply Nat.ltb_lt. rewrite (Wants E), length_firstn. lia. }
      cbn [length] in Enough.
      destruct (IH w' (skipn tk U) V' Pgives ltac:(lia))
        as [n [c2 [Z [N Ed]]]].
      exists (S n), c2. split; [|split; [lia|exact Ed]].
      destruct St as [->| ->]; cbn [snd]; now rewrite Did, Z.
  Qed.
End OnStream.

Theorem decoded_ok bytes data used gives :
  decode_zlib_as zlib_checks bytes = Zlib_decoded data used ->
  Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
  used + length data < length gives ->
  exists n c',
    zok (call_fast zlib_checks as_zlib true) data_f gives wrapped_start_f bytes
      = (n, (ZEnd, c'), skipn used bytes) /\
    n <= used + length data + 1 /\ data_f c' = data.
Proof.
  intros H Pos Enough. unfold decode_zlib_as in H.
  destruct (forallb is_byteb bytes); [|discriminate].
  destruct bytes as [|cmf [|flg rest]]; try discriminate.
  destruct (header_ok cmf flg) eqn:Hh; [|discriminate].
  destruct (fdict_set flg) eqn:Hd;
    [destruct (length rest <? 4); discriminate|].
  destruct (inflate_as zlib_checks rest) as [data0 used0| |] eqn:D;
    try discriminate.
  destruct (length (skipn used0 rest) <? 4) eqn:L4; [discriminate|].
  apply Nat.ltb_ge in L4.
  destruct (msb_first (firstn 4 (skipn used0 rest)) =? update 1 data0)%Z
    eqn:Ck; [|discriminate].
  apply Z.eqb_eq in Ck. inversion H; subst data0 used.
  destruct (ok_feed cmf flg rest data used0 Hh Hd D L4 Ck gives
    (ZHead [],shaped_start) (cmf :: flg :: rest) ltac:(cbn; repeat split; lia)
    Pos ltac:(cbn [CallGives.left length Nat.sub]; lia)) as [n [c [E [N W]]]].
  exists n, (shaped_fast c).
  change wrapped_start_f with (ZHead [], shaped_fast shaped_start).
  rewrite (zok_same (call_slow zlib_checks as_zlib true)
             (call_fast zlib_checks as_zlib true) data_s data_f shaped_fast
             (call_fast_same zlib_checks as_zlib true) data_f_same).
  rewrite E, data_f_same. split; [reflexivity|].
  split; [cbn [CallGives.left length Nat.sub] in N; lia | exact W].
Qed.

Corollary valid_stream_ok stream data more gives :
  zlib_1_4_stream stream data -> all_bytes more ->
  Forall (fun gr => 0 < fst gr /\ 0 < snd gr) gives ->
  length stream + length data < length gives ->
  exists n c',
    zok (call_fast zlib_checks as_zlib true) data_f gives wrapped_start_f
      (stream ++ more) = (n, (ZEnd, c'), more) /\
    n <= length stream + length data + 1 /\ data_f c' = data.
Proof.
  intros S M Pos Enough.
  pose proof (decode_zlib_as_complete zlib_checks zlib_1_4 stream data more
                zlib_checks_cover zlib_unambiguous S M) as D.
  destruct (decoded_ok _ _ _ gives D Pos Enough) as [n [c [Z [N Ed]]]].
  exists n, c. rewrite Z, skipn_app, skipn_all, Nat.sub_diag.
  split; [reflexivity|]. now split.
Qed.
