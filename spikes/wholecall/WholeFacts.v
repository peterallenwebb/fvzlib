(** * Facts about one call of the function under the whole call

    What [WholeMeets.v] needs of the functions of [Call.v] and
    [ZCall.v] and does not find proven: that a call only adds to the
    data, and how much; where a call leaves the stream; how many bytes
    are taken at each place in the header; and that nothing is written
    there. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne CallAny.
Import ListNotations.

Ltac ext_leaf H :=
  inversion H; subst; cbn [written fst snd]; eexists; reflexivity.

(** The function with room only adds to what is written. *)
Lemma go_room_extends how r : forall fuel p out pend far bits room
    stop k' bits' room',
  go_room how r fuel p out pend far bits room
  = Some (stop, k', bits', room') ->
  exists more, written k' = out ++ more.
Proof.
  induction fuel as [|f IH];
    intros p out pend far bits room stop k' bits' room' H;
    cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk;
    (destruct (skipn k pend) as [|x pend1] eqn:Sk; [|ext_leaf H]);
    (destruct far; [destruct (room - k =? 0); ext_leaf H|]);
    (destruct (ended (p, out ++ firstn k pend)); [ext_leaf H|]);
    (destruct ((negb (reads_on r) || (stored_waits r && is_data p))
               && (room - k =? 0)); [ext_leaf H|]);
    (destruct (item_z how (p, out ++ firstn k pend) bits)
       as [[[p1 out1] bits1]| |] eqn:It;
     [| ext_leaf H
      | destruct (far_waits r && (room - k =? 0));
        [destruct (far_back how (p, out ++ firstn k pend) bits)
           as [bits''|]|];
        ext_leaf H]).
  - discriminate.
  - destruct (IH _ _ _ _ _ _ _ _ _ _ H) as [more E].
    exists (firstn k pend ++ more). now rewrite E, app_assoc.
Qed.

(** The same of a call in the decided shape. *)
Lemma call_extends how r exact c given room stop c' taken room' :
  call_slow how r exact c given room = Some (stop, c', taken, room') ->
  exists more, data_s c' = data_s c ++ more.
Proof.
  destruct c as [[k held] failed]. unfold call_slow, shaped_call.
  destruct failed.
  { intro H. inversion H; subst. exists []. now rewrite app_nil_r. }
  destruct (room_call how r k held given room)
    as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
  destruct k as [[[p out] pend] far]. unfold room_call in Un.
  apply go_room_extends in Un. destruct Un as [more E]. cbv zeta.
  destruct stop0; intro H; inversion H; subst; cbn [data_s written fst snd];
    cbn [written fst snd] in E; exists more; exact E.
Qed.

Section Wrapped.
  Variable how : checks.
  Variable r : rules.
  Variable exact : bool.

  Local Abbreviation call := (call_slow how r exact).
  Local Abbreviation W := (wrapped (C := shaped (K := kept_state))).

  (** One call of the zlib stream's function: the data is added to, by
      no more than the room; a call that stops for want of room has
      filled it. *)
  Theorem wrapped_adds p c given room stop (w' : W) taken room' :
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    exists more, data_s (snd w') = data_s c ++ more /\
                 length more <= room /\
                 (stop = ZFull -> length more = room).
  Proof.
    assert (Same : forall st (w1 : W), snd w1 = c -> st <> ZFull ->
              exists more, data_s (snd w1) = data_s c ++ more /\
                           length more <= room /\
                           (st = ZFull -> length more = room)).
    { intros st w1 -> N. exists []. rewrite app_nil_r.
      split; [reflexivity|]. split; [cbn; lia | intro; contradiction]. }
    assert (Chk : forall c1 got gv rm before st (w1 : W) t rm',
              check_part data_s c1 got gv rm before = Some (st, w1, t, rm') ->
              snd w1 = c1 /\ st <> ZFull).
    { intros c1 got gv rm before st w1 t rm' H.
      apply check_part_any in H. tauto. }
    assert (Idp : forall c1 got gv rm before st (w1 : W) t rm',
              id_part c1 got gv rm before = Some (st, w1, t, rm') ->
              snd w1 = c1 /\ st <> ZFull).
    { intros c1 got gv rm before st w1 t rm' H.
      apply id_part_any in H. tauto. }
    assert (Dat : forall gv before st (w1 : W) t rm',
              data_part call data_s c gv room before = Some (st, w1, t, rm') ->
              exists more, data_s (snd w1) = data_s c ++ more /\
                           length more <= room /\
                           (st = ZFull -> length more = room)).
    { intros gv before st w1 t rm'. unfold data_part.
      destruct (call c gv room) as [[[[s0 c1] tk] rm]|] eqn:Ec; [|discriminate].
      destruct (call_extends _ _ _ _ _ _ _ _ _ _ Ec) as [more E].
      destruct (call_room _ _ _ _ _ _ _ _ _ _ Ec) as [A [B F]].
      rewrite E, length_app in A.
      destruct s0; intro H;
        [destruct (Chk _ _ _ _ _ _ _ _ _ H) as [-> N]; exists more;
         split; [exact E|]; split; [lia | intro; contradiction] | | |];
        inversion H; subst; exists more; cbn [snd];
        (split; [exact E|]); (split; [lia|]);
        first [discriminate | intros _; specialize (F eq_refl); lia]. }
    destruct p as [got|got|id| |got| |]; cbn [wrapped_call]; intro H.
    - unfold head_part in H. destruct (fill 2 got given) as [got' n].
      destruct got' as [|cmf [|flg [|z l]]];
        try (inversion H; subst; eapply Same; [reflexivity | discriminate]).
      destruct (header_ok cmf flg).
      + destruct (fdict_set flg).
        * destruct (Idp _ _ _ _ _ _ _ _ _ H) as [E N]. exact (Same _ _ E N).
        * exact (Dat _ _ _ _ _ _ H).
      + inversion H; subst. eapply Same; [reflexivity | discriminate].
    - destruct (Idp _ _ _ _ _ _ _ _ _ H) as [E N]. exact (Same _ _ E N).
    - inversion H; subst. eapply Same; [reflexivity | discriminate].
    - exact (Dat _ _ _ _ _ _ H).
    - destruct (Chk _ _ _ _ _ _ _ _ _ H) as [E N]. exact (Same _ _ E N).
    - inversion H; subst. eapply Same; [reflexivity | discriminate].
    - inversion H; subst. eapply Same; [reflexivity | discriminate].
  Qed.

  (** Where a call leaves the stream: a place as a call may be given
      it; and settled, as the call's stop says, exactly when the stop
      is the end, a refusal or a request for a dictionary. *)
  Definition stop_settles (stop : zstop) (p' : zplace) : Prop :=
    match stop with
    | ZWants | ZFull => settled p' = None
    | _ => settled p' = Some stop
    end.

  Theorem wrapped_place p c given room stop (w' : W) taken room' :
    well_placed p ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    well_placed (fst w') /\ stop_settles stop (fst w').
  Proof.
    assert (Chk : forall c1 got gv rm before st (w1 : W) t rm',
              check_part data_s c1 got gv rm before = Some (st, w1, t, rm') ->
              well_placed (fst w1) /\ stop_settles st (fst w1)).
    { intros c1 got gv rm before st w1 t rm'. unfold check_part.
      destruct (fill 4 got gv) as [got' n].
      destruct (length got' <? 4);
        [|destruct (msb_first got' =? update 1 (data_s c1))%Z];
        intro H; inversion H; subst; cbn; (split; [exact I | reflexivity]). }
    assert (Idp : forall c1 got gv rm before st (w1 : W) t rm',
              id_part c1 got gv rm before = Some (st, w1, t, rm') ->
              well_placed (fst w1) /\ stop_settles st (fst w1)).
    { intros c1 got gv rm before st w1 t rm'. unfold id_part.
      destruct (fill 4 got gv) as [got' n].
      destruct (length got' <? 4);
        intro H; inversion H; subst; cbn; (split; [exact I | reflexivity]). }
    assert (Dat : forall gv before st (w1 : W) t rm',
              data_part call data_s c gv room before = Some (st, w1, t, rm') ->
              well_placed (fst w1) /\ stop_settles st (fst w1)).
    { intros gv before st w1 t rm'. unfold data_part.
      destruct (call c gv room) as [[[[s0 c1] tk] rm]|]; [|discriminate].
      destruct s0; intro H;
        first [exact (Chk _ _ _ _ _ _ _ _ _ H)
              | inversion H; subst; cbn; split; [exact I | reflexivity]]. }
    intro Wp. destruct p as [got|got|id| |got| |]; cbn [wrapped_call]; intro H.
    - cbn [well_placed] in Wp. unfold head_part, fill in H.
      remember (got ++ firstn (2 - length got) given) as got' eqn:Eg.
      assert (L : length got' <= 2).
      { subst got'. rewrite length_app, length_firstn. lia. }
      destruct got' as [|cmf [|flg [|z l]]];
        try (inversion H; subst; cbn; split; [lia | reflexivity]).
      + destruct (header_ok cmf flg).
        * destruct (fdict_set flg);
            [exact (Idp _ _ _ _ _ _ _ _ _ H) | exact (Dat _ _ _ _ _ _ H)].
        * inversion H; subst; cbn. split; [exact I | reflexivity].
      + cbn [length] in L. lia.
    - exact (Idp _ _ _ _ _ _ _ _ _ H).
    - inversion H; subst; cbn. split; [exact I | reflexivity].
    - exact (Dat _ _ _ _ _ _ H).
    - exact (Chk _ _ _ _ _ _ _ _ _ H).
    - inversion H; subst; cbn. split; [exact I | reflexivity].
    - inversion H; subst; cbn. split; [exact I | reflexivity].
  Qed.

  (** How many bytes are taken at a place in the header. *)
  Definition counts (p : zplace) (T : list Z) : Prop :=
    match p with
    | ZHead got => T = got
    | ZId got => length T = 2 + length got /\ length got < 4
    | ZAsked _ => length T = 6
    | _ => True
    end.

  Lemma firstn_len {A : Type} k (l : list A) :
    firstn (length (firstn k l)) l = firstn k l.
  Proof.
    rewrite length_firstn. destruct (Nat.le_ge_cases k (length l)).
    - now rewrite Nat.min_l by lia.
    - rewrite Nat.min_r by lia. rewrite firstn_all. symmetry.
      apply firstn_all2. lia.
  Qed.

  Lemma check_counts c got gv rm before st (w1 : W) t rm' T :
    check_part data_s c got gv rm before = Some (st, w1, t, rm') ->
    counts (fst w1) T.
  Proof.
    unfold check_part. destruct (fill 4 got gv) as [got' n].
    destruct (length got' <? 4);
      [|destruct (msb_first got' =? update 1 (data_s c))%Z];
      intro H; inversion H; subst; exact I.
  Qed.

  Lemma data_counts c gv rm before st (w1 : W) t rm' T :
    data_part call data_s c gv rm before = Some (st, w1, t, rm') ->
    counts (fst w1) T.
  Proof.
    unfold data_part.
    destruct (call c gv rm) as [[[[s0 c1] tk] rm0]|]; [|discriminate].
    destruct s0; intro H;
      first [exact (check_counts _ _ _ _ _ _ _ _ _ _ H)
            | inversion H; subst; exact I].
  Qed.

  Lemma id_counts c got gv rm st (w1 : W) t rm' T :
    length T = 2 + length got -> length got < 4 ->
    id_part c got gv rm 0 = Some (st, w1, t, rm') ->
    counts (fst w1) (T ++ firstn t gv).
  Proof.
    intros LT Lg. unfold id_part, fill.
    remember (4 - length got) as k eqn:Ek.
    pose proof (length_firstn k gv) as Ln.
    destruct (length (got ++ firstn k gv) <? 4) eqn:L;
      intro H; inversion H; subst; cbn [fst counts];
      rewrite ?Nat.add_0_l, firstn_len; rewrite ?length_app;
      rewrite length_app in L;
      [apply Nat.ltb_lt in L | apply Nat.ltb_ge in L]; lia.
  Qed.

  Theorem wrapped_counts p c given room stop (w' : W) taken room' T :
    counts p T ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    counts (fst w') (T ++ firstn taken given).
  Proof.
    destruct p as [got|got|id| |got| |]; cbn [wrapped_call counts]; intros Ct H.
    - subst T. unfold head_part, fill in H.
      remember (2 - length got) as k eqn:Ek.
      pose proof (firstn_len k given) as Fl.
      set (n := length (firstn k given)) in *.
      remember (got ++ firstn k given) as got' eqn:Eg.
      assert (Same : forall st (w1 : W) rm,
                Some (ZWants, (ZHead got', c), n, room) = Some (st, w1, taken, rm) ->
                counts (fst w1) (got ++ firstn taken given)).
      { intros st w1 rm X. inversion X; subst. cbn [fst counts].
        now rewrite Fl. }
      destruct got' as [|cmf [|flg [|z l]]]; try exact (Same _ _ _ H).
      destruct (header_ok cmf flg).
      + destruct (fdict_set flg).
        * (* the identifier *)
          unfold id_part, fill in H. cbn [length] in H.
          change (4 - 0) with 4 in H.
          assert (L2 : length got + n = 2).
          { apply (f_equal (@length Z)) in Eg. rewrite length_app in Eg.
            cbn in Eg. unfold n. lia. }
          assert (Ng : n <= length given)
            by (unfold n; rewrite length_firstn; lia).
          pose proof (length_firstn 4 (skipn n given)) as Lf.
          rewrite length_skipn in Lf.
          remember (firstn 4 (skipn n given)) as idb eqn:Ei. clear Ei.
          cbn [app] in H.
          destruct (length idb <? 4) eqn:L;
            inversion H; subst taken w'; cbn [fst counts];
            [apply Nat.ltb_lt in L | apply Nat.ltb_ge in L];
            rewrite ?length_app, ?length_firstn; lia.
        * exact (data_counts _ _ _ _ _ _ _ _ _ H).
      + inversion H; subst. exact I.
    - destruct Ct as [LT Lg]. exact (id_counts _ _ _ _ _ _ _ _ _ LT Lg H).
    - inversion H; subst. cbn [fst counts firstn]. now rewrite app_nil_r.
    - exact (data_counts _ _ _ _ _ _ _ _ _ H).
    - exact (check_counts _ _ _ _ _ _ _ _ _ _ H).
    - inversion H; subst. exact I.
    - inversion H; subst. exact I.
  Qed.

  Theorem calls_count w T w2 T2 :
    calls_take call data_s w T w2 T2 ->
    counts (fst w) T -> counts (fst w2) T2.
  Proof.
    induction 1 as [w T|w T gv rm st wa tk rm' wb Tb H R IH]; intro Ct.
    - exact Ct.
    - apply IH. destruct w as [p c]. cbn [fst] in Ct.
      exact (wrapped_counts _ _ _ _ _ _ _ _ _ Ct H).
  Qed.

  (** In the header nothing is written yet. *)
  Definition quiet (w : W) : Prop :=
    match fst w with
    | ZHead _ | ZId _ | ZAsked _ => data_s (snd w) = []
    | _ => True
    end.

  Lemma check_quiet c got gv rm before st (w1 : W) t rm' :
    check_part data_s c got gv rm before = Some (st, w1, t, rm') -> quiet w1.
  Proof.
    unfold check_part. destruct (fill 4 got gv) as [got' n].
    destruct (length got' <? 4);
      [|destruct (msb_first got' =? update 1 (data_s c))%Z];
      intro H; inversion H; subst; exact I.
  Qed.

  Lemma data_quiet c gv rm before st (w1 : W) t rm' :
    data_part call data_s c gv rm before = Some (st, w1, t, rm') -> quiet w1.
  Proof.
    unfold data_part.
    destruct (call c gv rm) as [[[[s0 c1] tk] rm0]|]; [|discriminate].
    destruct s0; intro H;
      first [exact (check_quiet _ _ _ _ _ _ _ _ _ H)
            | inversion H; subst; exact I].
  Qed.

  Lemma id_quiet c got gv rm before st (w1 : W) t rm' :
    data_s c = [] ->
    id_part c got gv rm before = Some (st, w1, t, rm') -> quiet w1.
  Proof.
    intro Q. unfold id_part. destruct (fill 4 got gv) as [got' n].
    destruct (length got' <? 4); intro H; inversion H; subst; exact Q.
  Qed.

  Theorem wrapped_quiet p c given room stop (w' : W) taken room' :
    quiet (p, c) ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    quiet w'.
  Proof.
    destruct p as [got|got|id| |got| |]; cbn [wrapped_call]; intros Q H.
    - unfold quiet in Q. cbn [fst snd] in Q. unfold head_part in H.
      destruct (fill 2 got given) as [got' n].
      destruct got' as [|cmf [|flg [|z l]]];
        try (inversion H; subst; exact Q).
      destruct (header_ok cmf flg).
      + destruct (fdict_set flg).
        * exact (id_quiet _ _ _ _ _ _ _ _ _ Q H).
        * exact (data_quiet _ _ _ _ _ _ _ _ H).
      + inversion H; subst. exact I.
    - exact (id_quiet _ _ _ _ _ _ _ _ _ Q H).
    - inversion H; subst. exact Q.
    - exact (data_quiet _ _ _ _ _ _ _ _ H).
    - exact (check_quiet _ _ _ _ _ _ _ _ _ H).
    - inversion H; subst. exact I.
    - inversion H; subst. exact I.
  Qed.

  Theorem calls_quiet w T w2 T2 :
    calls_take call data_s w T w2 T2 -> quiet w -> quiet w2.
  Proof.
    induction 1 as [w T|w T gv rm st wa tk rm' wb Tb H R IH]; intro Q.
    - exact Q.
    - apply IH. destruct w as [p c].
      exact (wrapped_quiet _ _ _ _ _ _ _ _ Q H).
  Qed.
End Wrapped.

(** Calls one after another, and then one more. *)
Lemma calls_take_snoc {C : Type}
    (call : C -> list Z -> nat -> option (rstop * C * nat * nat))
    (data_of : C -> list Z) w T w1 T1 given room stop w2 taken room' :
  calls_take call data_of w T w1 T1 ->
  wrapped_call call data_of w1 given room = Some (stop, w2, taken, room') ->
  calls_take call data_of w T w2 (T1 ++ firstn taken given).
Proof.
  induction 1 as [w T|w T gv rm st wa tk rm' wb Tb H R IH]; intro E.
  - eapply take_call; [exact E | constructor].
  - eapply take_call; [exact H | exact (IH E)].
Qed.
