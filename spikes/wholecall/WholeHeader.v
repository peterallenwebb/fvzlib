(** * The header of a zlib stream, a call at a time

    For obligations 20 and 23 of the draft obligations: a call that has
    only part of a header in hand takes all it is given and waits; and
    a call that has two bytes in hand takes the first two.

    [header p T] says what the bytes taken are at each place.  The
    cases of the header's two parts are set out once, and the rest is
    read off them. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne CallAny WholeFacts.
Require InflateStream.
Import ListNotations.

Section Header.
  Variable how : checks.
  Variable r : rules.
  Variable exact : bool.

  Local Abbreviation call := (call_slow how r exact).
  Local Abbreviation W := (wrapped (C := shaped (K := kept_state))).

  (** What the bytes taken are, at each place. *)
  Definition header (p : zplace) (T : list Z) : Prop :=
    match p with
    | ZHead got => T = got /\ length got < 2
    | ZId got =>
        exists cmf flg, T = cmf :: flg :: got /\
          header_ok cmf flg = true /\ fdict_set flg = true /\ length got < 4
    | ZAsked _ =>
        exists cmf flg idb, T = cmf :: flg :: idb /\
          header_ok cmf flg = true /\ fdict_set flg = true /\ length idb = 4
    | ZBody | ZCheck _ | ZEnd =>
        exists cmf flg Tb, T = cmf :: flg :: Tb /\
          header_ok cmf flg = true /\ fdict_set flg = false
    | ZBad =>
        exists cmf flg Tb, T = cmf :: flg :: Tb /\
          (header_ok cmf flg = false \/ fdict_set flg = false)
    end.

  (** The places after a header that names no dictionary. *)
  Definition after_header (p : zplace) : Prop :=
    match p with
    | ZBody | ZCheck _ | ZEnd | ZBad => True
    | _ => False
    end.

  Lemma after_header_holds p cmf flg Tb :
    after_header p -> header_ok cmf flg = true -> fdict_set flg = false ->
    header p (cmf :: flg :: Tb).
  Proof.
    destruct p; cbn; intros B Ho Fd; try contradiction;
      exists cmf, flg, Tb; auto.
  Qed.

  Lemma check_after c got gv rm before st (w1 : W) t rm' :
    check_part data_s c got gv rm before = Some (st, w1, t, rm') ->
    after_header (fst w1) /\ exists x, t = before + x.
  Proof.
    unfold check_part. destruct (fill 4 got gv) as [got' n].
    destruct (length got' <? 4);
      [|destruct (msb_first got' =? update 1 (data_s c))%Z];
      intro H; injection H as <- <- <- <-; (split; [exact I | now exists n]).
  Qed.

  Lemma data_after c gv rm before st (w1 : W) t rm' :
    data_part call data_s c gv rm before = Some (st, w1, t, rm') ->
    after_header (fst w1) /\ exists x, t = before + x.
  Proof.
    unfold data_part.
    destruct (call c gv rm) as [[[[s0 c1] tk] rm0]|]; [|discriminate].
    destruct s0; intro H;
      try (injection H as <- <- <- <-; split; [exact I | now exists tk]).
    destruct (check_after _ _ _ _ _ _ _ _ _ H) as [A [x ->]].
    split; [exact A | exists (tk + x); lia].
  Qed.

  (** The four bytes of a dictionary's identifier. *)
  Lemma id_cases c got gv rm before st (w1 : W) t rm' :
    id_part c got gv rm before = Some (st, w1, t, rm') ->
    t = before + length (firstn (4 - length got) gv) /\ snd w1 = c /\
    ((length (got ++ firstn (4 - length got) gv) < 4 /\ st = ZWants /\
      fst w1 = ZId (got ++ firstn (4 - length got) gv)) \/
     (4 <= length (got ++ firstn (4 - length got) gv) /\ st = ZDict /\
      exists id, fst w1 = ZAsked id)).
  Proof.
    unfold id_part, fill.
    destruct (length (got ++ firstn (4 - length got) gv) <? 4) eqn:L;
      intro H; injection H as <- <- <- <-; cbn [fst snd];
      (split; [reflexivity|]); (split; [reflexivity|]).
    - left. apply Nat.ltb_lt in L. auto.
    - right. apply Nat.ltb_ge in L. split; [exact L|].
      split; [reflexivity | now eexists].
  Qed.

  (** The two bytes of the header. *)
  Lemma head_cases c got given room st (w1 : W) t rm' :
    head_part call data_s c got given room = Some (st, w1, t, rm') ->
    (length (got ++ firstn (2 - length got) given) <> 2 /\ st = ZWants /\
     w1 = (ZHead (got ++ firstn (2 - length got) given), c) /\
     t = length (firstn (2 - length got) given))
    \/
    (exists cmf flg,
       got ++ firstn (2 - length got) given = [cmf; flg] /\
       ((header_ok cmf flg = false /\ st = ZRefused /\ w1 = (ZBad, c) /\
         t = length (firstn (2 - length got) given))
        \/
        (header_ok cmf flg = true /\ fdict_set flg = true /\
         id_part c [] (skipn (length (firstn (2 - length got) given)) given)
           room (length (firstn (2 - length got) given))
         = Some (st, w1, t, rm'))
        \/
        (header_ok cmf flg = true /\ fdict_set flg = false /\
         data_part call data_s c
           (skipn (length (firstn (2 - length got) given)) given)
           room (length (firstn (2 - length got) given))
         = Some (st, w1, t, rm')))).
  Proof.
    unfold head_part, fill.
    remember (got ++ firstn (2 - length got) given) as got' eqn:Eg.
    remember (length (firstn (2 - length got) given)) as n eqn:En.
    destruct got' as [|cmf [|flg [|z l]]];
      try (intro H; injection H as <- <- <- <-; left;
           repeat split; cbn; lia).
    intro H. right. exists cmf, flg. split; [reflexivity|].
    destruct (header_ok cmf flg).
    - destruct (fdict_set flg).
      + right. left. auto.
      + right. right. auto.
    - left. injection H as <- <- <- <-. auto.
  Qed.

  Lemma taken_two_more (got given : list Z) (cmf flg : Z) x :
    got ++ firstn (2 - length got) given = [cmf; flg] ->
    got ++ firstn (length (firstn (2 - length got) given) + x) given
    = cmf :: flg
        :: firstn x (skipn (length (firstn (2 - length got) given)) given).
  Proof.
    intro Eg. rewrite firstn_plus, firstn_len, app_assoc, Eg. reflexivity.
  Qed.

  (** **One call keeps it.** *)
  Theorem wrapped_header p c given room stop (w' : W) taken room' T :
    header p T ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    header (fst w') (T ++ firstn taken given).
  Proof.
    destruct p as [got|got|id| |got| |]; cbn [wrapped_call header];
      intros Ct H.
    - destruct Ct as [-> Lg].
      destruct (head_cases _ _ _ _ _ _ _ _ H)
        as [[Ne [_ [-> ->]]]
           |[cmf [flg [Eg [[Ho [_ [-> ->]]]|[[Ho [Fd Hi]]|[Ho [Fd Hd]]]]]]]].
      + cbn [fst header]. rewrite firstn_len. split; [reflexivity|].
        rewrite length_app, length_firstn in *. lia.
      + cbn [fst header]. rewrite firstn_len, Eg. exists cmf, flg, []. auto.
      + destruct (id_cases _ _ _ _ _ _ _ _ _ Hi) as [-> [_ Cases]].
        rewrite (taken_two_more _ _ _ _ _ Eg), firstn_len.
        destruct Cases as [[L [_ Ep]]|[L [_ [id Ep]]]]; rewrite Ep;
          cbn [header app length] in *.
        * exists cmf, flg. auto.
        * exists cmf, flg. eexists. split; [reflexivity|].
          split; [exact Ho|]. split; [exact Fd|].
          rewrite length_firstn in *. lia.
      + destruct (data_after _ _ _ _ _ _ _ _ Hd) as [A [x ->]].
        rewrite (taken_two_more _ _ _ _ _ Eg).
        exact (after_header_holds _ _ _ _ A Ho Fd).
    - destruct Ct as [cmf [flg [-> [Ho [Fd Lg]]]]].
      destruct (id_cases _ _ _ _ _ _ _ _ _ H) as [-> [_ Cases]].
      cbn [Nat.add app]. rewrite firstn_len.
      destruct Cases as [[L [_ Ep]]|[L [_ [id Ep]]]]; rewrite Ep;
        cbn [header].
      + exists cmf, flg. auto.
      + exists cmf, flg. eexists. split; [reflexivity|].
        split; [exact Ho|]. split; [exact Fd|].
        rewrite length_app, length_firstn in *. lia.
    - injection H as <- <- <- <-. cbn [fst header firstn].
      now rewrite app_nil_r.
    - destruct Ct as [cmf [flg [Tb [-> [Ho Fd]]]]].
      destruct (data_after _ _ _ _ _ _ _ _ H) as [A [x ->]].
      exact (after_header_holds _ _ _ _ A Ho Fd).
    - destruct Ct as [cmf [flg [Tb [-> [Ho Fd]]]]].
      destruct (check_after _ _ _ _ _ _ _ _ _ H) as [A [x ->]].
      exact (after_header_holds _ _ _ _ A Ho Fd).
    - injection H as <- <- <- <-. cbn [fst header firstn].
      now rewrite app_nil_r.
    - injection H as <- <- <- <-. cbn [fst header firstn].
      now rewrite app_nil_r.
  Qed.

  Theorem calls_header w T w2 T2 :
    calls_take call data_s w T w2 T2 ->
    header (fst w) T -> header (fst w2) T2.
  Proof.
    induction 1 as [w T|w T gv rm st wa tk rm' wb Tb H R IH]; intro Ct.
    - exact Ct.
    - apply IH. destruct w as [p c]. cbn [fst] in Ct.
      exact (wrapped_header _ _ _ _ _ _ _ _ _ Ct H).
  Qed.

  (** At every place but the first two bytes, two bytes are taken. *)
  Lemma header_two p T :
    header p T -> (forall got, p <> ZHead got) -> 2 <= length T.
  Proof.
    destruct p as [got|got|id| |got| |]; cbn [header]; intros Ct N;
      try (now contradiction (N got));
      try (destruct Ct as [cmf [flg [x [-> _]]]]; cbn; lia).
    destruct Ct as [cmf [flg [-> _]]]. cbn. lia.
  Qed.

  (** **Obligation 23, of one call:** with two bytes in hand, two are
      taken. *)
  Theorem two_taken p c given room stop (w' : W) taken room' T :
    header p T -> 2 <= length (T ++ given) ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    2 <= length (T ++ firstn taken given).
  Proof.
    intros Ct L H.
    assert (HP : (exists got, p = ZHead got) \/ forall got, p <> ZHead got)
      by (destruct p; first [left; now eexists | right; discriminate]).
    destruct HP as [[got ->]|N].
    - cbn [header wrapped_call] in *. destruct Ct as [-> Lg].
      rewrite length_app in L.
      destruct (head_cases _ _ _ _ _ _ _ _ H)
        as [[Ne _]|[cmf [flg [Eg Cases]]]].
      + rewrite length_app, length_firstn in Ne. lia.
      + apply (f_equal (@length Z)) in Eg.
        rewrite length_app in Eg. cbn [length] in Eg.
        assert (Tk : length (firstn (2 - length got) given) <= taken).
        { destruct Cases as [[_ [_ [_ ->]]]|[[_ [_ Hi]]|[_ [_ Hd]]]].
          - lia.
          - destruct (id_cases _ _ _ _ _ _ _ _ _ Hi) as [-> _]. lia.
          - destruct (data_after _ _ _ _ _ _ _ _ Hd) as [_ [x ->]]. lia. }
        rewrite length_app, length_firstn. rewrite length_firstn in *. lia.
    - pose proof (header_two _ _ Ct N). rewrite length_app. lia.
  Qed.

  (** **Obligation 20, of one call:** with only part of a header in
      hand, the call takes all it is given and waits, and what is kept
      of the data is as it was. *)
  Theorem part_waits p c given room stop (w' : W) taken room' T :
    header p T -> InflateStream.part_of_header (T ++ given) ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    stop = ZWants /\ taken = length given /\ snd w' = c /\
    ((exists got, fst w' = ZHead got) \/ (exists got, fst w' = ZId got)).
  Proof.
    intros Ct Part H.
    assert (Dict : forall cmf flg rest, T ++ given = cmf :: flg :: rest ->
              zlib_header cmf flg true ->
              header_ok cmf flg = true /\ fdict_set flg = true).
    { intros cmf flg rest _ Zh.
      exact (proj1 (header_ok_iff cmf flg true (proj1 Zh)
                      (proj1 (proj2 Zh))) Zh). }
    destruct p as [got|got|id| |got| |]; cbn [header wrapped_call] in *.
    - destruct Ct as [-> Lg].
      destruct (head_cases _ _ _ _ _ _ _ _ H)
        as [[Ne [-> [-> ->]]]|[cmf' [flg' [Eg Cases]]]].
      + (* fewer than two bytes in all *)
        cbn [fst snd]. split; [reflexivity|].
        split; [|split; [reflexivity | left; now eexists]].
        destruct Part as [Short|[Short [cmf [flg [rest [Eb _]]]]]].
        * rewrite length_app in Short. rewrite length_firstn. lia.
        * exfalso. apply (f_equal (@length Z)) in Eb.
          rewrite length_app in Eb. cbn [length] in Eb.
          rewrite length_app, length_firstn in Ne. lia.
      + pose proof (f_equal (@length Z) Eg) as Le.
        rewrite length_app, length_firstn in Le. cbn [length] in Le.
        destruct Part as [Short|[Short [cmf [flg [rest [Eb Zh]]]]]].
        { rewrite length_app in Short. lia. }
        assert (Same : cmf' = cmf /\ flg' = flg).
        { rewrite <- (firstn_skipn (2 - length got) given) in Eb.
          rewrite app_assoc, Eg in Eb. cbn [app] in Eb.
          injection Eb as -> -> _. now split. }
        destruct Same as [-> ->].
        destruct (Dict _ _ _ Eb Zh) as [Ho Fd].
        rewrite length_app in Short.
        destruct Cases as [[Ho' _]|[[_ [_ Hi]]|[_ [Fd' _]]]];
          [congruence| |congruence].
        destruct (id_cases _ _ _ _ _ _ _ _ _ Hi) as [-> [Ec Cases]].
        cbn [app length] in Cases.
        rewrite length_firstn, length_skipn, length_firstn in *.
        destruct Cases as [[_ [-> Ep]]|[L4 _]]; [|lia].
        split; [reflexivity|].
        split; [rewrite ?length_skipn; cbn [length]; lia|].
        split; [exact Ec | right; eexists; exact Ep].
    - destruct Ct as [cmf0 [flg0 [-> [Ho0 [Fd0 Lg]]]]].
      destruct (id_cases _ _ _ _ _ _ _ _ _ H) as [-> [Ec Cases]].
      destruct Part as [Short|[Short _]]; cbn [app length] in Short;
        rewrite length_app in Short; [lia|].
      rewrite length_app, length_firstn in *.
      destruct Cases as [[_ [-> Ep]]|[L4 _]]; [|lia].
      split; [reflexivity|]. split; [lia|].
      split; [exact Ec | right; eexists; exact Ep].
    - exfalso. destruct Ct as [cmf0 [flg0 [idb [-> [_ [_ Li]]]]]].
      destruct Part as [Short|[Short _]]; cbn [app length] in Short;
        rewrite length_app in Short; lia.
    - exfalso. destruct Ct as [cmf0 [flg0 [Tb [-> [_ Fd0]]]]].
      destruct Part as [Short|[_ [cmf [flg [rest [Eb Zh]]]]]];
        [cbn [app length] in Short; lia|].
      destruct (Dict _ _ _ Eb Zh) as [_ Fd]. cbn [app] in Eb.
      injection Eb as _ -> _. congruence.
    - exfalso. destruct Ct as [cmf0 [flg0 [Tb [-> [_ Fd0]]]]].
      destruct Part as [Short|[_ [cmf [flg [rest [Eb Zh]]]]]];
        [cbn [app length] in Short; lia|].
      destruct (Dict _ _ _ Eb Zh) as [_ Fd]. cbn [app] in Eb.
      injection Eb as _ -> _. congruence.
    - exfalso. destruct Ct as [cmf0 [flg0 [Tb [-> [_ Fd0]]]]].
      destruct Part as [Short|[_ [cmf [flg [rest [Eb Zh]]]]]];
        [cbn [app length] in Short; lia|].
      destruct (Dict _ _ _ Eb Zh) as [_ Fd]. cbn [app] in Eb.
      injection Eb as _ -> _. congruence.
    - exfalso. destruct Ct as [cmf0 [flg0 [Tb [-> Bad]]]].
      destruct Part as [Short|[_ [cmf [flg [rest [Eb Zh]]]]]];
        [cbn [app length] in Short; lia|].
      destruct (Dict _ _ _ Eb Zh) as [Ho Fd]. cbn [app] in Eb.
      injection Eb as -> -> _. destruct Bad; congruence.
  Qed.

  Lemma two_then {A} (a b a' b' : A) l l' :
    a :: b :: l = a' :: b' :: l' -> a = a' /\ b = b' /\ l = l'.
  Proof. intro H. now inversion H. Qed.

  (** The identifier, when its four bytes are in hand. *)
  Lemma id_asked c got gv rm before st (w1 : W) t rm' :
    id_part c got gv rm before = Some (st, w1, t, rm') ->
    4 <= length (got ++ firstn (4 - length got) gv) ->
    st = ZDict /\
    fst w1 = ZAsked (msb_first (got ++ firstn (4 - length got) gv)) /\
    snd w1 = c /\ t = before + length (firstn (4 - length got) gv).
  Proof.
    unfold id_part, fill.
    destruct (length (got ++ firstn (4 - length got) gv) <? 4) eqn:L;
      intro H; injection H as <- <- <- <-; intro L4.
    - apply Nat.ltb_lt in L. lia.
    - cbn [fst snd]. auto.
  Qed.

  (** **Obligation 18, of one call:** when the six bytes of a header
      that names a dictionary are in hand, and no call before was
      final, the call takes up to the sixth and no more, keeps the data
      as it was, and stops at the request, with the identifier. *)
  Theorem dictionary_asked p c given room stop (w' : W) taken room' T
      cmf flg idb :
    header p T -> ZCall.settled p = None ->
    firstn 6 (T ++ given) = cmf :: flg :: idb -> length idb = 4 ->
    header_ok cmf flg = true -> fdict_set flg = true ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    stop = ZDict /\ T ++ firstn taken given = cmf :: flg :: idb /\
    snd w' = c /\ fst w' = ZAsked (msb_first idb).
  Proof.
    destruct p as [got|got|id| |got| |];
      cbn [header wrapped_call ZCall.settled];
      intros Ct Se F6 Li Ho Fd H; try discriminate Se.
    - destruct Ct as [-> Lg].
      assert (L6 : 6 <= length (got ++ given)).
      { pose proof (f_equal (@length Z) F6) as F.
        rewrite length_firstn in F. cbn [length] in F. lia. }
      rewrite length_app in L6.
      destruct (head_cases _ _ _ _ _ _ _ _ H)
        as [[Ne _]|[cmf' [flg' [Eg Cases]]]].
      { rewrite length_app, length_firstn in Ne. lia. }
      assert (En : length (firstn (2 - length got) given) = 2 - length got)
        by (rewrite length_firstn; lia).
      rewrite <- (firstn_skipn (2 - length got) given) in F6.
      rewrite app_assoc, Eg in F6.
      remember (skipn (2 - length got) given) as tl eqn:Et.
      cbn [app] in F6.
      change (firstn 6 (cmf' :: flg' :: tl))
        with (cmf' :: flg' :: firstn 4 tl) in F6.
      apply two_then in F6. destruct F6 as [-> [-> Ei]]. subst tl.
      rewrite <- En in Ei.
      destruct Cases as [[Ho' _]|[[_ [_ Hi]]|[_ [Fd' _]]]];
        [congruence| |congruence].
      change (4 - length (@nil Z)) with 4 in Hi.
      pose proof (id_asked _ _ _ _ _ _ _ _ _ Hi) as Ia.
      change (4 - length (@nil Z)) with 4 in Ia.
      change (@nil Z ++ firstn 4
                (skipn (length (firstn (2 - length got) given)) given))
        with (firstn 4 (skipn (length (firstn (2 - length got) given)) given))
        in Ia.
      rewrite Ei in Ia. destruct (Ia ltac:(lia)) as [-> [Ep [Ec ->]]].
      split; [reflexivity|]. split; [|split; [exact Ec | exact Ep]].
      rewrite (taken_two_more _ _ _ _ _ Eg), Li, Ei. reflexivity.
    - destruct Ct as [cmf0 [flg0 [-> [Ho0 [Fd0 Lg]]]]].
      cbn [app] in F6.
      change (firstn 6 (cmf0 :: flg0 :: got ++ given))
        with (cmf0 :: flg0 :: firstn 4 (got ++ given)) in F6.
      apply two_then in F6. destruct F6 as [-> [-> Ei]].
      rewrite firstn_app in Ei.
      rewrite (firstn_all2 (n := 4) got) in Ei by lia.
      destruct (id_asked _ _ _ _ _ _ _ _ _ H) as [-> [Ep [Ec ->]]].
      { rewrite Ei. lia. }
      rewrite Ei in Ep.
      split; [reflexivity|]. split; [|split; [exact Ec | exact Ep]].
      cbn [Nat.add app]. rewrite firstn_len, Ei. reflexivity.
    - exfalso. destruct Ct as [cmf0 [flg0 [Tb [-> [_ Fd0]]]]].
      cbn [app firstn] in F6. injection F6 as _ -> _. congruence.
    - exfalso. destruct Ct as [cmf0 [flg0 [Tb [-> [_ Fd0]]]]].
      cbn [app firstn] in F6. injection F6 as _ -> _. congruence.
  Qed.

  (** **Obligation 19, of one call:** when two bytes that are no
      header are in hand, and no call before was final, the call takes
      up to the second and no more, and refuses. *)
  Theorem no_header_refused p c given room stop (w' : W) taken room' T
      cmf flg rest :
    header p T -> ZCall.settled p = None ->
    T ++ given = cmf :: flg :: rest -> header_ok cmf flg = false ->
    wrapped_call call data_s (p, c) given room
    = Some (stop, w', taken, room') ->
    stop = ZRefused /\ T ++ firstn taken given = [cmf; flg] /\
    snd w' = c /\ exists got, p = ZHead got.
  Proof.
    destruct p as [got|got|id| |got| |];
      cbn [header wrapped_call ZCall.settled];
      intros Ct Se Eb Ho H; try discriminate Se.
    - destruct Ct as [-> Lg].
      pose proof (f_equal (@length Z) Eb) as L2.
      rewrite length_app in L2. cbn [length] in L2.
      destruct (head_cases _ _ _ _ _ _ _ _ H)
        as [[Ne _]|[cmf' [flg' [Eg Cases]]]].
      { rewrite length_app, length_firstn in Ne. lia. }
      rewrite <- (firstn_skipn (2 - length got) given) in Eb.
      rewrite app_assoc, Eg in Eb. cbn [app] in Eb.
      injection Eb as -> -> _.
      destruct Cases as [[_ [-> [-> ->]]]|[[Ho' _]|[Ho' _]]];
        [|congruence|congruence].
      split; [reflexivity|]. rewrite firstn_len.
      split; [exact Eg|]. split; [reflexivity | now eexists].
    - exfalso. destruct Ct as [cmf0 [flg0 [-> [Ho0 _]]]].
      cbn [app] in Eb. injection Eb as -> -> _. congruence.
    - exfalso. destruct Ct as [cmf0 [flg0 [Tb [-> [Ho0 _]]]]].
      cbn [app] in Eb. injection Eb as -> -> _. congruence.
    - exfalso. destruct Ct as [cmf0 [flg0 [Tb [-> [Ho0 _]]]]].
      cbn [app] in Eb. injection Eb as -> -> _. congruence.
  Qed.
End Header.
