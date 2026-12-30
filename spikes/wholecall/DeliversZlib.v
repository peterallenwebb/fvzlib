(** * The same of a zlib stream, from its first call

    The function for a zlib stream of [spikes/shortread] goes through a
    header, the Deflate data and a check.  Here what [seen] says of the
    data is carried through those places, [at_seen], and so the two
    rules are had of the bytes after a header that asks for no
    dictionary: [slow_delivers].  Of the bytes after a header that asks
    for one, nothing is said. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete DeflateZlib DeflateZlibFacts
  ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Needs Room RoomEnd Fast FastRoom Call CallEnd
  CallTook CallRefuse CallAny ZCall ZCallOne.
Require InflateStream.
Require Import DeliversItems DeliversSeen DeliversData.
Import ListNotations.

Local Abbreviation reads := (Resume.reads Items.ended (item zlib_checks)).

(** A call that ends the Deflate data is at the end, with all written. *)
Lemma go_room_done r : forall fuel p out pend far bits room k' bits' room',
  go_room zlib_checks r fuel p out pend far bits room
  = Some (RDone, k', bits', room') ->
  place_of k' = End /\ pending k' = [].
Proof.
  induction fuel as [|f IH];
    intros p out pend far bits room k' bits' room' H;
    cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    (destruct (skipn k pend) as [|x l]; [|discriminate H]);
    (destruct far;
     [match type of H with
      | context [if ?c then _ else _] => destruct c; discriminate H
      end|]);
    (destruct (Items.ended (p, out ++ firstn k pend)) eqn:En;
     [inversion H; subst; cbn [place_of pending fst snd];
      split; [|reflexivity];
      unfold Items.ended in En; cbn [fst] in En;
      destruct p; try discriminate En; reflexivity|]);
    match type of H with
    | (if ?c then _ else _) = _ => destruct c; [discriminate H|]
    end;
    (destruct (item_z zlib_checks (p, out ++ firstn k pend) bits)
       as [[[p1 o1] b1]| |] eqn:It).
  1, 4: shelve.
  1, 3: discriminate H.
  1, 2: match type of H with
        | match ?c with _ => _ end = _ => destruct c; discriminate H
        end.
  Unshelve.
  - discriminate H.
  - exact (IH _ _ _ _ _ _ _ _ _ H).
Qed.

Definition ended_kept (c : shaped (K := kept_state)) : Prop :=
  let '(k, _, _) := c in place_of k = End /\ pending k = [].

Lemma done_ended exact c given room c' tk rm :
  call_slow zlib_checks as_zlib exact c given room = Some (RDone, c', tk, rm) ->
  ended_kept c'.
Proof.
  destruct c as [[k held] failed]. destruct c' as [[k' held'] failed'].
  unfold call_slow, shaped_call. intro C.
  destruct failed; [discriminate C|].
  destruct (room_call zlib_checks as_zlib k held given room)
    as [[[[stop0 k0] rest0] room0]|] eqn:Un; [|discriminate].
  assert (A : stop0 = RDone /\ k0 = k').
  { destruct stop0; inversion C; subst; split; reflexivity. }
  destruct A as [-> ->].
  destruct k as [[[p out] pend] far]. unfold room_call in Un.
  exact (go_room_done _ _ _ _ _ _ _ _ _ _ _ Un).
Qed.

(** After the end of the Deflate data, whatever bytes follow. *)
Lemma check_delivers c Tb X (full : Prop) :
  seen c Tb -> ended_kept c -> both (Tb ++ X) (data_s c) full.
Proof.
  destruct c as [[k held] failed]. intros [_ [held0 J]] [Ep En].
  cbn [data_s]. unfold all_data in J. rewrite Ep, En, app_nil_r in J.
  pose proof (reads_kept good Items.ended (item zlib_checks)
                (item_good zlib_checks zlib_1_4 zlib_checks_follow
                   zlib_unambiguous) (item_kept zlib_checks)
                (Block, []) _ _ _ (bits_of_bytes X) Logic.I
                (whole_bytes X) J) as J'.
  rewrite <- bits_of_bytes_app in J'.
  assert (Enough : forall q D rest,
            reads (Block, []) (bits_of_bytes (Tb ++ X)) (q, D) rest ->
            agree D (written k) /\ (length D <= length (written k) \/ full)).
  { intros q D rest R.
    destruct (reads_order _ _ _ _ _ _ J' R) as [Y|Y].
    - inversion Y as [|? ? s1 b1 ? ? E0 It R3]; subst.
      + split; [reflexivity | left; lia].
      + discriminate E0.
    - destruct (reads_extends _ _ _ _ _ Y) as [more E]. cbn [snd] in E.
      split.
      + eapply (prefixes_agree D (written k) [] more);
          [apply app_nil_r | now symmetry].
      + left. rewrite E, length_app. lia. }
  split.
  - intros D rest Th. destruct (through_reads _ _ _ _ Th) as [q R].
    exact (Enough _ _ _ R).
  - intros D So.
    destruct (stored_so_far_reads _ _ _ So) as [last [todo [_ R]]].
    exact (Enough _ _ _ R).
Qed.

Section W.
  Variable exact : bool.
  Local Abbreviation call := (call_slow zlib_checks as_zlib exact).
  Local Abbreviation wcall := (wrapped_call call data_s).

  (** What a place says of the bytes taken so far. *)
  Definition at_seen (w : wrapped) (T : list Z) : Prop :=
    match fst w with
    | ZHead got => T = got /\ length got < 2 /\ seen (snd w) []
    | ZId _ =>
        exists cmf flg rest, T = cmf :: flg :: rest /\ fdict_set flg = true
    | ZBody =>
        exists cmf flg Tb, T = cmf :: flg :: Tb /\ fdict_set flg = false /\
          seen (snd w) Tb
    | ZCheck got =>
        exists cmf flg Tb, T = cmf :: flg :: Tb ++ got /\
          fdict_set flg = false /\ seen (snd w) Tb /\ ended_kept (snd w)
    | _ => True
    end.

  Lemma check_part_seen c cmf flg Tb got given room before stop w' taken
      room' :
    fdict_set flg = false -> seen c Tb -> ended_kept c ->
    check_part data_s c got given room before = Some (stop, w', taken, room') ->
    exists t, taken = before + t /\
      at_seen w' ((cmf :: flg :: Tb ++ got) ++ firstn t given).
  Proof.
    intros Hd Sn En. unfold check_part, fill.
    set (now := firstn (4 - length got) given).
    assert (N : firstn (length now) given = now) by apply firstn_its_length.
    destruct (length (got ++ now) <? 4) eqn:L.
    - intro H. inversion H. subst. exists (length now). split; [reflexivity|].
      rewrite N. unfold at_seen. cbn [fst snd].
      exists cmf, flg, Tb.
      split; [cbn [app]; now rewrite <- app_assoc|].
      split; [exact Hd | split; [exact Sn | exact En]].
    - destruct (msb_first (got ++ now) =? update 1 (data_s c))%Z;
        intro H; inversion H; subst; exists (length now);
        (split; [reflexivity | exact Logic.I]).
  Qed.

  Lemma data_part_seen c cmf flg Tb given room before stop w' taken room' :
    fdict_set flg = false -> seen c Tb ->
    data_part call data_s c given room before = Some (stop, w', taken, room') ->
    exists t, taken = before + t /\
      at_seen w' ((cmf :: flg :: Tb) ++ firstn t given).
  Proof.
    intros Hd Sn. unfold data_part.
    destruct (call c given room) as [[[[s c'] tk] rm]|] eqn:E; [|discriminate].
    assert (Kept : s <> RRefused -> seen c' (Tb ++ firstn tk given))
      by exact (seen_kept exact _ _ _ _ _ _ _ _ Sn E).
    destruct s.
    - intro H.
      destruct (check_part_seen _ cmf flg _ [] _ _ _ _ _ _ _ Hd
                  (Kept ltac:(discriminate)) (done_ended _ _ _ _ _ _ _ E) H)
        as [t [Et P]].
      exists (tk + t). split; [lia|].
      rewrite firstn_plus. rewrite app_nil_r in P.
      cbn [app] in P |- *. now rewrite <- app_assoc in P.
    - intro H. inversion H. subst. exists tk. split; [reflexivity|].
      unfold at_seen. cbn [fst snd]. exists cmf, flg, (Tb ++ firstn tk given).
      split; [reflexivity | split; [exact Hd | apply Kept; discriminate]].
    - intro H. inversion H. subst. exists tk. split; [reflexivity|].
      exact Logic.I.
    - intro H. inversion H. subst. exists tk. split; [reflexivity|].
      unfold at_seen. cbn [fst snd]. exists cmf, flg, (Tb ++ firstn tk given).
      split; [reflexivity | split; [exact Hd | apply Kept; discriminate]].
  Qed.

  Lemma id_part_seen (c : shaped (K := kept_state)) got given room before
      stop w' taken room' :
    id_part c got given room before = Some (stop, w', taken, room') ->
    (exists t, taken = before + t) /\
    forall T, (exists cmf flg rest, T = cmf :: flg :: rest /\
                 fdict_set flg = true) -> at_seen w' T.
  Proof.
    unfold id_part. destruct (fill 4 got given) as [got' n].
    destruct (length got' <? 4); intro H; inversion H; subst;
      (split; [now exists n|]); intros T P; [exact P | exact Logic.I].
  Qed.

  Lemma head_part_seen c got given room stop w' taken room' :
    length got < 2 -> seen c [] ->
    head_part call data_s c got given room = Some (stop, w', taken, room') ->
    at_seen w' (got ++ firstn taken given).
  Proof.
    intros G Sn. unfold head_part, fill.
    set (now := firstn (2 - length got) given).
    assert (N : firstn (length now) given = now) by apply firstn_its_length.
    assert (Ln : length (got ++ now) <= 2)
      by (unfold now; rewrite length_app, length_firstn; lia).
    destruct (got ++ now) as [|cmf [|flg [|x l]]] eqn:E.
    - intro H. inversion H. subst. rewrite N, E.
      unfold at_seen. cbn [fst snd].
      split; [reflexivity | split; [cbn; lia | exact Sn]].
    - intro H. inversion H. subst. rewrite N, E.
      unfold at_seen. cbn [fst snd].
      split; [reflexivity | split; [cbn; lia | exact Sn]].
    - destruct (header_ok cmf flg) eqn:Hh.
      + destruct (fdict_set flg) eqn:Hd; intro H.
        * destruct (id_part_seen _ _ _ _ _ _ _ _ _ H) as [[t Et] P].
          apply P. subst taken. rewrite firstn_plus, N, app_assoc, E.
          exists cmf, flg, (firstn t (skipn (length now) given)).
          split; [reflexivity | exact Hd].
        * destruct (data_part_seen _ cmf flg [] _ _ _ _ _ _ _ Hd Sn H)
            as [t [Et P]].
          subst taken. rewrite firstn_plus, N, app_assoc, E. exact P.
      + intro H. inversion H. exact Logic.I.
    - cbn [length] in Ln. lia.
  Qed.

  Theorem call_keeps_seen w T given room stop w' taken room' :
    at_seen w T ->
    wcall w given room = Some (stop, w', taken, room') ->
    at_seen w' (T ++ firstn taken given).
  Proof.
    destruct w as [p c]. intros P H. unfold at_seen in P. cbn [fst snd] in P.
    destruct p; unfold wrapped_call in H; cbv beta iota zeta in H.
    - destruct P as [-> [G Sn]].
      exact (head_part_seen _ _ _ _ _ _ _ _ G Sn H).
    - destruct (id_part_seen _ _ _ _ _ _ _ _ _ H) as [_ Q]. apply Q.
      destruct P as [cmf [flg [rest [-> Hd]]]].
      exists cmf, flg, (rest ++ firstn taken given).
      split; [reflexivity | exact Hd].
    - inversion H. exact Logic.I.
    - destruct P as [cmf [flg [Tb [-> [Hd Sn]]]]].
      destruct (data_part_seen _ cmf flg Tb _ _ _ _ _ _ _ Hd Sn H)
        as [t [Et Q]].
      cbn [Nat.add] in Et. subst t. exact Q.
    - destruct P as [cmf [flg [Tb [-> [Hd [Sn En]]]]]].
      destruct (check_part_seen _ cmf flg Tb _ _ _ _ _ _ _ _ Hd Sn En H)
        as [t [Et Q]].
      cbn [Nat.add] in Et. subst t. exact Q.
    - inversion H. exact Logic.I.
    - inversion H. exact Logic.I.
  Qed.

  Lemma calls_keep_seen w T w' T' :
    calls_take call data_s w T w' T' -> at_seen w T -> at_seen w' T'.
  Proof.
    induction 1 as [|w T given room stop w1 taken room' w' T' H _ IH];
      intro P; [exact P|].
    exact (IH (call_keeps_seen _ _ _ _ _ _ _ _ P H)).
  Qed.

  (** ** The two rules, of one call *)
  Lemma data_part_delivers c Tb given room before stop w' taken room' :
    seen c Tb ->
    data_part call data_s c given room before = Some (stop, w', taken, room') ->
    stop = ZWants \/ stop = ZFull ->
    exists t, taken = before + t /\
      both (Tb ++ firstn t given) (data_s (snd w')) (stop = ZFull).
  Proof.
    intros Sn. unfold data_part.
    destruct (call c given room) as [[[[s c'] tk] rm]|] eqn:E; [|discriminate].
    destruct s; intros H St.
    - unfold check_part, fill in H.
      set (now := firstn (4 - length (@nil Z)) (skipn tk given)) in H.
      destruct (length ([] ++ now) <? 4).
      + inversion H. subst. exists (tk + length now). split; [lia|].
        cbn [snd]. rewrite firstn_plus, app_assoc.
        apply check_delivers;
          [apply (seen_kept exact _ _ _ _ _ _ _ _ Sn E); discriminate
          | exact (done_ended _ _ _ _ _ _ _ E)].
      + destruct (msb_first ([] ++ now) =? update 1 (data_s c'))%Z;
          inversion H; subst; destruct St; discriminate.
    - inversion H. subst. exists tk. split; [reflexivity|]. cbn [snd].
      apply (both_weaken _ _ (RWants = RFull)); [discriminate|].
      apply (data_delivers exact _ _ _ _ _ _ _ _ Sn E). now left.
    - inversion H. subst. destruct St; discriminate.
    - inversion H. subst. exists tk. split; [reflexivity|]. cbn [snd].
      apply (both_weaken _ _ (RFull = RFull)); [reflexivity|].
      apply (data_delivers exact _ _ _ _ _ _ _ _ Sn E). now right.
  Qed.

  Theorem wrapped_delivers w T given room stop w' taken room' :
    at_seen w T ->
    wcall w given room = Some (stop, w', taken, room') ->
    stop = ZWants \/ stop = ZFull ->
    forall cmf flg B, T ++ firstn taken given = cmf :: flg :: B ->
      fdict_set flg = false -> both B (data_s (snd w')) (stop = ZFull).
  Proof.
    destruct w as [p c]. intros P H St cmf flg B EqT Hd.
    unfold at_seen in P. cbn [fst snd] in P.
    destruct p; unfold wrapped_call in H; cbv beta iota zeta in H.
    - (* in the header *)
      destruct P as [-> [G Sn]]. unfold head_part, fill in H.
      set (now := firstn (2 - length got) given) in *.
      assert (N : firstn (length now) given = now) by apply firstn_its_length.
      assert (Ln : length (got ++ now) <= 2)
        by (unfold now; rewrite length_app, length_firstn; lia).
      destruct (got ++ now) as [|c0 [|f0 [|x l]]] eqn:E.
      + inversion H. subst. rewrite N, E in EqT. discriminate EqT.
      + inversion H. subst. rewrite N, E in EqT. discriminate EqT.
      + destruct (header_ok c0 f0);
          [|inversion H; subst; destruct St; discriminate].
        destruct (fdict_set f0) eqn:Hd0.
        * destruct (id_part_seen _ _ _ _ _ _ _ _ _ H) as [[t Et] _].
          subst taken. rewrite firstn_plus, N, app_assoc, E in EqT.
          cbn [app] in EqT. injection EqT as _ <- _. congruence.
        * destruct (data_part_delivers _ [] _ _ _ _ _ _ _ Sn H St)
            as [t [Et Bo]].
          subst taken. rewrite firstn_plus, N, app_assoc, E in EqT.
          cbn [app] in EqT. injection EqT as _ _ <-. exact Bo.
      + cbn [length] in Ln. lia.
    - destruct P as [c0 [f0 [rest [-> Hd0]]]].
      cbn [app] in EqT. injection EqT as _ <- _. congruence.
    - inversion H. subst. destruct St; discriminate.
    - destruct P as [c0 [f0 [Tb [-> [_ Sn]]]]].
      destruct (data_part_delivers _ Tb _ _ _ _ _ _ _ Sn H St) as [t [Et Bo]].
      cbn [Nat.add] in Et. subst t.
      cbn [app] in EqT. injection EqT as _ _ <-. exact Bo.
    - destruct P as [c0 [f0 [Tb [-> [_ [Sn En]]]]]].
      unfold check_part, fill in H.
      set (now := firstn (4 - length got) given) in *.
      assert (N : firstn (length now) given = now) by apply firstn_its_length.
      destruct (length (got ++ now) <? 4).
      + inversion H. subst. cbn [snd]. cbn [Nat.add] in EqT.
        rewrite N in EqT. cbn [app] in EqT. injection EqT as _ _ <-.
        rewrite <- app_assoc. now apply check_delivers.
      + destruct (msb_first (got ++ now) =? update 1 (data_s c))%Z;
          inversion H; subst; destruct St; discriminate.
    - inversion H. subst. destruct St; discriminate.
    - inversion H. subst. destruct St; discriminate.
  Qed.

  (** After any calls from the start. *)
  Theorem slow_delivers w T given room stop w' taken room' :
    calls_take call data_s (ZHead [], shaped_start) [] w T ->
    wcall w given room = Some (stop, w', taken, room') ->
    stop = ZWants \/ stop = ZFull ->
    forall cmf flg B, T ++ firstn taken given = cmf :: flg :: B ->
      fdict_set flg = false -> both B (data_s (snd w')) (stop = ZFull).
  Proof.
    intros Calls.
    assert (P : at_seen (ZHead [], shaped_start) [])
      by (unfold at_seen; cbn [fst snd];
          split; [reflexivity | split; [cbn; lia | exact seen_start]]).
    exact (wrapped_delivers _ _ _ _ _ _ _ _ (calls_keep_seen _ _ _ _ Calls P)).
  Qed.
End W.
