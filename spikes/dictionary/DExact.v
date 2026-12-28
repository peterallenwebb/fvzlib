(** * After a dictionary: no byte past the end, the data whatever the check, and a stream with bytes after it

    For step 7 of Milestone 4.  Written in the night to 2026-12-28,
    while the owner was away.  No review has seen it.

    Three things that the obligations without a dictionary say of a
    zlib stream, [InflateStream.v] obligations 4, 12 and 15, proven
    here of the function after a dictionary is taken:

    - no byte is used past the end of the stream;
    - what is written begins the data whatever comes where the check
      goes, no byte of the check is used before all the data is
      written, and no more than its four bytes are used;
    - a whole stream comes to its end when other bytes follow it in
      what is given.

    They stand on a fuller account of a stream that was refused:
    [bad_at].  Either the Deflate data was refused, or the data ended
    and the four bytes of the check are not its Adler-32. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeComplete ZlibStream ZlibDecode Adler32
  Adler32Facts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne.
Require Import Whole WholeFacts WholeExact.
Require Import DWhole DHistory DData DStream DAnswers.
Require InflateStream.
Require Import DStored DAsBlocks DOfRuns DOfZlib.
Require CallSettles.
Import ListNotations.

(** ** Where a refused stream stands *)
Definition bad_at (dict : list Z) (w : dwrapped) (U : list Z) : Prop :=
  (forall more x u,
     inflate_as zlib_checks ((as_blocks dict ++ U) ++ more) <> Decoded x u) \/
  (exists Tb got,
     U = Tb ++ got /\ length got = 4 /\
     deflate_after zlib_1_4 dict Tb (ddata (snd w)) /\
     msb_first got <> adler32 (ddata (snd w))).

Definition xplace (dict : list Z) (w : dwrapped) (U : list Z) : Prop :=
  if is_bad (fst w) then bad_at dict w U else dplace dict w U.

(** The check value is refused only with four bytes that are not the
    Adler-32 of the data. *)
Lemma check_bad c got given room before stop (w' : dwrapped) taken room' :
  length got < 4 ->
  check_part ddata c got given room before = Some (stop, w', taken, room') ->
  is_bad (fst w') = true ->
  exists t, taken = before + t /\ snd w' = c /\
            length (got ++ firstn t given) = 4 /\
            msb_first (got ++ firstn t given) <> adler32 (ddata c).
Proof.
  intros G. unfold check_part, fill.
  set (now := firstn (4 - length got) given).
  assert (N : firstn (length now) given = now) by apply firstn_its_length.
  assert (Ln : length now <= 4 - length got)
    by (unfold now; rewrite length_firstn; lia).
  destruct (length (got ++ now) <? 4) eqn:L.
  - intros H B. inversion H. subst. discriminate B.
  - apply Nat.ltb_ge in L.
    assert (L4 : length (got ++ now) = 4) by (rewrite length_app in *; lia).
    destruct (msb_first (got ++ now) =? update 1 (ddata c))%Z eqn:Eq;
      intros H B; inversion H; subst; [discriminate B|].
    exists (length now). rewrite N. repeat split; [exact L4|].
    apply Z.eqb_neq in Eq. now rewrite <- update_1.
Qed.

Lemma xstep dict w T given room stop w1 taken room' :
  all_bytes dict ->
  dwrapped_call w given room = Some (stop, w1, taken, room') ->
  all_bytes (T ++ firstn taken given) ->
  xplace dict w T -> xplace dict w1 (T ++ firstn taken given).
Proof.
  intros ABd H AB P. unfold xplace in P.
  destruct (is_bad (fst w)) eqn:B0.
  { destruct (bad_stays _ _ _ _ _ _ _ B0 H) as [-> ->].
    unfold xplace. rewrite B0. cbn [firstn]. now rewrite app_nil_r. }
  unfold xplace. destruct (is_bad (fst w1)) eqn:B1;
    [|exact (dstep_place dict _ _ _ _ _ _ _ _ H AB P)].
  destruct w as [p c]. unfold dwrapped_call, wrapped_call in H.
  destruct p as [got|got|id| |got| |]; try (exfalso; exact P);
    try discriminate B0.
  - (* in the data *)
    unfold dplace in P. cbn [fst snd] in P. unfold data_part in H.
    destruct (dcall c given room) as [[[[s c'] tk] rm]|] eqn:E;
      [|discriminate].
    destruct s.
    + (* the data has ended: the check value is wrong *)
      destruct (check_bad c' [] _ _ _ _ _ _ _ ltac:(cbn; lia) H B1)
        as [t [Et [Sc [L4 Ne]]]].
      subst taken. cbn [Nat.add app] in *.
      rewrite firstn_plus, app_assoc in AB. rewrite firstn_plus, app_assoc.
      right. exists (T ++ firstn tk given), (firstn t (skipn tk given)).
      rewrite Sc. split; [reflexivity|]. split; [exact L4|].
      split; [|exact Ne].
      apply (the_data_with_a_dictionary dict c T given room c' tk rm P E).
      apply Forall_app in AB. exact (proj1 AB).
    + inversion H. subst. cbn in B1. discriminate B1.
    + (* the data is refused *)
      inversion H. subst. cbn [Nat.add]. left. intros more x u D.
      rewrite (app_assoc (as_blocks dict)) in D.
      exact (refusal_decoded dict ABd _ _ _ _ _ _ _ _ _ _ P E D).
    + inversion H. subst. cbn in B1. discriminate B1.
  - (* in the check value *)
    unfold dplace in P. cbn [fst snd] in P. destruct P as [Tb [-> [G En]]].
    destruct (check_bad c got _ _ _ _ _ _ _ G H B1) as [t [Et [Sc [L4 Ne]]]].
    subst taken. cbn [Nat.add]. right.
    exists Tb, (got ++ firstn t given). rewrite Sc, <- app_assoc.
    split; [reflexivity|]. split; [exact L4|]. split; [exact En | exact Ne].
  - (* at the end *)
    inversion H. subst. cbn in B1. discriminate B1.
Qed.

Lemma wcalls_xplace dict w T w' T' :
  all_bytes dict ->
  wcalls w T w' T' -> all_bytes T' -> xplace dict w T -> xplace dict w' T'.
Proof.
  intro ABd.
  induction 1 as [w T|w T given room stop w1 taken room' w' T' H C IH];
    intros AB P; [exact P|].
  apply IH; [exact AB|].
  apply (xstep dict _ _ _ _ _ _ _ _ ABd H); [|exact P].
  destruct (wcalls_more _ _ _ _ C) as [more E]. rewrite E in AB.
  apply Forall_app in AB. exact (proj1 AB).
Qed.

(** ** What follows, of one place *)

(** What is written begins the data, whatever comes where the check
    goes. *)
Lemma x_written dict w U more data after :
  all_bytes dict -> xplace dict w U ->
  data_after dict (U ++ more) data after ->
  exists rest, data = ddata (snd w) ++ rest.
Proof.
  intros ABd P [compressed [E [A Ba]]].
  pose proof (after_decoded_more dict compressed data after ABd Ba A) as D.
  assert (X : (as_blocks dict ++ compressed) ++ after
              = (as_blocks dict ++ U) ++ more)
    by (now rewrite <- !app_assoc, <- E).
  rewrite X in D.
  assert (Two : forall Tb got,
            U = Tb ++ got ->
            deflate_after zlib_1_4 dict Tb (ddata (snd w)) ->
            exists rest, data = ddata (snd w) ++ rest).
  { intros Tb got -> En.
    assert (E' : Tb ++ (got ++ more) = compressed ++ after)
      by (now rewrite <- E, <- app_assoc).
    destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [Ed _]].
    exists []. now rewrite app_nil_r. }
  destruct w as [p c]. unfold xplace in P. cbn [fst snd] in *.
  destruct p as [got|got|id| |got| |]; cbn [is_bad] in P;
    try (exfalso; exact P).
  - unfold dplace in P. cbn [fst snd] in P.
    exact (written_begins_decoded dict ABd c U more data _ P D).
  - unfold dplace in P. cbn [fst snd] in P. destruct P as [Tb [Eu [_ En]]].
    exact (Two Tb got Eu En).
  - unfold dplace in P. cbn [fst snd] in P.
    destruct P as [c0 [t0 [Eu [En _]]]]. exact (Two c0 t0 Eu En).
  - destruct P as [No|[Tb [got [Eu [_ [En _]]]]]].
    + exfalso. exact (No _ _ _ D).
    + exact (Two Tb got Eu En).
Qed.

(** No byte of the check is used before all the data is written, and no
    more than its four bytes are used. *)
Lemma x_check dict w U data after :
  all_bytes dict -> xplace dict w U ->
  data_after dict U data after ->
  (after <> [] -> ddata (snd w) = data) /\ length after <= 4.
Proof.
  intros ABd P [compressed [E [A Ba]]].
  pose proof (after_decoded_more dict compressed data after ABd Ba A) as D.
  assert (X : (as_blocks dict ++ compressed) ++ after
              = (as_blocks dict ++ U) ++ [])
    by (now rewrite app_nil_r, <- !app_assoc, <- E).
  rewrite X in D.
  assert (Two : forall Tb got,
            U = Tb ++ got ->
            deflate_after zlib_1_4 dict Tb (ddata (snd w)) ->
            ddata (snd w) = data /\ got = after).
  { intros Tb got -> En.
    destruct (two_after dict _ _ _ _ _ _ ABd En A E) as [_ [Ed Ex]]. auto. }
  destruct w as [p c]. unfold xplace in P. cbn [fst snd] in *.
  destruct p as [got|got|id| |got| |]; cbn [is_bad] in P;
    try (exfalso; exact P).
  - unfold dplace in P. cbn [fst snd] in P.
    pose proof (taken_within dict ABd c U [] _ _ P D) as L.
    rewrite E, !length_app in L.
    destruct after; [split; [intro N; now contradiction N | cbn; lia]|].
    cbn [length] in L. lia.
  - unfold dplace in P. cbn [fst snd] in P. destruct P as [Tb [Eu [G En]]].
    destruct (Two Tb got Eu En) as [Ed <-]. split; [auto | lia].
  - unfold dplace in P. cbn [fst snd] in P.
    destruct P as [c0 [t0 [Eu [En [L0 _]]]]].
    destruct (Two c0 t0 Eu En) as [Ed <-]. split; [auto | lia].
  - destruct P as [No|[Tb [got [Eu [L4 [En _]]]]]].
    + exfalso. exact (No _ _ _ D).
    + destruct (Two Tb got Eu En) as [Ed <-]. split; [auto | lia].
Qed.

(** No byte is used past the end of the stream. *)
Lemma x_never_past dict w U n data :
  all_bytes dict -> all_bytes U -> xplace dict w U ->
  n <= length U -> body_after dict (firstn n U) data -> n = length U.
Proof.
  intros ABd AU P Ln [compressed [trailer [E [A [At [Lt _]]]]]].
  assert (Da : data_after dict U data (trailer ++ skipn n U)).
  { exists compressed. split; [|split; [exact A|]].
    - now rewrite app_assoc, <- E, firstn_skipn.
    - apply Forall_app. split; [exact At|].
      rewrite <- (firstn_skipn n U) in AU. apply Forall_app in AU.
      exact (proj2 AU). }
  destruct (x_check dict w U data _ ABd P Da) as [_ L].
  rewrite length_app, Lt, length_skipn in L. lia.
Qed.

(** ** Of the whole call *)
Lemma after_place dict s U W :
  all_bytes dict -> after_dict dict s U W -> all_bytes U ->
  exists w, enter (dunder s) = DWrapped w None /\ xplace dict w U /\
            ddata (snd w) = W.
Proof.
  intros ABd [Dd [w [Eu [Cw [Ed En]]]]] AU.
  exists w. split; [exact Eu|]. split.
  - apply (wcalls_xplace dict _ _ _ _ ABd Cw AU).
    unfold xplace, dplace. cbn [fst snd is_bad]. constructor.
  - unfold ddata. rewrite En, Ed.
    now rewrite skipn_app, skipn_all, Nat.sub_diag.
Qed.

Theorem zlib_never_past dict s U W n data :
  all_bytes dict -> after_dict dict s U W -> all_bytes U ->
  n <= length U -> body_after dict (firstn n U) data -> n = length U.
Proof.
  intros ABd Af AU Ln B.
  destruct (after_place dict s U W ABd Af AU) as [w [_ [P _]]].
  exact (x_never_past dict w U n data ABd AU P Ln B).
Qed.

Theorem zlib_data_whatever_the_check dict s U W more data after :
  all_bytes dict -> after_dict dict s U W -> all_bytes U ->
  data_after dict (U ++ more) data after ->
  exists rest, data = W ++ rest.
Proof.
  intros ABd Af AU Da.
  destruct (after_place dict s U W ABd Af AU) as [w [_ [P <-]]].
  exact (x_written dict w U more data after ABd P Da).
Qed.

Theorem zlib_check_comes_last dict s U W data after :
  all_bytes dict -> after_dict dict s U W -> all_bytes U ->
  data_after dict U data after ->
  (after <> [] -> W = data) /\ length after <= 4.
Proof.
  intros ABd Af AU Da.
  destruct (after_place dict s U W ABd Af AU) as [w [_ [P <-]]].
  exact (x_check dict w U data after ABd P Da).
Qed.

(** ** A whole stream, with other bytes after it *)
Lemma wrapped_to_end_more dict (w : dwrapped) U rest extra room data :
  all_bytes dict -> all_bytes extra ->
  bplace dict w U ->
  body_after dict (U ++ rest) data ->
  length data <= length (ddata (snd w)) + room ->
  exists w' room',
    dwrapped_call w (rest ++ extra) room
    = Some (ZDone, w', length rest, room') /\
    ddata (snd w') = data.
Proof.
  intros ABd Ax P [compressed [trailer [E [A [At [Lt Mt]]]]]] Rm.
  assert (F4 : forall l, length l = 4 -> firstn 4 (l ++ extra) = l).
  { intros l L. rewrite firstn_app, L, Nat.sub_diag, firstn_O, app_nil_r.
    apply firstn_all2. lia. }
  destruct w as [p c]. unfold bplace in P. cbn [fst snd] in *.
  destruct p as [got|got|id| |got| |]; cbn [is_bad] in P;
    try (exfalso; exact P).
  - (* in the data *)
    unfold dplace in P. cbn [fst snd] in P.
    pose proof (after_decoded_more dict compressed data trailer ABd At A)
      as D.
    assert (X : (as_blocks dict ++ compressed) ++ trailer
                = (as_blocks dict ++ U) ++ rest)
      by (now rewrite <- !app_assoc, <- E).
    rewrite X in D.
    pose proof (taken_within dict ABd c U rest _ _ P D) as L.
    rewrite length_app in L.
    destruct (app_split U rest compressed trailer E ltac:(lia))
      as [r [-> ->]].
    assert (Bx : all_bytes (trailer ++ extra))
      by (apply Forall_app; split; assumption).
    destruct (comes_to_end_more dict ABd c U r (trailer ++ extra) data room
                P A Bx Rm) as [cd' [room' [C Ed']]].
    exists (ZEnd, cd'), room'. split; [|exact Ed'].
    unfold dwrapped_call, wrapped_call, data_part.
    rewrite <- app_assoc, C.
    rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
    unfold check_part, fill. cbn [length Nat.sub app].
    rewrite (F4 trailer Lt).
    replace (length trailer <? 4) with false
      by (symmetry; apply Nat.ltb_ge; lia).
    rewrite update_1, Ed', Mt, Z.eqb_refl.
    repeat f_equal. rewrite length_app. lia.
  - (* in the check value *)
    unfold dplace in P. cbn [fst snd] in P. destruct P as [Tb [-> [G En]]].
    assert (E' : Tb ++ (got ++ rest) = compressed ++ trailer)
      by (now rewrite <- E, <- app_assoc).
    destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [Ed Ex]].
    exists (ZEnd, c), room. split; [|exact Ed].
    assert (Lg : length got + length rest = 4)
      by (rewrite <- Lt, <- Ex, length_app; reflexivity).
    unfold dwrapped_call, wrapped_call, check_part, fill.
    assert (Fr : firstn (4 - length got) (rest ++ extra) = rest).
    { rewrite firstn_app.
      replace (4 - length got - length rest) with 0 by lia.
      rewrite firstn_O, app_nil_r. apply firstn_all2. lia. }
    rewrite Fr, Ex.
    replace (length trailer <? 4) with false
      by (symmetry; apply Nat.ltb_ge; lia).
    now rewrite update_1, Ed, Mt, Z.eqb_refl.
  - (* at the end *)
    unfold dplace in P. cbn [fst snd] in P.
    destruct P as [c0 [t0 [-> [En [L0 _]]]]].
    assert (E' : c0 ++ (t0 ++ rest) = compressed ++ trailer)
      by (now rewrite <- E, <- app_assoc).
    destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [Ed Ex]].
    assert (rest = []).
    { pose proof (f_equal (@length Z) Ex) as Le.
      rewrite length_app, L0, Lt in Le.
      destruct rest; [reflexivity | cbn [length] in Le; lia]. }
    subst rest. exists (ZEnd, c), room. now split.
  - (* after a refusal: there is no such stream *)
    exfalso. exact (P rest data
      (ex_intro _ compressed (ex_intro _ trailer
         (conj E (conj A (conj At (conj Lt Mt))))))).
Qed.

Theorem zlib_comes_to_end_more dict s U W c rest extra data :
  all_bytes dict ->
  after_dict dict s U W -> all_bytes U -> dmade s = true ->
  InflateStream.given c = rest ++ extra -> all_bytes extra ->
  body_after dict (U ++ rest) data ->
  length data <= length W + InflateStream.room c ->
  exists a s1,
    dwhole_call s c = Some (a, s1) /\
    InflateStream.ret a = InflateStream.Z_STREAM_END /\
    InflateStream.used a = length rest /\
    W ++ InflateStream.written a = data /\
    InflateStream.asked a = false.
Proof.
  intros ABd [Dd [w [Eu [Cw [Ed En]]]]] AU Mk Eg Ax B Rm.
  assert (P0 : bplace dict (ZBody, (seed shaped_start_f dict, length dict)) [])
    by (unfold bplace, dplace; cbn [fst snd is_bad]; constructor).
  pose proof (wcalls_bplace dict _ _ _ _ ABd Cw AU P0) as P.
  assert (Ew0 : ddata (snd w) = W).
  { unfold ddata. rewrite En, Ed.
    now rewrite skipn_app, skipn_all, Nat.sub_diag. }
  destruct (wrapped_to_end_more dict w U rest extra
              (InflateStream.room c) data ABd Ax P B
              ltac:(rewrite Ew0; exact Rm)) as [w' [room' [Ew Ed']]].
  assert (Pd : dplace dict w U).
  { apply (wcalls_place dict _ _ _ _ Cw AU).
    unfold dplace. cbn [fst snd]. constructor. }
  destruct (dwrapped_extends dict _ _ _ _ _ _ _ _ Pd Ew) as [[more Em] En'].
  assert (Wm : W ++ more = data).
  { rewrite <- Ed'. unfold ddata. rewrite En', En, Em, Ed.
    now rewrite <- app_assoc, skipn_app, skipn_all, Nat.sub_diag. }
  unfold dwhole_call. rewrite Dd, Eu. cbn [dstep]. rewrite Eg, Ew.
  cbv zeta. rewrite Mk. cbn [andb orb].
  do 2 eexists. split; [reflexivity|].
  cbn [InflateStream.ret InflateStream.used InflateStream.written
       InflateStream.asked ret_of].
  repeat split.
  rewrite !dall_wrapped, Em, skipn_app, skipn_all, Nat.sub_diag.
  exact Wm.
Qed.

(** ** What is always done

    Obligations 13, 21 and 22 of the text without a dictionary, of the
    function after a dictionary is taken: output that waits is written;
    a wrong check is refused when it can be; and a check that is cut
    short is waited for.  A reader with no part in the draft found on
    2026-12-28 that the draft did not say them. *)

Lemma check_part_keeps (c : dshaped) got given room before stop
    (w' : dwrapped) taken room' :
  check_part ddata c got given room before = Some (stop, w', taken, room') ->
  snd w' = c.
Proof.
  unfold check_part, fill. cbv beta iota zeta.
  destruct (length (got ++ firstn (4 - length got) given) <? 4);
    [|destruct (msb_first (got ++ firstn (4 - length got) given)
                =? update 1 (ddata c))%Z];
    intro H; injection H as _ <- _ _; reflexivity.
Qed.

(** A wrong check is refused when it can be: the rest of the Deflate
    data and four bytes that are not its check, with room for the
    data, whatever follows them. *)
Lemma wrapped_wrong_check dict (w : dwrapped) U rest extra room data after :
  all_bytes dict -> all_bytes extra ->
  xplace dict w U ->
  data_after dict (U ++ rest) data after -> length after = 4 ->
  msb_first after <> adler32 data ->
  length data <= length (ddata (snd w)) + room ->
  exists w' room',
    dwrapped_call w (rest ++ extra) room
    = Some (ZRefused, w', length rest, room') /\
    ddata (snd w') = data.
Proof.
  intros ABd Ax P [compressed [E [A Ba]]] L4 Wrong Rm.
  assert (F4 : firstn 4 (after ++ extra) = after).
  { rewrite firstn_app, L4, Nat.sub_diag, firstn_O, app_nil_r.
    apply firstn_all2. lia. }
  destruct w as [p c]. unfold xplace in P. cbn [fst snd] in *.
  destruct p as [got|got|id| |got| |]; cbn [is_bad] in P;
    try (exfalso; exact P).
  - (* in the data *)
    unfold dplace in P. cbn [fst snd] in P.
    pose proof (after_decoded_more dict compressed data after ABd Ba A) as D.
    assert (X : (as_blocks dict ++ compressed) ++ after
                = (as_blocks dict ++ U) ++ rest)
      by (now rewrite <- !app_assoc, <- E).
    rewrite X in D.
    pose proof (taken_within dict ABd c U rest _ _ P D) as L.
    rewrite length_app in L.
    destruct (app_split U rest compressed after E ltac:(lia))
      as [r [-> ->]].
    assert (Bx : all_bytes (after ++ extra))
      by (apply Forall_app; split; assumption).
    destruct (comes_to_end_more dict ABd c U r (after ++ extra) data room
                P A Bx Rm) as [cd' [room' [C Ed']]].
    exists (ZBad, cd'), room'. split; [|exact Ed'].
    unfold dwrapped_call, wrapped_call, data_part.
    rewrite <- app_assoc, C.
    rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
    unfold check_part, fill. cbn [length Nat.sub app].
    rewrite F4.
    replace (length after <? 4) with false
      by (symmetry; apply Nat.ltb_ge; lia).
    rewrite update_1, Ed'.
    destruct (Z.eqb_spec (msb_first after) (adler32 data)) as [Q|_];
      [now contradiction Wrong|].
    repeat f_equal. rewrite length_app. lia.
  - (* in the check value *)
    unfold dplace in P. cbn [fst snd] in P. destruct P as [Tb [-> [G En]]].
    assert (E' : Tb ++ (got ++ rest) = compressed ++ after)
      by (now rewrite <- E, <- app_assoc).
    destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [Ed Ex]].
    exists (ZBad, c), room. split; [|exact Ed].
    assert (Lg : length got + length rest = 4)
      by (rewrite <- L4, <- Ex, length_app; reflexivity).
    unfold dwrapped_call, wrapped_call, check_part, fill.
    assert (Fr : firstn (4 - length got) (rest ++ extra) = rest).
    { rewrite firstn_app.
      replace (4 - length got - length rest) with 0 by lia.
      rewrite firstn_O, app_nil_r. apply firstn_all2. lia. }
    rewrite Fr, Ex.
    replace (length after <? 4) with false
      by (symmetry; apply Nat.ltb_ge; lia).
    rewrite update_1, Ed.
    destruct (Z.eqb_spec (msb_first after) (adler32 data)) as [Q|_];
      [now contradiction Wrong|].
    reflexivity.
  - (* at the end: the check was right *)
    exfalso. unfold dplace in P. cbn [fst snd] in P.
    destruct P as [c0 [t0 [-> [En [L0 M0]]]]].
    assert (E' : c0 ++ (t0 ++ rest) = compressed ++ after)
      by (now rewrite <- E, <- app_assoc).
    destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [Ed Ex]].
    assert (rest = []).
    { pose proof (f_equal (@length Z) Ex) as Le.
      rewrite length_app, L0, L4 in Le.
      destruct rest; [reflexivity | cbn [length] in Le; lia]. }
    subst rest. rewrite app_nil_r in Ex. apply Wrong.
    rewrite <- Ex, <- Ed. exact M0.
  - (* after a refusal *)
    destruct P as [No|[Tb [got [-> [Lg [En Mg]]]]]].
    + exfalso.
      pose proof (after_decoded_more dict compressed data after ABd Ba A)
        as D.
      assert (X : (as_blocks dict ++ compressed) ++ after
                  = (as_blocks dict ++ U) ++ rest)
        by (now rewrite <- !app_assoc, <- E).
      rewrite X in D. exact (No _ _ _ D).
    + assert (E' : Tb ++ (got ++ rest) = compressed ++ after)
        by (now rewrite <- E, <- app_assoc).
      destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [Ed Ex]].
      assert (rest = []).
      { pose proof (f_equal (@length Z) Ex) as Le.
        rewrite length_app, Lg, L4 in Le.
        destruct rest; [reflexivity | cbn [length] in Le; lia]. }
      subst rest. exists (ZBad, c), room. split; [reflexivity | exact Ed].
Qed.

(** A check that is cut short is waited for: the rest of the Deflate
    data and fewer than four bytes after it, with room for the data.
    All that is given is used, and all the data is written. *)
Lemma wrapped_short_check dict (w : dwrapped) U given room data after :
  all_bytes dict ->
  xplace dict w U ->
  data_after dict (U ++ given) data after -> length after < 4 ->
  length data <= length (ddata (snd w)) + room ->
  exists w' room',
    dwrapped_call w given room = Some (ZWants, w', length given, room') /\
    ddata (snd w') = data.
Proof.
  intros ABd P [compressed [E [A Ba]]] L4 Rm.
  destruct w as [p c]. unfold xplace in P. cbn [fst snd] in *.
  destruct p as [got|got|id| |got| |]; cbn [is_bad] in P;
    try (exfalso; exact P).
  - (* in the data *)
    unfold dplace in P. cbn [fst snd] in P.
    pose proof (after_decoded_more dict compressed data after ABd Ba A) as D.
    assert (X : (as_blocks dict ++ compressed) ++ after
                = (as_blocks dict ++ U) ++ given)
      by (now rewrite <- !app_assoc, <- E).
    rewrite X in D.
    pose proof (taken_within dict ABd c U given _ _ P D) as L.
    rewrite length_app in L.
    destruct (app_split U given compressed after E ltac:(lia))
      as [r [-> ->]].
    destruct (comes_to_end_more dict ABd c U r after data room P A Ba Rm)
      as [cd' [room' [C Ed']]].
    exists (ZCheck after, cd'), room'. split; [|exact Ed'].
    unfold dwrapped_call, wrapped_call, data_part. rewrite C.
    rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
    unfold check_part, fill. cbn [length Nat.sub app].
    rewrite (firstn_all2 (n := 4) after) by lia.
    replace (length after <? 4) with true
      by (symmetry; apply Nat.ltb_lt; lia).
    repeat f_equal. rewrite length_app. lia.
  - (* in the check value *)
    unfold dplace in P. cbn [fst snd] in P. destruct P as [Tb [-> [G En]]].
    assert (E' : Tb ++ (got ++ given) = compressed ++ after)
      by (now rewrite <- E, <- app_assoc).
    destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [Ed Ex]].
    exists (ZCheck (got ++ given), c), room. split; [|exact Ed].
    assert (Lg : length got + length given < 4)
      by (rewrite <- length_app, Ex; exact L4).
    unfold dwrapped_call, wrapped_call, check_part, fill.
    rewrite (firstn_all2 (n := 4 - length got) given) by lia.
    replace (length (got ++ given) <? 4) with true
      by (symmetry; apply Nat.ltb_lt; rewrite length_app; lia).
    reflexivity.
  - (* at the end *)
    exfalso. unfold dplace in P. cbn [fst snd] in P.
    destruct P as [c0 [t0 [-> [En [L0 _]]]]].
    assert (E' : c0 ++ (t0 ++ given) = compressed ++ after)
      by (now rewrite <- E, <- app_assoc).
    destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [_ Ex]].
    pose proof (f_equal (@length Z) Ex) as Le.
    rewrite length_app in Le. lia.
  - (* after a refusal *)
    exfalso. destruct P as [No|[Tb [got [-> [Lg [En _]]]]]].
    + pose proof (after_decoded_more dict compressed data after ABd Ba A)
        as D.
      assert (X : (as_blocks dict ++ compressed) ++ after
                  = (as_blocks dict ++ U) ++ given)
        by (now rewrite <- !app_assoc, <- E).
      rewrite X in D. exact (No _ _ _ D).
    + assert (E' : Tb ++ (got ++ given) = compressed ++ after)
        by (now rewrite <- E, <- app_assoc).
      destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [_ Ex]].
      pose proof (f_equal (@length Z) Ex) as Le.
      rewrite length_app in Le. lia.
Qed.

(** Output that waits is written: all the Deflate data has been used,
    not all of it is written, and there is room. *)
Lemma wrapped_writes_on dict (w : dwrapped) U given room data after stop
    (w' : dwrapped) taken room' :
  all_bytes dict -> all_bytes given ->
  xplace dict w U ->
  data_after dict U data after ->
  ddata (snd w) <> data -> 0 < room ->
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  ddata (snd w') <> ddata (snd w).
Proof.
  intros ABd Bg P [compressed [E [A Ba]]] Nw Pos H.
  destruct w as [p c]. unfold xplace in P. cbn [fst snd] in *.
  destruct p as [got|got|id| |got| |]; cbn [is_bad] in P;
    try (exfalso; exact P).
  - (* in the data *)
    unfold dplace in P. cbn [fst snd] in P.
    pose proof (after_decoded_more dict compressed data after ABd Ba A) as D.
    assert (X : (as_blocks dict ++ compressed) ++ after
                = (as_blocks dict ++ U) ++ [])
      by (now rewrite app_nil_r, <- !app_assoc, <- E).
    rewrite X in D.
    pose proof (taken_within dict ABd c U [] _ _ P D) as L.
    rewrite E, !length_app in L.
    assert (after = [])
      by (destruct after; [reflexivity | cbn [length] in L; lia]).
    subst after. rewrite app_nil_r in E. subst U.
    unfold dwrapped_call, wrapped_call, data_part in H.
    destruct (dcall c given room) as [[[[st cd'] tk] rm]|] eqn:C;
      [|discriminate H].
    pose proof (writes_on dict ABd c compressed given room data st cd' tk rm
                  P A Bg Nw Pos C) as Wn.
    destruct st.
    + apply check_part_keeps in H. rewrite H. exact Wn.
    + injection H as _ <- _ _. exact Wn.
    + injection H as _ <- _ _. exact Wn.
    + injection H as _ <- _ _. exact Wn.
  - (* in the check value: all the data is written *)
    exfalso. unfold dplace in P. cbn [fst snd] in P.
    destruct P as [Tb [-> [G En]]].
    destruct (two_after dict _ _ _ _ _ _ ABd En A E) as [_ [Ed _]].
    exact (Nw Ed).
  - (* at the end *)
    exfalso. unfold dplace in P. cbn [fst snd] in P.
    destruct P as [c0 [t0 [-> [En _]]]].
    destruct (two_after dict _ _ _ _ _ _ ABd En A E) as [_ [Ed _]].
    exact (Nw Ed).
  - (* after a refusal *)
    exfalso. destruct P as [No|[Tb [got [-> [_ [En _]]]]]].
    + pose proof (after_decoded_more dict compressed data after ABd Ba A)
        as D.
      assert (X : (as_blocks dict ++ compressed) ++ after
                  = (as_blocks dict ++ U) ++ [])
        by (now rewrite app_nil_r, <- !app_assoc, <- E).
      rewrite X in D. exact (No _ _ _ D).
    + destruct (two_after dict _ _ _ _ _ _ ABd En A E) as [_ [Ed _]].
      exact (Nw Ed).
Qed.

(** ** What a call leaves unread

    For obligation 24 after a dictionary. *)

(** The check value never stops for want of room. *)
Lemma check_part_not_full (c : dshaped) got given room before stop
    (w' : dwrapped) taken room' :
  check_part ddata c got given room before = Some (stop, w', taken, room') ->
  stop <> ZFull.
Proof.
  unfold check_part, fill. cbv beta iota zeta.
  destruct (length (got ++ firstn (4 - length got) given) <? 4);
    [|destruct (msb_first (got ++ firstn (4 - length got) given)
                =? update 1 (ddata c))%Z];
    intro H; injection H as <- _ _ _; discriminate.
Qed.

(** A call of the function for a zlib stream after its dictionary that
    stops for want of room has settled the next byte. *)
Lemma wrapped_settles dict (w : dwrapped) U given room (w' : dwrapped)
    taken room' :
  all_bytes dict ->
  xplace dict w U ->
  dwrapped_call w given room = Some (ZFull, w', taken, room') ->
  CallSettles.settled zlib_checks
    ((as_blocks dict ++ U) ++ firstn taken given) (dict ++ ddata (snd w')).
Proof.
  intros ABd P H.
  destruct w as [p c]. unfold xplace in P. cbn [fst snd] in *.
  unfold dwrapped_call, wrapped_call in H.
  destruct p as [got|got|id| |got| |]; cbn [is_bad] in P;
    try (exfalso; exact P); try discriminate H.
  - unfold dplace in P. cbn [fst snd] in P. unfold data_part in H.
    destruct (dcall c given room) as [[[[st cd'] tk] rm]|] eqn:C;
      [|discriminate H].
    destruct st; try discriminate H.
    + exfalso. exact (check_part_not_full _ _ _ _ _ _ _ _ _ H eq_refl).
    + injection H as <- <- _. cbn [snd].
      exact (settles_on dict ABd c U given room cd' tk rm P C).
  - exfalso. exact (check_part_not_full _ _ _ _ _ _ _ _ _ H eq_refl).
Qed.
