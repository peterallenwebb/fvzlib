(** * A refusal of a zlib stream after its dictionary is of a wrong stream

    After the dictionary is taken, a call that
    returns [Z_DATA_ERROR] has used bytes that begin no rest of a zlib
    stream with that dictionary: whether the Deflate data was refused,
    or the check value was wrong. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeComplete ZlibStream ZlibDecode Adler32
  Adler32Facts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne.
Require Import Whole WholeFacts WholeExact.
Require Import DWhole DHistory DData DStream DAnswers.
Require InflateStream.
Require Import DStored DAsBlocks DOfRuns.
Import ListNotations.

(** Two Deflate streams with one dictionary before them, one at the
    start of the other's bytes, are the same stream. *)
Lemma two_after dict a da b db x y :
  all_bytes dict ->
  deflate_after zlib_1_4 dict a da -> deflate_after zlib_1_4 dict b db ->
  a ++ x = b ++ y -> a = b /\ da = db /\ x = y.
Proof.
  intros AB A B E.
  pose proof (after_as_block dict a da AB A) as Za.
  pose proof (after_as_block dict b db AB B) as Zb.
  assert (E' : (as_blocks dict ++ a) ++ x = (as_blocks dict ++ b) ++ y)
    by (now rewrite <- !app_assoc, E).
  destruct (two_streams zlib_checks zlib_1_4
              zlib_checks_cover zlib_unambiguous _ _ _ _ _ _ Za Zb E')
    as [Eb [Ed Ex]].
  apply app_inv_head in Eb. apply app_inv_head in Ed. now repeat split.
Qed.

Definition is_bad (p : zplace) : bool :=
  match p with ZBad => true | _ => false end.

(** No rest of a zlib stream with the dictionary begins with [U]. *)
Definition no_stream (dict U : list Z) : Prop :=
  forall more data, ~ body_after dict (U ++ more) data.

(** [dplace] of [DStream.v], and of a refused place that nothing
    begins with the bytes taken. *)
Definition bplace (dict : list Z) (w : dwrapped) (U : list Z) : Prop :=
  if is_bad (fst w) then no_stream dict U else dplace dict w U.

(** The check value is wrong: then no stream. *)
Lemma check_refuses dict c Tb got given room before stop (w' : dwrapped)
    taken room' :
  all_bytes dict ->
  (forall t, taken = before + t ->
             deflate_after zlib_1_4 dict Tb (ddata c)) ->
  length got < 4 ->
  check_part ddata c got given room before = Some (stop, w', taken, room') ->
  is_bad (fst w') = true ->
  exists t, taken = before + t /\
            no_stream dict ((Tb ++ got) ++ firstn t given).
Proof.
  intros AB En0 G. unfold check_part, fill.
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
    pose proof (En0 _ eq_refl) as En.
    exists (length now). split; [reflexivity|]. rewrite N.
    intros more data [compressed [trailer [E [A [_ [Lt Mt]]]]]].
    assert (E' : Tb ++ ((got ++ now) ++ more) = compressed ++ trailer)
      by (now rewrite <- E, <- !app_assoc).
    destruct (two_after dict _ _ _ _ _ _ AB En A E') as [_ [Ed Ex]].
    assert (more = []).
    { pose proof (f_equal (@length Z) Ex) as Le.
      rewrite length_app, L4, Lt in Le.
      destruct more; [reflexivity | cbn [length] in Le; lia]. }
    subst more. rewrite app_nil_r in Ex. subst trailer.
    apply Z.eqb_neq in Eq. apply Eq. now rewrite update_1, Ed.
Qed.

Lemma bad_stays (w : dwrapped) given room stop w1 taken room' :
  is_bad (fst w) = true ->
  dwrapped_call w given room = Some (stop, w1, taken, room') ->
  w1 = w /\ taken = 0.
Proof.
  destruct w as [p c]. destruct p; try discriminate. intros _ H.
  unfold dwrapped_call, wrapped_call in H. inversion H. now split.
Qed.

(** One call keeps the place. *)
Lemma bstep dict w T given room stop w1 taken room' :
  all_bytes dict ->
  dwrapped_call w given room = Some (stop, w1, taken, room') ->
  all_bytes (T ++ firstn taken given) ->
  bplace dict w T -> bplace dict w1 (T ++ firstn taken given).
Proof.
  intros ABd H AB P. unfold bplace in P.
  destruct (is_bad (fst w)) eqn:B0.
  { destruct (bad_stays _ _ _ _ _ _ _ B0 H) as [-> ->].
    unfold bplace. rewrite B0. cbn [firstn]. now rewrite app_nil_r. }
  unfold bplace. destruct (is_bad (fst w1)) eqn:B1;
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
      assert (En : forall t, taken = 0 + tk + t ->
                deflate_after zlib_1_4 dict (T ++ firstn tk given) (ddata c')).
      { intros t Et.
        apply (the_data_with_a_dictionary dict c T given room c' tk rm P E).
        subst taken. cbn [Nat.add] in AB.
        rewrite firstn_plus, app_assoc in AB.
        apply Forall_app in AB. exact (proj1 AB). }
      destruct (check_refuses dict c' (T ++ firstn tk given) [] _ _ _ _ _ _ _
                  ABd En ltac:(cbn; lia) H B1) as [t [Et Pc]].
      subst taken. cbn [Nat.add]. rewrite firstn_plus, app_assoc.
      now rewrite app_nil_r in Pc.
    + inversion H. subst. cbn in B1. discriminate B1.
    + (* the data is refused *)
      inversion H. subst. cbn [Nat.add].
      intros more data [compressed [trailer [Eb [A [At _]]]]].
      pose proof (after_decoded_more dict compressed data trailer ABd At A)
        as D.
      rewrite <- app_assoc, <- Eb in D.
      replace (as_blocks dict ++ (T ++ firstn taken given) ++ more)
        with (((as_blocks dict ++ T) ++ firstn taken given) ++ more) in D
        by (now rewrite <- !app_assoc).
      exact (refusal_decoded dict ABd _ _ _ _ _ _ _ _ _ _ P E D).
    + inversion H. subst. cbn in B1. discriminate B1.
  - (* in the check value *)
    unfold dplace in P. cbn [fst snd] in P. destruct P as [Tb [-> [G En]]].
    destruct (check_refuses dict c Tb got _ _ _ _ _ _ _ ABd (fun _ _ => En)
                G H B1) as [t [Et Pc]].
    subst taken. exact Pc.
  - (* at the end *)
    inversion H. subst. cbn in B1. discriminate B1.
Qed.

Lemma wcalls_bplace dict w T w' T' :
  all_bytes dict ->
  wcalls w T w' T' -> all_bytes T' -> bplace dict w T -> bplace dict w' T'.
Proof.
  intro ABd.
  induction 1 as [w T|w T given room stop w1 taken room' w' T' H C IH];
    intros AB P; [exact P|].
  apply IH; [exact AB|].
  apply (bstep dict _ _ _ _ _ _ _ _ ABd H); [|exact P].
  destruct (wcalls_more _ _ _ _ C) as [more E]. rewrite E in AB.
  apply Forall_app in AB. exact (proj1 AB).
Qed.

(** A call that is refused leaves the refused place. *)
Lemma refused_leaves (w : dwrapped) given room w' taken room' :
  dwrapped_call w given room = Some (ZRefused, w', taken, room') ->
  is_bad (fst w') = true.
Proof.
  assert (Ck : forall c got gv rm before (w1 : dwrapped) t rm',
             check_part ddata c got gv rm before
             = Some (ZRefused, w1, t, rm') -> is_bad (fst w1) = true).
  { intros c got gv rm before w1 t rm'. unfold check_part.
    destruct (fill 4 got gv) as [g n].
    destruct (length g <? 4);
      [|destruct (msb_first g =? update 1 (ddata c))%Z];
      intro H; inversion H; reflexivity. }
  assert (Dt : forall c gv rm before (w1 : dwrapped) t rm',
             data_part dcall ddata c gv rm before
             = Some (ZRefused, w1, t, rm') -> is_bad (fst w1) = true).
  { intros c gv rm before w1 t rm'. unfold data_part.
    destruct (dcall c gv rm) as [[[[s c'] tk] r]|]; [|discriminate].
    destruct s; [apply Ck| | |]; intro H; inversion H; reflexivity. }
  assert (Id : forall c got gv rm before (w1 : dwrapped) t rm',
             id_part c got gv rm before
             = Some (ZRefused, w1, t, rm') -> is_bad (fst w1) = true).
  { intros c got gv rm before w1 t rm'. unfold id_part.
    destruct (fill 4 got gv) as [g n].
    destruct (length g <? 4); intro H; inversion H. }
  destruct w as [p c]. unfold dwrapped_call, wrapped_call.
  destruct p as [got|got|id| |got| |]; intro H.
  - unfold head_part in H. destruct (fill 2 got given) as [got' n].
    destruct got' as [|cmf [|flg [|z l]]]; try (inversion H; fail).
    destruct (header_ok cmf flg); [|inversion H; reflexivity].
    destruct (fdict_set flg); [exact (Id _ _ _ _ _ _ _ _ H)
                              | exact (Dt _ _ _ _ _ _ _ H)].
  - exact (Id _ _ _ _ _ _ _ _ H).
  - inversion H.
  - exact (Dt _ _ _ _ _ _ _ H).
  - exact (Ck _ _ _ _ _ _ _ _ H).
  - inversion H.
  - inversion H. reflexivity.
Qed.

(** **A refusal is of a wrong stream.**  After the dictionary is
    taken, the calls have used [U].  A call that then returns
    [Z_DATA_ERROR], having had the memory it asked for, has used bytes
    with which, after [U], no rest of a zlib stream with that
    dictionary begins. *)
Theorem zlib_refusal_is_sound dict s U W c a s1 more data :
  all_bytes dict ->
  after_dict dict s U W ->
  all_bytes (U ++ firstn (InflateStream.used a) (InflateStream.given c)) ->
  had_its_memory c a ->
  dwhole_call s c = Some (a, s1) ->
  InflateStream.ret a = InflateStream.Z_DATA_ERROR ->
  ~ body_after dict
      ((U ++ firstn (InflateStream.used a) (InflateStream.given c)) ++ more)
      data.
Proof.
  intros ABd [Dd [w [Eu [Cw _]]]] AB G H R.
  destruct (granted_call _ _ _ _ Dd G H)
    as [stop [u' [taken [St [_ [_ [Us [_ Rt]]]]]]]].
  rewrite R in Rt. symmetry in Rt. apply ret_refused in Rt. subst stop.
  rewrite Eu in St. cbn [dstep] in St.
  destruct (dwrapped_call w (InflateStream.given c) (InflateStream.room c))
    as [[[[st w'] tk] rm]|] eqn:Ew; [|discriminate].
  injection St as -> _ <-.
  assert (P : bplace dict w U).
  { apply (wcalls_bplace dict _ _ _ _ ABd Cw).
    - apply Forall_app in AB. exact (proj1 AB).
    - unfold bplace, dplace. cbn [fst snd is_bad]. constructor. }
  rewrite Us in *.
  pose proof (bstep dict _ _ _ _ _ _ _ _ ABd Ew AB P) as P1.
  unfold bplace in P1. rewrite (refused_leaves _ _ _ _ _ _ Ew) in P1.
  exact (P1 more data).
Qed.

(** ** A stream that is one comes to its end *)

Lemma app_split {A : Type} (a x b y : list A) :
  a ++ x = b ++ y -> length a <= length b ->
  exists r, b = a ++ r /\ x = r ++ y.
Proof.
  revert b. induction a as [|h a IH]; intros b E L.
  - exists b. now split.
  - destruct b as [|h' b]; [cbn in L; lia|].
    cbn in E. injection E as -> E. cbn in L.
    destruct (IH b E ltac:(lia)) as [r [-> ->]]. exists r. now split.
Qed.

(** One call of the wrapper, given the rest of the stream and room for
    the rest of its data, ends the stream. *)
Lemma wrapped_to_end dict (w : dwrapped) U given room data :
  all_bytes dict ->
  bplace dict w U ->
  body_after dict (U ++ given) data ->
  length data <= length (ddata (snd w)) + room ->
  exists w' room',
    dwrapped_call w given room = Some (ZDone, w', length given, room') /\
    ddata (snd w') = data.
Proof.
  intros ABd P [compressed [trailer [E [A [At [Lt Mt]]]]]] Rm.
  destruct w as [p c]. unfold bplace in P. cbn [fst snd] in *.
  destruct p as [got|got|id| |got| |]; cbn [is_bad] in P;
    try (exfalso; exact P).
  - (* in the data *)
    unfold dplace in P. cbn [fst snd] in P.
    pose proof (after_decoded_more dict compressed data trailer ABd At A)
      as D.
    assert (X : (as_blocks dict ++ compressed) ++ trailer
                = (as_blocks dict ++ U) ++ given)
      by (now rewrite <- !app_assoc, <- E).
    rewrite X in D.
    pose proof (taken_within dict ABd c U given _ _ P D) as L.
    rewrite length_app in L.
    destruct (app_split U given compressed trailer E ltac:(lia))
      as [r [-> ->]].
    destruct (comes_to_end_more dict ABd c U r trailer data room P A At Rm)
      as [cd' [room' [C Ed']]].
    exists (ZEnd, cd'), room'. split; [|exact Ed'].
    unfold dwrapped_call, wrapped_call, data_part. rewrite C.
    rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
    unfold check_part, fill. cbn [length Nat.sub app].
    rewrite firstn_all2 by lia.
    replace (length trailer <? 4) with false
      by (symmetry; apply Nat.ltb_ge; lia).
    rewrite update_1, Ed', Mt, Z.eqb_refl.
    repeat f_equal. rewrite length_app. lia.
  - (* in the check value *)
    unfold dplace in P. cbn [fst snd] in P. destruct P as [Tb [-> [G En]]].
    assert (E' : Tb ++ (got ++ given) = compressed ++ trailer)
      by (now rewrite <- E, <- app_assoc).
    destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [Ed Ex]].
    exists (ZEnd, c), room. split; [|exact Ed].
    assert (Lg : length got + length given = 4)
      by (rewrite <- Lt, <- Ex, length_app; reflexivity).
    unfold dwrapped_call, wrapped_call, check_part, fill.
    rewrite firstn_all2 by lia. rewrite Ex.
    replace (length trailer <? 4) with false
      by (symmetry; apply Nat.ltb_ge; lia).
    now rewrite update_1, Ed, Mt, Z.eqb_refl.
  - (* at the end *)
    unfold dplace in P. cbn [fst snd] in P.
    destruct P as [c0 [t0 [-> [En [L0 _]]]]].
    assert (E' : c0 ++ (t0 ++ given) = compressed ++ trailer)
      by (now rewrite <- E, <- app_assoc).
    destruct (two_after dict _ _ _ _ _ _ ABd En A E') as [_ [Ed Ex]].
    assert (given = []).
    { pose proof (f_equal (@length Z) Ex) as Le.
      rewrite length_app, L0, Lt in Le.
      destruct given; [reflexivity | cbn [length] in Le; lia]. }
    subst given. exists (ZEnd, c), room. now split.
  - (* after a refusal: there is no such stream *)
    exfalso. exact (P given data
      (ex_intro _ compressed (ex_intro _ trailer
         (conj E (conj A (conj At (conj Lt Mt))))))).
Qed.

(** **A stream that is one comes to its end.**  After the dictionary
    is taken the calls have used [U] and written [W].  A call given
    the rest of a zlib stream with that dictionary, and room for the
    rest of its data, returns [Z_STREAM_END] with all of what it was
    given used and the rest of the data written.  The window was made
    when the dictionary was taken, so the call asks for no memory. *)
Theorem zlib_comes_to_end dict s U W c data :
  all_bytes dict ->
  after_dict dict s U W -> all_bytes U -> dmade s = true ->
  body_after dict (U ++ InflateStream.given c) data ->
  length data <= length W + InflateStream.room c ->
  exists a s1,
    dwhole_call s c = Some (a, s1) /\
    InflateStream.ret a = InflateStream.Z_STREAM_END /\
    InflateStream.used a = length (InflateStream.given c) /\
    W ++ InflateStream.written a = data /\
    InflateStream.asked a = false.
Proof.
  intros ABd [Dd [w [Eu [Cw [Ed En]]]]] AU Mk B Rm.
  assert (P0 : bplace dict (ZBody, (seed shaped_start_f dict, length dict)) [])
    by (unfold bplace, dplace; cbn [fst snd is_bad]; constructor).
  pose proof (wcalls_bplace dict _ _ _ _ ABd Cw AU P0) as P.
  assert (Ew0 : ddata (snd w) = W).
  { unfold ddata. rewrite En, Ed.
    now rewrite skipn_app, skipn_all, Nat.sub_diag. }
  destruct (wrapped_to_end dict w U (InflateStream.given c)
              (InflateStream.room c) data ABd P B
              ltac:(rewrite Ew0; exact Rm)) as [w' [room' [Ew Ed']]].
  assert (Pd : dplace dict w U).
  { apply (wcalls_place dict _ _ _ _ Cw AU).
    unfold dplace. cbn [fst snd]. constructor. }
  destruct (dwrapped_extends dict _ _ _ _ _ _ _ _ Pd Ew) as [[more Em] En'].
  assert (Wm : W ++ more = data).
  { rewrite <- Ed'. unfold ddata. rewrite En', En, Em, Ed.
    now rewrite <- app_assoc, skipn_app, skipn_all, Nat.sub_diag. }
  unfold dwhole_call. rewrite Dd, Eu. cbn [dstep]. rewrite Ew.
  cbv zeta. rewrite Mk. cbn [andb orb].
  do 2 eexists. split; [reflexivity|].
  cbn [InflateStream.ret InflateStream.used InflateStream.written
       InflateStream.asked ret_of].
  repeat split.
  rewrite !dall_wrapped, Em, skipn_app, skipn_all, Nat.sub_diag.
  exact Wm.
Qed.
