(** * The bounds of a call, with a dictionary before the data

    For step 7 of the design of Milestone 4.  No review has seen it.

    Of one call of the zlib stream's function past the header, where a
    dictionary stands before the data: it takes no more than it is
    given, it writes no more than its room, and what it holds is bytes
    if the dictionary is.  [DMeets.v] needs them for the bounds that
    the draft of [DObligations.v] promises.

    They come from what is proven of the slow function for the data,
    in [spikes/shortread] and [spikes/wholecall]: past the header the
    function for the data is the slow one's state made fast, started
    with the dictionary as the data so far. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne CallAny.
Require Import Whole WholeFacts WholeBytes.
Require Import DWhole DHistory DData DStream DAnswers.
Require InflateStream.
Require Import DOfRuns.
Import ListNotations.

(** Where the function for the data stands when [dict] is taken. *)
Definition zc (dict : list Z) : dshaped :=
  (seed shaped_start_f dict, length dict).

Lemma slow_calls_bytes c T c' T' :
  slow_calls zlib_checks as_zlib true c T c' T' ->
  kept_bytes c -> kept_bytes c'.
Proof.
  induction 1 as [|c T given room stop c1 taken room' c' T' E _ IH];
    intro B; [exact B|].
  apply IH. exact (call_bytes _ _ _ _ _ _ _ _ _ _ E B).
Qed.

Lemma with_bytes dict : all_bytes dict -> kept_bytes (shaped_with dict).
Proof.
  intro B. unfold shaped_with, start_with, kept_bytes, all_data.
  cbn. now rewrite app_nil_r.
Qed.

(** Past the header, the function for the data is the slow one's state
    made fast, with the dictionary's length beside it; and what it
    holds is bytes if the dictionary is. *)
Lemma stands_slow dict w U :
  body_of (zc dict) w U ->
  exists cs, snd w = (shaped_fast cs, length dict) /\
             (all_bytes dict -> kept_bytes cs).
Proof.
  intros [Tb [more [D _]]]. unfold zc in D. rewrite seed_start in D.
  destruct (dcalls_slow _ _ _ _ D _ _ eq_refl) as [cs [E S]].
  exists cs. split; [exact E|]. intro B.
  exact (slow_calls_bytes _ _ _ _ S (with_bytes _ B)).
Qed.

(** **A call writes no more than its room.** *)
Theorem dwrapped_room dict w U given room stop w' taken room' :
  body_of (zc dict) w U ->
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  exists more, data_f (fst (snd w')) = data_f (fst (snd w)) ++ more /\
               length more <= room.
Proof.
  intros B H. destruct (stands_slow _ _ _ B) as [cs [E _]].
  assert (Same : forall w1 : dwrapped, snd w1 = snd w ->
            exists more, data_f (fst (snd w1)) = data_f (fst (snd w)) ++ more /\
                         length more <= room).
  { intros w1 ->. exists []. rewrite app_nil_r. split; [reflexivity|cbn; lia]. }
  destruct w as [p c]. cbn [snd fst] in *. subst c.
  unfold dwrapped_call, wrapped_call in H.
  destruct p as [got|got|id| |got| |];
    try (exfalso; destruct B as [Tb [more [_ [_ F]]]]; exact F).
  - unfold data_part in H.
    destruct (dcall (shaped_fast cs, length dict) given room)
      as [[[[s c'] tk] rm]|] eqn:Ec; [|discriminate].
    destruct (dcall_slow _ _ _ _ _ _ _ _ Ec) as [cs' [-> Hs]].
    destruct (call_extends _ _ _ _ _ _ _ _ _ _ Hs) as [m Em].
    destruct (call_room _ _ _ _ _ _ _ _ _ _ Hs) as [A _].
    assert (X : exists more,
               data_f (fst (shaped_fast cs', length dict))
               = data_f (shaped_fast cs) ++ more /\ length more <= room).
    { exists m. cbn [fst]. rewrite !data_f_same. split; [exact Em|].
      rewrite Em, length_app in A. lia. }
    destruct s.
    + destruct (check_part_leaves _ _ _ _ _ _ _ _ _ H) as [_ ->]. exact X.
    + inversion H; subst. exact X.
    + inversion H; subst. exact X.
    + inversion H; subst. exact X.
  - destruct (check_part_leaves _ _ _ _ _ _ _ _ _ H) as [_ E].
    apply Same. exact E.
  - inversion H; subst. apply Same. reflexivity.
  - inversion H; subst. apply Same. reflexivity.
Qed.

(** **A call takes no more than it is given.** *)
Theorem dwrapped_takes (w : dwrapped) given room stop w' taken room' :
  well_placed (fst w) ->
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  taken <= length given.
Proof.
  destruct w as [p c]. cbn [fst]. unfold dwrapped_call.
  apply wrapped_takes; unfold dcall.
  - intros c0 gv rm st c1 tk rm'.
    destruct (call_fast zlib_checks as_zlib true (fst c0) gv rm)
      as [[[[s2 c2] t2] r2]|] eqn:E; [|discriminate].
    intro X; inversion X; subst; unfold call_fast in E.
    eapply takes_what_it_was_given; eassumption.
  - intros c0 gv rm c1 tk rm'.
    destruct (call_fast zlib_checks as_zlib true (fst c0) gv rm)
      as [[[[s2 c2] t2] r2]|] eqn:E; [|discriminate].
    intro X; inversion X; subst; unfold call_fast in E.
    eapply wants_takes_all; eassumption.
Qed.

(** **A call that stops for want of room has filled the room.** *)
Theorem dwrapped_full dict w U given room w' taken room' :
  body_of (zc dict) w U ->
  dwrapped_call w given room = Some (ZFull, w', taken, room') ->
  exists more, data_f (fst (snd w')) = data_f (fst (snd w)) ++ more /\
               length more = room.
Proof.
  intros B H. destruct (stands_slow _ _ _ B) as [cs [E _]].
  assert (Ck : forall c got gv rm before (w1 : dwrapped) t rm',
             check_part ddata c got gv rm before
             <> Some (ZFull, w1, t, rm')).
  { intros c got gv rm before w1 t rm'. unfold check_part.
    destruct (fill 4 got gv) as [g n].
    destruct (length g <? 4); [|destruct (_ =? _)%Z]; discriminate. }
  destruct w as [p c]. cbn [snd fst] in *. subst c.
  unfold dwrapped_call, wrapped_call in H.
  destruct p as [got|got|id| |got| |];
    try (exfalso; destruct B as [Tb [more [_ [_ F]]]]; exact F).
  - unfold data_part in H.
    destruct (dcall (shaped_fast cs, length dict) given room)
      as [[[[s c'] tk] rm]|] eqn:Ec; [|discriminate].
    destruct (dcall_slow _ _ _ _ _ _ _ _ Ec) as [cs' [-> Hs]].
    destruct (call_extends _ _ _ _ _ _ _ _ _ _ Hs) as [m Em].
    destruct (call_room _ _ _ _ _ _ _ _ _ _ Hs) as [A [_ Fu]].
    destruct s.
    + exfalso. exact (Ck _ _ _ _ _ _ _ _ H).
    + discriminate H.
    + discriminate H.
    + inversion H; subst. exists m. cbn [fst snd]. rewrite !data_f_same.
      split; [exact Em|]. rewrite Em, length_app, (Fu eq_refl) in A. lia.
  - exfalso. exact (Ck _ _ _ _ _ _ _ _ H).
  - discriminate H.
  - discriminate H.
Qed.

(** **A call that stops for want of input has taken all it was
    given.** *)
Theorem dwrapped_wants (w : dwrapped) given room w' taken room' :
  well_placed (fst w) ->
  dwrapped_call w given room = Some (ZWants, w', taken, room') ->
  taken = length given.
Proof.
  destruct w as [p c]. cbn [fst]. unfold dwrapped_call.
  apply wrapped_wants_takes_all; unfold dcall.
  - intros c0 gv rm st c1 tk rm'.
    destruct (call_fast zlib_checks as_zlib true (fst c0) gv rm)
      as [[[[s2 c2] t2] r2]|] eqn:E; [|discriminate].
    intro X; inversion X; subst; unfold call_fast in E.
    eapply takes_what_it_was_given; eassumption.
  - intros c0 gv rm c1 tk rm'.
    destruct (call_fast zlib_checks as_zlib true (fst c0) gv rm)
      as [[[[s2 c2] t2] r2]|] eqn:E; [|discriminate].
    intro X; inversion X; subst; unfold call_fast in E.
    eapply wants_takes_all; eassumption.
Qed.

(** **What is held is bytes,** if the dictionary is. *)
Theorem dwrapped_bytes dict w U :
  all_bytes dict -> body_of (zc dict) w U ->
  all_bytes (data_f (fst (snd w))).
Proof.
  intros Bd B. destruct (stands_slow _ _ _ B) as [cs [E K]].
  rewrite E. cbn [fst]. rewrite data_f_same.
  apply kept_bytes_written. exact (K Bd).
Qed.
