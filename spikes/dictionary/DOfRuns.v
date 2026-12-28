(** * What is written is right, of runs of the whole call with a dictionary

    [DAsBlocks.v] is of the function for the
    data.  This file is of the whole call's own answers, as
    [DAnswers.v] is: of a raw stream given its dictionary before the
    first call, and of a zlib stream after its dictionary is taken. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne.
Require Import Whole WholeFacts.
Require Import DWhole DHistory DData DStream DAnswers.
Require InflateStream.
Require Import DStored DAsBlocks.
Import ListNotations.

(** ** The wrapper changes the data only through the function for the data *)

(** After the header and the dictionary, whatever the wrapper has
    taken begins with what the function for the data has taken, and
    the state it keeps is the one those calls left. *)
Definition body_of (c0 : dshaped) (w : dwrapped) (U : list Z) : Prop :=
  exists Tb more,
    dcalls c0 [] (snd w) Tb /\ U = Tb ++ more /\
    match fst w with
    | ZBody => more = []
    | ZCheck _ | ZEnd | ZBad => True
    | ZHead _ | ZId _ | ZAsked _ => False
    end.

Lemma body_step c0 w U given room stop w' taken room' :
  body_of c0 w U ->
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  body_of c0 w' (U ++ firstn taken given).
Proof.
  destruct w as [p c]. intros [Tb [more [Dc [-> Pl]]]] H.
  cbn [fst snd] in *. unfold dwrapped_call, wrapped_call in H.
  destruct p as [got|got|id| |got| |]; try contradiction.
  - (* in the data *)
    subst more. rewrite app_nil_r. unfold data_part in H.
    destruct (dcall c given room) as [[[[st c1] tk] rm]|] eqn:C;
      [|discriminate].
    pose proof (dcalls_then _ _ _ _ _ _ _ _ _ _ Dc C) as Dc1.
    destruct st.
    + (* the data ended: the check value follows *)
      unfold check_part in H.
      destruct (fill 4 [] (skipn tk given)) as [got' n].
      cbn [Nat.add] in H.
      exists (Tb ++ firstn tk given), (firstn n (skipn tk given)).
      destruct (length got' <? 4);
        [|destruct (msb_first got' =? update 1 (ddata c1))%Z];
        inversion H; subst; cbn [fst snd];
        (split; [exact Dc1|]); (split; [|exact I]);
        now rewrite firstn_plus, app_assoc.
    + inversion H; subst. exists (Tb ++ firstn taken given), [].
      rewrite app_nil_r. cbn [Nat.add fst snd]. now repeat split.
    + inversion H; subst. exists (Tb ++ firstn taken given), [].
      rewrite app_nil_r. cbn [Nat.add fst snd]. now repeat split.
    + inversion H; subst. exists (Tb ++ firstn taken given), [].
      rewrite app_nil_r. cbn [Nat.add fst snd]. now repeat split.
  - (* at the check value *)
    unfold check_part in H.
    destruct (fill 4 got given) as [got' n].
    exists Tb, (more ++ firstn taken given).
    rewrite app_assoc.
    destruct (length got' <? 4);
      [|destruct (msb_first got' =? update 1 (ddata c))%Z];
      inversion H; subst; cbn [fst snd]; now repeat split.
  - inversion H; subst. exists Tb, more. cbn [firstn fst snd].
    rewrite app_nil_r. now repeat split.
  - inversion H; subst. exists Tb, more. cbn [firstn fst snd].
    rewrite app_nil_r. now repeat split.
Qed.

Lemma body_calls c0 w T w' T' :
  wcalls w T w' T' -> body_of c0 w T -> body_of c0 w' T'.
Proof.
  induction 1 as [w T|w T given room stop w1 taken room' w' T' H _ IH];
    intro B; [exact B|].
  exact (IH (body_step _ _ _ _ _ _ _ _ _ B H)).
Qed.

(** ** A zlib stream, after its dictionary *)

(** **What is written is right.**  [after_dict dict s U W]: since the
    dictionary was taken the calls have used [U] and written [W]
    ([DAnswers.v]).  If the rest of a zlib stream with that dictionary,
    the part after its six bytes of header, begins with [U], then [W]
    begins its data.  Whatever the calls returned: a refusal and
    memory refused are among them. *)
Theorem zlib_written_is_right dict s U W more data :
  all_bytes dict ->
  after_dict dict s U W ->
  body_after dict (U ++ more) data ->
  exists rest, data = W ++ rest.
Proof.
  intros AB [_ [w [_ [Cw [Ed En]]]]] [compressed [trailer [E [A [At _]]]]].
  assert (B0 : body_of (seed shaped_start_f dict, length dict)
                 (ZBody, (seed shaped_start_f dict, length dict)) []).
  { exists [], []. cbn [fst snd]. repeat split. constructor. }
  destruct (body_calls _ _ _ _ _ Cw B0) as [Tb [m [Dc [EU _]]]].
  pose proof (after_decoded_more dict compressed data trailer AB At A) as D.
  rewrite <- app_assoc, <- E, EU in D.
  replace (as_blocks dict ++ (Tb ++ m) ++ more)
    with ((as_blocks dict ++ Tb) ++ m ++ more) in D
    by (now rewrite <- !app_assoc).
  destruct (written_begins_decoded dict AB _ _ _ _ _ Dc D) as [rest R].
  exists rest. rewrite R. f_equal.
  unfold ddata. rewrite En, Ed.
  now rewrite skipn_app, skipn_all, Nat.sub_diag.
Qed.

(** ** A raw stream, given its dictionary before the first call *)

Theorem raw_written_is_right dict s U W more data :
  all_bytes dict ->
  raw_after dict s U W ->
  deflate_after zlib_1_4 dict (U ++ more) data ->
  exists rest, data = W ++ rest.
Proof.
  intros AB [_ [c [_ [Dc Ed]]]] A.
  destruct (written_begins dict AB _ _ _ _ Dc A) as [rest R].
  exists rest. rewrite R. f_equal.
  unfold ddata. cbn [fst snd]. rewrite Ed.
  now rewrite skipn_app, skipn_all, Nat.sub_diag.
Qed.

Lemma ret_refused how stop taken wrote :
  ret_of how stop taken wrote = InflateStream.Z_DATA_ERROR -> stop = ZRefused.
Proof.
  intro H. destruct stop; try reflexivity; unfold ret_of in H;
    try destruct (is_finish how || nothing taken wrote);
    vm_compute in H; discriminate.
Qed.

(** **A refusal is of a wrong stream.**  When a call returns
    [Z_DATA_ERROR], no Deflate stream with the dictionary before it
    begins with the bytes used. *)
Theorem raw_refusal_is_sound dict s U W c a s1 more data :
  all_bytes dict ->
  raw_after dict s U W -> had_its_memory c a ->
  dwhole_call s c = Some (a, s1) ->
  InflateStream.ret a = InflateStream.Z_DATA_ERROR ->
  ~ deflate_after zlib_1_4 dict
      ((U ++ firstn (InflateStream.used a) (InflateStream.given c)) ++ more)
      data.
Proof.
  intros AB [Dd [c0 [Eu [Dc _]]]] G H R.
  destruct (granted_call _ _ _ _ Dd G H)
    as [stop [u' [taken [St [_ [_ [Us [_ Rt]]]]]]]].
  rewrite R in Rt. symmetry in Rt. apply ret_refused in Rt. subst stop.
  rewrite Eu in St. cbn [enter dstep] in St.
  destruct (call_fast zlib_checks as_zlib true c0 (InflateStream.given c)
              (InflateStream.room c)) as [[[[st c'] tk] rm]|] eqn:C;
    [|discriminate].
  destruct st; try discriminate. injection St as _ <-.
  rewrite Us.
  apply (refusal_is_sound dict AB (c0, length dict) U
           (InflateStream.given c) (InflateStream.room c)
           (c', length dict) tk rm more data Dc).
  unfold dcall. cbn [fst snd]. now rewrite C.
Qed.

(** **A stream that is one comes to its end.**  A raw stream given its
    dictionary first: a call given the rest of a Deflate stream with
    the dictionary before it, and room for the rest of its data,
    returns [Z_STREAM_END] with the rest of the data written.  The
    window is made when the dictionary is taken, so the call asks for
    no memory. *)
Theorem raw_comes_to_end dict s U W c data :
  all_bytes dict ->
  raw_after dict s U W -> dmade s = true ->
  deflate_after zlib_1_4 dict (U ++ InflateStream.given c) data ->
  length data <= length W + InflateStream.room c ->
  exists a s1,
    dwhole_call s c = Some (a, s1) /\
    InflateStream.ret a = InflateStream.Z_STREAM_END /\
    InflateStream.used a = length (InflateStream.given c) /\
    W ++ InflateStream.written a = data /\
    InflateStream.asked a = false.
Proof.
  intros AB [Dd [c0 [Eu [Dc Ed]]]] Mk A Rm.
  assert (Ew : ddata (c0, length dict) = W).
  { unfold ddata. cbn [fst snd]. rewrite Ed.
    now rewrite skipn_app, skipn_all, Nat.sub_diag. }
  destruct (comes_to_end dict AB (c0, length dict) U (InflateStream.given c)
              data (InflateStream.room c) Dc A ltac:(rewrite Ew; exact Rm))
    as [cd' [taken [room' [C [E Tk]]]]].
  unfold dcall in C. cbn [fst snd] in C.
  destruct (call_fast zlib_checks as_zlib true c0 (InflateStream.given c)
              (InflateStream.room c)) as [[[[st c1] tk] rm]|] eqn:Cf;
    [|discriminate].
  assert (Est : st = RDone) by congruence.
  assert (Ecd : cd' = (c1, length dict)) by congruence.
  assert (Etk : tk = taken) by congruence.
  subst st cd' tk. clear C.
  unfold ddata in E. cbn [fst snd] in E.
  destruct (written_begins dict AB (c0, length dict) U
              (InflateStream.given c) data Dc A) as [rest R].
  rewrite Ew in R.
  assert (Ed1 : data_f c1 = dict ++ data).
  { pose proof (dcalls_then _ _ _ _ (InflateStream.given c)
                  (InflateStream.room c) RDone (c1, length dict) taken rm Dc
                  ltac:(unfold dcall; cbn [fst snd]; now rewrite Cf)) as Dc1.
    destruct (after_dictionary dict _ _ AB Dc1) as [cs [Ecs [_ Eds]]].
    injection Ecs as ->. rewrite data_f_same, Eds. f_equal.
    unfold ddata. cbn [fst snd]. exact E. }
  unfold dwhole_call. rewrite Dd, Eu. cbn [enter dstep]. rewrite Cf.
  cbv zeta. rewrite Mk. cbn [andb orb dall].
  do 2 eexists. split; [reflexivity|].
  cbn [InflateStream.ret InflateStream.used InflateStream.written
       InflateStream.asked ret_of].
  repeat split; [exact Tk|].
  rewrite Ed, Ed1, R, length_app, skipn_app, skipn_all2 by lia.
  replace (length dict + length W - length dict) with (length W) by lia.
  now rewrite skipn_app, skipn_all, Nat.sub_diag.
Qed.

(** ** The window is made when a dictionary is taken, and stays made

    So [dmade s = true], which the theorems of an end suppose, holds
    after [inflateSetDictionary] returns [Z_OK], and after any calls of
    [inflate] from there. *)
Lemma with_window_ok s granted u asked s2 :
  with_window s granted u = (InflateStream.Z_OK, asked, s2) ->
  dmade s2 = true.
Proof.
  unfold with_window. destruct (dmade s); [|destruct granted]; intro H.
  - now inversion H.
  - now inversion H.
  - injection H as E _ _. vm_compute in E. discriminate E.
Qed.

Theorem dictionary_makes_window s dict granted asked s2 :
  set_dictionary s dict granted = Some (InflateStream.Z_OK, asked, s2) ->
  dmade s2 = true.
Proof.
  assert (No : forall (e : Z) (b : bool) (t : dwhole),
             e <> InflateStream.Z_OK ->
             Some (e, b, t) = Some (InflateStream.Z_OK, asked, s2) ->
             dmade s2 = true).
  { intros e b t Ne H. injection H as E _ _. contradiction. }
  unfold set_dictionary. destruct (dunder s) as [[p c] have|c].
  - destruct p as [got|got|id| |got| |];
      try (apply No; vm_compute; discriminate).
    destruct (ddead s); [apply No; vm_compute; discriminate|].
    destruct (update 1 dict =? id)%Z;
      [|apply No; vm_compute; discriminate].
    intro H. injection H as H. exact (with_window_ok _ _ _ _ _ H).
  - destruct (can_seed c);
      [|destruct (ddead s || snd c); [|discriminate]];
      intro H; injection H as H; exact (with_window_ok _ _ _ _ _ H).
Qed.

Lemma call_keeps_window s c a s1 :
  dmade s = true -> ddead s = false ->
  dwhole_call s c = Some (a, s1) ->
  dmade s1 = true /\ ddead s1 = false /\ InflateStream.asked a = false.
Proof.
  intros Mk Dd. unfold dwhole_call. rewrite Dd. cbv zeta. rewrite Mk.
  destruct (dstep (enter (dunder s)) (InflateStream.given c)
              (InflateStream.room c)) as [[[stop u'] taken]|];
    [|discriminate].
  cbn [andb orb]. intro H. inversion H. cbn. now repeat split.
Qed.

Theorem window_stays s s' U W r :
  ran s s' U W r -> dmade s = true -> ddead s = false ->
  dmade s' = true /\ ddead s' = false.
Proof.
  induction 1 as [s|s c a s1 s' U W r _ H _ IH]; intros Mk Dd;
    [now split|].
  destruct (call_keeps_window _ _ _ _ Mk Dd H) as [Mk1 [Dd1 _]].
  exact (IH Mk1 Dd1).
Qed.
