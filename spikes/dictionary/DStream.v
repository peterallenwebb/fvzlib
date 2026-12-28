(** * A whole zlib stream with a dictionary

    A DRAFT, for step 7 of the design of Milestone 4.  Seen by no
    review.

    [DData.v] is of the function for the data.  This file puts the
    zlib wrapper around it: the six bytes of a header that names a
    dictionary, the Deflate data with the dictionary before it, and the
    four bytes of the check value, which is of the data alone.

    [zlib_stream_after] is a draft of what such a stream is.  It is the
    trusted [zlib_stream_as] of [spec/format/ZlibStream.v] with the
    dictionary's identifier after the header, as the trusted
    [names_dictionary] has it, and [deflate_after] for [deflate_as]. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 Adler32Facts Deflate
  DeflateDecode DeflateZlib DeflateZlibFacts DeflateDecodeFacts
  DeflateDecodeComplete DeflateDecodeContinued ZlibStream ZlibDecode
  ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne Needs CallTook.
Require Import Whole WholeFacts DWhole DHistory DData.
Import ListNotations.

(** ** The draft relation *)

(** What follows the six bytes of the header: the Deflate data with
    the dictionary before it, and the Adler-32 of the data alone. *)
Definition body_after (dict bytes data : list Z) : Prop :=
  exists compressed trailer : list Z,
    bytes = compressed ++ trailer /\
    deflate_after zlib_1_4 dict compressed data /\
    all_bytes trailer /\
    length trailer = 4%nat /\
    msb_first trailer = adler32 data.

(** All the Deflate data that follows the header is in the bytes: they
    are a whole Deflate stream with the dictionary before it, which
    stands for [data], and then [after], which is where the check goes.
    Nothing is said of [after] but that it is bytes: the check may be
    missing, cut short or wrong.  As [data_in] of [InflateStream.v]. *)
Definition data_after (dict bytes data after : list Z) : Prop :=
  exists compressed : list Z,
    bytes = compressed ++ after /\
    deflate_after zlib_1_4 dict compressed data /\
    all_bytes after.

(** [bytes] is a zlib stream that names the dictionary [dict], and
    with it stands for [data]. *)
Definition zlib_stream_after (dict bytes data : list Z) : Prop :=
  exists (cmf flg : Z) (dictid rest : list Z),
    bytes = [cmf; flg] ++ dictid ++ rest /\
    zlib_header cmf flg true /\
    all_bytes dictid /\
    length dictid = 4%nat /\
    msb_first dictid = adler32 dict /\
    body_after dict rest data.

(** Such a stream names its dictionary, as the trusted text has it. *)
Lemma stream_after_names dict bytes data :
  zlib_stream_after dict bytes data -> names_dictionary bytes (adler32 dict).
Proof.
  intros [cmf [flg [dictid [rest [E [H [B [L [M _]]]]]]]]].
  exists cmf, flg, dictid, rest.
  exact (conj E (conj H (conj B (conj L M)))).
Qed.

(** ** The calls of the wrapper, one after another *)

Definition dwrapped : Type := (zplace * dshaped)%type.

Inductive wcalls : dwrapped -> list Z -> dwrapped -> list Z -> Prop :=
| w_none w T : wcalls w T w T
| w_call w T given room stop w1 taken room' w' T' :
    dwrapped_call w given room = Some (stop, w1, taken, room') ->
    wcalls w1 (T ++ firstn taken given) w' T' ->
    wcalls w T w' T'.

Lemma wcalls_more w T w' T' :
  wcalls w T w' T' -> exists more, T' = T ++ more.
Proof.
  induction 1 as [w T|w T given room stop w1 taken room' w' T' _ _ IH].
  - exists []. now rewrite app_nil_r.
  - destruct IH as [more E]. exists (firstn taken given ++ more).
    now rewrite E, app_assoc.
Qed.

Lemma dcalls_then a Ta b Tb given room stop b' taken room' :
  dcalls a Ta b Tb ->
  dcall b given room = Some (stop, b', taken, room') ->
  dcalls a Ta b' (Tb ++ firstn taken given).
Proof.
  induction 1 as [c T|c T g r s c1 tk r' c' T' H _ IH]; intro D.
  - eapply d_call; [exact D | constructor].
  - eapply d_call; [exact H | exact (IH D)].
Qed.

(** ** What a place says of the bytes taken after the header *)

Definition dplace (dict : list Z) (w : dwrapped) (T : list Z) : Prop :=
  match fst w with
  | ZBody => dcalls (seed shaped_start_f dict, length dict) [] (snd w) T
  | ZCheck got =>
      exists Tb, T = Tb ++ got /\ length got < 4 /\
                 deflate_after zlib_1_4 dict Tb (ddata (snd w))
  | ZEnd =>
      exists compressed trailer,
        T = compressed ++ trailer /\
        deflate_after zlib_1_4 dict compressed (ddata (snd w)) /\
        length trailer = 4 /\
        msb_first trailer = adler32 (ddata (snd w))
  | ZBad => True
  | ZHead _ | ZId _ | ZAsked _ => False
  end.

Lemma dcheck_place dict c Tb got given room before stop w' taken room' :
  (forall t, taken = before + t ->
             deflate_after zlib_1_4 dict Tb (ddata c)) ->
  length got < 4 ->
  check_part ddata c got given room before = Some (stop, w', taken, room') ->
  exists t, taken = before + t /\
            dplace dict w' ((Tb ++ got) ++ firstn t given).
Proof.
  intros En0 G. unfold check_part, fill.
  set (now := firstn (4 - length got) given).
  assert (N : firstn (length now) given = now) by apply firstn_its_length.
  assert (Ln : length now <= 4 - length got)
    by (unfold now; rewrite length_firstn; lia).
  destruct (length (got ++ now) <? 4) eqn:L.
  - intro H. inversion H. subst.
    pose proof (En0 _ eq_refl) as En.
    exists (length now). split; [reflexivity|].
    rewrite N. unfold dplace. cbn [fst snd]. apply Nat.ltb_lt in L.
    exists Tb. split; [now rewrite <- app_assoc|]. split; assumption.
  - apply Nat.ltb_ge in L.
    assert (L4 : length (got ++ now) = 4) by (rewrite length_app in *; lia).
    destruct (msb_first (got ++ now) =? update 1 (ddata c))%Z eqn:Eq;
      intro H; inversion H; subst; pose proof (En0 _ eq_refl) as En;
      exists (length now);
      (split; [reflexivity|]); rewrite N; unfold dplace; cbn [fst snd];
      [|exact Logic.I].
    exists Tb, (got ++ now). split; [now rewrite <- app_assoc|].
    split; [exact En|]. split; [exact L4|].
    apply Z.eqb_eq in Eq. now rewrite Eq, update_1.
Qed.

Lemma dstep_place dict w T given room stop w1 taken room' :
  dwrapped_call w given room = Some (stop, w1, taken, room') ->
  all_bytes (T ++ firstn taken given) ->
  dplace dict w T -> dplace dict w1 (T ++ firstn taken given).
Proof.
  destruct w as [p c]. unfold dwrapped_call, wrapped_call.
  destruct p as [got|got|id| |got| |]; intros H AB P;
    try (exfalso; exact P).
  - (* in the data *)
    unfold dplace in P. cbn [fst snd] in P. unfold data_part in H.
    destruct (dcall c given room) as [[[[s c'] tk] rm]|] eqn:E;
      [|discriminate].
    pose proof (dcalls_then _ _ _ _ _ _ _ _ _ _ P E) as P'.
    destruct s.
    + (* the data has ended *)
      assert (En : forall t, taken = 0 + tk + t ->
                deflate_after zlib_1_4 dict (T ++ firstn tk given) (ddata c')).
      { intros t Et.
        apply (the_data_with_a_dictionary dict c T given room c' tk rm P E).
        subst taken. cbn [Nat.add] in AB.
        rewrite firstn_plus, app_assoc in AB.
        apply Forall_app in AB. exact (proj1 AB). }
      destruct (dcheck_place dict c' (T ++ firstn tk given) [] _ _ _ _ _ _ _
                  En ltac:(cbn; lia) H) as [t [Et Pc]].
      subst taken. cbn [Nat.add]. rewrite firstn_plus, app_assoc.
      now rewrite app_nil_r in Pc.
    + inversion H. subst. exact P'.
    + inversion H. subst. exact Logic.I.
    + inversion H. subst. exact P'.
  - (* in the check value *)
    unfold dplace in P. cbn [fst snd] in P. destruct P as [Tb [-> [G En]]].
    destruct (dcheck_place dict c Tb got _ _ _ _ _ _ _ (fun _ _ => En) G H)
      as [t [Et Pc]].
    subst taken. exact Pc.
  - (* at the end *)
    inversion H. subst. cbn [firstn]. now rewrite app_nil_r.
  - (* after a refusal *)
    inversion H. subst. exact Logic.I.
Qed.

Lemma wcalls_place dict w T w' T' :
  wcalls w T w' T' -> all_bytes T' -> dplace dict w T -> dplace dict w' T'.
Proof.
  induction 1 as [w T|w T given room stop w1 taken room' w' T' H C IH];
    intros AB P; [exact P|].
  apply IH; [exact AB|].
  apply (dstep_place dict _ _ _ _ _ _ _ _ H); [|exact P].
  destruct (wcalls_more _ _ _ _ C) as [more E]. rewrite E in AB.
  apply Forall_app in AB. exact (proj1 AB).
Qed.

(** ** The theorem

    **The bytes after the header.**  The wrapper stands where the whole
    call puts it when it goes on after a dictionary: in the data, with
    the dictionary before it.  The caller gives what bytes it will at
    each call, with what room it will.  When the calls say the stream
    has ended, the bytes taken in all are the Deflate data with the
    dictionary before it, and then four bytes that are the Adler-32 of
    the data alone. *)
Theorem the_body_after_a_dictionary dict c' T :
  wcalls (ZBody, (seed shaped_start_f dict, length dict)) [] (ZEnd, c') T ->
  all_bytes T ->
  body_after dict T (ddata c').
Proof.
  intros C AB.
  assert (P : dplace dict (ZBody, (seed shaped_start_f dict, length dict)) [])
    by (unfold dplace; cbn [fst snd]; constructor).
  pose proof (wcalls_place dict _ _ _ _ C AB P) as Q.
  unfold dplace in Q. cbn [fst snd] in Q.
  destruct Q as [compressed [trailer [E [D [L M]]]]].
  exists compressed, trailer.
  refine (conj E (conj D (conj _ (conj L M)))).
  rewrite E in AB. apply Forall_app in AB. exact (proj2 AB).
Qed.

(** ** The header: what is taken up to the request *)

(** What a place in the header says of the bytes taken, [T]; [c0] is
    the function for the data, which the header does not touch. *)
Definition hplace (c0 : dshaped) (w : dwrapped) (T : list Z) : Prop :=
  match fst w with
  | ZHead got => snd w = c0 /\ T = got /\ length got < 2
  | ZId got =>
      snd w = c0 /\
      exists cmf flg, T = [cmf; flg] ++ got /\ header_ok cmf flg = true /\
                      fdict_set flg = true /\ length got < 4
  | ZAsked id =>
      snd w = c0 /\
      exists cmf flg dictid,
        T = [cmf; flg] ++ dictid /\ header_ok cmf flg = true /\
        fdict_set flg = true /\ length dictid = 4 /\ msb_first dictid = id
  | ZBody | ZCheck _ | ZEnd | ZBad => True
  end.

Definition past_header (w : dwrapped) : Prop :=
  match fst w with
  | ZHead _ | ZId _ | ZAsked _ => False
  | ZBody | ZCheck _ | ZEnd | ZBad => True
  end.

Lemma past_header_place c0 w T : past_header w -> hplace c0 w T.
Proof.
  destruct w as [p c]. unfold past_header, hplace. cbn [fst].
  destruct p; intro H; try exact Logic.I; contradiction.
Qed.

Lemma check_part_past c got given room before stop w' taken room' :
  check_part ddata c got given room before = Some (stop, w', taken, room') ->
  past_header w'.
Proof.
  unfold check_part. destruct (fill 4 got given) as [got' n].
  destruct (length got' <? 4); [|destruct (_ =? _)%Z];
    intro H; inversion H; exact Logic.I.
Qed.

Lemma data_part_past c given room before stop w' taken room' :
  data_part dcall ddata c given room before = Some (stop, w', taken, room') ->
  past_header w'.
Proof.
  unfold data_part.
  destruct (dcall c given room) as [[[[s c'] tk] rm]|]; [|discriminate].
  destruct s; try (intro H; inversion H; exact Logic.I).
  apply check_part_past.
Qed.

Lemma did_place (c : dshaped) cmf flg got given room before stop w' taken
    room' :
  header_ok cmf flg = true -> fdict_set flg = true -> length got < 4 ->
  id_part c got given room before = Some (stop, w', taken, room') ->
  exists t, taken = before + t /\
            hplace c w' (([cmf; flg] ++ got) ++ firstn t given).
Proof.
  intros Hh Hd G. unfold id_part, fill.
  set (now := firstn (4 - length got) given).
  assert (N : firstn (length now) given = now) by apply firstn_its_length.
  assert (Ln : length now <= 4 - length got)
    by (unfold now; rewrite length_firstn; lia).
  destruct (length (got ++ now) <? 4) eqn:L;
    intro H; inversion H; subst; exists (length now);
    (split; [reflexivity|]); rewrite N; unfold hplace; cbn [fst snd];
    (split; [reflexivity|]).
  - apply Nat.ltb_lt in L. exists cmf, flg.
    split; [now rewrite <- app_assoc|]. repeat split; assumption.
  - apply Nat.ltb_ge in L. exists cmf, flg, (got ++ now).
    split; [now rewrite <- app_assoc|].
    repeat split; try assumption. rewrite length_app in *. lia.
Qed.

Lemma hstep_place c0 w T given room stop w1 taken room' :
  dwrapped_call w given room = Some (stop, w1, taken, room') ->
  hplace c0 w T -> hplace c0 w1 (T ++ firstn taken given).
Proof.
  destruct w as [p c]. unfold dwrapped_call, wrapped_call.
  destruct p as [got|got|id| |got| |]; intros H P.
  - (* in the two bytes *)
    unfold hplace in P. cbn [fst snd] in P. destruct P as [-> [-> G]].
    unfold head_part, fill in H.
    set (now := firstn (2 - length got) given) in H.
    assert (N : firstn (length now) given = now) by apply firstn_its_length.
    assert (Ln : length now <= 2 - length got)
      by (unfold now; rewrite length_firstn; lia).
    destruct (got ++ now) as [|a [|b [|x l]]] eqn:E.
    + inversion H. subst. rewrite N, E. unfold hplace. cbn. repeat split; lia.
    + inversion H. subst. rewrite N, E. unfold hplace. cbn. repeat split; lia.
    + destruct (header_ok a b) eqn:Hh.
      * destruct (fdict_set b) eqn:Hd.
        -- destruct (did_place c0 a b [] _ _ _ _ _ _ _ Hh Hd
                       ltac:(cbn; lia) H) as [t [-> Pi]].
           rewrite firstn_plus, N, app_assoc, E.
           now rewrite app_nil_r in Pi.
        -- apply past_header_place. exact (data_part_past _ _ _ _ _ _ _ _ H).
      * inversion H. exact Logic.I.
    + apply (f_equal (@length Z)) in E. rewrite length_app in E.
      cbn [length] in E. lia.
  - (* in the identifier *)
    unfold hplace in P. cbn [fst snd] in P.
    destruct P as [-> [cmf [flg [-> [Hh [Hd G]]]]]].
    destruct (did_place c0 cmf flg got _ _ _ _ _ _ _ Hh Hd G H)
      as [t [Et Pi]].
    cbn [Nat.add] in Et. subst taken. exact Pi.
  - (* at the request *)
    inversion H. subst. cbn [firstn]. now rewrite app_nil_r.
  - apply past_header_place. exact (data_part_past _ _ _ _ _ _ _ _ H).
  - apply past_header_place. exact (check_part_past _ _ _ _ _ _ _ _ _ H).
  - inversion H. exact Logic.I.
  - inversion H. exact Logic.I.
Qed.

Lemma wcalls_hplace c0 w T w' T' :
  wcalls w T w' T' -> hplace c0 w T -> hplace c0 w' T'.
Proof.
  induction 1 as [w T|w T given room stop w1 taken room' w' T' H _ IH];
    intro P; [exact P|].
  exact (IH (hstep_place c0 _ _ _ _ _ _ _ _ H P)).
Qed.

(** **A whole stream with its dictionary.**  The wrapper is started on
    a zlib stream and called until it stands at a request for a
    dictionary: [T0] is what it took.  The dictionary [dict] has the
    Adler-32 that was asked for, which is what [set_dictionary] tests.
    The whole call then goes on in the data with the dictionary before
    it ([enter]), and [T] is what the calls after it took.  When they
    say the stream has ended, the bytes taken in all are a zlib stream
    that names [dict], and with it stands for the data written, the
    dictionary not in it. *)
Theorem a_stream_with_its_dictionary dict id c T0 c' T :
  wcalls (ZHead [], (shaped_start_f, 0)) [] (ZAsked id, c) T0 ->
  update 1 dict = id ->
  wcalls (ZBody, (seed (fst c) dict, length dict)) [] (ZEnd, c') T ->
  all_bytes (T0 ++ T) ->
  zlib_stream_after dict (T0 ++ T) (ddata c').
Proof.
  intros C0 Id C AB.
  assert (P0 : hplace (shaped_start_f, 0) (ZHead [], (shaped_start_f, 0)) [])
    by (unfold hplace; cbn; repeat split; lia).
  pose proof (wcalls_hplace _ _ _ _ _ C0 P0) as Q.
  unfold hplace in Q. cbn [fst snd] in Q.
  destruct Q as [-> [cmf [flg [dictid [-> [Hh [Hd [L M]]]]]]]].
  cbn [fst] in C.
  apply Forall_app in AB. destruct AB as [AB0 ABT].
  pose proof (the_body_after_a_dictionary dict c' T C ABT) as B.
  cbn [app] in AB0. inversion AB0 as [|? ? Bc AB1]. subst.
  inversion AB1 as [|? ? Bf ABd]. subst.
  exists cmf, flg, dictid, T.
  refine (conj _ (conj _ (conj ABd (conj L (conj _ B))))).
  - reflexivity.
  - apply (header_ok_iff cmf flg true Bc Bf). now split.
  - rewrite <- update_1. congruence.
Qed.
