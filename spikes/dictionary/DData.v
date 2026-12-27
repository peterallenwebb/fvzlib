(** * The data of a stream with a dictionary: the function that runs

    A DRAFT, for step 7 of the design of Milestone 4.  Seen by no
    review.

    [DHistory.v] is of the slow function for the data.  This file
    carries it to the function that the whole call uses and the trial
    runs, started with a dictionary as [DWhole.v] starts it ([seed]),
    and to the function for the data that a zlib stream with a
    dictionary is given ([dcall], whose data leaves the dictionary
    out). *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne Needs CallTook.
Require Import Whole WholeFacts DWhole DHistory.
Import ListNotations.

(** Calls of the function for the data that a stream with a dictionary
    is given, one after another.  [T] is the bytes taken before, and
    [T'] those taken by the end. *)
Inductive dcalls : dshaped -> list Z -> dshaped -> list Z -> Prop :=
| d_none c T : dcalls c T c T
| d_call c T given room stop c1 taken room' c' T' :
    dcall c given room = Some (stop, c1, taken, room') ->
    dcalls c1 (T ++ firstn taken given) c' T' ->
    dcalls c T c' T'.

(** [seed] at the start is the slow function's start with the
    dictionary before it. *)
Lemma seed_start dict :
  seed shaped_start_f dict = shaped_fast (shaped_with dict).
Proof.
  unfold seed, shaped_start_f, room_start_f, shaped_with, start_with,
    shaped_fast, kept_fast_room.
  now rewrite rev_append_rev, app_nil_r.
Qed.

Lemma dcall_slow c n given room stop c1 taken room' :
  dcall (shaped_fast c, n) given room = Some (stop, c1, taken, room') ->
  exists c1s,
    c1 = (shaped_fast c1s, n) /\
    call_slow zlib_checks as_zlib true c given room
    = Some (stop, c1s, taken, room').
Proof.
  unfold dcall. cbn [fst snd]. rewrite call_fast_same.
  destruct (call_slow zlib_checks as_zlib true c given room)
    as [[[[stop0 c1s] taken0] room0]|]; [|discriminate].
  cbn [option_map answer_shaped_fast]. intro H. inversion H; subst.
  now exists c1s.
Qed.

Lemma dcalls_slow : forall cd T cd' T',
  dcalls cd T cd' T' ->
  forall c n, cd = (shaped_fast c, n) ->
  exists c', cd' = (shaped_fast c', n) /\
             slow_calls zlib_checks as_zlib true c T c' T'.
Proof.
  induction 1 as [cd T|cd T given room stop c1 taken room' cd' T' H _ IH];
    intros c n E; subst.
  - exists c. split; [reflexivity | constructor].
  - destruct (dcall_slow _ _ _ _ _ _ _ _ H) as [c1s [E1 Hs]].
    destruct (IH _ _ E1) as [c' [E' Cs]].
    exists c'. split; [exact E'|].
    eapply slow_call; [exact Hs | exact Cs].
Qed.

Lemma slow_calls_extend c T c' T' :
  slow_calls zlib_checks as_zlib true c T c' T' ->
  exists more, data_s c' = data_s c ++ more.
Proof.
  induction 1 as [|c T given room stop c1 taken room' c' T' H _ IH].
  - exists []. now rewrite app_nil_r.
  - destruct (call_extends _ _ _ _ _ _ _ _ _ _ H) as [m1 E1].
    destruct IH as [m2 E2]. exists (m1 ++ m2).
    now rewrite E2, E1, app_assoc.
Qed.

(** **The data of a stream with a dictionary.**  The function for the
    data, started with the dictionary before it.  The caller gives what
    bytes it will at each call, with what room it will.  When a call
    says the stream has ended, the bytes taken in all are a Deflate
    stream, with the dictionary before it, of the data that the
    function counts as written: by the trusted relation for a series of
    blocks, by zlib's reading of Deflate, with fewer than eight bits
    left over.  The bytes taken are supposed to be bytes. *)
Theorem the_data_with_a_dictionary dict c T given room c' taken room' :
  dcalls (seed shaped_start_f dict, length dict) [] c T ->
  dcall c given room = Some (RDone, c', taken, room') ->
  all_bytes (T ++ firstn taken given) ->
  deflate_after zlib_1_4 dict (T ++ firstn taken given) (ddata c').
Proof.
  intros Cs H AB. rewrite seed_start in Cs.
  destruct (dcalls_slow _ _ _ _ Cs _ _ eq_refl) as [cs [-> Ss]].
  destruct (dcall_slow _ _ _ _ _ _ _ _ H) as [cs' [-> Hs]].
  destruct (slow_end_with_history zlib_checks zlib_1_4 zlib_checks_follow
              zlib_checks_cover zlib_unambiguous as_zlib true dict
              cs T given room cs' taken room' Ss Hs) as [rest [B L]].
  destruct (slow_calls_extend _ _ _ _ Ss) as [m1 E1].
  destruct (call_extends _ _ _ _ _ _ _ _ _ _ Hs) as [m2 E2].
  assert (Ed : data_s cs' = dict ++ (m1 ++ m2)).
  { rewrite E2, E1. cbn [data_s shaped_with start_with written fst snd].
    now rewrite app_assoc. }
  split; [exact AB|]. exists rest. split; [|exact L].
  unfold ddata. cbn [fst snd]. rewrite data_f_same, Ed.
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
  rewrite <- Ed. exact B.
Qed.

(** The same of a raw stream given its dictionary before the first
    call: the bytes taken in all are a Deflate stream, with the
    dictionary before it, of the data written. *)
Corollary a_raw_stream_with_a_dictionary dict c T given room c' taken room' :
  dcalls (seed shaped_start_f dict, 0) [] c T ->
  dcall c given room = Some (RDone, c', taken, room') ->
  all_bytes (T ++ firstn taken given) ->
  exists data,
    data_f (fst c') = dict ++ data /\
    deflate_after zlib_1_4 dict (T ++ firstn taken given) data.
Proof.
  intros Cs H AB. rewrite seed_start in Cs.
  destruct (dcalls_slow _ _ _ _ Cs _ _ eq_refl) as [cs [-> Ss]].
  destruct (dcall_slow _ _ _ _ _ _ _ _ H) as [cs' [-> Hs]].
  destruct (slow_end_with_history zlib_checks zlib_1_4 zlib_checks_follow
              zlib_checks_cover zlib_unambiguous as_zlib true dict
              cs T given room cs' taken room' Ss Hs) as [rest [B L]].
  destruct (slow_calls_extend _ _ _ _ Ss) as [m1 E1].
  destruct (call_extends _ _ _ _ _ _ _ _ _ _ Hs) as [m2 E2].
  assert (Ed : data_s cs' = dict ++ (m1 ++ m2)).
  { rewrite E2, E1. cbn [data_s shaped_with start_with written fst snd].
    now rewrite app_assoc. }
  exists (m1 ++ m2). cbn [fst]. rewrite data_f_same.
  split; [exact Ed|].
  split; [exact AB|]. exists rest. split; [|exact L]. rewrite <- Ed. exact B.
Qed.
