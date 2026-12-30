(** * How much is written after a dictionary

    Written in the night of 2026-12-28, while the owner was away.  Seen
    by no review.

    Without a dictionary the function writes no more than 1,032 bytes
    for each byte it uses: [WholeExpands.v].  After a dictionary this
    file proves the same, 1,032 for each byte used since:
    [going_within] for a zlib stream, and [raw_going_within] for a raw
    one.  It is of the function, and not of the drafts, which bound
    nothing that is written.  It is a bound that is enough for a
    caller's loop, of the function; it is not said to be the least,
    and nothing is said by it of the C.

    Until 2026-12-29 the bound here was 1,032 for each byte and 1,031
    more.  [WholeExpands.v] kept its bound from call to call as a count
    of bytes taken; the dictionary is in the data from the start, with
    no byte taken for it; and so the count was started at the
    dictionary's length made up to a multiple of 1,032.  The
    collaborator's review of that day proved the bound without the
    1,031, by carrying the dictionary's length apart, and the owner
    took its recommendation.  [WholeExpands.v] now carries it:
    [within_from].  The proofs here are the review's. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete ZlibStream.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne.
Require Import Whole WholeFacts WholeExpands.
Require Import DWhole DHistory DData DStream DAnswers DOfRuns DBounds DMeets.
Require InflateStream DObligations DRawObligations DRawMeets.
Import ListNotations.

(** Calls of the function for the data keep the bound of
    [WholeExpands.v], with any data there before, counted from any
    number of bytes. *)
Lemma slow_calls_expand initial c T c' T' :
  slow_calls zlib_checks as_zlib true c T c' T' ->
  forall n, within_from initial c (n + length T) ->
            within_from initial c' (n + length T').
Proof.
  induction 1 as [|c T given room stop c1 taken room' c' T' H _ IH];
    intros n B; [exact B|].
  apply IH. rewrite length_app, length_firstn, Nat.add_assoc.
  exact (call_expands_from zlib_checks zlib_1_4 zlib_checks_follow
           zlib_unambiguous zlib_rows_within as_zlib true initial
           _ _ _ _ _ _ _ _ H B).
Qed.

(** The function with [d] before the data is within the bound, with
    [d] there before and no byte taken. *)
Lemma within_with d : within_from (length d) (shaped_with d) 0.
Proof.
  unfold within_from, shaped_with. split; [intros _; exact I|].
  change (length (d ++ []) + 129 * 0 <= length d + 1032 * 0).
  rewrite app_nil_r. lia.
Qed.

(** The calls after the dictionary [h] have taken [T], and the function
    holds [h] and then [W].  Then [W] is within 1,032 for each byte of
    [T]. *)
Lemma dcalls_written h cd T W :
  dcalls (zc h) [] cd T -> data_f (fst cd) = h ++ W ->
  length W <= 1032 * length T.
Proof.
  intros Dc Dw.
  destruct (dcalls_slow _ _ _ _ Dc (shaped_with h) (length h))
    as (c' & Ew & Sc).
  { unfold zc. now rewrite seed_start. }
  pose proof (slow_calls_expand (length h) _ _ _ _ Sc 0) as X.
  cbn [length] in X. rewrite Nat.add_0_r in X. specialize (X (within_with h)).
  rewrite Ew in Dw. cbn [fst] in Dw. rewrite data_f_same in Dw.
  destruct c' as [[k held] failed]. destruct X as [_ X].
  unfold all_data in X. rewrite length_app in X.
  change (data_s (k, held, failed)) with (written k) in Dw.
  rewrite Dw, length_app in X.
  lia.
Qed.

(** **A zlib stream, after its dictionary is taken.** *)
Theorem going_within t s h U W :
  druns (dstart InflateStream.Zlib_wrapped) t s ->
  DObligations.stands t = DObligations.Going h U W ->
  all_bytes h -> all_bytes U ->
  length W <= 1032 * length U.
Proof.
  intros R E Bh BU.
  pose proof (runs_agree _ _ _ _ start_agrees R) as A.
  unfold DObligations.stands in E. rewrite E in A.
  destruct A as (_ & _ & _ & Af).
  destruct (Af Bh BU) as (_ & w & _ & Wc & Dw & Ln).
  destruct (body_calls (zc h) _ _ _ _ Wc (the_body_starts h))
    as (Tb & more & Dc & EU & _).
  pose proof (dcalls_written h _ Tb W Dc Dw). subst U. rewrite length_app. lia.
Qed.

(** **A raw stream, after the dictionary given at the start.** *)
Theorem raw_going_within t s h U W :
  druns (dstart InflateStream.Raw) t s ->
  (forall d, In d t -> DObligations.given_bytes d) ->
  DRawObligations.rstands t = DRawObligations.RGoing h U W ->
  length W <= 1032 * length U.
Proof.
  intros R B E.
  destruct (DRawMeets.rruns_agree t DRawObligations.RStart _ _ eq_refl I B R)
    as [A _].
  unfold DRawObligations.rstands in E. rewrite E in A.
  destruct A as (_ & _ & _ & _ & c & _ & Dc & Dw).
  exact (dcalls_written h (c, length h) U W Dc Dw).
Qed.
