(** * Deflate: what follows for streams (Layer 1)

    [DeflateDecodeFacts.v] and [DeflateDecodeComplete.v] prove that the
    decoder answers [Decoded data used] exactly when the first [used]
    bytes of the input are a stream that stands for [data].  This file
    states what that means for the relation and for the decoder's other
    answers.  Each theorem is proven for any reading that is read in only
    one way, and then stated for RFC 1951 and for zlib's reading.

    - A stream stands for one sequence of data only: [deflate_unique].
    - Bytes begin with at most one stream.  Where it ends and what it
      stands for are fixed by the bytes: [stream_at_start_unique].
    - If the decoder does not answer [Decoded], no beginning of the input
      is a stream: [invalid_no_stream], [incomplete_no_stream].  The
      whole of the input is one of its beginnings.
    - The two readings differ, and neither has all the streams of the
      other: [zlib_takes_more], [zlib_takes_less].

    The theorems about the decoder's answers ask that the input be bytes.
    The decoder answers [Invalid] for an input with an integer that is
    not a byte anywhere in it, even after a stream, so without that the
    third statement is false.  [DeflateDecodeTests.v] has such an input.

    What is not proven here:

    - anything about bytes that could be continued.  [Invalid] is proven
      to mean that no beginning of the input is a stream.  That no stream
      begins with the input, which is what the specification of the
      milestone says [Invalid] means, is more, and is not proven;
    - that every beginning of a stream, short of the whole, is answered
      [Incomplete];
    - that bytes which are a stream under both readings are a stream
      under the reading [common].

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts DeflateDecodeComplete.
Import ListNotations.

(** ** For any reading that is read in only one way *)

Theorem deflate_as_unique (how : checks) (r : reading)
    (bytes data data' : list Z) :
  covers how r -> unambiguous r ->
  deflate_as r bytes data -> deflate_as r bytes data' ->
  data = data'.
Proof.
  intros Hcovers Hun H H'.
  pose proof (inflate_as_complete how r bytes data [] Hcovers Hun H
                (Forall_nil _)) as E.
  pose proof (inflate_as_complete how r bytes data' [] Hcovers Hun H'
                (Forall_nil _)) as E'.
  rewrite E in E'. now inversion E'.
Qed.

Theorem stream_at_start_unique_as (how : checks) (r : reading)
    (bytes data data' : list Z) (used used' : nat) :
  follows how r -> covers how r -> unambiguous r ->
  all_bytes bytes ->
  used <= length bytes -> used' <= length bytes ->
  deflate_as r (firstn used bytes) data ->
  deflate_as r (firstn used' bytes) data' ->
  used = used' /\ data = data'.
Proof.
  intros Hfollows Hcovers Hun Hall L L' H H'.
  pose proof (proj2 (inflate_as_exactly how r bytes data used
                       Hfollows Hcovers Hun Hall) (conj L H)) as E.
  pose proof (proj2 (inflate_as_exactly how r bytes data' used'
                       Hfollows Hcovers Hun Hall) (conj L' H')) as E'.
  rewrite E in E'. inversion E'. now split.
Qed.

Lemma firstn_at_most {A : Type} (count : nat) (l : list A) :
  firstn count l = firstn (Nat.min count (length l)) l.
Proof.
  destruct (Nat.le_ge_cases count (length l)) as [H|H].
  - now rewrite Nat.min_l.
  - rewrite Nat.min_r by exact H. now rewrite firstn_all, firstn_all2.
Qed.

Theorem not_decoded_no_stream (how : checks) (r : reading) (bytes : list Z) :
  follows how r -> covers how r -> unambiguous r ->
  all_bytes bytes ->
  (forall data used, inflate_as how bytes <> Decoded data used) ->
  forall used data, ~ deflate_as r (firstn used bytes) data.
Proof.
  intros Hfollows Hcovers Hun Hall Hnot used data H.
  rewrite firstn_at_most in H.
  apply (Hnot data (Nat.min used (length bytes))).
  apply (proj2 (inflate_as_exactly how r bytes data _
                  Hfollows Hcovers Hun Hall)).
  split; [apply Nat.le_min_r | exact H].
Qed.

(** ** For RFC 1951 *)

(** A Deflate stream stands for one sequence of data only. *)
Theorem deflate_unique (bytes data data' : list Z) :
  deflate bytes data -> deflate bytes data' -> data = data'.
Proof.
  apply (deflate_as_unique rfc_checks);
    [apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** Bytes begin with at most one Deflate stream. *)
Theorem stream_at_start_unique (bytes data data' : list Z)
    (used used' : nat) :
  all_bytes bytes ->
  used <= length bytes -> used' <= length bytes ->
  deflate (firstn used bytes) data -> deflate (firstn used' bytes) data' ->
  used = used' /\ data = data'.
Proof.
  apply (stream_at_start_unique_as rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** If the decoder answers [Invalid] for some bytes, no beginning of them
    is a Deflate stream.  The same for [Incomplete]. *)
Theorem invalid_no_stream (bytes : list Z) :
  all_bytes bytes -> inflate bytes = Invalid ->
  forall used data, ~ deflate (firstn used bytes) data.
Proof.
  intros Hall H.
  apply (not_decoded_no_stream rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous
    | exact Hall |].
  intros data used E. change (inflate bytes = Decoded data used) in E.
  rewrite H in E. discriminate.
Qed.

Theorem incomplete_no_stream (bytes : list Z) :
  all_bytes bytes -> inflate bytes = Incomplete ->
  forall used data, ~ deflate (firstn used bytes) data.
Proof.
  intros Hall H.
  apply (not_decoded_no_stream rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous
    | exact Hall |].
  intros data used E. change (inflate bytes = Decoded data used) in E.
  rewrite H in E. discriminate.
Qed.

(** In particular the bytes themselves are not a stream. *)
Corollary invalid_not_a_stream (bytes data : list Z) :
  all_bytes bytes -> inflate bytes = Invalid -> ~ deflate bytes data.
Proof.
  intros Hall H Hstream.
  apply (invalid_no_stream bytes Hall H (length bytes) data).
  now rewrite firstn_all.
Qed.

(** ** For zlib's reading *)

Theorem zlib_deflate_unique (bytes data data' : list Z) :
  zlib_deflate bytes data -> zlib_deflate bytes data' -> data = data'.
Proof.
  apply (deflate_as_unique zlib_checks);
    [apply zlib_checks_cover | apply zlib_unambiguous].
Qed.

Theorem zlib_stream_at_start_unique (bytes data data' : list Z)
    (used used' : nat) :
  all_bytes bytes ->
  used <= length bytes -> used' <= length bytes ->
  zlib_deflate (firstn used bytes) data ->
  zlib_deflate (firstn used' bytes) data' ->
  used = used' /\ data = data'.
Proof.
  apply (stream_at_start_unique_as zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
Qed.

Theorem zlib_invalid_no_stream (bytes : list Z) :
  all_bytes bytes -> zlib_inflate bytes = Invalid ->
  forall used data, ~ zlib_deflate (firstn used bytes) data.
Proof.
  intros Hall H.
  apply (not_decoded_no_stream zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous | exact Hall |].
  intros data used E. change (zlib_inflate bytes = Decoded data used) in E.
  rewrite H in E. discriminate.
Qed.

Theorem zlib_incomplete_no_stream (bytes : list Z) :
  all_bytes bytes -> zlib_inflate bytes = Incomplete ->
  forall used data, ~ zlib_deflate (firstn used bytes) data.
Proof.
  intros Hall H.
  apply (not_decoded_no_stream zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous | exact Hall |].
  intros data used E. change (zlib_inflate bytes = Decoded data used) in E.
  rewrite H in E. discriminate.
Qed.

(** ** The two readings differ

    Neither has all the streams of the other.  The bytes are those of
    [tests/differential/deflate_cases.txt], where zlib itself is run on
    them: the case [length_284_all_bits] for the first theorem and
    [dynamic_31_distance_codes] for the second.
    [DeflateZlibTests.v] has bytes for each of the four differences. *)

Local Open Scope Z_scope.

(** zlib's reading has a stream that is not an RFC stream, for any data. *)
Theorem zlib_takes_more :
  exists bytes data,
    zlib_deflate bytes data /\ forall other, ~ deflate bytes other.
Proof.
  exists [75; 28; 249; 0; 0], (repeat 97 259). split.
  - apply zlib_inflate_decoded_all. vm_compute. reflexivity.
  - intros other H. apply inflate_exactly_all in H.
    vm_compute in H. discriminate.
Qed.

(** And the RFC has a stream that is not a stream under zlib's reading. *)
Theorem zlib_takes_less :
  exists bytes data,
    deflate bytes data /\ forall other, ~ zlib_deflate bytes other.
Proof.
  exists [13; 222; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 19; 11],
         [97; 97; 97; 97].
  split.
  - apply inflate_decoded_all. vm_compute. reflexivity.
  - intros other H. apply zlib_inflate_exactly_all in H.
    vm_compute in H. discriminate.
Qed.
