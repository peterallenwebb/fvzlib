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
    - If the decoder answers [Invalid], no stream begins with the input:
      however the bytes are continued, the result is not a stream.  This
      is [invalid_begins_no_stream].
    - Every beginning of a stream, short of the whole, is answered
      [Incomplete]: [beginning_incomplete].
    - The two readings differ, and neither has all the streams of the
      other: [zlib_takes_more], [zlib_takes_less].

    The third statement asks that the input be bytes.  The decoder
    answers [Invalid] for an input with an integer that is not a byte
    anywhere in it, even after a stream, so without that it is false.
    [DeflateDecodeTests.v] has such an input.  The fourth does not ask
    it: what is not bytes begins no stream.

    The fourth and fifth rest on [DeflateDecodeContinued.v], which proves
    that the answer [Invalid] is kept when more bytes follow.

    What is not proven here:

    - the converse of the fourth.  It is false: [DeflateDecodeTests.v]
      has bytes that begin no stream and are answered [Incomplete].  The
      decoder answers [Invalid] when it has read what is wrong, and not
      before;
    - that bytes which are a stream under both readings are a stream
      under the reading [common].

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts DeflateDecodeComplete
  DeflateDecodeContinued.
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

(** If the decoder answers [Invalid], no stream begins with the bytes.
    Nothing is asked of [more]: with what is not bytes there is no stream
    either. *)
Theorem invalid_begins_no_stream_as (how : checks) (r : reading)
    (bytes : list Z) :
  follows how r -> covers how r -> unambiguous r ->
  inflate_as how bytes = Invalid ->
  forall more data, ~ deflate_as r (bytes ++ more) data.
Proof.
  intros Hfollows Hcovers Hun H more data Hstream.
  pose proof (invalid_kept how r bytes more Hfollows Hun H) as K.
  pose proof (inflate_as_complete how r (bytes ++ more) data [] Hcovers Hun
                Hstream (Forall_nil _)) as D.
  rewrite app_nil_r, K in D. discriminate.
Qed.

(** Every beginning of a stream, short of the whole, is answered
    [Incomplete].  It is not [Decoded], because bytes begin with at most
    one stream.  It is not [Invalid], because a stream begins with it. *)
Theorem beginning_incomplete_as (how : checks) (r : reading)
    (stream data : list Z) (count : nat) :
  follows how r -> covers how r -> unambiguous r ->
  deflate_as r stream data -> count < length stream ->
  inflate_as how (firstn count stream) = Incomplete.
Proof.
  intros Hfollows Hcovers Hun Hstream Hcount.
  pose proof Hstream as [Hall _].
  destruct (inflate_as how (firstn count stream)) as [data' used| |] eqn:E;
    [exfalso | exfalso | reflexivity].
  - assert (Hall' : all_bytes (firstn count stream)).
    { unfold all_bytes in *. rewrite <- (firstn_skipn count stream) in Hall.
      now apply Forall_app in Hall. }
    apply (inflate_as_exactly how r _ _ _ Hfollows Hcovers Hun Hall') in E.
    destruct E as [Hused Hd]. rewrite length_firstn in Hused.
    rewrite firstn_firstn in Hd.
    replace (Nat.min used count) with used in Hd by lia.
    assert (Hwhole : deflate_as r (firstn (length stream) stream) data)
      by now rewrite firstn_all.
    assert (Hused' : used <= length stream) by lia.
    destruct (stream_at_start_unique_as how r stream data' data used
                (length stream) Hfollows Hcovers Hun Hall Hused'
                (Nat.le_refl _) Hd Hwhole) as [Eused _].
    lia.
  - apply (invalid_begins_no_stream_as how r _ Hfollows Hcovers Hun E
             (skipn count stream) data).
    now rewrite firstn_skipn.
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

(** If the decoder answers [Invalid], no Deflate stream begins with the
    bytes.  This is what the specification of the milestone says
    [Invalid] means. *)
Theorem invalid_begins_no_stream (bytes : list Z) :
  inflate bytes = Invalid ->
  forall more data, ~ deflate (bytes ++ more) data.
Proof.
  apply (invalid_begins_no_stream_as rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** Every beginning of a Deflate stream, short of the whole, is answered
    [Incomplete]. *)
Theorem beginning_incomplete (stream data : list Z) (count : nat) :
  deflate stream data -> count < length stream ->
  inflate (firstn count stream) = Incomplete.
Proof.
  apply (beginning_incomplete_as rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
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

Theorem zlib_invalid_begins_no_stream (bytes : list Z) :
  zlib_inflate bytes = Invalid ->
  forall more data, ~ zlib_deflate (bytes ++ more) data.
Proof.
  apply (invalid_begins_no_stream_as zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
Qed.

Theorem zlib_beginning_incomplete (stream data : list Z) (count : nat) :
  zlib_deflate stream data -> count < length stream ->
  zlib_inflate (firstn count stream) = Incomplete.
Proof.
  apply (beginning_incomplete_as zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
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
