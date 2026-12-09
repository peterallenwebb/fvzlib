(** * The zlib stream: what both readings of Deflate take (Layer 1)

    A zlib stream is a header, a Deflate stream and a checksum.  The two
    readings of Deflate, the RFC's and zlib's, so give two kinds of zlib
    stream, [zlib_stream] and [zlib_1_4_stream].  [zlib_stream_as_more],
    in [ZlibDecodeFacts.v], says that a zlib stream under the reading
    [common] is one under both.

    This file has the other direction.  Bytes that are a zlib stream
    under both readings are one under [common], and stand for the same
    data under both: [zlib_stream_both_is_common].  So a zlib stream
    under [common] is exactly a zlib stream under both readings:
    [zlib_stream_common_exactly_both].

    It rests on [both_is_common] of [DeflateStreamFacts.v], which says
    the same of the Deflate stream.

    These theorems are in a file of their own, and not in
    [ZlibDecodeFacts.v], for one reason.  The program that is extracted
    from the decoders needs [ZlibDecodeFacts.v], and so needs every file
    that one needs.  [DeflateStreamFacts.v] is not among them, and the
    decoders do not depend on it.  It stays so.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Lia.
From fvzlib.format Require Import Bytes Deflate DeflateZlib DeflateZlibFacts
  DeflateDecodeComplete DeflateStreamFacts ZlibStream ZlibDecodeFacts.
Import ListNotations.

(** Bytes that are a zlib stream under both readings of Deflate are one
    under [common], and stand for the same data under both.  The two
    bytes of the header and the four of the checksum leave one place for
    the compressed data, so both readings are of the same Deflate stream,
    and [both_is_common] applies. *)
Theorem zlib_stream_both_is_common (bytes data data' : list Z) :
  zlib_stream bytes data -> zlib_1_4_stream bytes data' ->
  data' = data /\ zlib_stream_as common bytes data.
Proof.
  intros [cmf [flg [compressed [trailer
            [E [Hheader [Hdeflate [Hall [Hlen Hadler]]]]]]]]]
         [cmf' [flg' [compressed' [trailer'
            [E' [_ [Hdeflate' [_ [Hlen' _]]]]]]]]].
  assert (Ec : compressed' = compressed).
  { rewrite E in E'. cbn [app] in E'.
    assert (Et : compressed ++ trailer = compressed' ++ trailer')
      by congruence.
    assert (Hl : length compressed = length compressed').
    { apply (f_equal (@length Z)) in Et. rewrite !length_app in Et. lia. }
    transitivity (firstn (length compressed) (compressed' ++ trailer')).
    - symmetry. now apply firstn_exact.
    - rewrite <- Et. now apply firstn_exact. }
  subst compressed'.
  destruct (both_is_common _ _ _ Hdeflate Hdeflate') as [Edata Hcommon].
  split; [exact Edata|]. exists cmf, flg, compressed, trailer.
  split; [exact E | split; [exact Hheader | split; [exact Hcommon|]]].
  split; [exact Hall | split; [exact Hlen | exact Hadler]].
Qed.

(** So a zlib stream under [common] is exactly a zlib stream under both
    readings of Deflate. *)
Theorem zlib_stream_common_exactly_both (bytes data : list Z) :
  zlib_stream_as common bytes data <->
  zlib_stream bytes data /\ zlib_1_4_stream bytes data.
Proof.
  split.
  - intro H. split.
    + now apply (zlib_stream_as_more common); [apply common_rfc|].
    + now apply (zlib_stream_as_more common); [apply common_zlib|].
  - intros [H H'].
    exact (proj2 (zlib_stream_both_is_common bytes data data H H')).
Qed.
