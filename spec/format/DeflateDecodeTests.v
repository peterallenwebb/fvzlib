(** * Deflate: the decoder on test vectors (Layer 1)

    The decoder of [DeflateDecode.v] is run on streams, and Rocq checks
    each answer when it compiles this file.

    The examples are of two kinds, and they do not weigh the same.

    - An example that ends in [deflate stream data] is about the
      definition of the format.  The decoder computes the answer, and the
      theorem [inflate_decoded] turns the answer into the statement.
    - An example that ends in [= Invalid] or [= Incomplete] is an answer
      of the decoder.  By [invalid_no_stream] and [incomplete_no_stream]
      of [DeflateStreamFacts.v] it means that no beginning of those bytes
      is a stream, the whole of them included.  [= Invalid] means more,
      by [invalid_begins_no_stream]: the bytes cannot be continued into
      a stream.  [= Incomplete] does not mean that they can.  The last
      two sections turn some of these answers into statements of the
      relation.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateVectors DeflateDecodeComplete DeflateStreamFacts.
Import ListNotations.
Local Open Scope Z_scope.

(** Prove [deflate stream data] by running the decoder. *)
Ltac by_decoding := apply inflate_decoded_all; vm_compute; reflexivity.

(** ** Streams made by zlib

    Each stream of [DeflateVectors.v] was made by the compressor of zlib
    1.4 from the data beside it.  Each is a Deflate stream in the sense of
    [Deflate.v], and stands for that data. *)

Example zlib_empty : deflate empty_stream empty_data.
Proof. by_decoding. Qed.

Example zlib_empty_stored : deflate empty_stored_stream empty_stored_data.
Proof. by_decoding. Qed.

Example zlib_one_byte : deflate one_byte_stream one_byte_data.
Proof. by_decoding. Qed.

Example zlib_ten_bytes : deflate ten_bytes_stream ten_bytes_data.
Proof. by_decoding. Qed.

(** Three of these streams are the ones that [DeflateTests.v] derives rule
    by rule, without the decoder. *)
Example derived_by_hand :
  empty_stored_stream = [1; 0; 0; 255; 255] /\
  one_byte_stream = [75; 4; 0] /\
  ten_bytes_stream = [75; 76; 132; 1; 0].
Proof. repeat split. Qed.

(** A fixed block with lengths and distances. *)
Example zlib_hello : deflate hello_stream hello_data.
Proof. by_decoding. Qed.

(** A stored block. *)
Example zlib_hello_stored : deflate hello_stored_stream hello_stored_data.
Proof. by_decoding. Qed.

(** Three blocks, the second an empty stored block after bits that are
    skipped. *)
Example zlib_hello_flushed : deflate hello_flushed_stream hello_flushed_data.
Proof. by_decoding. Qed.

(** A dynamic block. *)
Example zlib_text : deflate text_stream text_data.
Proof. by_decoding. Qed.

Example zlib_text_fixed : deflate text_fixed_stream text_fixed_data.
Proof. by_decoding. Qed.

Example zlib_text_huffman : deflate text_huffman_stream text_huffman_data.
Proof. by_decoding. Qed.

(** Length 258, and copies that overlap their own output. *)
Example zlib_run : deflate run_stream run_data.
Proof. by_decoding. Qed.

Example zlib_run_rle : deflate run_rle_stream run_rle_data.
Proof. by_decoding. Qed.

Example zlib_all_bytes : deflate all_bytes_stream all_bytes_data.
Proof. by_decoding. Qed.

(** Distances with extra bits.  Reading note R5: had the definition the
    order of extra bits wrong, the data here would differ. *)
Example zlib_far : deflate far_stream far_data.
Proof. by_decoding. Qed.

Example zlib_skewed : deflate skewed_stream skewed_data.
Proof. by_decoding. Qed.

Example zlib_four_values : deflate four_values_stream four_values_data.
Proof. by_decoding. Qed.

Example zlib_four_values_flushed :
  deflate four_values_flushed_stream four_values_flushed_data.
Proof. by_decoding. Qed.

(** ** Streams made by hand

    All are a single fixed block, except the last. *)

(** The byte 97, then length 3 at distance 1. *)
Example copy_three : deflate [75; 4; 2; 0] [97; 97; 97; 97].
Proof. by_decoding. Qed.

(** Reading note R4: length code 284 with extra bits 30 stands for 257. *)
Example length_284_last : deflate [75; 28; 241; 0; 0] (repeat 97 258).
Proof. by_decoding. Qed.

(** Length code 285 stands for 258. *)
Example length_285 : deflate [75; 28; 5; 0] (repeat 97 259).
Proof. by_decoding. Qed.

(** Two fixed blocks, of one byte each. *)
Example two_blocks : deflate [74; 4; 44; 9; 0] [97; 98].
Proof. by_decoding. Qed.

(** ** Bytes after the stream

    Reading note R9: the decoder says how many bytes the stream took, and
    bytes after them are not looked at. *)

Example bytes_after : inflate (one_byte_stream ++ [1; 2; 3]) = Decoded [97] 3.
Proof. vm_compute. reflexivity. Qed.

Example bytes_after_stored :
  inflate (empty_stored_stream ++ [9]) = Decoded [] 5.
Proof. vm_compute. reflexivity. Qed.

(** What the theorem makes of such an answer. *)
Example bytes_after_is_a_stream :
  deflate (firstn 3 (one_byte_stream ++ [1; 2; 3])) [97].
Proof. apply inflate_decoded. vm_compute. reflexivity. Qed.

(** ** What the decoder rejects

    These are answers of the decoder.  The last section says what they
    mean for the format. *)

(** Block type 3. *)
Example reject_block_type_3 : inflate [7] = Invalid.
Proof. vm_compute. reflexivity. Qed.

(** Reading note R8: a stored block in which NLEN is not the complement of
    LEN. *)
Example reject_bad_nlen : inflate [1; 0; 0; 0; 0] = Invalid.
Proof. vm_compute. reflexivity. Qed.

(** A distance that reaches back past the beginning of the output: length
    3 at distance 1 with no output, and at distance 2 after one byte. *)
Example reject_distance_at_start : inflate [3; 2; 0] = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example reject_distance_too_far : inflate [75; 4; 66; 0] = Invalid.
Proof. vm_compute. reflexivity. Qed.

(** Reading note R4: length code 284 with all five extra bits set.  zlib
    1.4, as its source reads, takes this as length 258. *)
Example reject_length_284_all_bits : inflate [75; 28; 249; 0; 0] = Invalid.
Proof. vm_compute. reflexivity. Qed.

(** Reading note R7: literal and length value 286, and distance code 30. *)
Example reject_symbol_286 : inflate [75; 28; 3; 0] = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example reject_distance_code_30 : inflate [75; 4; 62; 0] = Invalid.
Proof. vm_compute. reflexivity. Qed.

(** Integers that are not bytes. *)
Example reject_not_a_byte : inflate [75; 4; 256] = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example reject_negative : inflate [-1] = Invalid.
Proof. vm_compute. reflexivity. Qed.

(** ** Input that ends too soon *)

Example incomplete_nothing : inflate [] = Incomplete.
Proof. vm_compute. reflexivity. Qed.

(** A stored block that promises five bytes and has two. *)
Example incomplete_stored : inflate [1; 5; 0; 250; 255; 1; 2] = Incomplete.
Proof. vm_compute. reflexivity. Qed.

(** ** Incomplete does not say that a stream begins so

    [Incomplete] says that the input ended, and that nothing wrong was
    found in the bytes that were there.  It does not say that the bytes
    can be continued into a stream.  No stream begins with any of the
    three inputs below.  The decoder answers [Incomplete], and answers
    [Invalid] once it has been given enough to read on.  That no stream
    begins with them is proven in the last section. *)

(** A dynamic block that declares 288 literal and length codes, which is
    more than the 286 allowed.  The decoder reads the two other counts
    before it looks at the first, and the input ends before that. *)
Example incomplete_though_no_stream_begins_so : inflate [253] = Incomplete.
Proof. vm_compute. reflexivity. Qed.

Example invalid_once_there_is_more : inflate [253; 255; 255] = Invalid.
Proof. vm_compute. reflexivity. Qed.

(** A stored block with LEN 0.  The first byte of NLEN is 0, and should be
    255.  The decoder compares the two when it has all of NLEN.  With one
    more byte this is [reject_bad_nlen] above. *)
Example incomplete_though_nlen_is_wrong : inflate [1; 0; 0; 0] = Incomplete.
Proof. vm_compute. reflexivity. Qed.

(** A fixed block that begins with a length, code 280, when there is no
    output to copy from.  One bit of the distance code is there.  Every
    distance is at least 1, so none will do. *)
Example incomplete_though_nothing_to_copy : inflate [27; 0] = Incomplete.
Proof. vm_compute. reflexivity. Qed.

Example invalid_once_the_distance_is_read : inflate [27; 0; 0] = Invalid.
Proof. vm_compute. reflexivity. Qed.

(** ** Every beginning of a stream

    This is what [Incomplete] promises: every beginning of a stream,
    short of the whole, is answered [Incomplete].  It is the theorem
    [beginning_incomplete] of [DeflateStreamFacts.v].  Here it is seen by
    running the decoder on every beginning of three streams, and then
    said of one of them with the theorem. *)

(** Is every beginning of [stream], short of the whole, answered
    [Incomplete]? *)
Definition every_beginning_incomplete (stream : list Z) : bool :=
  forallb (fun count =>
             match inflate (firstn count stream) with
             | Incomplete => true
             | _ => false
             end)
          (seq 0 (length stream)).

(** A fixed block, a stream of three blocks, and a dynamic block. *)
Example beginnings_of_hello : every_beginning_incomplete hello_stream = true.
Proof. vm_compute. reflexivity. Qed.

Example beginnings_of_hello_flushed :
  every_beginning_incomplete hello_flushed_stream = true.
Proof. vm_compute. reflexivity. Qed.

Example beginnings_of_text : every_beginning_incomplete text_stream = true.
Proof. vm_compute. reflexivity. Qed.

(** By the theorem.  The decoder is run once, on the whole stream. *)
Example text_cut_anywhere (count : nat) :
  (count < length text_stream)%nat ->
  inflate (firstn count text_stream) = Incomplete.
Proof.
  apply beginning_incomplete with (data := text_data). by_decoding.
Qed.

(** ** What the answers say about the format

    The decoder decodes every stream, so bytes it does not decode have no
    stream at their start.  [invalid_no_stream] and [incomplete_no_stream]
    say so, and here they are used on answers given above.  Each example
    says that no beginning of the bytes, the whole of them included, is a
    Deflate stream, whatever data is put beside it. *)

Lemma these_are_bytes (l : list Z) : forallb is_byteb l = true -> all_bytes l.
Proof.
  intro H. apply Forall_forall. intros z Hz. rewrite forallb_forall in H.
  now apply is_byteb_ok, H.
Qed.

Ltac no_stream_by_invalid :=
  apply invalid_no_stream;
  [apply these_are_bytes; reflexivity | vm_compute; reflexivity].

Ltac no_stream_by_incomplete :=
  apply incomplete_no_stream;
  [apply these_are_bytes; reflexivity | vm_compute; reflexivity].

(** Block type 3. *)
Example no_stream_with_block_type_3 :
  forall used data, ~ deflate (firstn used [7]) data.
Proof. no_stream_by_invalid. Qed.

(** Reading note R8: NLEN is not the complement of LEN. *)
Example no_stream_with_bad_nlen :
  forall used data, ~ deflate (firstn used [1; 0; 0; 0; 0]) data.
Proof. no_stream_by_invalid. Qed.

(** A distance that reaches back past the beginning of the output. *)
Example no_stream_with_distance_too_far :
  forall used data, ~ deflate (firstn used [75; 4; 66; 0]) data.
Proof. no_stream_by_invalid. Qed.

(** Reading note R4: length code 284 with all five extra bits set. *)
Example no_stream_with_length_284_all_bits :
  forall used data, ~ deflate (firstn used [75; 28; 249; 0; 0]) data.
Proof. no_stream_by_invalid. Qed.

(** Reading note R7: literal and length value 286, and distance code
    30. *)
Example no_stream_with_symbol_286 :
  forall used data, ~ deflate (firstn used [75; 28; 3; 0]) data.
Proof. no_stream_by_invalid. Qed.

Example no_stream_with_distance_code_30 :
  forall used data, ~ deflate (firstn used [75; 4; 62; 0]) data.
Proof. no_stream_by_invalid. Qed.

(** An input answered [Incomplete]: a stored block that promises five
    bytes and has two.  No beginning of it is a stream.  That is all the
    theorem says: with three more bytes it would be one. *)
Example no_stream_in_stored_cut_short :
  forall used data, ~ deflate (firstn used [1; 5; 0; 250; 255; 1; 2]) data.
Proof. no_stream_by_incomplete. Qed.

Example stored_cut_short_continued :
  deflate [1; 5; 0; 250; 255; 1; 2; 3; 4; 5] [1; 2; 3; 4; 5].
Proof. by_decoding. Qed.

(** The theorems ask that the input be bytes, and need to.  The decoder
    answers [Invalid] for an input with an integer that is not a byte
    anywhere in it.  Here that integer comes after a stream, so the
    answer is [Invalid] and yet the input begins with a stream. *)
Example invalid_for_what_is_not_bytes :
  inflate [75; 4; 0; 256] = Invalid /\
  deflate (firstn 3 [75; 4; 0; 256]) [97].
Proof. split; [vm_compute; reflexivity | by_decoding]. Qed.

(** ** No stream begins so

    [invalid_no_stream] is about the beginnings of the input.
    [invalid_begins_no_stream] is about what could follow it: if the
    decoder answers [Invalid], the bytes are not the beginning of any
    stream.  This is what the specification of the milestone says
    [Invalid] means. *)

(** Block type 3. *)
Example nothing_begins_with_block_type_3 :
  forall more data, ~ deflate ([7] ++ more) data.
Proof. apply invalid_begins_no_stream. vm_compute. reflexivity. Qed.

(** A distance that reaches back past the beginning of the output. *)
Example nothing_begins_with_distance_too_far :
  forall more data, ~ deflate ([75; 4; 66; 0] ++ more) data.
Proof. apply invalid_begins_no_stream. vm_compute. reflexivity. Qed.

(** Reading note R4: length code 284 with all five extra bits set. *)
Example nothing_begins_with_length_284_all_bits :
  forall more data, ~ deflate ([75; 28; 249; 0; 0] ++ more) data.
Proof. apply invalid_begins_no_stream. vm_compute. reflexivity. Qed.

(** The same can be proven of bytes that are answered [Incomplete], when
    the decoder answers [Invalid] for them with any bytes after them, up
    to some number of bytes.

    [comes_to_invalid depth bytes]: the decoder answers [Invalid] for
    the bytes, or it answers [Incomplete] and the same holds, with one
    less for [depth], of the bytes with each of the 256 bytes after
    them. *)
Fixpoint comes_to_invalid (depth : nat) (bytes : list Z) : bool :=
  match inflate bytes with
  | Invalid => true
  | Decoded _ _ => false
  | Incomplete =>
      match depth with
      | O => false
      | S d =>
          forallb (fun n => comes_to_invalid d (bytes ++ [Z.of_nat n]))
            (seq 0 256)
      end
  end.

Lemma comes_to_invalid_ok (depth : nat) (bytes : list Z) :
  comes_to_invalid depth bytes = true ->
  forall more data, ~ deflate (bytes ++ more) data.
Proof.
  revert bytes. induction depth as [|d IH]; intros bytes H more data Hstream;
    cbn [comes_to_invalid] in H; destruct (inflate bytes) eqn:E;
    try discriminate;
    try exact (invalid_begins_no_stream bytes E more data Hstream).
  destruct more as [|x more].
  - rewrite app_nil_r in Hstream. apply inflate_exactly_all in Hstream.
    rewrite E in Hstream. discriminate.
  - pose proof Hstream as [Hall _]. unfold all_bytes in Hall.
    apply Forall_app in Hall. destruct Hall as [_ Hall].
    apply Forall_inv in Hall. unfold is_byte in Hall.
    rewrite forallb_forall in H. specialize (H (Z.to_nat x)).
    rewrite Z2Nat.id in H by lia.
    apply (IH (bytes ++ [x])) with (more := more) (data := data).
    + apply H. apply in_seq. lia.
    + now rewrite <- app_assoc.
Qed.

(** A stored block with LEN 0 and the first byte of NLEN wrong.  It is
    answered [Incomplete] above, and [Invalid] with any one byte more. *)
Example nothing_begins_with_nlen_begun_wrong :
  forall more data, ~ deflate ([1; 0; 0; 0] ++ more) data.
Proof. apply (comes_to_invalid_ok 1). vm_compute. reflexivity. Qed.

(** A dynamic block that declares 288 literal and length codes.  It is
    answered [Incomplete] above, and with any one byte more, and
    [Invalid] with any two. *)
Example nothing_begins_with_288_codes :
  forall more data, ~ deflate ([253] ++ more) data.
Proof. apply (comes_to_invalid_ok 2). vm_compute. reflexivity. Qed.

(** A fixed block that begins with a length when there is no output to
    copy from.  It is answered [Incomplete] above.  Some distance codes
    take more extra bits than one more byte holds, so [Invalid] comes
    with two more bytes at the latest. *)
Example nothing_begins_with_nothing_to_copy :
  forall more data, ~ deflate ([27; 0] ++ more) data.
Proof. apply (comes_to_invalid_ok 2). vm_compute. reflexivity. Qed.
