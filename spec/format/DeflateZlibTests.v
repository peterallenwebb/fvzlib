(** * Deflate as zlib 1.4 reads it: test vectors (Layer 1)

    The decoder under zlib's reading, [zlib_inflate], is run on streams,
    and Rocq checks each answer when it compiles this file.

    Every example here that is about a definition of the format is
    proven by running a decoder and turning its answer into the statement
    with a theorem.  For [zlib_deflate stream data] or
    [deflate stream data] the theorem is one direction of the decoder's.
    For a statement that some bytes are not a stream it is the other,
    from [DeflateDecodeComplete.v].  An example that ends in [= Invalid]
    is the answer of a decoder as it stands.

    The bytes of the cases made by hand are those of
    [tests/differential/deflate_cases.txt], where each is written out bit
    by bit, and where zlib itself is run on them.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateVectors DeflateZlib DeflateZlibFacts
  DeflateDecodeComplete.
Import ListNotations.
Local Open Scope Z_scope.

(** Prove [zlib_deflate stream data] by running the decoder. *)
Ltac by_decoding_as_zlib :=
  apply zlib_inflate_decoded_all; vm_compute; reflexivity.

Ltac by_decoding := apply inflate_decoded_all; vm_compute; reflexivity.

(** Prove that some bytes are not an RFC stream, for any data, by running
    the decoder: it decodes every stream, and does not decode these. *)
Ltac not_an_rfc_stream :=
  let data := fresh "data" in
  let H := fresh "H" in
  intros data H; apply inflate_exactly_all in H; vm_compute in H;
  discriminate.

(** The same for zlib's reading. *)
Ltac not_a_zlib_stream :=
  let data := fresh "data" in
  let H := fresh "H" in
  intros data H; apply zlib_inflate_exactly_all in H; vm_compute in H;
  discriminate.

(** ** Streams made by zlib

    What zlib's compressor writes, zlib's reading takes. *)

Example zlib_reads_empty : zlib_deflate empty_stream empty_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_empty_stored :
  zlib_deflate empty_stored_stream empty_stored_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_one_byte : zlib_deflate one_byte_stream one_byte_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_ten_bytes : zlib_deflate ten_bytes_stream ten_bytes_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_hello : zlib_deflate hello_stream hello_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_hello_stored :
  zlib_deflate hello_stored_stream hello_stored_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_hello_flushed :
  zlib_deflate hello_flushed_stream hello_flushed_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_text : zlib_deflate text_stream text_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_text_fixed : zlib_deflate text_fixed_stream text_fixed_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_text_huffman :
  zlib_deflate text_huffman_stream text_huffman_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_run : zlib_deflate run_stream run_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_run_rle : zlib_deflate run_rle_stream run_rle_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_all_bytes : zlib_deflate all_bytes_stream all_bytes_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_far : zlib_deflate far_stream far_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_skewed : zlib_deflate skewed_stream skewed_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_four_values :
  zlib_deflate four_values_stream four_values_data.
Proof. by_decoding_as_zlib. Qed.

Example zlib_reads_four_values_flushed :
  zlib_deflate four_values_flushed_stream four_values_flushed_data.
Proof. by_decoding_as_zlib. Qed.

(** ** The table of lengths *)

(** The row for code 284 is the only one that differs. *)
Example row_284_differs :
  filter (fun row => negb (same_row (fst row) (snd row)))
         (combine length_table zlib_length_table)
  = [((284%nat, 5%nat, 227, 257), (284%nat, 5%nat, 227, 258))].
Proof. vm_compute. reflexivity. Qed.

Example same_number_of_rows :
  length zlib_length_table = length length_table.
Proof. reflexivity. Qed.

(** ** The four differences, one input for each

    Each input is a stream under one reading, and is not a stream under
    the other, whatever data is put beside it.  So each difference is
    real.  The decoder under the other reading answers [Invalid]. *)

(** Reading note R4: a fixed block with length code 284 and all five
    extra bits set.  Case [length_284_all_bits]. *)
Definition length_284_all_bits : list Z := [75; 28; 249; 0; 0].

Example zlib_takes_284_for_258 :
  zlib_deflate length_284_all_bits (repeat 97 259).
Proof. by_decoding_as_zlib. Qed.

Example rfc_decoder_rejects_284_for_258 :
  inflate length_284_all_bits = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example rfc_has_no_284_for_258 :
  forall data, ~ deflate length_284_all_bits data.
Proof. not_an_rfc_stream. Qed.

(** Reading note R1: a dynamic block whose literal and length code is one
    code of one bit, for the end of the block.  Case
    [dynamic_end_only]. *)
Definition end_only_block : list Z :=
  [5; 192; 129; 8; 0; 0; 0; 0; 32; 127; 235; 3].

Example zlib_takes_end_only : zlib_deflate end_only_block [].
Proof. by_decoding_as_zlib. Qed.

Example rfc_decoder_rejects_end_only : inflate end_only_block = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example rfc_has_no_end_only : forall data, ~ deflate end_only_block data.
Proof. not_an_rfc_stream. Qed.

(** Reading note R1: a dynamic block with two distance code lengths, both
    zero.  Case [dynamic_two_distance_lengths_zero]. *)
Definition two_zero_distances : list Z :=
  [5; 193; 129; 8; 0; 0; 0; 0; 32; 214; 253; 37; 46; 4].

Example zlib_takes_two_zero_distances :
  zlib_deflate two_zero_distances [97; 97; 97].
Proof. by_decoding_as_zlib. Qed.

Example rfc_decoder_rejects_two_zero_distances :
  inflate two_zero_distances = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example rfc_has_no_two_zero_distances :
  forall data, ~ deflate two_zero_distances data.
Proof. not_an_rfc_stream. Qed.

(** Reading note R2: dynamic blocks that declare 31 and 32 distance
    codes.  Cases [dynamic_31_distance_codes] and
    [dynamic_32_distance_codes]. *)
Definition distance_codes_31 : list Z :=
  [13; 222; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 19; 11].

Definition distance_codes_32 : list Z :=
  [13; 223; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 147; 44].

Example rfc_takes_31_distance_codes :
  deflate distance_codes_31 [97; 97; 97; 97].
Proof. by_decoding. Qed.

Example rfc_takes_32_distance_codes :
  deflate distance_codes_32 [97; 97; 97; 97].
Proof. by_decoding. Qed.

Example zlib_decoder_rejects_31_distance_codes :
  zlib_inflate distance_codes_31 = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example zlib_decoder_rejects_32_distance_codes :
  zlib_inflate distance_codes_32 = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example zlib_has_no_31_distance_codes :
  forall data, ~ zlib_deflate distance_codes_31 data.
Proof. not_a_zlib_stream. Qed.

Example zlib_has_no_32_distance_codes :
  forall data, ~ zlib_deflate distance_codes_32 data.
Proof. not_a_zlib_stream. Qed.

(** ** Blocks that both readings take

    The dynamic blocks made by hand that are streams under both. *)

(** Two literal and length codes of one bit, and one distance code of
    zero bits.  Case [dynamic_literals]. *)
Definition dynamic_literals : list Z :=
  [5; 192; 129; 8; 0; 0; 0; 0; 32; 214; 253; 37; 14; 1].

Example both_take_dynamic_literals :
  deflate dynamic_literals [97; 97; 97] /\
  zlib_deflate dynamic_literals [97; 97; 97].
Proof. split; [by_decoding | by_decoding_as_zlib]. Qed.

(** The case RFC 1951 names: one distance code, of one bit.  Case
    [dynamic_one_distance_code]. *)
Definition one_distance_code : list Z :=
  [13; 192; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 11].

Example both_take_one_distance_code :
  deflate one_distance_code [97; 97; 97; 97] /\
  zlib_deflate one_distance_code [97; 97; 97; 97].
Proof. split; [by_decoding | by_decoding_as_zlib]. Qed.

(** A repeat that runs from the literal and length code lengths into
    those of the distance codes.  Case [dynamic_repeat_into_distances]. *)
Definition repeat_into_distances : list Z :=
  [13; 195; 5; 1; 0; 0; 0; 128; 160; 173; 252; 63; 97; 105; 2].

Example both_take_repeat_into_distances :
  deflate repeat_into_distances [97; 97; 97; 97] /\
  zlib_deflate repeat_into_distances [97; 97; 97; 97].
Proof. split; [by_decoding | by_decoding_as_zlib]. Qed.

(** ** Where the readings agree, so do the decoders

    On these inputs that neither reading takes, both decoders answer
    [Invalid]. *)
Example both_decoders_reject :
  map inflate [[7]; [1; 0; 0; 0; 0]; [3; 2; 0]; [75; 28; 3; 0]]
  = map zlib_inflate [[7]; [1; 0; 0; 0; 0]; [3; 2; 0]; [75; 28; 3; 0]]
  /\ map inflate [[7]; [1; 0; 0; 0; 0]; [3; 2; 0]; [75; 28; 3; 0]]
     = [Invalid; Invalid; Invalid; Invalid].
Proof. vm_compute. split; reflexivity. Qed.
