(** * The zlib stream: examples (Layer 1)

    The decoder of [ZlibDecode.v] is run on inputs, and Rocq checks each
    answer when it compiles this file.

    The examples are of two kinds.

    - An example that ends in [zlib_stream stream data], or says that
      something is or is not a header, is about the definition of the
      format.  The decoder computes the answer, and a theorem of
      [ZlibDecodeFacts.v] turns the answer into the statement.
    - An example that ends in an answer of the decoder is about the
      decoder.

    None of the zlib streams here was made by zlib.  Each is a Deflate
    stream with a header put before it and a checksum after it, by hand
    or by [wrap] below.  The Deflate streams of [DeflateVectors.v] were
    made by zlib.  Whole zlib streams made by zlib are in the
    differential test of this decoder, [tools/zlib_differential.py],
    which has zlib make them in each full build.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts DeflateStreamFacts
  DeflateVectors ZlibStream ZlibDecode ZlibDecodeFacts ZlibStreamFacts.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Numbers of more than one byte

    RFC 1950, section 2.1: "the decimal number 520 is stored as" the
    bytes 00000010 and 00001000, "less significant byte = 8", "more
    significant byte = 2 x 256". *)
Example rfc_520 : msb_first [2; 8] = 520.
Proof. reflexivity. Qed.

(** ** The fields of the header

    120 is 01111000 in bits: CM is 8 and CINFO is 7.  156 is 10011100:
    FCHECK is 28, FDICT is clear and FLEVEL is 2.  187 is 10111011:
    FCHECK is 27, FDICT is set and FLEVEL is 2. *)
Example cmf_120 : is_cmf 120 8 7.
Proof. unfold is_cmf. repeat split; cbn; lia. Qed.

Example flg_156 : is_flg 156 28 false 2.
Proof. unfold is_flg. repeat split; cbn; lia. Qed.

Example flg_187 : is_flg 187 27 true 2.
Proof. unfold is_flg. repeat split; cbn; lia. Qed.

(** ** Headers *)

(** Prove [zlib_header cmf flg fdict] by running the decoder's tests. *)
Ltac a_header :=
  apply header_ok_iff; [unfold is_byte; lia | unfold is_byte; lia |];
  split; vm_compute; reflexivity.

(** Prove that two bytes are no header, whatever FDICT is. *)
Ltac not_a_header :=
  let fdict := fresh "fdict" in
  let H := fresh "H" in
  intros fdict H;
  apply header_ok_iff in H; [| unfold is_byte; lia | unfold is_byte; lia];
  destruct H as [H _]; vm_compute in H; discriminate.

(** The four headers that zlib writes for a window of 32K, one for each
    value of FLEVEL. *)
Example header_fastest : zlib_header 120 1 false.
Proof. a_header. Qed.

Example header_fast : zlib_header 120 94 false.
Proof. a_header. Qed.

Example header_default : zlib_header 120 156 false.
Proof. a_header. Qed.

Example header_best : zlib_header 120 218 false.
Proof. a_header. Qed.

(** CINFO 0: a window of 256 bytes. *)
Example header_smallest_window : zlib_header 8 29 false.
Proof. a_header. Qed.

(** FDICT set. *)
Example header_with_dictionary : zlib_header 120 187 true.
Proof. a_header. Qed.

(** FDICT is fixed by the bytes. *)
Example header_default_no_dictionary : ~ zlib_header 120 156 true.
Proof.
  intro H. apply header_ok_iff in H; [| unfold is_byte; lia..].
  destruct H as [_ H]. vm_compute in H. discriminate.
Qed.

(** The two bytes are not a multiple of 31. *)
Example no_header_check : forall fdict, ~ zlib_header 120 157 fdict.
Proof. not_a_header. Qed.

(** CM is 7.  The two bytes are a multiple of 31. *)
Example no_header_cm_7 : forall fdict, ~ zlib_header 119 9 fdict.
Proof. not_a_header. Qed.

(** CM is 15, which the RFC calls reserved. *)
Example no_header_cm_15 : forall fdict, ~ zlib_header 127 7 fdict.
Proof. not_a_header. Qed.

(** CINFO is 8.  The two bytes are a multiple of 31. *)
Example no_header_cinfo_8 : forall fdict, ~ zlib_header 136 28 fdict.
Proof. not_a_header. Qed.

(** ** Streams *)

(** Prove [zlib_stream stream data] by running the decoder. *)
Ltac by_decoding := apply decode_zlib_exactly_all; vm_compute; reflexivity.

(** No data.  The Adler-32 of no data is 1. *)
Example stream_of_nothing : zlib_stream [120; 156; 3; 0; 0; 0; 0; 1] [].
Proof. by_decoding. Qed.

(** One byte. *)
Example stream_of_one_byte :
  zlib_stream [120; 156; 75; 4; 0; 0; 98; 0; 98] [97].
Proof. by_decoding. Qed.

(** A short text with repeats. *)
Example stream_of_hello :
  zlib_stream
    [120; 156; 203; 72; 205; 201; 201; 215; 81; 200; 192; 164; 0;
     124; 22; 9; 53]
    hello_data.
Proof. by_decoding. Qed.

(** The four bytes of a number, most significant first. *)
Definition four_bytes (n : Z) : list Z :=
  [n / 16777216; (n / 65536) mod 256; (n / 256) mod 256; n mod 256].

(** A Deflate stream with the default header before it and the checksum
    of the data after it. *)
Definition wrap (stream data : list Z) : list Z :=
  [120; 156] ++ stream ++ four_bytes (adler32 data).

Example wrap_is_as_by_hand :
  wrap hello_stream hello_data
  = [120; 156; 203; 72; 205; 201; 201; 215; 81; 200; 192; 164; 0;
     124; 22; 9; 53].
Proof. vm_compute. reflexivity. Qed.

(** Streams of [DeflateVectors.v], wrapped: a stored block, three blocks,
    a dynamic block, and a stream of all 256 bytes. *)
Example stream_of_hello_stored :
  zlib_stream (wrap hello_stored_stream hello_stored_data) hello_stored_data.
Proof. by_decoding. Qed.

Example stream_of_hello_flushed :
  zlib_stream (wrap hello_flushed_stream hello_flushed_data)
    hello_flushed_data.
Proof. by_decoding. Qed.

Example stream_of_text : zlib_stream (wrap text_stream text_data) text_data.
Proof. by_decoding. Qed.

Example stream_of_all_bytes :
  zlib_stream (wrap all_bytes_stream all_bytes_data) all_bytes_data.
Proof. by_decoding. Qed.

(** "Any data which may appear after ADLER32 are not part of the zlib
    stream."  The decoder says how many bytes the stream took. *)
Example bytes_after_the_stream :
  decode_zlib [120; 156; 75; 4; 0; 0; 98; 0; 98; 1; 2; 3]
  = Zlib_decoded [97] 9.
Proof. vm_compute. reflexivity. Qed.

(** ** FLEVEL

    The stream of one byte with each of the other three headers.  The
    first is by the theorem, from [stream_of_one_byte].  The others are
    by running the decoder. *)
Example one_byte_fastest :
  zlib_stream [120; 1; 75; 4; 0; 0; 98; 0; 98] [97].
Proof.
  apply (flevel_not_needed rfc_1951 120 156 1 [75; 4; 0; 0; 98; 0; 98] [97]).
  - exact header_default.
  - exact header_fastest.
  - exact stream_of_one_byte.
Qed.

Example one_byte_fast : zlib_stream [120; 94; 75; 4; 0; 0; 98; 0; 98] [97].
Proof. by_decoding. Qed.

Example one_byte_best : zlib_stream [120; 218; 75; 4; 0; 0; 98; 0; 98] [97].
Proof. by_decoding. Qed.

(** ** The window size in the header (reading note Z1)

    The header below says CINFO 0, a window of 256 bytes.  The compressed
    data is a stored block of 300 bytes and then a fixed block that
    copies three bytes from a distance of 300.  The relation does not
    limit distances by the window of the header, so this is a zlib
    stream.

    The fixed block is the bytes 3, 134, 21, 0: the three header bits,
    the code for length 3, distance code 16 with its seven extra bits
    for 300, and the end of the block. *)
Definition far_back_data : list Z :=
  map (fun n => Z.of_nat (n mod 251)) (seq 0 300).

Definition far_back_stream : list Z :=
  [0; 44; 1; 211; 254] ++ far_back_data ++ [3; 134; 21; 0].

Example distance_beyond_the_header_window :
  zlib_stream
    ([8; 29] ++ far_back_stream
       ++ four_bytes (adler32 (far_back_data ++ [0; 1; 2])))
    (far_back_data ++ [0; 1; 2]).
Proof. by_decoding. Qed.

(** ** What the decoder rejects *)

(** The header check, CM and CINFO. *)
Example reject_header_check :
  decode_zlib [120; 157; 75; 4; 0; 0; 98; 0; 98] = Zlib_invalid.
Proof. vm_compute. reflexivity. Qed.

Example reject_cm_7 :
  decode_zlib [119; 9; 75; 4; 0; 0; 98; 0; 98] = Zlib_invalid.
Proof. vm_compute. reflexivity. Qed.

Example reject_cinfo_8 :
  decode_zlib [136; 28; 75; 4; 0; 0; 98; 0; 98] = Zlib_invalid.
Proof. vm_compute. reflexivity. Qed.

(** The checksum.  Its last byte is 99 and should be 98. *)
Example reject_wrong_check :
  decode_zlib [120; 156; 75; 4; 0; 0; 98; 0; 99] = Zlib_invalid.
Proof. vm_compute. reflexivity. Qed.

(** The checksum with its bytes in the other order. *)
Example reject_check_least_significant_first :
  decode_zlib
    [120; 156; 203; 72; 205; 201; 201; 215; 81; 200; 192; 164; 0;
     53; 9; 22; 124]
  = Zlib_invalid.
Proof. vm_compute. reflexivity. Qed.

(** The compressed data: block type 3. *)
Example reject_bad_deflate : decode_zlib [120; 156; 7] = Zlib_invalid.
Proof. vm_compute. reflexivity. Qed.

(** An integer that is not a byte. *)
Example reject_not_a_byte : decode_zlib [120; 156; 256] = Zlib_invalid.
Proof. vm_compute. reflexivity. Qed.

(** ** Input that ends too soon *)

Example incomplete_nothing : decode_zlib [] = Zlib_incomplete.
Proof. vm_compute. reflexivity. Qed.

(** One byte, and it could not begin a header.  The decoder looks at the
    header when it has both bytes. *)
Example incomplete_one_byte : decode_zlib [119] = Zlib_incomplete.
Proof. vm_compute. reflexivity. Qed.

Example incomplete_header_only : decode_zlib [120; 156] = Zlib_incomplete.
Proof. vm_compute. reflexivity. Qed.

(** The compressed data is all there, and none of the checksum. *)
Example incomplete_no_check :
  decode_zlib [120; 156; 75; 4; 0] = Zlib_incomplete.
Proof. vm_compute. reflexivity. Qed.

(** Three bytes of the checksum. *)
Example incomplete_check_cut_short :
  decode_zlib [120; 156; 75; 4; 0; 0; 98; 0] = Zlib_incomplete.
Proof. vm_compute. reflexivity. Qed.

(** ** A header that names a preset dictionary *)

(** The identifier is the four bytes after the header, most significant
    first.  1, 2, 3, 4 is 16909060. *)
Example needs_dictionary :
  decode_zlib [120; 187; 1; 2; 3; 4] = Needs_dictionary 16909060.
Proof. vm_compute. reflexivity. Qed.

(** What comes after the identifier is not read. *)
Example needs_dictionary_whatever_follows :
  decode_zlib [120; 187; 1; 2; 3; 4; 7; 7; 7] = Needs_dictionary 16909060.
Proof. vm_compute. reflexivity. Qed.

(** By the theorem, the same as a statement of the relation. *)
Example names_dictionary_16909060 :
  names_dictionary [120; 187; 1; 2; 3; 4] 16909060.
Proof.
  apply decode_zlib_dictionary; [|vm_compute; reflexivity].
  apply checked_bytes. reflexivity.
Qed.

(** Three bytes of the identifier. *)
Example incomplete_dictionary_id :
  decode_zlib [120; 187; 1; 2; 3] = Zlib_incomplete.
Proof. vm_compute. reflexivity. Qed.

(** ** What the answers say about the format *)

(** If the decoder answers [Zlib_invalid], no zlib stream begins with the
    bytes.  Here: a wrong checksum, and a wrong header. *)
Example nothing_begins_with_wrong_check :
  forall more data,
    ~ zlib_stream ([120; 156; 75; 4; 0; 0; 98; 0; 99] ++ more) data.
Proof. apply invalid_begins_no_zlib_stream. vm_compute. reflexivity. Qed.

Example nothing_begins_with_cm_7 :
  forall more data, ~ zlib_stream ([119; 9] ++ more) data.
Proof. apply invalid_begins_no_zlib_stream. vm_compute. reflexivity. Qed.

(** Every beginning of a zlib stream is answered [Zlib_incomplete].  The
    decoder is run once, on the whole stream. *)
Example text_cut_anywhere (count : nat) :
  (count < length (wrap text_stream text_data))%nat ->
  decode_zlib (firstn count (wrap text_stream text_data)) = Zlib_incomplete.
Proof.
  apply zlib_stream_beginning_incomplete with (data := text_data).
  by_decoding.
Qed.

(** ** What zlib 1.4 takes

    The two kinds of zlib stream differ where the two readings of Deflate
    do.  One example each way, with the Deflate streams of
    [DeflateStreamFacts.v]. *)

(** Length code 284 with all five extra bits set, for 259 bytes.  zlib
    takes it.  It is not a zlib stream as the RFCs have it. *)
Example zlib_1_4_takes_284_for_258 :
  zlib_1_4_stream [120; 156; 75; 28; 249; 0; 0; 217; 168; 98; 36]
    (repeat 97 259).
Proof. apply decode_zlib_1_4_exactly_all. vm_compute. reflexivity. Qed.

Example rfc_has_no_284_for_258 :
  forall data,
    ~ zlib_stream [120; 156; 75; 28; 249; 0; 0; 217; 168; 98; 36] data.
Proof.
  intros data H. apply decode_zlib_exactly_all in H.
  vm_compute in H. discriminate.
Qed.

(** A dynamic block that declares 31 distance codes.  It is a zlib stream
    as the RFCs have it.  zlib does not take it. *)
Example rfc_takes_31_distance_codes :
  zlib_stream
    [120; 156; 13; 222; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 19; 11;
     3; 206; 1; 133]
    [97; 97; 97; 97].
Proof. by_decoding. Qed.

Example zlib_1_4_has_no_31_distance_codes :
  forall data,
    ~ zlib_1_4_stream
        [120; 156; 13; 222; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 19; 11;
         3; 206; 1; 133]
        data.
Proof.
  intros data H. apply decode_zlib_1_4_exactly_all in H.
  vm_compute in H. discriminate.
Qed.

(** ** Streams that both readings take

    [zlib_stream_common_exactly_both]: a zlib stream under the reading
    [common] is exactly a zlib stream under both readings.  There is no
    decoder for [common] here.  With the theorem none is needed: bytes
    that the two decoders both decode are a stream under [common]. *)
Example common_takes_hello :
  zlib_stream_as common
    [120; 156; 203; 72; 205; 201; 201; 215; 81; 200; 192; 164; 0;
     124; 22; 9; 53]
    hello_data.
Proof.
  apply zlib_stream_common_exactly_both.
  split; [apply decode_zlib_exactly_all | apply decode_zlib_1_4_exactly_all];
    vm_compute; reflexivity.
Qed.

(** The same for a Deflate stream, by [common_exactly_both].  This is
    the case RFC 1951 names: one distance code, of one bit. *)
Example common_takes_one_distance_code :
  deflate_as common
    [13; 192; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 11]
    [97; 97; 97; 97].
Proof.
  apply common_exactly_both.
  split; [apply inflate_decoded_all | apply zlib_inflate_decoded_all];
    vm_compute; reflexivity.
Qed.

(** And bytes that one reading does not take are no stream under
    [common].  The block that declares 31 distance codes, again. *)
Example common_has_no_31_distance_codes :
  forall data,
    ~ zlib_stream_as common
        [120; 156; 13; 222; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 19; 11;
         3; 206; 1; 133]
        data.
Proof.
  intros data H. apply zlib_stream_common_exactly_both in H.
  destruct H as [_ H]. now apply zlib_1_4_has_no_31_distance_codes in H.
Qed.
