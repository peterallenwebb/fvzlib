(** * uncompress and uncompress2: examples (Layer 2)

    The reference function of [UncompressFacts.v] is run on calls, and
    Rocq checks each answer when it compiles this file.  So is the
    function that checks what a call gave back.

    The examples are of three kinds.

    - What the reference function gives back for a call.  It meets the
      specification, so each is something the specification allows.
    - What [uncompress2_check] says of something a call might give back.
      By [uncompress2_check_iff] that is whether the specification allows
      it.
    - What the specification requires of every call on some source.

    No example here is a call of zlib.  [tools/zlib_differential.py] makes
    those, and gives what zlib gives back to [uncompress2_check].

    This file may depend on the Rocq standard library and Layers 1 and 2
    only. *)

From Stdlib Require Import ZArith List PeanoNat Lia.
From fvzlib.format Require Import Bytes ZlibStream ZlibDecode
  ZlibDecodeFacts.
From fvzlib.api Require Import Uncompress UncompressFacts.
Import ListNotations.
Local Open Scope Z_scope.

Ltac are_bytes := apply checked_bytes; vm_compute; reflexivity.

(** ** The sources *)

(** A stream that stands for the one byte 97. *)
Definition one_byte : list Z := [120; 156; 75; 4; 0; 0; 98; 0; 98].

(** A stream that stands for "hello, hello, hello, hello", 26 bytes. *)
Definition hello : list Z :=
  [120; 156; 203; 72; 205; 201; 201; 215; 81; 200; 192; 164; 0;
   124; 22; 9; 53].

Definition hello_data : list Z :=
  [104; 101; 108; 108; 111; 44; 32; 104; 101; 108; 108; 111; 44; 32;
   104; 101; 108; 108; 111; 44; 32; 104; 101; 108; 108; 111].

(** A stream that stands for no data. *)
Definition of_nothing : list Z := [120; 156; 3; 0; 0; 0; 0; 1].

(** ** A source that begins with a stream *)

Example hello_begins_with_a_stream : begins_with hello 17 hello_data.
Proof. apply begins_with_decoded; [are_bytes | vm_compute; reflexivity]. Qed.

Example room_for_the_data :
  uncompress2_reference hello 26
  = {| code := Z_OK; buffer := hello_data; buffer_len := 26;
       consumed := 17 |}.
Proof. vm_compute. reflexivity. Qed.

Example more_room_than_the_data :
  uncompress2_reference hello 1000
  = {| code := Z_OK; buffer := hello_data; buffer_len := 26;
       consumed := 17 |}.
Proof. vm_compute. reflexivity. Qed.

(** "In the case where there is not enough room, uncompress() will fill
    the output buffer with the uncompressed data up to that point." *)
Example one_byte_too_little_room :
  uncompress2_reference hello 25
  = {| code := Z_BUF_ERROR; buffer := firstn 25 hello_data;
       buffer_len := 25; consumed := 0 |}.
Proof. vm_compute. reflexivity. Qed.

Example no_room :
  code (uncompress2_reference hello 0) = Z_BUF_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** A stream for no data needs no room. *)
Example nothing_needs_no_room :
  uncompress2_reference of_nothing 0
  = {| code := Z_OK; buffer := []; buffer_len := 0; consumed := 8 |}.
Proof. vm_compute. reflexivity. Qed.

(** Reading note Z4: bytes after the stream.  The call succeeds, and
    [uncompress2] says how many bytes the stream took. *)
Example bytes_after_the_stream :
  uncompress2_reference (one_byte ++ [7; 7; 7]) 1
  = {| code := Z_OK; buffer := [97]; buffer_len := 1; consumed := 9 |}.
Proof. vm_compute. reflexivity. Qed.

(** ** A source that begins with no stream *)

(** "Z_DATA_ERROR if the input data was corrupted or incomplete". *)
Example incomplete :
  code (uncompress2_reference (firstn 16 hello) 26) = Z_DATA_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example no_source :
  code (uncompress2_reference [] 26) = Z_DATA_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example wrong_checksum :
  code (uncompress2_reference [120; 156; 75; 4; 0; 0; 98; 0; 99] 1)
  = Z_DATA_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example wrong_header :
  code (uncompress2_reference [120; 157; 75; 4; 0; 0; 98; 0; 98] 1)
  = Z_DATA_ERROR.
Proof. vm_compute. reflexivity. Qed.

(** A header that names a preset dictionary.  [uncompress] has no way to
    be given one. *)
Example needs_a_dictionary :
  code (uncompress2_reference [120; 187; 1; 2; 3; 4; 75; 4; 0] 1)
  = Z_DATA_ERROR.
Proof. vm_compute. reflexivity. Qed.

Example cut_stream_begins_no_stream : begins_no_stream (firstn 16 hello).
Proof.
  apply not_decoded_no_stream; [are_bytes|].
  intros data used H. vm_compute in H. discriminate H.
Qed.

(** ** What the specification allows *)

(** The destination may be longer than the data.  What is after the data
    is not looked at. *)
Example data_and_more_in_the_buffer :
  uncompress2_check one_byte 3
    {| code := Z_OK; buffer := [97; 0; 0]; buffer_len := 1;
       consumed := 9 |} = true.
Proof. vm_compute. reflexivity. Qed.

Example other_data_is_not_allowed :
  uncompress2_check one_byte 3
    {| code := Z_OK; buffer := [98; 0; 0]; buffer_len := 1;
       consumed := 9 |} = false.
Proof. vm_compute. reflexivity. Qed.

Example another_length_is_not_allowed :
  uncompress2_check one_byte 3
    {| code := Z_OK; buffer := [97; 0; 0]; buffer_len := 2;
       consumed := 9 |} = false.
Proof. vm_compute. reflexivity. Qed.

Example another_count_consumed_is_not_allowed :
  uncompress2_check one_byte 3
    {| code := Z_OK; buffer := [97; 0; 0]; buffer_len := 1;
       consumed := 8 |} = false.
Proof. vm_compute. reflexivity. Qed.

(** With room, a buffer error is not allowed for a stream, and neither is
    a data error. *)
Example errors_are_not_allowed_for_a_stream :
  uncompress2_check one_byte 3
    {| code := Z_BUF_ERROR; buffer := [97; 0; 0]; buffer_len := 1;
       consumed := 9 |} = false /\
  uncompress2_check one_byte 3
    {| code := Z_DATA_ERROR; buffer := [0; 0; 0]; buffer_len := 0;
       consumed := 0 |} = false.
Proof. vm_compute. split; reflexivity. Qed.

(** Without room, the buffer must hold the data as far as there is room.
    Reading note Z2: the two lengths may be anything. *)
Example buffer_filled :
  uncompress2_check hello 3
    {| code := Z_BUF_ERROR; buffer := [104; 101; 108]; buffer_len := 3;
       consumed := 5 |} = true /\
  uncompress2_check hello 3
    {| code := Z_BUF_ERROR; buffer := [104; 101; 108]; buffer_len := 0;
       consumed := 99 |} = true /\
  uncompress2_check hello 3
    {| code := Z_BUF_ERROR; buffer := [104; 101; 0]; buffer_len := 3;
       consumed := 5 |} = false.
Proof. vm_compute. repeat split. Qed.

Example ok_is_not_allowed_without_room :
  uncompress2_check hello 3
    {| code := Z_OK; buffer := [104; 101; 108]; buffer_len := 3;
       consumed := 17 |} = false.
Proof. vm_compute. reflexivity. Qed.

(** Reading note Z3: for a source that begins with no stream, a data
    error and a buffer error are both allowed, whatever the room.
    [Z_OK] is not. *)
Example no_stream_either_error :
  uncompress2_check (firstn 16 hello) 26
    {| code := Z_DATA_ERROR; buffer := []; buffer_len := 0;
       consumed := 0 |} = true /\
  uncompress2_check (firstn 16 hello) 26
    {| code := Z_BUF_ERROR; buffer := []; buffer_len := 0;
       consumed := 0 |} = true /\
  uncompress2_check (firstn 16 hello) 26
    {| code := Z_OK; buffer := hello_data; buffer_len := 26;
       consumed := 16 |} = false.
Proof. vm_compute. repeat split. Qed.

(** [Z_MEM_ERROR] is allowed for any call. *)
Example mem_error_anywhere :
  uncompress2_check hello 26
    {| code := Z_MEM_ERROR; buffer := []; buffer_len := 0;
       consumed := 0 |} = true /\
  uncompress2_check [] 0
    {| code := Z_MEM_ERROR; buffer := []; buffer_len := 0;
       consumed := 0 |} = true.
Proof. vm_compute. split; reflexivity. Qed.

(** A code that the manual does not name is not allowed. *)
Example other_codes_are_not_allowed :
  uncompress2_check hello 26
    {| code := -2; buffer := []; buffer_len := 0; consumed := 0 |} = false /\
  uncompress2_check [] 0
    {| code := 1; buffer := []; buffer_len := 0; consumed := 0 |} = false.
Proof. vm_compute. split; reflexivity. Qed.

(** ** What the specification requires of every call *)

(** Any call on [hello] with room for 26 bytes that does not run out of
    memory returns [Z_OK] and gives back the data. *)
Example every_call_decodes_hello (a : returned) :
  meets2 hello 26 a -> code a <> Z_MEM_ERROR ->
  code a = Z_OK /\ buffer_len a = 26%nat /\
  firstn 26 (buffer a) = hello_data /\ consumed a = 17%nat.
Proof.
  intros H Hnot.
  destruct (uncompress2_stream_fits hello 26 a 17 hello_data)
    as [Hok [Hlen [Hdata Hused]]]; try assumption.
  - are_bytes.
  - exact hello_begins_with_a_stream.
  - vm_compute. lia.
  - rewrite Hlen in Hdata. now repeat split.
Qed.

(** No call on the cut stream returns [Z_OK], whatever the room. *)
Example no_call_decodes_a_cut_stream (room : nat) (a : returned) :
  meets (firstn 16 hello) room a -> code a <> Z_OK.
Proof.
  intros H Hok.
  assert (Hall : all_bytes (firstn 16 hello)) by are_bytes.
  destruct (uncompress_ok _ _ _ Hall H Hok) as [used [data [Hbegins _]]].
  exact (cut_stream_begins_no_stream used data Hbegins).
Qed.

(** ** The two readings of Deflate

    The specification follows zlib's reading. *)

(** Length code 284 with all its extra bits set.  This is not a zlib
    stream as the RFCs have it, and zlib takes it: [rfc_has_no_284_for_258]
    of [ZlibTests.v].  The specification has [uncompress] decode it. *)
Example zlib_only_stream_is_decoded :
  uncompress2_reference
    [120; 156; 75; 28; 249; 0; 0; 217; 168; 98; 36] 259
  = {| code := Z_OK; buffer := repeat 97 259; buffer_len := 259;
       consumed := 11 |}.
Proof. vm_compute. reflexivity. Qed.

(** A dynamic block that declares 31 distance codes.  This is a zlib
    stream as the RFCs have it, for the data 97, 97, 97, 97:
    [rfc_takes_31_distance_codes] of [ZlibTests.v].  zlib does not take
    it, and under the specification no call returns [Z_OK] for it. *)
Definition distance_codes_31 : list Z :=
  [120; 156; 13; 222; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 19; 11;
   3; 206; 1; 133].

Example rfc_only_stream_is_an_rfc_stream :
  zlib_stream distance_codes_31 [97; 97; 97; 97].
Proof. apply decode_zlib_exactly_all. vm_compute. reflexivity. Qed.

Example rfc_only_stream_is_not_decoded (room : nat) (a : returned) :
  meets distance_codes_31 room a -> code a <> Z_OK.
Proof.
  intros H Hok.
  assert (Hall : all_bytes distance_codes_31) by are_bytes.
  destruct (uncompress_ok _ _ _ Hall H Hok) as [used [data [Hbegins _]]].
  apply begins_with_decoded in Hbegins; [|exact Hall].
  vm_compute in Hbegins. discriminate Hbegins.
Qed.
