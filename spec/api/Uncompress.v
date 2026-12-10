(** * uncompress and uncompress2: API behavior (Layer 2)

    Source: the zlib manual, [zlib.h], release 1.4, the entries for
    [uncompress], [uncompress_z], [uncompress2] and [uncompress2_z], and
    its list of return codes.

    This file is trusted reading.  It contains definitions only.  It says
    what a call may return and leave in the destination buffer, in terms of
    the format specification of Layer 1.  It says nothing about C, memory,
    or cost.  Those belong to Layer 3.

    Each specification is a relation between the arguments of a call and
    what the call gives back.  Where the manual makes no promise it is
    meant to allow anything.  What follows says where it does otherwise.

    The stream is the zlib stream as zlib 1.4 reads it, [zlib_1_4_stream]
    of [ZlibStream.v].  It is not the stream of the RFCs, [zlib_stream].
    This file is to say what the function of the library does, and the two
    readings differ: [docs/design/deflate-differences.md] has the table.

    Three things here are readings of the manual, which
    [docs/design/deflate-reading-notes.md] records.

    - Z2.  The manual does not say whether what it says of [*destLen] and
      [*sourceLen] holds when the function does not return [Z_OK].
      Nothing is promised of them then.
    - Z3.  A source that is not a stream, with little room: the manual
      has [Z_DATA_ERROR] for "corrupted or incomplete" input and
      [Z_BUF_ERROR] for "not enough room", and does not say which comes
      first.  Either is allowed, whatever the room.
    - Z4.  Bytes after the stream.  The source may be longer than the
      stream at its beginning, and the call succeeds.  For [uncompress]
      that is more than the manual clearly says.

    Not covered: the arguments as C values.  A null pointer, a length that
    does not fit its type, and buffers that overlap are Layer 3 matters.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List.
From fvzlib.format Require Import Bytes ZlibStream.
Import ListNotations.

(** ** Return codes

<<
    #define Z_OK            0
    #define Z_DATA_ERROR   (-3)
    #define Z_MEM_ERROR    (-4)
    #define Z_BUF_ERROR    (-5)
>>

    "Return codes for the compression/decompression functions. Negative
    values are errors, positive values are used for special but normal
    events."  These four are the ones the entry for [uncompress] names. *)
Definition Z_OK : Z := 0%Z.
Definition Z_DATA_ERROR : Z := (-3)%Z.
Definition Z_MEM_ERROR : Z := (-4)%Z.
Definition Z_BUF_ERROR : Z := (-5)%Z.

(** ** The stream at the beginning of the source

    [begins_with source used data]: the first [used] bytes of [source] are
    a zlib stream, as zlib 1.4 reads one, and it stands for [data]. *)
Definition begins_with (source : list Z) (used : nat) (data : list Z)
  : Prop :=
  used <= length source /\ zlib_1_4_stream (firstn used source) data.

(** No stream is at the beginning of [source].  The source may be
    invalid, or end too soon, or have a header that names a preset
    dictionary.  Of that last case the manual's entry says nothing. *)
Definition begins_no_stream (source : list Z) : Prop :=
  forall used data, ~ begins_with source used data.

(** ** uncompress and uncompress_z

    "Decompresses the source buffer into the destination buffer.
    sourceLen is the byte length of the source buffer.  On entry, *destLen
    is the total size of the destination buffer, which must be large
    enough to hold the entire uncompressed data.  (The size of the
    uncompressed data must have been saved previously by the compressor
    and transmitted to the decompressor by some mechanism outside the
    scope of this compression library.)  On exit, *destLen is the actual
    size of the uncompressed data.

    uncompress returns Z_OK if success, Z_MEM_ERROR if there was not
    enough memory, Z_BUF_ERROR if there was not enough room in the output
    buffer, or Z_DATA_ERROR if the input data was corrupted or incomplete.
    In the case where there is not enough room, uncompress() will fill the
    output buffer with the uncompressed data up to that point."

    The arguments of a call:

    - [source], the bytes source[0..sourceLen-1];
    - [room], the value of [*destLen] on entry.

    What the call gives back:

    - [result], the value returned;
    - [dest], the bytes of the destination buffer on exit;
    - [dest_len], the value of [*destLen] on exit.

    What is promised:

    - [Z_MEM_ERROR] may be returned for any call.  Whether there is enough
      memory is not something this layer knows.  Nothing else is promised
      of such a call.
    - If the source begins with a stream and there is room for its data,
      the result is [Z_OK], [dest_len] is the length of the data, and the
      destination begins with the data.
    - If the source begins with a stream and there is not room for its
      data, the result is [Z_BUF_ERROR], and the destination is filled
      with the data as far as there is room.
    - If the source begins with no stream, the result is [Z_DATA_ERROR] or
      [Z_BUF_ERROR].

    "Must be large enough" is read as a condition for success, not as a
    condition on the call: the manual goes on to say what is returned when
    there is not enough room.

    [uncompress_z] is declared beside [uncompress], and the manual has
    this one description for the two.  They differ in the C types of the
    lengths, so this relation is for both. *)
Definition uncompress_spec (source : list Z) (room : nat)
    (result : Z) (dest : list Z) (dest_len : nat) : Prop :=
  all_bytes source ->
  result = Z_MEM_ERROR \/
  ((forall used data,
      begins_with source used data ->
      (length data <= room ->
       result = Z_OK /\ dest_len = length data /\
       firstn dest_len dest = data) /\
      (room < length data ->
       result = Z_BUF_ERROR /\ firstn room dest = firstn room data)) /\
   (begins_no_stream source ->
    result = Z_DATA_ERROR \/ result = Z_BUF_ERROR)).

(** ** uncompress2 and uncompress2_z

    "Same as uncompress, except that sourceLen is a pointer, where the
    length of the source is *sourceLen.  On return, *sourceLen is the
    number of source bytes consumed."

    One more thing is given back: [source_len], the value of [*sourceLen]
    on return.  When the result is [Z_OK] it is the length of the stream
    at the beginning of the source.  Reading note Z2: when the result is
    not [Z_OK], nothing is promised of it. *)
Definition uncompress2_spec (source : list Z) (room : nat)
    (result : Z) (dest : list Z) (dest_len source_len : nat) : Prop :=
  uncompress_spec source room result dest dest_len /\
  (all_bytes source -> result = Z_OK ->
   forall used data, begins_with source used data -> source_len = used).
