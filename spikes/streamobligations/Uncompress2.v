(** * uncompress and uncompress2: a second, stronger relation (Layer 2)

    A DRAFT.  Not read by the owner, and not accepted.  Step 2 of the
    design of Milestone 4, [docs/design/milestone-4.md].  Revised on
    2026-12-25 on the collaborator's review of the first text.  It is to
    be reviewed again before it goes to [spec/api].

    Source: the owner's decision of 2026-12-25 on the review of the
    Milestone 2 specification, finding F3 and F4.  The relation of
    [Uncompress.v] is a least contract: it promises nothing of a call that
    fails, and lets [Z_MEM_ERROR] be answered for any call.  This relation
    stands beside it and not in its place.  It is for the claim about the
    C.  It asks:

    - both lengths bounded, and equal to what was used and written, once
      the stream is set up;
    - [Z_BUF_ERROR] only with a full destination and input left;
    - a header that names a dictionary, a header that is no header, and
      a source too short to hold a header and more, each with its own
      result;
    - [Z_MEM_ERROR] only where an allocation was refused;
    - and, of a stream whose check is wrong or missing, that what is
      written is still its data.

    This relation speaks of the two lengths as given back.  It cannot
    say that they are what was used and written, because it does not
    speak of the calls of [inflate].  [Uncompress2Calls.v] does, and is
    to be read with this.

    What zlib does was seen in the reviewer's calls and in the assistant's
    trials.  The manual's entry says less than this.

    This file is to be trusted reading.  It contains definitions only.
    It may depend on the Rocq standard library, Layer 1 and
    [Uncompress.v]. *)

From Stdlib Require Import ZArith List.
From fvzlib.format Require Import Bytes Adler32 DeflateZlib ZlibStream.
From fvzlib.api Require Import Uncompress.
Import ListNotations.

(** ** What the allocator did

    The call asks for memory once to set the stream up, and it may ask
    once more, for the window.

    - [Granted]: every request the call made was granted.
    - [No_state]: the first request was refused.
    - [No_window]: the first was granted and the second refused. *)
Inductive memory : Type := Granted | No_state | No_window.

(** ** The call

    The arguments and what is given back are those of [uncompress2_spec]:
    [source], [room], and [result], [dest], [dest_len], [source_len]. *)

(** What holds whenever the stream was set up. *)
Definition set_up (source : list Z) (room : nat) (dest : list Z)
    (dest_len source_len : nat) : Prop :=
  (** The lengths are bounded. *)
  source_len <= length source /\ dest_len <= room /\
  dest_len <= length dest /\
  (** Nothing wrong is written, and nothing after the stream is used.  If
      the source begins with a stream, no more than the stream was used,
      and what was written begins its data. *)
  (forall used data, begins_with source used data ->
     source_len <= used /\ exists rest, data = firstn dest_len dest ++ rest) /\
  (** The same of a stream whose check is wrong or missing.  If the
      source begins with a header that names no dictionary and a whole
      Deflate stream, then, whatever follows: what was written begins the
      data; if any byte after the Deflate stream was used, it is all the
      data; and no more than four bytes after it were used. *)
  (forall cmf flg compressed after data,
     source = [cmf; flg] ++ compressed ++ after ->
     zlib_header cmf flg false -> zlib_deflate compressed data ->
     (exists rest, data = firstn dest_len dest ++ rest) /\
     (2 + length compressed < source_len -> firstn dest_len dest = data) /\
     source_len <= 2 + length compressed + 4).

(** What holds when every request for memory was granted. *)
Definition with_memory (source : list Z) (room : nat)
    (result : Z) (dest : list Z) (dest_len source_len : nat) : Prop :=
  (result = Z_OK \/ result = Z_DATA_ERROR \/ result = Z_BUF_ERROR) /\
  (** Success: the bytes used are a stream, and the bytes written are its
      data. *)
  (result = Z_OK ->
     begins_with source source_len (firstn dest_len dest)) /\
  (** Not enough room: the destination is full and input is left. *)
  (result = Z_BUF_ERROR -> dest_len = room /\ source_len < length source) /\
  (** Bad data: no stream is at the beginning of the source. *)
  (result = Z_DATA_ERROR -> begins_no_stream source) /\
  (** A stream at the beginning is decoded if there is room, and reported
      as too large if there is not. *)
  (forall used data, begins_with source used data ->
     (length data <= room -> result = Z_OK) /\
     (room < length data -> result = Z_BUF_ERROR)) /\
  (** A whole wrong check, with room for the data, is bad data.  If the
      source begins with a header that names no dictionary, a whole
      Deflate stream, and four bytes that are not the check of its data,
      and there is room for the data: the result is [Z_DATA_ERROR], all
      the data was written, and the source was used to the end of those
      four bytes and no further.  A check that is cut short is the
      next. *)
  (forall cmf flg compressed after rest data,
     source = [cmf; flg] ++ compressed ++ after ++ rest ->
     zlib_header cmf flg false -> zlib_deflate compressed data ->
     length after = 4 -> msb_first after <> adler32 data ->
     length data <= room ->
     result = Z_DATA_ERROR /\ firstn dest_len dest = data /\
     source_len = 2 + length compressed + 4) /\
  (** A check that is cut short, with room for the data, is bad data.
      If the source is a header that names no dictionary, a whole
      Deflate stream, and fewer than four bytes after it and no more,
      and there is room for the data: the result is [Z_DATA_ERROR], all
      the data was written and no more, and all the source was used.
      It is so whatever the bytes of the check that are there.  The
      owner decided this on 2026-12-26, on the collaborator's review. *)
  (forall cmf flg compressed after data,
     source = [cmf; flg] ++ compressed ++ after ->
     zlib_header cmf flg false -> zlib_deflate compressed data ->
     length after < 4 -> length data <= room ->
     result = Z_DATA_ERROR /\ source_len = length source /\
     dest_len = length data /\ firstn dest_len dest = data) /\
  (** "Buffer error" is said only where more room is needed.  If the
      result is [Z_BUF_ERROR], then every zlib stream that begins with
      the bytes used, whatever comes after them, has more data than
      there was room for.  So it is never said of bytes that could yet
      be a stream that fits.  The owner decided this on 2026-12-27, on
      the collaborator's review. *)
  (result = Z_BUF_ERROR ->
   forall more data,
     zlib_1_4_stream (firstn source_len source ++ more) data ->
     room < length data).

(** The sources with a result of their own, whatever the room. *)
Definition own_results (source : list Z) (result : Z)
    (dest_len source_len : nat) : Prop :=
  (** A header that names a dictionary: bad data, six bytes used. *)
  (forall id, names_dictionary (firstn 6 source) id ->
     result = Z_DATA_ERROR /\ source_len = 6 /\ dest_len = 0) /\
  (** Two bytes that are no header: bad data, two bytes used. *)
  (forall cmf flg rest, source = cmf :: flg :: rest ->
     (forall fdict, ~ zlib_header cmf flg fdict) ->
     result = Z_DATA_ERROR /\ source_len = 2 /\ dest_len = 0) /\
  (** A source that is short: no more than two bytes; or fewer than six
      that begin with a header that names a dictionary.  Bad data, all
      the source used, nothing written.  A header that names no
      dictionary, with nothing after it, is among these.  The owner
      decided this on 2026-12-26, on the collaborator's review. *)
  (length source <= 2 \/
   (length source < 6 /\
    exists cmf flg rest, source = cmf :: flg :: rest /\
      zlib_header cmf flg true) ->
     result = Z_DATA_ERROR /\ source_len = length source /\ dest_len = 0).

Definition uncompress2_strong (source : list Z) (room : nat) (m : memory)
    (result : Z) (dest : list Z) (dest_len source_len : nat) : Prop :=
  all_bytes source ->
  match m with
  | No_state =>
      (** Nothing was done: both lengths are as they were. *)
      result = Z_MEM_ERROR /\ dest_len = room /\ source_len = length source
  | No_window =>
      (** A window is asked for only by a call that wrote something.  So
          something was written, and the source began with neither of
          the two headers that have a result of their own. *)
      result = Z_MEM_ERROR /\ 0 < dest_len /\
      set_up source room dest dest_len source_len /\
      own_results source result dest_len source_len
  | Granted =>
      set_up source room dest dest_len source_len /\
      with_memory source room result dest dest_len source_len /\
      own_results source result dest_len source_len
  end.
