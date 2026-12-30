(** * inflate, called piece by piece: what a caller may rely on (Layer 2)

    A DRAFT.  Not read by the owner, and not accepted.  Step 2 of the
    design of Milestone 4, [docs/design/milestone-4.md].  Revised on
    2026-12-25 on the collaborator's review of the first text, which
    proved that the first text let wrong decoders through.  Obligations
    20 to 23 were added on 2026-12-26, on two more reviews, and the
    owner took them as written that day.  Obligation 24 was added the
    same day, to be tried here: the owner's decision on a third review.
    Obligations 25 and 26 were added on 2026-12-28 as a draft apart,
    and joined to this text on 2026-12-29 by the owner's decision on a
    seventh review.  Obligation 27 was added that day, by the same
    decision.  The obligations are now [obliged]: [meets], [delivers]
    and [refuses_reserved].  All of it is to be reviewed again before
    it goes to [spec/api].

    Source: the zlib manual, [zlib.h], release 1.4, the entries for
    [inflateInit], [inflateInit2], [inflate] and [inflateEnd].  Where the
    manual does not say, the source is zlib's code as read, [inflate.c] of
    the pinned release, and each such place says so.

    This file is to be trusted reading.  It contains definitions only.  It
    says what each call of [inflate] may return, use and write, in terms
    of the format specification of Layer 1.  It says nothing about C or
    memory contents.  Those belong to Layer 3.

    It is not a description of what zlib does at each call.  That is the
    function of step 4, which is tested and not trusted.  This file says
    only what holds of every call, however the input and the room are cut.

    For: a zlib stream or a raw Deflate stream, with the window of 32K;
    the flush values [Z_NO_FLUSH], [Z_SYNC_FLUSH] and [Z_FINISH]; no
    dictionary set.  The stream is as zlib 1.4 reads it.

    Not covered: the arguments as C values.  A stream that is not set up,
    a null [next_out], and a null [next_in] with input said to be there,
    give [Z_STREAM_ERROR], and are Layer 3 matters.  Nothing is said of
    [msg] or [data_type].  The histories and the counters here are numbers
    without bound.  That zlib's [total_in] and [total_out] are of type
    [uLong] is a Layer 3 matter.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List Bool.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateZlib ZlibStream.
Import ListNotations.

(** ** Return codes and flush values

<<
    #define Z_OK            0
    #define Z_STREAM_END    1
    #define Z_NEED_DICT     2
    #define Z_DATA_ERROR   (-3)
    #define Z_MEM_ERROR    (-4)
    #define Z_BUF_ERROR    (-5)
>> *)
Definition Z_OK : Z := 0%Z.
Definition Z_STREAM_END : Z := 1%Z.
Definition Z_NEED_DICT : Z := 2%Z.
Definition Z_DATA_ERROR : Z := (-3)%Z.
Definition Z_MEM_ERROR : Z := (-4)%Z.
Definition Z_BUF_ERROR : Z := (-5)%Z.

Inductive flush : Type := No_flush | Sync_flush | Finish.

(** ** The kind of stream

    What [inflateInit2] was asked for: [windowBits] 15, a zlib stream, or
    -15, a raw Deflate stream.  [inflateInit] is the first. *)
Inductive kind : Type := Zlib_wrapped | Raw.

(** [whole k bytes data]: the bytes are one whole stream of the kind, as
    zlib 1.4 reads it, and it stands for [data]. *)
Definition whole (k : kind) (bytes data : list Z) : Prop :=
  match k with
  | Zlib_wrapped => zlib_1_4_stream bytes data
  | Raw => zlib_deflate bytes data
  end.

(** Some whole stream begins with [bytes]. *)
Definition begins (k : kind) (bytes : list Z) : Prop :=
  exists more data, whole k (bytes ++ more) data.

(** [data_in bytes data after]: all the Deflate data of a zlib stream is in
    the bytes.  They are a header that names no dictionary, a whole
    Deflate stream that stands for [data], and then [after], which is where
    the check goes.  Nothing is said of [after]: the check may be missing,
    cut short or wrong. *)
Definition data_in (bytes data after : list Z) : Prop :=
  exists (cmf flg : Z) (compressed : list Z),
    bytes = [cmf; flg] ++ compressed ++ after /\
    zlib_header cmf flg false /\
    zlib_deflate compressed data.

(** [all_data k bytes data]: all the data of a stream of the kind is in
    the bytes, and it is [data]. *)
Definition all_data (k : kind) (bytes data : list Z) : Prop :=
  match k with
  | Zlib_wrapped => exists after, data_in bytes data after
  | Raw => zlib_deflate bytes data
  end.

(** ** One call

    What the caller gives:

    - [given], the bytes next_in[0..avail_in-1];
    - [room], the value of [avail_out];
    - [how], the flush value;
    - [granted], what the allocator answers if this call asks it for
      memory.  If the call does not ask, it means nothing.

    What the call gives back:

    - [ret], the value returned;
    - [used], how far [next_in] has moved;
    - [written], the bytes written, from the old [next_out] to the new;
    - [asked], whether the call asked the allocator for memory.  A call
      asks at most once, and what it asks for is the window.  That a call
      of the C asks no more than once is for Layer 3 to show;
    - [total_in], [total_out] and [adler], the fields of those names on
      return, as numbers.  Their C types are a Layer 3 matter. *)
Record call : Type :=
  { given : list Z; room : nat; how : flush; granted : bool }.

Record answer : Type :=
  { ret : Z; used : nat; written : list Z; asked : bool;
    total_in : nat; total_out : nat; adler : Z }.

Definition event : Type := (call * answer)%type.

(** ** The two histories

    All the bytes used so far, in order, and all the bytes written so far.
    They are kept apart from [total_in], [total_out] and [adler], which
    are what zlib reports.  [counters] below says when the two agree. *)
Definition taken (e : event) : list Z := firstn (used (snd e)) (given (fst e)).

Definition all_used (h : list event) : list Z := flat_map taken h.

Definition all_written (h : list event) : list Z :=
  flat_map (fun e => written (snd e)) h.

(** A return value after which nothing more happens.  "Needs a dictionary"
    is among them here, because no dictionary can be set. *)
Definition final (z : Z) : Prop :=
  z = Z_STREAM_END \/ z = Z_DATA_ERROR \/ z = Z_MEM_ERROR \/ z = Z_NEED_DICT.

(** The events that zlib's counters count: all but a call that returned
    [Z_MEM_ERROR].  Source: zlib's code as read.  When the allocation of
    the window fails, [inflate] returns before it adds to [total_in] and
    [total_out] and before it brings [adler] up to date, though the
    pointers have moved. *)
Definition counted (h : list event) : list event :=
  filter (fun e => negb (ret (snd e) =? Z_MEM_ERROR)%Z) h.

(** ** The next byte of the data is settled

    [next_settled k I O]: with [I] used and [O] written, the next byte of
    the data is known, in one of two ways.  Each is said of every stream
    that begins with [I], and so of no stream if none does.

    - It is one byte, the same in every such stream.  So it is with a
      literal or a copy from earlier data that has been read and not yet
      written.
    - Or, in every such stream, there is a byte after [I], and that byte
      is the next byte of the data.  So it is in a stored block, whose
      bytes are the data.

    Which of the two holds is said once, and not stream by stream. *)
Definition next_settled (k : kind) (I O : list Z) : Prop :=
  (exists b, forall more data, whole k (I ++ more) data ->
     nth_error data (length O) = Some b) \/
  (forall more data, whole k (I ++ more) data ->
     exists b, hd_error more = Some b /\
               nth_error data (length O) = Some b).

(** ** What is never done

    [never_done k h e]: the call [e], made after the calls [h], does none
    of the things a caller must be safe from.  [I] and [O] are the two
    histories with this call in them. *)
Definition never_done (k : kind) (h : list event) (e : event) : Prop :=
  let c := fst e in
  let a := snd e in
  let I := all_used (h ++ [e]) in
  let O := all_written (h ++ [e]) in
  (** 0. The codes.  "inflate() returns Z_OK ..., Z_STREAM_END ...,
      Z_NEED_DICT ..., Z_DATA_ERROR ..., Z_MEM_ERROR ..., Z_BUF_ERROR". *)
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR \/ final (ret a)) /\
  (** 1. Bounds.  No more is used than was given, no more is written than
      there was room for, and what is written is bytes. *)
  used a <= length (given c) /\
  length (written a) <= room c /\
  all_bytes (written a) /\
  (** 2. Nothing wrong is written.  If a stream begins with what has been
      used, what has been written begins its data. *)
  (forall more data, whole k (I ++ more) data ->
     exists rest, data = O ++ rest) /\
  (** 3. The end.  "Z_STREAM_END if the end of the compressed data has
      been reached and all uncompressed output has been produced". *)
  (ret a = Z_STREAM_END -> whole k I O) /\
  (** 4. Never past the end.  If what has been used begins with a whole
      stream, it is that stream and no more.  Source: zlib's code as
      read. *)
  (forall n data, n <= length I -> whole k (firstn n I) data ->
     n = length I) /\
  (** 5. An error is an error.  "Z_DATA_ERROR if the input data was
      corrupted (input stream not conforming to the zlib format or
      incorrect check value". *)
  (ret a = Z_DATA_ERROR -> ~ begins k I) /\
  (** 6. A dictionary.  "Z_NEED_DICT if a preset dictionary is needed at
      this point".  "If a preset dictionary is needed after this call
      ..., inflate sets strm->adler to the Adler-32 checksum of the
      dictionary chosen by the compressor and returns Z_NEED_DICT". *)
  (ret a = Z_NEED_DICT ->
     k = Zlib_wrapped /\ length I = 6 /\ names_dictionary I (adler a)) /\
  (** 7. Memory.  "Z_MEM_ERROR if there was not enough memory".  Read as:
      at a call that asked for memory and was refused, and only there or
      after such a call.  And [inflate] asks at most once in the life of
      a stream.  Source of the last: zlib's code as read. *)
  (ret a = Z_MEM_ERROR ->
     (asked a = true /\ granted c = false) \/
     exists e', In e' h /\ ret (snd e') = Z_MEM_ERROR) /\
  (asked a = true -> granted c = false -> ret a = Z_MEM_ERROR) /\
  (asked a = true -> forall e', In e' h -> asked (snd e') = false) /\
  (** And memory is asked for only by a call that has written something.
      Source: zlib's code as read.  The window is made when there is
      output to keep in it. *)
  (asked a = true -> written a <> []) /\
  (** 8. What is final stays final.  Source: zlib's code as read. *)
  (forall e', In e' h -> final (ret (snd e')) ->
     ret a = ret (snd e') /\ used a = 0 /\ written a = [] /\
     asked a = false) /\
  (** 9. The return value, by flush value.  "Z_OK if some progress has
      been made (more input processed or more output produced)",
      "Z_BUF_ERROR if no progress was possible or if there was not enough
      room in the output buffer when Z_FINISH is used".  With [Z_FINISH],
      [Z_BUF_ERROR] says only that the end was not reached.  That [Z_OK]
      is never returned then is zlib's code as read. *)
  match how c with
  | Finish => ret a <> Z_OK
  | No_flush | Sync_flush =>
      (ret a = Z_OK -> 0 < used a \/ written a <> []) /\
      (ret a = Z_BUF_ERROR -> used a = 0 /\ written a = [])
  end /\
  (** 10. The counters.  They are the lengths of the two histories, over
      the calls that are counted.  For a zlib stream, "otherwise it sets
      strm->adler to the Adler-32 checksum of all output produced so far
      (that is, total_out bytes)": otherwise than at obligation 6.  Of a
      raw stream's [adler] nothing is said. *)
  total_in a = length (all_used (counted (h ++ [e]))) /\
  total_out a = length (all_written (counted (h ++ [e]))) /\
  (k = Zlib_wrapped -> ret a <> Z_NEED_DICT ->
     adler a = adler32 (all_written (counted (h ++ [e])))) /\
  (** 15. For a zlib stream, the data and the check.  If what has been
      used begins the header and the Deflate data of a zlib stream, what
      has been written begins that data, whatever comes where the check
      goes.  And if all the Deflate data is in what has been used:

      - no byte of the check is used before all the data is written;
      - and no more than the four bytes of the check are used.

      Source: zlib's code as read.  The loop of [uncompress] relies on
      this: it takes "no progress, and no input left" to mean that the
      stream is incomplete.  It is not so of a raw stream, whose last
      bytes may be used while output waits for room. *)
  (k = Zlib_wrapped ->
     (forall more data after, data_in (I ++ more) data after ->
        exists rest, data = O ++ rest) /\
     (forall data after, data_in I data after ->
        (after <> [] -> O = data) /\ length after <= 4)) /\
  (** 17. Where a call stops.  "inflate decompresses as much data as
      possible, and stops when the input buffer becomes empty or the
      output buffer becomes full".  A call that returns [Z_OK] or
      [Z_BUF_ERROR] has used all it was given or filled all the room. *)
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR ->
     used a = length (given c) \/ length (written a) = room c) /\
  (** 24. What a call leaves unread.  A call that returns [Z_OK] or
      [Z_BUF_ERROR] and has not used all it was given has read as far as
      a byte that it must write: the next byte of the data is settled by
      what has been used.  What it left unread plays no part: the caller
      may give other bytes next.  Source: zlib's code as read.  With no
      room, zlib reads on until it has a byte to write: a literal, a
      copy from earlier data, or a byte of a stored block.  The owner
      decided on 2026-12-26 that this is tried here, on the
      collaborator's review.  The collaborator worded it. *)
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR -> used a < length (given c) ->
     next_settled k I O).

(** ** Part of a header

    Bytes in hand that are part of the header of a zlib stream and not
    yet all of it: fewer than two bytes; or the two bytes of a header
    that names a dictionary, and fewer than six.  Until there are two
    bytes nothing can be said of them, and a header that names a
    dictionary is not whole before the four bytes of the identifier. *)
Definition part_of_header (bytes : list Z) : Prop :=
  length bytes < 2 \/
  (length bytes < 6 /\
   exists cmf flg rest, bytes = cmf :: flg :: rest /\
     zlib_header cmf flg true).

(** ** What is always done

    [always_done k h e]: the call [e], made after the calls [h], does not
    refuse work it could do.  It is asked only before the end or an
    error.

    Source: zlib's code as read, with "inflate decompresses as much data
    as possible, and stops when the input buffer becomes empty or the
    output buffer becomes full" and "Z_BUF_ERROR if no progress was
    possible". *)
Definition always_done (k : kind) (h : list event) (e : event) : Prop :=
  let c := fst e in
  let a := snd e in
  let I := all_used (h ++ [e]) in
  let O := all_written (h ++ [e]) in
  (forall e', In e' h -> ~ final (ret (snd e'))) ->
  (** 18. A header that names a dictionary.  When the six bytes of such a
      header are in hand, the call uses up to the sixth and no more,
      writes nothing, asks for no memory, and returns [Z_NEED_DICT] with
      the identifier in [adler].  For every flush value and any room. *)
  (k = Zlib_wrapped ->
   forall id, names_dictionary (firstn 6 (all_used h ++ given c)) id ->
     ret a = Z_NEED_DICT /\ length I = 6 /\ O = [] /\ asked a = false /\
     adler a = id) /\
  (** 19. Two bytes that are no header.  When they are in hand, the call
      uses up to the second and no more, writes nothing, asks for no
      memory, and returns [Z_DATA_ERROR].  For every flush value and any
      room. *)
  (k = Zlib_wrapped ->
   forall cmf flg rest, all_used h ++ given c = cmf :: flg :: rest ->
     (forall fdict, ~ zlib_header cmf flg fdict) ->
     ret a = Z_DATA_ERROR /\ length I = 2 /\ O = [] /\ asked a = false) /\
  (** 20. Part of a header.  While what has been used and what is given
      are only part of a header, the call uses all it is given, writes
      nothing, asks for no memory, and returns [Z_OK] or [Z_BUF_ERROR]:
      it does not refuse, and it does not end the stream.  Which of the
      two it returns is then settled by obligation 9: [Z_BUF_ERROR] with
      [Z_FINISH] or if it was given nothing, and [Z_OK] otherwise.  For
      every flush value and any room.  Source: zlib's code as read.

      Without this a decoder could refuse the first two bytes of a
      header that names a dictionary, since no stream that this text
      takes begins with them, and obligation 18 would never be reached.
      The collaborator's review of 2026-12-26 found that. *)
  (k = Zlib_wrapped ->
     (part_of_header (all_used h ++ given c) ->
        used a = length (given c) /\ O = [] /\ asked a = false /\
        (ret a = Z_OK \/ ret a = Z_BUF_ERROR)) /\
     (** 23. A header is taken when it is in hand.  When what has been
         used and what is given hold two bytes or more, the first two
         have been used when the call returns.  For every flush value,
         any room, and whether or not memory is granted.  Source: zlib's
         code as read.

         Without this a decoder given a whole header that names no
         dictionary, and no room, could use nothing and answer that it
         could do nothing; and the loop of [uncompress], with input
         left, would answer "buffer error" where zlib answers "bad
         data" with the two bytes used.  The collaborator's review of
         2026-12-26 found that.  Of the bytes after the header this
         says nothing. *)
     (2 <= length (all_used h ++ given c) -> 2 <= length I)) /\
  (** The rest is asked only of a call that was not refused memory. *)
  ((asked a = true -> granted c = true) ->
   (** 16. The end is reached when it can be.  A call that has the rest of
       a whole stream in hand, and room for the rest of its data, returns
       the end.  For every flush value.  With [Z_FINISH] and a first call
       it is the manual's "all pending input is processed and all pending
       output is flushed". *)
   (forall n data,
      whole k (all_used h ++ firstn n (given c)) data ->
      length data <= length (all_written h) + room c ->
      ret a = Z_STREAM_END) /\
   (** 21. A wrong check is refused when it can be.  A call that has in
       hand the rest of the Deflate data of a zlib stream, and of four
       bytes after it that are not the check of the data, and room for
       the rest of the data, returns [Z_DATA_ERROR].  By then all the
       data is written, and what has been used ends with the fourth of
       those bytes.  For every flush value.  Source: zlib's code as
       read.  The manual's words at obligation 5 say what the error
       means, and not that it is given when it can be.

       Without this a decoder could write all the data, stop before a
       wrong check, and answer that it could do nothing; and the loop of
       [uncompress] would answer "buffer error" where there was room for
       the data.  The collaborator's review of 2026-12-26 found that,
       and the owner decided the same day that the text requires what
       zlib does.  A check that is cut short is 22's. *)
   (k = Zlib_wrapped ->
    (forall n data after,
       data_in (all_used h ++ firstn n (given c)) data after ->
       length after = 4 -> msb_first after <> adler32 data ->
       length data <= length (all_written h) + room c ->
       ret a = Z_DATA_ERROR /\ O = data /\
       I = all_used h ++ firstn n (given c)) /\
    (** 22. A check that is cut short is waited for.  A call that has in
        hand the rest of the Deflate data of a zlib stream, with fewer
        than four bytes after it in all that it was given, and room for
        the rest of the data, uses all it was given and leaves all the
        data written, and returns [Z_OK] or [Z_BUF_ERROR]: it does not
        refuse, whatever the bytes of the check that are there, and it
        does not end the stream.  Which of the two it returns is
        settled by obligation 9.  For the three flush values of this
        text, and the window of 32K.  Source: zlib's code as read: it
        waits for all four bytes before it compares.

        "In hand" counts what the calls before used and all that this
        call is given.  It does not count bytes that were given before
        and not used, since the caller gives those again.

        Without this a decoder could write all the data, stop before a
        check that is cut short, and answer that it could do nothing;
        and the loop of [uncompress] would answer "buffer error" where
        zlib answers "bad data" with all the source used.  The
        assistant kept that run after the review of 2026-12-26, and the
        owner decided on the collaborator's second review the same day
        that the text requires what zlib does. *)
    (forall data after,
       data_in (all_used h ++ given c) data after -> length after < 4 ->
       length data <= length (all_written h) + room c ->
       I = all_used h ++ given c /\ O = data /\
       (ret a = Z_OK \/ ret a = Z_BUF_ERROR))) /\
   (** 13. Draining.  If all the data is in what has been used, and
       some of it is not yet written, and there is room, the call
       writes something.  For every flush value.  Which code the call
       returns is settled by 9 and 16.

       Until 2026-12-28 this was said only of [Z_NO_FLUSH] and
       [Z_SYNC_FLUSH].  The collaborator's review of that day asked for
       [Z_FINISH] as well, and the owner decided so.  zlib does it: see
       [held.py] of [spikes/dictionary]. *)
   (forall data, all_data k (all_used h) data ->
      all_written h <> data -> 0 < room c -> written a <> [])).

(** Obligation 12 of the first text, "no refusal with something to work
    on", is no longer written here.  It follows from 9 and 17: with
    [Z_NO_FLUSH] or [Z_SYNC_FLUSH], a call that returns [Z_BUF_ERROR] was
    given no input or no room. *)

(** ** A run of calls

    [meets k t]: the calls [t], in order, on one stream of kind [k], are
    such as a caller may rely on.  What is promised of a call is promised
    if that call and the calls before it were given bytes.  What a later
    call is given does not matter. *)
Definition meets (k : kind) (t : list event) : Prop :=
  forall h e rest, t = h ++ e :: rest ->
    (forall e', In e' (h ++ [e]) -> all_bytes (given (fst e'))) ->
    never_done k h e /\ always_done k h e.

(** ** Data that may not be kept back

    Obligations 25 and 26.  Source: zlib's code as read.  They were
    tried against pristine zlib before they were written: [held.py] of
    [spikes/dictionary].

    Where they come from.  A reader with no part in the drafts found on
    2026-12-28 that a decoder could use the bytes of whole blocks, write
    none of their data though it had room, and meet obligations 1 to
    24: see [KeptBackPlain.v] of [spikes/dictionary].  The
    collaborator's review of that day proposed 25, proved that it still
    let by a decoder that keeps back the bytes of a stored block that
    is not yet whole, and proposed 26 for that.

    - 25, whole blocks.  The data of the whole blocks in the bytes used
      is written, or the call filled its room.
    - 26, a stored block so far.  When the bytes used end inside the
      data of a stored block, the bytes of that block that were used
      are written too, or the call filled its room.

    They are said of a call that goes on: one that returns [Z_OK] or
    [Z_BUF_ERROR].  They hold for every flush value.  They say nothing
    of data inside a block with codes that is not whole: there zlib may
    keep back what it has not yet decoded, and how much is not said. *)

(** ** Whole blocks

    [through_block bits before after rest]: the bits begin with one or
    more whole blocks, which with [before] written before them leave
    [after] written; [rest] is the bits after the last of them.  A
    block is followed by another only if it is not marked as the last.

    The bits are all the bits of the bytes used, so that a stored
    block's padding is counted from where the bytes end, as [stored] of
    the trusted text counts it. *)
Inductive through_block
  : list bool -> list Z -> list Z -> list bool -> Prop :=
| cut_here final bt bits before after rest :
    block_body zlib_1_4 bt bits before after rest ->
    through_block (final :: number_bits 2 bt ++ bits) before after rest
| cut_later bt bits before middle rest after tail :
    block_body zlib_1_4 bt bits before middle rest ->
    through_block rest middle after tail ->
    through_block (false :: number_bits 2 bt ++ bits) before after tail.

(** 25.  [H] is what was written before the stream's data: nothing, or
    a dictionary.  [U] is all the Deflate bytes used, this call's among
    them, without the bytes of any header.  [O] is all the data written,
    this call's among it.  For any whole blocks that begin [U], with
    data [D]: what is written and [D] agree as far as both go, and all
    of [D] is written unless the call filled its room. *)
Definition delivered (H U O : list Z) (c : call) (a : answer) : Prop :=
  forall D rest, through_block (bits_of_bytes U) H (H ++ D) rest ->
  firstn (length D) O = firstn (length O) D /\
  (length D <= length O \/ length (written a) = room c).

(** ** A stored block so far

    [stored_so_far bits before after]: the bits are whole blocks, none
    marked as the last, and then a stored block with its two lengths
    and some of its data, but not all.  [after] is [before] with the
    data of the whole blocks and the bytes of the stored block that are
    there.  No bit is missing from any code: the bits end where a byte
    of the stored block's data ends. *)
Inductive stored_so_far : list bool -> list Z -> list Z -> Prop :=
| stored_cut final pad n data before :
    length pad < 8 -> n < 2 ^ 16 -> length data < n -> all_bytes data ->
    stored_so_far
      (final :: number_bits 2 0 ++ pad ++ number_bits 16 n ++
         number_bits 16 (2 ^ 16 - 1 - n) ++ bits_of_bytes data)
      before (before ++ data)
| stored_later bt bits before middle rest after :
    block_body zlib_1_4 bt bits before middle rest ->
    stored_so_far rest middle after ->
    stored_so_far (false :: number_bits 2 bt ++ bits) before after.

(** 26.  As 25, of the data up to the last byte used of a stored block
    that is not whole. *)
Definition stored_delivered (H U O : list Z) (c : call) (a : answer) : Prop :=
  forall D, stored_so_far (bits_of_bytes U) H (H ++ D) ->
  firstn (length D) O = firstn (length O) D /\
  (length D <= length O \/ length (written a) = room c).

(** ** Of a run of calls *)

(** A call that goes on. *)
Definition goes_on (a : answer) : Prop := ret a = Z_OK \/ ret a = Z_BUF_ERROR.

(** The Deflate bytes of what a stream has used.  A raw stream is
    Deflate from its first byte.  A zlib stream's Deflate bytes come
    after its header of two bytes, when that header asks for no
    dictionary.  When it asks for one, the bytes after it are the
    dictionary's identifier and not Deflate, and nothing is said here:
    the rules for a stream with a dictionary say it,
    [KeptBackRules.v] of [spikes/dictionary].

    As first written, on 2026-12-28, this took off the two bytes
    whatever the header said.  That was false of zlib: see
    [an_identifier_is_not_deflate] of [DeliveredRuns.v]. *)
Definition deflate_part (k : kind) (U B : list Z) : Prop :=
  match k with
  | Raw => B = U
  | Zlib_wrapped =>
      exists cmf flg, zlib_header cmf flg false /\ U = cmf :: flg :: B
  end.

(** [delivers k t]: every call of the run that goes on has kept back
    no data that 25 or 26 says is to be written.  As in [meets], it is
    said where what the calls were given is bytes. *)
Definition delivers (k : kind) (t : list event) : Prop :=
  forall h c a rest B, t = h ++ (c, a) :: rest ->
    (forall e', In e' (h ++ [(c, a)]) -> all_bytes (given (fst e'))) ->
    goes_on a ->
    deflate_part k (all_used (h ++ [(c, a)])) B ->
    delivered [] B (all_written (h ++ [(c, a)])) c a /\
    stored_delivered [] B (all_written (h ++ [(c, a)])) c a.

(** What 25 and 26 do not say.

    - Anything of the bytes after a header that asks for a dictionary,
      before the dictionary is given.
    - Anything of data inside a block with codes that is not whole.
      zlib writes most of it; which bytes it may keep back is not said.
    - Anything of a call that ends the stream or refuses it.  The end
      is in obligations 3 and 16, and a data error in 5.  (Obligation 6
      is of a dictionary.)
    - How far a call reads ahead when it has no room: that is still a
      limit of the text, by the owner's decision of 2026-12-28. *)

(** ** A first block of no type

    Obligation 27.  Source: zlib's code as read.  It was tried against
    pristine zlib before it was written, at every window, with every
    flush value, with and without room, and with the allocator granting
    and refusing: [reserved.py] of [spikes/callbycall].  The function
    of step 4 is proven to keep it: [Reserved.v] of [spikes/wholecall].

    At the start of a raw stream, or after the two bytes of a header
    that asks for no dictionary: when the first byte of the Deflate
    data is in hand and the type of its block is the reserved one, the
    call uses up to that byte and no more, writes nothing, asks for no
    memory, and returns [Z_DATA_ERROR].  For every flush value and any
    room.  Source: zlib's code as read.

    Where it comes from.  The collaborator's review of 2026-12-29
    proved that a decoder could refuse such a stream at once, as zlib
    does, and write bytes of its own with the refusal, and meet every
    obligation above: no obligation says what may be written with a
    refusal of bad data.  This says it for the one refusal that needs
    no data decoded.  What may be written before a refusal that comes
    later is still not said. *)

(** The bytes before the Deflate data: none, or a header that asks for
    no dictionary. *)
Definition before_deflate (k : kind) (P : list Z) : Prop :=
  match k with
  | Raw => P = []
  | Zlib_wrapped =>
      exists cmf flg, zlib_header cmf flg false /\ P = [cmf; flg]
  end.

(** The first three bits of a block are whether it is the last, and
    its type in two bits.  The reserved type is 3: both bits set. *)
Definition reserved_block (b : Z) : Prop :=
  firstn 2 (skipn 1 (bits_of_bytes [b])) = [true; true].

Definition refuses_reserved (k : kind) (t : list event) : Prop :=
  forall h c a rest, t = h ++ (c, a) :: rest ->
    (forall e', In e' (h ++ [(c, a)]) -> all_bytes (given (fst e'))) ->
    (forall e', In e' h -> ~ final (ret (snd e'))) ->
    forall P b more, before_deflate k P ->
      all_used h ++ given c = P ++ b :: more -> reserved_block b ->
      ret a = Z_DATA_ERROR /\
      length (all_used (h ++ [(c, a)])) = length P + 1 /\
      all_written (h ++ [(c, a)]) = [] /\ asked a = false.

(** ** The obligations, whole

    [obliged k t]: the calls [t] are such as a caller may rely on, by
    every obligation of this text: 0 to 10, 13 and 15 to 24, which is
    [meets]; 25 and 26, which is [delivers]; and 27, which is
    [refuses_reserved].  There is no 11, 12 or 14 among them: 11 is
    [expands_within] below, kept apart; 12 follows from 9 and 17; 14 is
    the caller's loop, a theorem. *)
Definition obliged (k : kind) (t : list event) : Prop :=
  meets k t /\ delivers k t /\ refuses_reserved k t.

(** ** How much can be written

    No more than 1,032 bytes are written for each byte used.  Source: the
    format, as zlib's documentation has it.  It is not in the manual's
    entry.

    It is kept apart from [obliged], so that nothing else rests on it,
    by the owner's decision.  And it does not follow from [obliged]:
    [Expansion.v] has calls that are [obliged] and write more.  They
    are of bytes that begin no stream, where the text says nothing of
    what is written with the refusal but obligation 27's one case.  So
    a caller that relies on the bound has to name it, beside [obliged].

    Where it stands.  It is proven of the function of step 4, for
    every input: [run_expands] and [raw_run_expands] of
    [spikes/wholecall], and with a dictionary [DExpands.v] of
    [spikes/dictionary].  It is not proven of zlib's C: that is still
    to be established.  It held on test, on inputs that come nowhere
    near it. *)
Definition expands_within (t : list event) : Prop :=
  forall h e rest, t = h ++ e :: rest ->
    length (all_written (h ++ [e])) <= 1032 * length (all_used (h ++ [e])).

(** ** The life of a stream

    From [inflateInit2] to [inflateEnd].

    "inflateInit returns Z_OK if success, Z_MEM_ERROR if there was not
    enough memory".  "inflateEnd ...  All dynamically allocated data
    structures for this stream are freed. ...  inflateEnd returns Z_OK if
    success".

    A stream holds at most two pieces of memory: its state, which
    [inflateInit2] asks for, and its window, which a call of [inflate] may
    ask for. *)
Inductive piece : Type := The_state | The_window.

(** - [state_granted], what the allocator answers the one request that
      [inflateInit2] makes;
    - [init_ret], what [inflateInit2] returns;
    - [calls], the calls of [inflate];
    - [ended], what [inflateEnd] returns and the pieces it gives back to
      the allocator, in order.  [None] if it is not called. *)
Record life : Type :=
  { state_granted : bool; init_ret : Z; calls : list event;
    ended : option (Z * list piece) }.

(** How many times the calls were granted the window. *)
Definition granted_in (t : list event) : nat :=
  length (filter (fun e => asked (snd e) && granted (fst e)) t).

Definition is_state (p : piece) : bool :=
  match p with The_state => true | The_window => false end.

Definition is_window (p : piece) : bool :=
  match p with The_state => false | The_window => true end.

(** [lives k l]: the life is one a caller may rely on.

    If the request of [inflateInit2] is refused, the stream is not set
    up: there is nothing to call and nothing to end.  If it is granted,
    the calls are as [meets] has them, and [inflateEnd] returns [Z_OK] and
    gives back the state once, and the window once if a call was granted
    it and not otherwise.  Source of the pieces: zlib's code as read. *)
Definition lives (k : kind) (l : life) : Prop :=
  if state_granted l
  then init_ret l = Z_OK /\ meets k (calls l) /\
       exists freed, ended l = Some (Z_OK, freed) /\
         length (filter is_state freed) = 1 /\
         length (filter is_window freed) = granted_in (calls l)
  else init_ret l = Z_MEM_ERROR /\ calls l = [] /\ ended l = None.

(** [lives_obliged k l]: the life is one a caller may rely on, and its
    calls are as every obligation has them.

    [lives] was written when [meets] was the whole of the obligations,
    and still says [meets] of the calls: obligations 25, 26 and 27 are
    not in it.  The collaborator's review of 2026-12-30 showed the
    difference by a life: [BadData.reports_and_invents_life] is one
    that [lives] takes, whose one call refuses a first block of the
    reserved type and writes two bytes of its own with the refusal.
    [lives] is kept as it was, for the proofs that stand on it.  This
    is what a client is to be given. *)
Definition lives_obliged (k : kind) (l : life) : Prop :=
  lives k l /\ obliged k (calls l).
