(** * What a caller may rely on, with a dictionary: a raw stream

    A DRAFT, for step 7 of the design of Milestone 4.  Not trusted
    reading: no review has seen it, and the owner has not read it.
    Written in the night to 2026-12-28, while the owner was away.

    It says, for a raw Deflate stream, what the owner decided on
    2026-12-27:

    - "The promise about the data starts with one dictionary, given
      before the first call of [inflate]."
    - What a dictionary does after a failure is recorded apart, and is
      not part of that promise.
    - A dictionary given in the middle is put off: no promise.

    So a dictionary given at any time but the start leaves the stream
    where this text promises nothing more of its data.  That is on
    purpose.

    Until 2026-12-28 it promised nothing at all there.  The
    collaborator's review of that day asked that the bounds, the
    counters and the memory still be promised, and that a dictionary
    taken after memory was refused should not bring the stream back.
    The owner decided so.  Those rules are here, tried against zlib
    first: [free.py].

    Of a call of [inflate] after the dictionary it says what
    [DObligations.v] says after a dictionary of a zlib stream, without
    the check: what is written is right, an end is an end, a refusal is
    only of a wrong stream, no byte is used past the end, the return
    value by flush value, where a call stops, a whole stream comes to
    its end whatever follows it, and what is over stays over.

    What it stands on.  [InflateStream.v], for a call of [inflate] and
    its answer.  [DObligations.v], for what is done to a stream.  And
    [deflate_after] of [DHistory.v], which is itself a draft: the bytes
    are a series of Deflate blocks that with the dictionary before them
    stand for the data, with fewer than eight bits left over.

    What it does not say is listed at the end. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 Adler32Facts Deflate
  DeflateZlib.
Require InflateStream.
Require Import DHistory DStream DObligations.
Import ListNotations.
Import InflateStream.

(** A raw stream after the dictionary [h]: the bytes, and the data. *)
Definition raw_after_dict (h bytes data : list Z) : Prop :=
  deflate_after zlib_1_4 h bytes data.

(** ** Where a raw stream stands

    - [RStart]: nothing has been done.
    - [RPlain n m dead]: [inflate] was called first.  No dictionary is
      set, and the calls are a run of [InflateStream.v].  [n] and [m]
      are the counters as the last call reported them, and [dead] says
      whether a call was refused memory.
    - [RGoing h U W]: the dictionary [h] was taken at the start.  [U]
      is what the calls of [inflate] since have used, and [W] what they
      have written.
    - [ROver r]: a call of [inflate] after the dictionary returned [r],
      which is [Z_STREAM_END] or [Z_DATA_ERROR].
    - [RDead]: memory was refused when the dictionary was given.
    - [RFree n m dead]: a dictionary was given at another time than
      the start.  Nothing more is promised of the data.  [n] and [m]
      are the counters, and [dead] says whether memory was refused, to
      a call of [inflate] or to a dictionary. *)
Inductive rphase : Type :=
| RStart
| RPlain (n m : nat) (dead : bool)
| RGoing (h U W : list Z)
| ROver (r : Z) (n m : nat)
| RDead
| RFree (n m : nat) (dead : bool).

(** A call of [inflate] was refused memory. *)
Definition no_memory (a : answer) : bool := (ret a =? Z_MEM_ERROR)%Z.

(** A dictionary was refused memory: it asked, and the allocator did
    not grant. *)
Definition refused (granted asked : bool) : bool := asked && negb granted.

Definition rgoes (h U W : list Z) (c : call) (a : answer) : rphase :=
  if is_over (ret a) then ROver (ret a) (total_in a) (total_out a)
  else RGoing h (U ++ taken (c, a)) (W ++ written a).

(** Where it stands next.  The dictionary given at the start is taken
    if the window is granted.  A dictionary given at any other time
    leaves the stream free.  A stream that was refused memory stays
    so: a dictionary taken afterwards does not bring it back. *)
Definition rnext (p : rphase) (d : did) : rphase :=
  match p, d with
  | RStart, Inflated _ a => RPlain (total_in a) (total_out a) (no_memory a)
  | RStart, Gave dict granted _ _ => if granted then RGoing dict [] [] else RDead
  | RPlain _ _ dead, Inflated _ a =>
      RPlain (total_in a) (total_out a) (dead || no_memory a)
  | RPlain n m dead, Gave _ granted _ asked =>
      RFree n m (dead || refused granted asked)
  | RGoing h U W, Inflated c a => rgoes h U W c a
  | RGoing _ U W, Gave _ _ _ _ => RFree (length U) (length W) false
  | ROver r n m, Inflated _ _ => ROver r n m
  | ROver _ n m, Gave _ _ _ _ => RFree n m false
  | RDead, Inflated _ _ => RDead
  | RDead, Gave _ _ _ _ => RFree 0 0 true
  | RFree n m true, Inflated _ _ => RFree n m true
  | RFree _ _ false, Inflated _ a => RFree (total_in a) (total_out a) false
  | RFree n m dead, Gave _ granted _ asked =>
      RFree n m (dead || refused granted asked)
  end.

(** ** A call of [inflate] after the dictionary

    [h] stands before the data.  [U0] and [W0] are what the calls since
    it was taken have used and written. *)
Definition in_raw_data (h U0 W0 : list Z) (c : call) (a : answer) : Prop :=
  let U := U0 ++ taken (c, a) in
  let W := W0 ++ written a in
  (** It asks for no memory: the window was made with the dictionary.
      And for no dictionary. *)
  asked a = false /\
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR \/
   ret a = Z_STREAM_END \/ ret a = Z_DATA_ERROR) /\
  (** Bounds, as obligation 1. *)
  used a <= length (given c) /\
  length (written a) <= room c /\
  all_bytes (written a) /\
  (** Nothing wrong is written: if what has been used begins a stream
      after [h], what has been written begins its data. *)
  (forall more data, raw_after_dict h (U ++ more) data ->
     exists rest, data = W ++ rest) /\
  (** The end is an end. *)
  (ret a = Z_STREAM_END -> raw_after_dict h U W) /\
  (** A refusal is only of a wrong stream. *)
  (ret a = Z_DATA_ERROR ->
     forall more data, ~ raw_after_dict h (U ++ more) data) /\
  (** Never past the end, as obligation 4. *)
  (forall n data, n <= length U -> raw_after_dict h (firstn n U) data ->
     n = length U) /\
  (** The return value, by flush value, as obligation 9. *)
  match how c with
  | Finish => ret a <> Z_OK
  | No_flush | Sync_flush =>
      (ret a = Z_OK -> 0 < used a \/ written a <> []) /\
      (ret a = Z_BUF_ERROR -> used a = 0 /\ written a = [])
  end /\
  (** Where a call stops, as obligation 17. *)
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR ->
     used a = length (given c) \/ length (written a) = room c) /\
  (** A whole stream comes to its end: the rest of it given, with room
      for all its data, whatever bytes follow it in what is given.  And
      none of those is used. *)
  (forall rest extra data, given c = rest ++ extra ->
     raw_after_dict h (U0 ++ rest) data ->
     length data <= length W0 + room c ->
     ret a = Z_STREAM_END /\ used a = length rest /\ W = data) /\
  (** Output that waits is written, as obligation 13.  If all the
      stream has been used, and some of its data is not yet written,
      and there is room, the call writes something.  For every flush
      value, as there.  Added on 2026-12-28, after a reader with no
      part in this text found that it did not say it; tried against
      zlib first.  [Z_FINISH] was added the same day, on the
      collaborator's review and the owner's decision. *)
  (forall data, raw_after_dict h U0 data ->
     W0 <> data -> 0 < room c -> written a <> []) /\
  (** What a call leaves unread, as obligation 24.  A call that returns
      [Z_OK] or [Z_BUF_ERROR] and has not used all it was given has read
      as far as a byte that it must write: the next byte of the data is
      settled by what has been used.  Added on 2026-12-28; tried
      against zlib first. *)
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR -> used a < length (given c) ->
     next_settled_by (raw_after_dict h) U W).

(** ** The counters after the dictionary, as obligation 10

    [total_in] is what the calls since have used and [total_out] what
    they have written.  The dictionary is not counted.  Of a raw
    stream's [adler] nothing is said, as without a dictionary. *)
Definition the_raw_counters (U0 W0 : list Z) (c : call) (a : answer) : Prop :=
  total_in a = length (U0 ++ taken (c, a)) /\
  total_out a = length (W0 ++ written a).

(** ** What is promised of one thing done, where the stream stands *)
Definition rrule (p : rphase) (d : did) : Prop :=
  match p, d with
  (** The dictionary at the start.  The window is asked for, once.
      Refused: [Z_MEM_ERROR].  Otherwise [Z_OK], whatever the
      dictionary: a raw stream names none. *)
  | RStart, Gave dict granted r asked =>
      asked = true /\ r = (if granted then Z_OK else Z_MEM_ERROR)
  | RGoing h U W, Inflated c a =>
      in_raw_data h U W c a /\ the_raw_counters U W c a
  (** What is over stays over, and the counters stay as the last call
      left them. *)
  | ROver r0 n m, Inflated c a =>
      ret a = r0 /\ used a = 0 /\ written a = [] /\ asked a = false /\
      total_in a = n /\ total_out a = m
  (** Dead: [inflate] returns [Z_MEM_ERROR] and does nothing, and
      nothing is counted. *)
  | RDead, Inflated c a =>
      ret a = Z_MEM_ERROR /\ used a = 0 /\ written a = [] /\ asked a = false /\
      total_in a = 0 /\ total_out a = 0
  (** A dictionary given after the one of the start, to a stream that
      is live or over: the window is made, so no memory is asked for,
      and it is [Z_OK]. *)
  | RGoing _ _ _, Gave _ _ r asked => asked = false /\ r = Z_OK
  | ROver _ _ _, Gave _ _ r asked => asked = false /\ r = Z_OK
  (** A dictionary given after memory was refused at the start: the
      window is asked for again. *)
  | RDead, Gave _ granted r asked =>
      asked = true /\ r = (if granted then Z_OK else Z_MEM_ERROR)
  (** A dictionary given where the stream is free and was not refused
      memory: the window is made, as above. *)
  | RFree _ _ false, Gave _ _ r asked => asked = false /\ r = Z_OK
  (** Any other dictionary: [Z_MEM_ERROR] if it asks for memory and is
      refused, and [Z_OK] otherwise.  Whether it asks is not said: the
      window may be made or not. *)
  | RPlain _ _ _, Gave _ granted r asked =>
      r = (if refused granted asked then Z_MEM_ERROR else Z_OK)
  | RFree _ _ true, Gave _ granted r asked =>
      r = (if refused granted asked then Z_MEM_ERROR else Z_OK)
  (** Free, and memory was refused before: as dead, with the counters
      as they stood. *)
  | RFree n m true, Inflated c a =>
      ret a = Z_MEM_ERROR /\ used a = 0 /\ written a = [] /\ asked a = false /\
      total_in a = n /\ total_out a = m
  (** Free: nothing is promised of the data.  The window is made, so
      no memory is asked for.  The bounds hold, as obligation 1, and
      the counters count, as obligation 10. *)
  | RFree n m false, Inflated c a =>
      asked a = false /\
      (ret a = Z_OK \/ ret a = Z_BUF_ERROR \/
       ret a = Z_STREAM_END \/ ret a = Z_DATA_ERROR) /\
      used a <= length (given c) /\
      length (written a) <= room c /\
      total_in a = n + used a /\ total_out a = m + length (written a)
  (** Before any dictionary, what a call of [inflate] promises is the
      obligations of [InflateStream.v]: see [rmeets]. *)
  | RStart, Inflated _ _ => True
  | RPlain _ _ _, Inflated _ _ => True
  end.

(** ** A run *)
Definition rstands (t : list did) : rphase := fold_left rnext t RStart.

Definition plain (p : rphase) : Prop :=
  match p with RStart | RPlain _ _ _ => True | _ => False end.

(** [rmeets t]: what was done, in order, to one raw stream is such as a
    caller may rely on.  As in [meets], what is promised of one thing
    done is promised if it and all before it were given bytes.

    And while no dictionary has been given, the calls of [inflate] are
    a run that meets the obligations of [InflateStream.v] for a raw
    stream. *)
Definition rmeets (t : list did) : Prop :=
  (forall h d rest, t = h ++ d :: rest ->
     (forall d', In d' (h ++ [d]) -> given_bytes d') ->
     rrule (rstands h) d) /\
  (forall h rest, t = h ++ rest -> plain (rstands h) ->
     meets Raw (calls_of h)).

(** ** Data that may not be kept back

    Obligations 25 and 26 of [InflateStream.v], after the dictionary
    given at the start: [both_rules] of [DObligations.v].  Joined to
    this draft on 2026-12-29, as there. *)

(** A raw stream, after the dictionary given at its start. *)
Definition rdelivered_at (p : rphase) (d : did) : Prop :=
  match p, d with
  | RGoing h U W, Inflated c a => both_rules h U W c a
  | _, _ => True
  end.

Definition rdelivers (t : list did) : Prop :=
  (forall h d rest, t = h ++ d :: rest ->
     (forall d', In d' (h ++ [d]) -> given_bytes d') ->
     rdelivered_at (rstands h) d) /\
  (forall h rest, t = h ++ rest -> plain (rstands h) ->
     delivers Raw (calls_of h)).

(** ** A first block of the reserved type is refused at once

    Obligation 27 of [InflateStream.v], after the dictionary given at
    the start: [first_reserved] of [DObligations.v].  A draft, from
    2026-12-30; tried against zlib first.  It is said of a call where
    none of the Deflate data has been used. *)
Definition rrefused_at (p : rphase) (d : did) : Prop :=
  match p, d with
  | RGoing _ [] W, Inflated c a => first_reserved W c a
  | _, _ => True
  end.

Definition rrefuses (t : list did) : Prop :=
  (forall h d rest, t = h ++ d :: rest ->
     (forall d', In d' (h ++ [d]) -> given_bytes d') ->
     rrefused_at (rstands h) d) /\
  (forall h rest, t = h ++ rest -> plain (rstands h) ->
     refuses_reserved Raw (calls_of h)).

(** ** The draft, whole

    [robliged t]: every rule of this draft, with 25, 26 and 27. *)
Definition robliged (t : list did) : Prop :=
  rmeets t /\ rdelivers t /\ rrefuses t.

(** ** What this does not say

    - The data of a stream that was given a dictionary after a call
      of [inflate], after another dictionary, after the end, after a
      refusal, or after memory was refused.  By the owner's decision
      of 2026-12-27.  Of such a stream it says the bounds, the
      counters and the memory, and no more: not that what is written
      is bytes, not the return value by flush value, not where a call
      stops, and not that what is over stays over.
    - What is written in the call that meets bytes that begin no
      stream.  As in [InflateStream.v], for Deflate data that is wrong
      the promises are those of the bytes before it, and the bounds.
      But for one case, since 2026-12-30: a first block of the
      reserved type, before the dictionary or straight after the one
      given at the start, is refused at once with nothing written,
      [rrefuses].  It is not said where the stream is free, [RFree].
    - [adler], of which nothing is said for a raw stream.
    - Progress over a run of calls: that a caller's loop ends.
    - The life of the stream: that [inflateEnd] gives back the window
      that [inflateSetDictionary] asked for.  [lives] of
      [InflateStream.v] counts the windows granted to calls of
      [inflate], and after a dictionary there is none.  A draft for it
      is in [DLife.v], which stands on this text.
    - A window smaller than 32K. *)
