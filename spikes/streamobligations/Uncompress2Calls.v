(** * uncompress2 as calls of inflate (Layer 2)

    A DRAFT.  Not read by the owner, and not accepted.  Step 2 of the
    design of Milestone 4, [docs/design/milestone-4.md].  Written on
    2026-12-25 on the collaborator's review, which showed that
    [Uncompress2.v] alone lets the two lengths be made up.

    Source: zlib's code as read, [uncompr.c] of the pinned release.
    [uncompress2] sets a stream up, calls [inflate] in a loop, ends the
    stream, and gives back a result and two lengths worked out from where
    the stream's pointers stopped.

    [Uncompress2.v] speaks of the two lengths as given back.  This file
    says what they are: the number of bytes the calls used, and the
    number they wrote.  A claim about the C of [uncompress2] is to show
    this relation, for some life of a stream that [lives].

    For lengths that fit an [unsigned].  For larger ones the C gives the
    input and the room in parts, and that is not covered here.

    This file is to be trusted reading.  It contains definitions only. *)

From Stdlib Require Import ZArith List Bool.
From fvzlib.format Require Import Bytes.
From fvzlib.api Require Uncompress.
Require Import InflateStream Uncompress2.
Import ListNotations.

(** ** The loop

<<
    do {
        if (stream.avail_out == 0) { stream.avail_out = left; left = 0; }
        if (stream.avail_in == 0) { stream.avail_in = len; len = 0; }
        err = inflate(&stream, Z_NO_FLUSH);
    } while (err == Z_OK);
>>

    The first call is given all the source and all the room.  Each later
    call is given what is left of each.

    [pattern source room0 t]: the calls [t] are those of the loop. *)
Definition pattern (source : list Z) (room0 : nat) (t : list event) : Prop :=
  forall h e rest, t = h ++ e :: rest ->
    given (fst e) = skipn (length (all_used h)) source /\
    room (fst e) = room0 - length (all_written h) /\
    how (fst e) = No_flush /\
    (forall e', In e' h -> ret (snd e') = Z_OK).

(** What [uncompress2] returns, from what the last call returned.

<<
    return err == Z_STREAM_END ? Z_OK :
           err == Z_NEED_DICT ? Z_DATA_ERROR  :
           err == Z_BUF_ERROR && len == 0 ? Z_DATA_ERROR :
           err;
>> *)
Definition result_of (source : list Z) (t : list event) (z : Z) : Z :=
  if (z =? Z_STREAM_END)%Z then Uncompress.Z_OK
  else if (z =? Z_NEED_DICT)%Z then Uncompress.Z_DATA_ERROR
  else if ((z =? Z_BUF_ERROR)%Z && (length (all_used t) =? length source))
       then Uncompress.Z_DATA_ERROR
  else z.

(** The call asked for memory and was refused. *)
Definition refused (e : event) : bool :=
  asked (snd e) && negb (granted (fst e)).

(** What the allocator did, from the life of the stream. *)
Definition memory_of (l : life) : memory :=
  if state_granted l
  then if existsb refused (calls l) then No_window else Granted
  else No_state.

(** ** The call

    [uncompress2_calls source room l result dest dest_len source_len]:
    the call of [uncompress2] made the stream whose life is [l].

    If the stream was not set up, the call returns [Z_MEM_ERROR] and both
    lengths are as they were.

    If it was, the calls of [inflate] are those of the loop, and the last
    of them did not return [Z_OK].  The result is worked out from what it
    returned.  [source_len] is the number of bytes the calls used, and
    [dest_len] the number they wrote, the call that was refused memory
    among them.  The destination begins with what they wrote. *)
Definition uncompress2_calls (source : list Z) (room : nat) (l : life)
    (result : Z) (dest : list Z) (dest_len source_len : nat) : Prop :=
  if state_granted l
  then exists h e,
         calls l = h ++ [e] /\
         pattern source room (calls l) /\
         ret (snd e) <> Z_OK /\
         result = result_of source (calls l) (ret (snd e)) /\
         source_len = length (all_used (calls l)) /\
         dest_len = length (all_written (calls l)) /\
         firstn dest_len dest = all_written (calls l)
  else result = Uncompress.Z_MEM_ERROR /\ dest_len = room /\
       source_len = length source.
