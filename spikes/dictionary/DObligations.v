(** * What a caller may rely on, with a dictionary: a zlib stream

    A DRAFT, for step 7 of the design of Milestone 4.  Not trusted
    reading: no review has seen it, and the owner has not read it.

    It says, for a zlib stream, what the owner decided on 2026-12-27 the
    obligations for a dictionary are to hold: rules D0 to D5 and D7 of
    the spike, with the phases of a stream said outright and which rule
    comes first; and, of their own, that what is written is right, that
    an end is an end, that a refusal is only of a wrong stream, and that
    a whole stream comes to its end.

    Made stronger later the same night, after the assistant read it for
    wrong decoders that meet it and found some.  Of a call of [inflate]
    after a dictionary is taken it now says again what [InflateStream.v]
    says of any call, in its obligations 4, 8, 9, 12, 15 and 17: what is
    over stays over; no byte is used past the end; the return value by
    flush value; the data whatever the check; where a call stops; and a
    whole stream comes to its end whatever follows it.

    What it stands on.  [InflateStream.v], for a call of [inflate] and
    its answer.  And two relations of [DStream.v], which are themselves
    drafts.  [body_after]: the bytes after the six of the header are a
    Deflate stream that with the dictionary before it stands for the
    data, and then the check of the data.  [data_after]: the same
    Deflate stream, and then any bytes.

    What it does not say is listed at the end. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 ZlibStream.
Require InflateStream.
Require Import DStream.
Import ListNotations.
Import InflateStream.

Definition Z_STREAM_ERROR : Z := (-2)%Z.

(** ** What is done to a stream

    A call of [inflate], with its answer.  Or a call of
    [inflateSetDictionary]: the dictionary, what the allocator answers
    if it is asked, the value returned, and whether it was asked. *)
Inductive did : Type :=
| Inflated (c : call) (a : answer)
| Gave (dict : list Z) (granted : bool) (ret : Z) (asked : bool).

(** ** Where a stream stands

    - [Open]: no call of [inflate] has asked for a dictionary.
    - [Asked id have]: the last call of [inflate] returned "needs a
      dictionary" with the identifier [id], or one has been taken since
      and [inflate] has not been called.  [have] is what has been
      taken: each dictionary after the last.
    - [Going h U W]: [inflate] has gone on, with [h] before the data.
      [U] is what the calls since have used and [W] what they have
      written.
    - [Over r n m ad]: a call of [inflate] after the dictionary
      returned [r], which is [Z_STREAM_END] or [Z_DATA_ERROR], and
      reported the counters [n] and [m] and [ad] for [adler].
    - [Dead id]: memory was refused while a dictionary was taken, at
      the request with the identifier [id]. *)
Inductive phase : Type :=
| Open
| Asked (id : Z) (have : option (list Z))
| Going (h U W : list Z)
| Over (r : Z) (n m : nat) (ad : Z)
| Dead (id : Z).

(** A return value after which nothing more happens, once a dictionary
    is taken. *)
Definition is_over (z : Z) : bool :=
  ((z =? Z_STREAM_END) || (z =? Z_DATA_ERROR))%Z.

(** Where a stream stands after a call of [inflate] in the data. *)
Definition goes (h U W : list Z) (c : call) (a : answer) : phase :=
  if is_over (ret a) then Over (ret a) (total_in a) (total_out a) (adler a)
  else Going h (U ++ taken (c, a)) (W ++ written a).

(** Where it stands next.  A call of [inflateSetDictionary] moves it
    only at a request, and only with a dictionary whose Adler-32 is the
    identifier.  So one that is refused changes nothing: rule D7.  The
    first that is taken asks for the window; if that is refused, the
    stream is dead. *)
Definition next (p : phase) (d : did) : phase :=
  match p, d with
  | Open, Inflated c a =>
      if (ret a =? Z_NEED_DICT)%Z then Asked (adler a) None else Open
  | Asked id (Some h), Inflated c a => goes h [] [] c a
  | Asked id have, Gave dict granted _ _ =>
      if (adler32 dict =? id)%Z then
        match have with
        | None => if granted then Asked id (Some dict) else Dead id
        | Some h => Asked id (Some (h ++ dict))
        end
      else p
  | Going h U W, Inflated c a => goes h U W c a
  | _, _ => p
  end.

(** ** The next byte of the data is settled

    As [next_settled] of [InflateStream.v], with [stream] for the
    streams of that text.  [next_settled_by stream I O]: with [I] used
    and [O] written, the next byte of the data is known, in one of two
    ways, each said of every stream that begins with [I].  It is one
    byte, the same in every such stream.  Or in every such stream there
    is a byte after [I], and that byte is the next byte of the data. *)
Definition next_settled_by (stream : list Z -> list Z -> Prop)
    (I O : list Z) : Prop :=
  (exists b, forall more data, stream (I ++ more) data ->
     nth_error data (length O) = Some b) \/
  (forall more data, stream (I ++ more) data ->
     exists b, hd_error more = Some b /\ nth_error data (length O) = Some b).

(** ** A call of [inflate] after a dictionary is taken

    [h] stands before the data.  [U0] and [W0] are what the calls since
    it was taken have used and written. *)
Definition in_the_data (h U0 W0 : list Z) (c : call) (a : answer) : Prop :=
  let U := U0 ++ taken (c, a) in
  let W := W0 ++ written a in
  (** D4.  It goes on.  It asks for no memory, and for no dictionary. *)
  asked a = false /\
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR \/
   ret a = Z_STREAM_END \/ ret a = Z_DATA_ERROR) /\
  (** Bounds, as obligation 1. *)
  used a <= length (given c) /\
  length (written a) <= room c /\
  all_bytes (written a) /\
  (** D6.  Nothing wrong is written: if what has been used begins a
      stream after [h], what has been written begins its data. *)
  (forall more data, body_after h (U ++ more) data ->
     exists rest, data = W ++ rest) /\
  (** The end is an end: the bytes used are a whole stream after [h],
      and what was written is its data. *)
  (ret a = Z_STREAM_END -> body_after h U W) /\
  (** A refusal is only of a wrong stream. *)
  (ret a = Z_DATA_ERROR -> forall more data, ~ body_after h (U ++ more) data) /\
  (** Never past the end, as obligation 4.  If what has been used
      begins with a whole stream after [h], it is that stream and no
      more. *)
  (forall n data, n <= length U -> body_after h (firstn n U) data ->
     n = length U) /\
  (** The return value, by flush value, as obligation 9. *)
  match how c with
  | Finish => ret a <> Z_OK
  | No_flush | Sync_flush =>
      (ret a = Z_OK -> 0 < used a \/ written a <> []) /\
      (ret a = Z_BUF_ERROR -> used a = 0 /\ written a = [])
  end /\
  (** The data and the check, as obligation 15.  What has been written
      begins the data, whatever comes where the check goes.  And if all
      the Deflate data is in what has been used: no byte of the check
      is used before all the data is written, and no more than the four
      bytes of the check are used. *)
  (forall more data after, data_after h (U ++ more) data after ->
     exists rest, data = W ++ rest) /\
  (forall data after, data_after h U data after ->
     (after <> [] -> W = data) /\ length after <= 4) /\
  (** Where a call stops, as obligation 17.  A call that returns [Z_OK]
      or [Z_BUF_ERROR] has used all it was given or filled all the
      room. *)
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR ->
     used a = length (given c) \/ length (written a) = room c) /\
  (** A whole stream comes to its end: the rest of it given, with room
      for all its data, whatever bytes follow it in what is given.  And
      none of those is used. *)
  (forall rest extra data, given c = rest ++ extra ->
     body_after h (U0 ++ rest) data ->
     length data <= length W0 + room c ->
     ret a = Z_STREAM_END /\ used a = length rest /\ W = data) /\
  (** What follows is of "what is always done".  The three were added
      on 2026-12-28, after a reader with no part in this text found
      that it did not say them.  Each was tried against zlib first.

      A wrong check is refused when it can be, as obligation 21.  A
      call that has in hand the rest of the Deflate data, and four
      bytes after it that are not the check of the data, and room for
      the rest of the data, returns [Z_DATA_ERROR].  By then all the
      data is written, and what has been used ends with the fourth of
      those bytes.  For every flush value. *)
  (forall n data after,
     data_after h (U0 ++ firstn n (given c)) data after ->
     length after = 4 -> msb_first after <> adler32 data ->
     length data <= length W0 + room c ->
     ret a = Z_DATA_ERROR /\ W = data /\ U = U0 ++ firstn n (given c)) /\
  (** A check that is cut short is waited for, as obligation 22.  A
      call that has in hand the rest of the Deflate data, with fewer
      than four bytes after it in all that it was given, and room for
      the rest of the data, uses all it was given and leaves all the
      data written, and returns [Z_OK] or [Z_BUF_ERROR]: it does not
      refuse, whatever the bytes of the check that are there, and it
      does not end the stream.  For every flush value. *)
  (forall data after,
     data_after h (U0 ++ given c) data after -> length after < 4 ->
     length data <= length W0 + room c ->
     U = U0 ++ given c /\ W = data /\
     (ret a = Z_OK \/ ret a = Z_BUF_ERROR)) /\
  (** Output that waits is written, as obligation 13.  If all the
      Deflate data is in what has been used, and some of the data is
      not yet written, and there is room, the call writes something.
      For every flush value, as there: [Z_FINISH] was added on
      2026-12-28, on the collaborator's review and the owner's
      decision. *)
  (forall data after, data_after h U0 data after ->
     W0 <> data -> 0 < room c -> written a <> []) /\
  (** What a call leaves unread, as obligation 24.  A call that returns
      [Z_OK] or [Z_BUF_ERROR] and has not used all it was given has read
      as far as a byte that it must write: the next byte of the data is
      settled by what has been used.  Added on 2026-12-28, after the
      obligations of the text without a dictionary were gone through by
      number; tried against zlib first. *)
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR -> used a < length (given c) ->
     next_settled_by (body_after h) U W).

(** ** The counters after a dictionary is taken, as obligation 10

    [total_in] counts the six bytes of the header and what the calls
    since have used; [total_out] what they have written; and [adler] is
    the Adler-32 of what they have written.  "inflate() ... sets
    strm->adler to the Adler-32 checksum of all output produced so far
    (that is, total_out bytes)".  The dictionary is not output, and is
    not counted. *)
Definition the_counters (U0 W0 : list Z) (c : call) (a : answer) : Prop :=
  total_in a = 6 + length (U0 ++ taken (c, a)) /\
  total_out a = length (W0 ++ written a) /\
  adler a = adler32 (W0 ++ written a).

(** ** What is promised of one thing done, where the stream stands *)
Definition rule (p : phase) (d : did) : Prop :=
  match p, d with
  (** D1.  Not at a request: refused, and no memory is asked for. *)
  | Open, Gave _ _ r asked => r = Z_STREAM_ERROR /\ asked = false
  | Going _ _ _, Gave _ _ r asked => r = Z_STREAM_ERROR /\ asked = false
  (** What a call of [inflate] promises before any request is the
      obligations of [InflateStream.v]: see [dmeets]. *)
  | Open, Inflated _ _ => True
  (** D0.  Until one is taken, [inflate] asks again and does nothing. *)
  | Asked id None, Inflated c a =>
      ret a = Z_NEED_DICT /\ used a = 0 /\ written a = [] /\
      asked a = false /\ adler a = id /\ total_in a = 6 /\ total_out a = 0
  | Asked id have, Gave dict granted r asked =>
      if (adler32 dict =? id)%Z then
        (** D5 first, then D3.  The first that is taken asks for the
            window, once.  Refused: [Z_MEM_ERROR].  Otherwise [Z_OK]. *)
        asked = (match have with None => true | Some _ => false end) /\
        r = (if asked && negb granted then Z_MEM_ERROR else Z_OK)
      else
        (** D2.  Another Adler-32: refused, and no memory asked for. *)
        r = Z_DATA_ERROR /\ asked = false
  | Asked id (Some h), Inflated c a =>
      in_the_data h [] [] c a /\ the_counters [] [] c a
  | Going h U W, Inflated c a => in_the_data h U W c a /\ the_counters U W c a
  (** D5.  Dead: [inflate] returns [Z_MEM_ERROR] and does nothing, and
      no dictionary is taken.  The counters are as the request left
      them. *)
  | Dead id, Inflated c a =>
      ret a = Z_MEM_ERROR /\ used a = 0 /\ written a = [] /\ asked a = false /\
      total_in a = 6 /\ total_out a = 0 /\ adler a = id
  | Dead _, Gave _ _ r asked => r = Z_STREAM_ERROR /\ asked = false
  (** What is over stays over, as obligation 8.  Every call of
      [inflate] returns the same and does nothing, and no dictionary is
      taken.  The counters stay as the last call left them. *)
  | Over r0 n m ad, Inflated c a =>
      ret a = r0 /\ used a = 0 /\ written a = [] /\ asked a = false /\
      total_in a = n /\ total_out a = m /\ adler a = ad
  | Over _ _ _ _, Gave _ _ r asked => r = Z_STREAM_ERROR /\ asked = false
  end.

(** ** A run *)
Definition stands (t : list did) : phase := fold_left next t Open.

Definition calls_of (t : list did) : list event :=
  flat_map (fun d => match d with Inflated c a => [(c, a)] | Gave _ _ _ _ => [] end) t.

Definition given_bytes (d : did) : Prop :=
  match d with
  | Inflated c _ => all_bytes (given c)
  | Gave dict _ _ _ => all_bytes dict
  end.

Definition none_taken (p : phase) : Prop :=
  match p with Open | Asked _ None => True | _ => False end.

(** [dmeets t]: what was done, in order, to one zlib stream is such as a
    caller may rely on.  As in [meets], what is promised of one thing
    done is promised if it and all before it were given bytes.

    And while no dictionary has been taken, the calls of [inflate] are
    a run that meets the obligations of [InflateStream.v], as if no
    call of [inflateSetDictionary] had been made. *)
Definition dmeets (t : list did) : Prop :=
  (forall h d rest, t = h ++ d :: rest ->
     (forall d', In d' (h ++ [d]) -> given_bytes d') ->
     rule (stands h) d) /\
  (forall h rest, t = h ++ rest -> none_taken (stands h) ->
     meets Zlib_wrapped (calls_of h)).

(** ** Data that may not be kept back

    Obligations 25 and 26 of [InflateStream.v], said where a stream
    with a dictionary stands.  They were a draft apart, in
    [KeptBackRules.v], from 2026-12-28, and were joined to this draft
    on 2026-12-29 by the owner's decision on a seventh review.  The
    three runs that keep data back, which they refuse, are still in
    [KeptBackRules.v]. *)

(** Both rules of one call that goes on, with [h] written before the
    data, [U0] used before the call and [W0] written before it. *)
Definition both_rules (h U0 W0 : list Z) (c : call) (a : answer) : Prop :=
  goes_on a ->
  delivered h (U0 ++ taken (c, a)) (W0 ++ written a) c a /\
  stored_delivered h (U0 ++ taken (c, a)) (W0 ++ written a) c a.

(** A zlib stream.  After its dictionary is taken, the bytes used are
    the Deflate data's, and the dictionary is what was written before
    it. *)
Definition delivered_at (p : phase) (d : did) : Prop :=
  match p, d with
  | Asked _ (Some h), Inflated c a => both_rules h [] [] c a
  | Going h U W, Inflated c a => both_rules h U W c a
  | _, _ => True
  end.

(** [ddelivers t]: of all that was done to one zlib stream.  Before
    any dictionary is taken, the calls are a run of [InflateStream.v],
    and [delivers] is said of them.  As in [dmeets], what is promised
    of a thing done is promised if it and the things done before it
    were given bytes. *)
Definition ddelivers (t : list did) : Prop :=
  (forall h d rest, t = h ++ d :: rest ->
     (forall d', In d' (h ++ [d]) -> given_bytes d') ->
     delivered_at (stands h) d) /\
  (forall h rest, t = h ++ rest -> none_taken (stands h) ->
     delivers Zlib_wrapped (calls_of h)).

(** ** A first block of the reserved type is refused at once

    Obligation 27 of [InflateStream.v], said where a stream with a
    dictionary stands.  A draft, from 2026-12-30; tried against zlib
    first.

    [first_reserved W0 c a]: the call [c] is given a byte that begins a
    block of the reserved type.  It returns [Z_DATA_ERROR], has used
    that byte and no more, has written nothing, and asks for no memory.
    [W0] is what the calls since the dictionary had written: nothing. *)
Definition first_reserved (W0 : list Z) (c : call) (a : answer) : Prop :=
  forall b more, given c = b :: more -> reserved_block b ->
    ret a = Z_DATA_ERROR /\ used a = 1 /\
    W0 ++ written a = [] /\ asked a = false.

(** A zlib stream.  It is said of a call where the dictionary is taken
    and none of the Deflate data has been used: the first call of
    [inflate] after the dictionary, and each call after one that was
    given nothing. *)
Definition refused_at (p : phase) (d : did) : Prop :=
  match p, d with
  | Asked _ (Some _), Inflated c a => first_reserved [] c a
  | Going _ [] W, Inflated c a => first_reserved W c a
  | _, _ => True
  end.

(** [drefuses t]: of all that was done to one zlib stream.  Before any
    dictionary is taken, the calls are a run of [InflateStream.v], and
    [refuses_reserved] is said of them.  As in [dmeets], what is
    promised of a thing done is promised if it and the things done
    before it were given bytes. *)
Definition drefuses (t : list did) : Prop :=
  (forall h d rest, t = h ++ d :: rest ->
     (forall d', In d' (h ++ [d]) -> given_bytes d') ->
     refused_at (stands h) d) /\
  (forall h rest, t = h ++ rest -> none_taken (stands h) ->
     refuses_reserved Zlib_wrapped (calls_of h)).

(** ** The draft, whole

    [dobliged t]: every rule of this draft, with 25, 26 and 27. *)
Definition dobliged (t : list did) : Prop :=
  dmeets t /\ ddelivers t /\ drefuses t.

(** ** What this does not say

    - What is written in the call that meets Deflate data that begins
      no stream.  As in [InflateStream.v], the promises are those of
      the bytes before it, and the bounds.  But for one case, since
      2026-12-30: a first block of the reserved type is refused at
      once with nothing written, before any dictionary is taken and
      straight after one is: [drefuses].
    - Progress over a run of calls: that a caller's loop ends.
    - The life of the stream: that [inflateEnd] gives back the window
      that [inflateSetDictionary] asked for.  [lives] of
      [InflateStream.v] counts the windows granted to calls of
      [inflate], and after a dictionary there is none.  A draft for it
      is in [DLife.v], which stands on this text.
    - A raw stream.  [DRawObligations.v] is a draft for one.
    - A window smaller than 32K.
    - That the whole of what was used, from the first byte of the
      header, is a zlib stream that names the dictionary: when two are
      taken, [h] is both, and the theorem about the format is of one. *)
