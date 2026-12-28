(** * What a caller may rely on, with a dictionary: a zlib stream

    A DRAFT, for step 7 of the design of Milestone 4.  Not trusted
    reading: no review has seen it, and the owner has not read it.

    It says, for a zlib stream, what the owner decided on 2026-12-27 the
    obligations for a dictionary are to hold: rules D0 to D5 and D7 of
    the spike, with the phases of a stream said outright and which rule
    comes first; and, of their own, that what is written is right, that
    an end is an end, that a refusal is only of a wrong stream, and that
    a whole stream comes to its end.

    What it stands on.  [InflateStream.v], for a call of [inflate] and
    its answer.  And [body_after] of [DStream.v], which is itself a
    draft: the bytes after the six of the header are a Deflate stream
    that with the dictionary before it stands for the data, and then
    the check of the data.

    What it does not say is listed at the end. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32.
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
    - [Dead]: memory was refused while a dictionary was taken. *)
Inductive phase : Type :=
| Open
| Asked (id : Z) (have : option (list Z))
| Going (h U W : list Z)
| Dead.

(** Where it stands next.  A call of [inflateSetDictionary] moves it
    only at a request, and only with a dictionary whose Adler-32 is the
    identifier.  So one that is refused changes nothing: rule D7.  The
    first that is taken asks for the window; if that is refused, the
    stream is dead. *)
Definition next (p : phase) (d : did) : phase :=
  match p, d with
  | Open, Inflated c a =>
      if (ret a =? Z_NEED_DICT)%Z then Asked (adler a) None else Open
  | Asked id (Some h), Inflated c a => Going h (taken (c, a)) (written a)
  | Asked id have, Gave dict granted _ _ =>
      if (adler32 dict =? id)%Z then
        match have with
        | None => if granted then Asked id (Some dict) else Dead
        | Some h => Asked id (Some (h ++ dict))
        end
      else p
  | Going h U W, Inflated c a => Going h (U ++ taken (c, a)) (W ++ written a)
  | _, _ => p
  end.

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
  (** A whole stream comes to its end: all of it given, with room for
      all its data. *)
  (forall data, body_after h (U0 ++ given c) data ->
     length data <= length W0 + room c ->
     ret a = Z_STREAM_END /\ used a = length (given c) /\ W = data).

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
      asked a = false /\ adler a = id
  | Asked id have, Gave dict granted r asked =>
      if (adler32 dict =? id)%Z then
        (** D5 first, then D3.  The first that is taken asks for the
            window, once.  Refused: [Z_MEM_ERROR].  Otherwise [Z_OK]. *)
        asked = (match have with None => true | Some _ => false end) /\
        r = (if asked && negb granted then Z_MEM_ERROR else Z_OK)
      else
        (** D2.  Another Adler-32: refused, and no memory asked for. *)
        r = Z_DATA_ERROR /\ asked = false
  | Asked id (Some h), Inflated c a => in_the_data h [] [] c a
  | Going h U W, Inflated c a => in_the_data h U W c a
  (** D5.  Dead: [inflate] returns [Z_MEM_ERROR] and does nothing, and
      no dictionary is taken. *)
  | Dead, Inflated c a =>
      ret a = Z_MEM_ERROR /\ used a = 0 /\ written a = [] /\ asked a = false
  | Dead, Gave _ _ r asked => r = Z_STREAM_ERROR /\ asked = false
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

(** ** What this does not say

    - The counters and [adler] after a dictionary is taken.
    - Progress: that a call with input and room does something.
    - A raw stream.
    - A window smaller than 32K.
    - That the whole of what was used, from the first byte of the
      header, is a zlib stream that names the dictionary: when two are
      taken, [h] is both, and the theorem about the format is of one. *)
