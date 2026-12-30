(** * The life of a stream that may be given a dictionary

    A DRAFT, for step 7 of the design of Milestone 4.  Not trusted
    reading: no review has seen it, and the owner has not read it.

    Why it is here.  [lives] of [InflateStream.v] says what [inflateEnd]
    gives back: the state once, and the window once if a call of
    [inflate] was granted it.  With a dictionary the window is asked for
    by [inflateSetDictionary], and no call of [inflate] asks.  So of a
    stream given a dictionary [lives] says nothing; and read as it
    stands it would have the window kept.  A reader with no part in the
    drafts found that on 2026-12-28.

    What it says.  From [inflateInit2] to [inflateEnd], with calls of
    [inflate] and of [inflateSetDictionary] between, in any order:

    - if the request of [inflateInit2] is refused, the stream is not set
      up: nothing is done to it, and there is nothing to end;
    - if it is granted, what is done is as the draft for that kind of
      stream has it, and [inflateEnd] returns [Z_OK] and gives back the
      state once, and the window once for each time it was granted:
      to a call of [inflate], or to a call of [inflateSetDictionary].

    Source of the pieces: zlib's code as read.  "inflateEnd ...  All
    dynamically allocated data structures for this stream are freed."

    It was tried against zlib before it was written here: see the
    spike's README.

    The window is granted once at most, to whatever asked for it.  A
    request that is refused may be followed by one that is granted.
    This was not a rule until 2026-12-28: the collaborator's review of
    that day proved that without it a second dictionary of a raw stream
    could claim a second window, and two would then have to be given
    back.  The owner decided that it is a rule.  It holds where the
    drafts for the data promise nothing more, too.

    What it does not say.  The order in which the two are given back:
    zlib gives back the window first, on test, and [lives] does not say
    it either; by the owner's decision of 2026-12-28 a caller is
    promised the counts.  And a life whose stream is not ended. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
Require InflateStream.
Require Import DObligations DRawObligations.
Import ListNotations.
Import InflateStream.

(** Whether the allocator granted the window to this thing done: it was
    asked, and it granted. *)
Definition got_window (d : did) : bool :=
  match d with
  | Inflated c a => asked a && granted c
  | Gave _ granted _ asked => asked && granted
  end.

(** How many times the window was granted, in what was done. *)
Definition windows_granted (t : list did) : nat :=
  length (filter got_window t).

(** - [dstate_granted], what the allocator answers the one request that
      [inflateInit2] makes;
    - [dinit_ret], what [inflateInit2] returns;
    - [ddone], what was done to the stream, in order;
    - [dended], what [inflateEnd] returns and the pieces it gives back
      to the allocator, in order.  [None] if it is not called. *)
Record dlife : Type :=
  { dstate_granted : bool; dinit_ret : Z; ddone : list did;
    dended : option (Z * list piece) }.

(** [lives_with good l]: the life is one a caller may rely on, where
    [good] says what may be relied on of what was done. *)
Definition lives_with (good : list did -> Prop) (l : dlife) : Prop :=
  if dstate_granted l
  then dinit_ret l = Z_OK /\ good (ddone l) /\
       windows_granted (ddone l) <= 1 /\
       exists freed, dended l = Some (Z_OK, freed) /\
         length (filter is_state freed) = 1 /\
         length (filter is_window freed) = windows_granted (ddone l)
  else dinit_ret l = Z_MEM_ERROR /\ ddone l = [] /\ dended l = None.

(** A zlib stream, and a raw stream. *)
Definition dlives : dlife -> Prop := lives_with dmeets.
Definition rlives : dlife -> Prop := lives_with rmeets.

(** The same with every rule of the drafts.  [dlives] and [rlives] were
    written when [dmeets] and [rmeets] were the whole of the drafts,
    and say no more of what was done: rules 25, 26 and 27 after a
    dictionary are not in them.  The collaborator's review of
    2026-12-30 pointed it out.  The two are kept for the proofs that
    stand on them.  These are what a client is to be given. *)
Definition dlives_obliged : dlife -> Prop := lives_with dobliged.
Definition rlives_obliged : dlife -> Prop := lives_with robliged.
