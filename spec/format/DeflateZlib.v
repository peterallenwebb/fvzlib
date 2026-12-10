(** * Deflate as zlib 1.4 reads it (Layer 1)

    [Deflate.v] says which bytes are a Deflate stream as RFC 1951 has it.
    This file says which bytes zlib 1.4 takes for one, in its default
    configuration.  It does so by giving the [reading] of [Deflate.v] that
    zlib follows.  The two readings differ in four places, and each field
    of [zlib_1_4] below is one of them.  [zlib_deflate], at the end, is the
    definition the rest lead up to.

    This file is trusted reading.  It contains definitions only.

    Its source is not a document.  It is zlib's code as read, [inflate.c]
    and [inftrees.c] of the pinned release, and zlib's answers as tested.
    The differential test of the build gives a fixed set of inputs to zlib
    and requires the decoder under this reading to agree with it on every
    one.  That is evidence that this is what zlib accepts.  It is not a
    proof, which would have to be about zlib's C.

    The comments name the reading notes of
    [docs/design/deflate-reading-notes.md].  [DeflateZlibFacts.v] states
    how this reading and the RFC's differ.

    Not covered: preset dictionaries, and windows smaller than 32K.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat.
From fvzlib.format Require Import Bytes Deflate.
Import ListNotations.

(** ** The literal and length code (reading note R1)

    zlib takes a full code, as the RFC does, and one thing more: a code of
    a single symbol, of one bit, when the symbol is 256, the end of the
    block.  zlib also refuses a code that gives 256 no length.  That is not
    said here: a block cannot end without that code, so no stream has one. *)
Definition end_only (lens : list nat) : Prop :=
  nth 256 lens 0 = 1 /\ forall m, m <> 256 -> nth m lens 0 = 0.

Definition zlib_literal_code (lens : list nat) : Prop :=
  full 15 lens \/ end_only lens.

(** ** The distance code (reading note R1)

    The RFC's reading takes a full code, a single code of one bit, or
    exactly one length that is zero.  zlib takes the first two, and any
    number of lengths that are all zero. *)
Definition no_codes (lens : list nat) : Prop := Forall (fun l => l = 0) lens.

Definition zlib_distance_code (lens : list nat) : Prop :=
  full 15 lens \/ single_code lens \/ no_codes lens.

(** ** The table of lengths (reading note R4)

    The RFC's table, but code 284 stands for 227 to 258, not to 257.  So
    with all five of its extra bits set it stands for 258, which code 285
    stands for too. *)
Definition zlib_length_table : list (nat * nat * Z * Z) :=
  map (fun row : nat * nat * Z * Z =>
         let '(symbol, width, first, last) := row in
         if symbol =? 284 then (symbol, width, first, 258%Z) else row)
      length_table.

(** ** The reading

    Reading note R2: a dynamic block may declare at most 30 distance
    codes, where the RFC's field can say 32. *)
Definition zlib_1_4 : reading :=
  {| is_literal_code := zlib_literal_code;
     is_distance_code := zlib_distance_code;
     most_distance_codes := 30;
     length_values := zlib_length_table |}.

(** [zlib_deflate bytes data]: the bytes are a Deflate stream as zlib 1.4
    has it, and it stands for [data]. *)
Definition zlib_deflate (bytes data : list Z) : Prop :=
  deflate_as zlib_1_4 bytes data.
