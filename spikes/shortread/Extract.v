(** The decoder that reads an item at a time, written out as an OCaml
    program for the trial against zlib: as [Items.v] has it, with zlib's
    timing in two places, as [Timing.v] has it, with room for the
    output, as [Room.v] has it, and fast, as [Fast.v] and [FastRoom.v]
    have it.

    Nothing is proven from this file.  Extraction, the OCaml compiler and
    [driver.ml] are trusted for the trial only.  The Makefile copies this
    file to the build directory and compiles it there, so what it writes
    is not left among the sources. *)
From Corelib Require Extraction.
From Stdlib Require Import ZArith List.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts.
Require Import Resume Items Timing Room Fast FastRoom.
Import ListNotations.

(** One call: the place, the bits held, and the bytes now given.  With
    zlib's reading of Deflate. *)
Definition zlib_call (s : state) (held : list bool) (piece : list Z)
  : option (stop * state * list bool) :=
  Resume.call ended (item zlib_checks) s held (bits_of_bytes piece).

Definition zlib_call_z (s : state) (held : list bool) (piece : list Z)
  : option (stop * state * list bool) :=
  Resume.call ended (item_z zlib_checks) s held (bits_of_bytes piece).

Definition start : state := (Block, []).

(** One call with room for the output, as [Room.v] has it, with its
    three switches. *)
Definition zlib_room_call (on stored far : bool) (s : kept_state)
    (held : list bool) (piece : list Z) (room : nat)
  : option (rstop * kept_state * list bool * nat) :=
  room_call zlib_checks
    {| reads_on := on; stored_waits := stored; far_waits := far |}
    s held piece room.

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "pieces.ml" zlib_call zlib_call_z start zlib_room_call room_start
  zlib_call_f start_f zlib_room_call_f room_start_f.
