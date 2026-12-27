(** [uncompress2] as a program over the function, written out as an
    OCaml program for the trial against zlib's [uncompress2].  Nothing is
    proven from this file. *)
From Corelib Require Extraction.
From Stdlib Require Import ZArith List.
Require Import WholeUncompress.

Extraction Language OCaml.
Set Extraction Output Directory ".".
(* Of each library by itself, because the program is written with
   modules that stand for other files. *)
Separate Extraction uncompress2_fn.
