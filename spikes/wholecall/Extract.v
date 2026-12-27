(** The whole call, written out as an OCaml program for the trial
    against zlib.  Nothing is proven from this file. *)
From Corelib Require Extraction.
From Stdlib Require Import ZArith List.
Require Import Whole.
Require InflateStream.

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "wholecall.ml" whole_call start.
