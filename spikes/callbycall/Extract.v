(** The whole call with any window, written out as an OCaml program for
    the test against zlib.  Nothing is proven from this file. *)
From Corelib Require Extraction.
From Stdlib Require Import ZArith List.
Require Import Whole AnyWindow.
Require InflateStream.

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "anywindow.ml" any_call start_any window_bytes window_made.
