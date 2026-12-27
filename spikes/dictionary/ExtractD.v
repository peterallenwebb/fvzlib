(** The function with a dictionary, written out as an OCaml program
    for the trial against zlib.  Nothing is proven from this file. *)
From Corelib Require Extraction.
From Stdlib Require Import ZArith List.
Require Import DWhole.
Require InflateStream.
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "dwhole.ml" dwhole_call set_dictionary dstart dadler.
