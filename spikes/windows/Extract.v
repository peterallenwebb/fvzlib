(** The function with a window, written out as an OCaml program for the
    trial against zlib.  Nothing is proven from this file. *)
From Corelib Require Extraction.
From Stdlib Require Import ZArith List.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts.
Require Import Resume Items Timing Room Fast FastRoom Call ZCall
  Window WindowFast WindowCall WindowZ.
Import ListNotations.

(** The two switches of [Window.v], from two booleans. *)
Definition switches (next waiting : bool) : wrules :=
  {| next_call_looks := next; waiting_looked_at := waiting |}.

(** Raw Deflate, with a window of [W] bytes.  With both switches on it
    is the function as zlib does it. *)
Definition raw_call_w (next waiting : bool) (W : Z) :=
  call_wf zlib_checks as_zlib (switches next waiting) W true.

(** A zlib stream, with the window asked for: 0, or 8 to 15. *)
Definition zlib_call_w (next waiting : bool) (asked : Z) :=
  wrapped_call_w
    (fun W => call_wf zlib_checks as_zlib (switches next waiting) W true)
    data_wf asked.

Definition zlib_start_w
  : wrapped (C := with_window (C := shaped (K := fkept_w))) :=
  (ZHead [], (32768%Z, shaped_start_wf)).

Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "wpieces.ml" raw_call_w shaped_start_wf zlib_call_w zlib_start_w.
