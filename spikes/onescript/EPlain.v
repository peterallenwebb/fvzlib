(** [adler32_combine] as it is: proven by the script. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Bytes Adler32 Adler32Facts.
From fvzlib.api Require Import Adler32.
From fvzlib.api Require Adler32Facts.
From fvzlib.proofs.lib Require Import Ticks TickLogic.
From fvzlib.proofs.adler32 Require Import adler32_clight Bridge Model Spec
  Contract Ticked CostContract.
(* Last, so that its tactics are the ones in force. *)
From fvzlib.proofs.adler32 Require Import Combine.
Require Import Forms.

Abbreviation TICKS := false.
Abbreviation VPROG := Vprog.
Abbreviation GPROG :=
  [combine_internal_spec; adler32_combine_funspec].
Abbreviation FUNCTION := f_adler32_combine.
Abbreviation SPEC := adler32_combine_funspec.

Load script_combine_exported.
