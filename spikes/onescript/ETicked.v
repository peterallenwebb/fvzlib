(** [adler32_combine] with ticks: proven by the script. *)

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

Abbreviation TICKS := true.
Abbreviation VPROG := Vprog_ticks.
Abbreviation GPROG :=
  [combine_internal_ticked_spec; adler32_combine_ticked_funspec].
Abbreviation FUNCTION := f_adler32_combine_ticked.
Abbreviation SPEC := adler32_combine_ticked_funspec.

Load script_combine_exported.
