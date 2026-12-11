(** The internal combine function with ticks: proven by the script. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Bytes Adler32 Adler32Facts.
From fvzlib.api Require Import Adler32.
From fvzlib.api Require Adler32Facts.
From fvzlib.proofs.lib Require Import Census Guard Ticks TickLogic.
From fvzlib.proofs.adler32 Require Import adler32_clight Bridge Model Spec
  Contract Ticked CostContract CombineGuarded.
(* Last, so that its tactics are the ones in force. *)
From fvzlib.proofs.adler32 Require Import Combine.
Require Import Forms.

Abbreviation TICKS := true.
Abbreviation GUARDS := false.
Abbreviation VPROG := Vprog_ticks.
Abbreviation GPROG := (@nil (ident * funspec)).
Abbreviation FUNCTION := f_adler32_combine__ticked.
Abbreviation SPEC := combine_internal_ticked_spec.

Load script_combine_internal.
