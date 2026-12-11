(** [adler32_z] with ticks, with a buffer that is not empty: the contract
    of [VerifTicked.v], proven by the script. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Bytes Adler32 Adler32Facts.
From fvzlib.api Require Import Adler32.
From fvzlib.api Require Adler32Facts.
From fvzlib.proofs.lib Require Import Ticks TickLogic.
From fvzlib.proofs.adler32 Require Import adler32_clight Bridge Model Steps
  Buffer Spec Contract Ticked CostContract EmptyBuffer.
From fvzlib.proofs.adler32 Require Import Verif VerifTicked.
Require Import Forms.

Abbreviation TICKS := true.
Abbreviation VPROG := Vprog_ticks.
Abbreviation FUNCTION := f_adler32_z_ticked.
Abbreviation SPEC := adler32_z_buffer_ticked_spec.

Load script_adler32_z_buffer.
