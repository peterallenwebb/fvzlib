(** [adler32_z] as it is, with a buffer that is not empty: the contract
    of [Spec.v], proven by the script. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Bytes Adler32 Adler32Facts.
From fvzlib.api Require Import Adler32.
From fvzlib.api Require Adler32Facts.
From fvzlib.proofs.lib Require Import Ticks TickLogic.
From fvzlib.proofs.adler32 Require Import adler32_clight Bridge Model Steps
  Buffer Spec Contract Ticked CostContract EmptyBuffer.
From fvzlib.proofs.adler32 Require Import Verif VerifTicked.
Require Import Forms.

Abbreviation TICKS := false.
Abbreviation VPROG := Vprog.
Abbreviation FUNCTION := f_adler32_z.
Abbreviation SPEC := adler32_z_buffer_spec.

Load script_adler32_z_buffer.
