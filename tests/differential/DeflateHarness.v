(** * Deflate: the reference decoder against zlib, case by case

    This file is test code.  It is not part of any layer and nothing is
    proven from it.

    [tools/deflate_differential.py] gives a fixed set of inputs to the
    real zlib and to puff, and writes a generated file, [DeflateCases.v],
    with each input and what the decoder of
    [spec/format/DeflateDecode.v] must answer for the three to agree.
    That file ends with

      Example all_agree : failures cases = [].
      Proof. vm_cast_no_check (eq_refl (@nil Z)). Qed.

    So Rocq itself runs the decoder on each input.  The decoder is not
    extracted or translated.  The evaluation is done by Rocq's virtual
    machine when the kernel checks the proof at [Qed].

    The inputs are held in primitive strings, as in [Adler32Harness.v],
    whose reader of hexadecimal is used here. *)

From Stdlib Require Import ZArith List Uint63 PrimString.
From fvzlib.format Require Import Bytes Deflate DeflateDecode.
From fvzlib.tests.differential Require Import Adler32Harness.
Import ListNotations.
Local Open Scope Z_scope.

(** ** What a case asks of the decoder *)

Inductive wanted : Type :=
| Decodes (data : string) (used : Z)
    (** [Decoded], with this data, written in hexadecimal, and this many
        bytes of input used *)
| Stops     (** [Incomplete] *)
| Rejects   (** [Invalid] *)
| Fails.    (** [Invalid] or [Incomplete], either *)

(** An input, written in hexadecimal, and what is wanted. *)
Definition case : Type := string * wanted.

Fixpoint same (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && same a' b'
  | _, _ => false
  end.

Definition meets (c : case) : bool :=
  match inflate (bytes_of_hex (fst c)), snd c with
  | Decoded data used, Decodes data' used' =>
      same data (bytes_of_hex data') && (Z.of_nat used =? used')
  | Incomplete, Stops => true
  | Incomplete, Fails => true
  | Invalid, Rejects => true
  | Invalid, Fails => true
  | _, _ => false
  end.

(** The positions, counted from 0, of the cases that are not met. *)
Fixpoint failures_from (position : Z) (cases : list case) : list Z :=
  match cases with
  | [] => []
  | c :: rest =>
      if meets c then failures_from (position + 1) rest
      else position :: failures_from (position + 1) rest
  end.

Definition failures (cases : list case) : list Z := failures_from 0 cases.

(** ** What the decoder answers

    For the report, and to tell [Invalid] from [Incomplete] where a case
    accepts either: 0 for [Decoded], 1 for [Invalid], 2 for
    [Incomplete]. *)
Definition answer (c : case) : Z :=
  match inflate (bytes_of_hex (fst c)) with
  | Decoded _ _ => 0
  | Invalid => 1
  | Incomplete => 2
  end.

Definition answers (cases : list case) : list Z := map answer cases.

(** ** The harness on a few cases *)

Local Open Scope pstring_scope.

Example meets_decoded : meets ("4b0400", Decodes "61" 3) = true.
Proof. vm_compute. reflexivity. Qed.

Example meets_bytes_after : meets ("4b0400010203", Decodes "61" 3) = true.
Proof. vm_compute. reflexivity. Qed.

Example other_data_is_not_met : meets ("4b0400", Decodes "62" 3) = false.
Proof. vm_compute. reflexivity. Qed.

Example other_count_is_not_met : meets ("4b0400", Decodes "61" 2) = false.
Proof. vm_compute. reflexivity. Qed.

Example more_data_is_not_met : meets ("4b0400", Decodes "6161" 3) = false.
Proof. vm_compute. reflexivity. Qed.

Example decoded_does_not_fail : meets ("4b0400", Fails) = false.
Proof. vm_compute. reflexivity. Qed.

Example meets_invalid :
  meets ("07", Rejects) = true /\ meets ("07", Fails) = true /\
  meets ("07", Stops) = false /\ meets ("07", Decodes "" 1) = false.
Proof. vm_compute. repeat split. Qed.

Example meets_incomplete :
  meets ("4b", Stops) = true /\ meets ("4b", Fails) = true /\
  meets ("4b", Rejects) = false /\ meets ("", Stops) = true.
Proof. vm_compute. repeat split. Qed.

Example failures_example :
  failures [("4b0400", Decodes "61" 3); ("07", Stops); ("4b", Stops);
            ("4b", Rejects)] = [1; 3].
Proof. vm_compute. reflexivity. Qed.

Example answers_example : answers [("4b0400", Fails); ("07", Fails);
                                   ("4b", Fails)] = [0; 1; 2].
Proof. vm_compute. reflexivity. Qed.
