(** * The client that asks for two tables in one array, and the two transformations on it

    [readtwo.c] is [inftrees.c], read as zlib compiles it, with a [main]
    after it.  This file shows four things, each by computation.

    - [inflate_table] in the client is the function clightgen gives for
      [inftrees.c] alone, and the structures are the same.
    - The split of structure copies and then the [break] at the end of
      the [switch] both apply to the whole of the client, and keep all
      its definitions.
    - What they make of [inflate_table] is [f_inflate_table_ended], the
      function [../tableproven/WholeEnded.v] proves for every kind of
      code.
    - Every variable of the client with its copies split is within the
      reach of a pointer, which the theorem about copies asks.

    What this does not show.  The client is one file that includes
    [inftrees.c].  It is not [inftrees.c] compiled apart and linked. *)
From compcert Require Import Coqlib AST Ctypes Clight Clightdefs Maps.
From Stdlib Require Import List ZArith.
From fvzlib.proofs.lib Require Import Copies Reach.
Require inftrees_clight SplitMade Ended readtwo_clight.
Require Import EndSwitch.
Import ListNotations.

Example table_same :
  readtwo_clight.f_inflate_table = inftrees_clight.f_inflate_table.
Proof. vm_compute. reflexivity. Qed.

Example composites_same :
  readtwo_clight.composites = inftrees_clight.composites.
Proof. vm_compute. reflexivity. Qed.

Definition code_shape : shape :=
  {| sh_struct := SplitMade._code;
     sh_f1 := inftrees_clight._op; sh_f2 := inftrees_clight._bits;
     sh_f3 := inftrees_clight._val;
     sh_t1 := SplitMade._copy_op; sh_t2 := SplitMade._copy_bits;
     sh_t3 := SplitMade._copy_val |}.

Definition both : option Clight.program :=
  option_map (end_program [inftrees_clight._inflate_table])
    (split_program code_shape [inftrees_clight._inflate_table]
       readtwo_clight.prog).

Definition table_of (tp : Clight.program) : option function :=
  match find (fun d => Pos.eqb (fst d) inftrees_clight._inflate_table) (prog_defs tp) with
  | Some (_, Gfun (Internal f)) => Some f
  | _ => None
  end.

Example both_apply :
  option_map (fun tp => (length (prog_defs tp), variables_within_reach tp)) both
  = Some (length (prog_defs readtwo_clight.prog), true).
Proof. vm_compute. reflexivity. Qed.

Example table_is_ended :
  match both with Some tp => table_of tp | None => None end
  = Some Ended.f_inflate_table_ended.
Proof. vm_compute. reflexivity. Qed.

(** The split alone, which the theorem about copies is used on. *)
Definition split_only : option Clight.program :=
  split_program code_shape [inftrees_clight._inflate_table]
    readtwo_clight.prog.

Example split_within_reach :
  option_map variables_within_reach split_only = Some true.
Proof. vm_compute. reflexivity. Qed.
