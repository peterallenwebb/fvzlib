(** * The client program, and the two transformations on it

    [client.c] is [inflate.c], read as zlib compiles it, with a [main]
    after it.  This file shows three things, each by computation.

    - [inflate] in the client is the function clightgen gives for
      [inflate.c] alone, and the structures are the same.
    - The removal of jumps and then the split of structure copies both
      apply to the whole of the client, and every variable of the result
      is within the reach of a pointer.
    - What they make of [inflate] is [f_inflate_split], the function the
      contracts of the spikes are proven for.

    What this does not show.  The client is one file that includes
    [inflate.c].  It is not [inflate.c] compiled apart and linked. *)
From compcert Require Import Coqlib AST Ctypes Clight Clightdefs Maps.
From Stdlib Require Import List ZArith.
From fvzlib.proofs.lib Require Import Jumps Copies Reach.
Require inflate_clight Made SplitMade client_clight.
Import ListNotations.

(** inflate in the client is inflate as inflate.c gives it. *)
Example inflate_same : client_clight.f_inflate = inflate_clight.f_inflate.
Proof. vm_compute. reflexivity. Qed.

Example composites_same :
  client_clight.composites = inflate_clight.composites.
Proof. vm_compute. reflexivity. Qed.

Definition code_shape : shape :=
  {| sh_struct := SplitMade._code;
     sh_f1 := inflate_clight._op; sh_f2 := inflate_clight._bits;
     sh_f3 := inflate_clight._val;
     sh_t1 := SplitMade._copy_op; sh_t2 := SplitMade._copy_bits;
     sh_t3 := SplitMade._copy_val |}.

Definition both : option Clight.program :=
  match remove_jumps_program
          [(inflate_clight._inflate, inflate_clight._inf_leave)]
          client_clight.prog with
  | Some tp1 => split_program code_shape [inflate_clight._inflate] tp1
  | None => None
  end.

Definition inflate_of (tp : Clight.program) : option function :=
  match find (fun d => Pos.eqb (fst d) inflate_clight._inflate) (prog_defs tp) with
  | Some (_, Gfun (Internal f)) => Some f
  | _ => None
  end.

Example both_apply :
  option_map (fun tp => (length (prog_defs tp), variables_within_reach tp)) both
  = Some (length (prog_defs client_clight.prog), true).
Proof. vm_compute. reflexivity. Qed.

Example inflate_is_split :
  match both with Some tp => inflate_of tp | None => None end
  = Some SplitMade.f_inflate_split.
Proof. vm_compute. reflexivity. Qed.
