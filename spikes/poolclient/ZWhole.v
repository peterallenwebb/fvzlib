(** * The client, and the two transformations on it

    [client.c] is zlib's [inflate.c] and [zutil.c], read as zlib
    compiles them, the pool of [pool.h] and [poolstd.h], and a [main].
    This file shows four things, each by computation.

    - [inflate] in the client is the function clightgen gives for
      [inflate.c] alone, and the structures are the same: the pool
      declares none.
    - The removal of jumps and then the split of structure copies both
      apply to the whole of the client, and every variable of the
      result, the pool's array among them, is within the reach of a
      pointer.
    - What they make of [inflate] is [f_inflate_split], the function
      the contracts of the spikes are proven for.
    - The two functions of the pool are left as they were. *)
From compcert Require Import Coqlib AST Ctypes Clight Clightdefs Maps.
From Stdlib Require Import List ZArith.
From fvzlib.proofs.lib Require Import Jumps Copies Reach.
Require inflate_clight Made SplitMade.
Require prog_clight.
Import ListNotations.

Example inflate_same : prog_clight.f_inflate = inflate_clight.f_inflate.
Proof. vm_compute. reflexivity. Qed.

Example composites_same : prog_clight.composites = inflate_clight.composites.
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
          prog_clight.prog with
  | Some tp1 => split_program code_shape [inflate_clight._inflate] tp1
  | None => None
  end.

Definition function_of (id : ident) (tp : Clight.program) : option function :=
  match find (fun d => Pos.eqb (fst d) id) (prog_defs tp) with
  | Some (_, Gfun (Internal f)) => Some f
  | _ => None
  end.

Example both_apply :
  option_map (fun tp => (length (prog_defs tp), variables_within_reach tp)) both
  = Some (length (prog_defs prog_clight.prog), true).
Proof. vm_compute. reflexivity. Qed.

Example inflate_is_split :
  match both with Some tp => function_of inflate_clight._inflate tp | None => None end
  = Some SplitMade.f_inflate_split.
Proof. vm_compute. reflexivity. Qed.

Example pool_untouched :
  match both with
  | Some tp => (function_of prog_clight._my_alloc tp, function_of prog_clight._my_free tp)
  | None => (None, None)
  end
  = (Some prog_clight.f_my_alloc, Some prog_clight.f_my_free).
Proof. vm_compute. reflexivity. Qed.
