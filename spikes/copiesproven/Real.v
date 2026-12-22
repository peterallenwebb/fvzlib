(** * The real functions, held to the split that is proven

    [proofs/lib/Copies.v] is the split the theorem is about.  It checks
    more than the split the spikes have used, which is [split_function]
    of [../structcopies/Split.v].  This file shows that zlib's three
    functions pass those checks, and are the functions the proven split
    computes.

    Each result is computed by Rocq from the function clightgen gives,
    or from the one [../forwardjumps] makes of it.

    What this does not show.  No program that has [inflate] in it is
    taken through the theorem here.  The theorem is about a whole
    program, with a [main], and [inflate.c] has none. *)

From compcert Require Import Coqlib AST Ctypes Clight Clightdefs.
From Stdlib Require Import List ZArith.
From fvzlib.proofs.lib Require Import Jumps Copies Reach.
Require inflate_clight infback_clight inftrees_clight Made SplitMade.
Import ListNotations.

(** The structure, its fields, and the temporaries of
    [../structcopies]. *)
Definition code_shape : shape :=
  {| sh_struct := SplitMade._code;
     sh_f1 := inftrees_clight._op; sh_f2 := inftrees_clight._bits;
     sh_f3 := inftrees_clight._val;
     sh_t1 := SplitMade._copy_op; sh_t2 := SplitMade._copy_bits;
     sh_t3 := SplitMade._copy_val |}.

(** ** The shape of the structure, in each of the three files *)
Example shape_holds :
  (shape_ok code_shape (prog_comp_env inflate_clight.prog),
   shape_ok code_shape (prog_comp_env infback_clight.prog),
   shape_ok code_shape (prog_comp_env inftrees_clight.prog))
  = (true, true, true).
Proof. vm_compute. reflexivity. Qed.

(** ** The checks on each function, one by one

    The temporaries differ, none is a parameter, none is read, and every
    copy has a variable of the function on one side. *)
Definition checks (f : function) : list bool :=
  [carriers_distinct code_shape; carriers_not_params code_shape f;
   carriers_unread code_shape (fn_body f); copies_ok code_shape f (fn_body f)].

Example inflate_checks : checks Made.f_inflate_leave = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

Example back_checks :
  checks Made.f_inflateBack_leave = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

Example table_checks :
  checks inftrees_clight.f_inflate_table = [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

(** ** The proven split gives the functions the spikes use *)

(** [inflate], with its jumps removed first. *)
Example inflate_is_split :
  split_function code_shape Made.f_inflate_leave
  = Some SplitMade.f_inflate_split.
Proof. vm_compute. reflexivity. Qed.

Example back_is_split :
  split_function code_shape Made.f_inflateBack_leave
  = Some SplitMade.f_inflateBack_split.
Proof. vm_compute. reflexivity. Qed.

(** [inflate_table] has no jump. *)
Example table_is_split :
  split_function code_shape inftrees_clight.f_inflate_table
  = Some SplitMade.f_inflate_table_split.
Proof. vm_compute. reflexivity. Qed.

(** ** The two transformations, one after the other, on [inflate.c]

    The removal of jumps, and then the split, each applied to the whole
    of the file as a program with [inflate] the one function named. *)
Definition both : option Clight.program :=
  match remove_jumps_program
          [(inflate_clight._inflate, inflate_clight._inf_leave)]
          inflate_clight.prog with
  | Some tp1 => split_program code_shape [inflate_clight._inflate] tp1
  | None => None
  end.

(** The program has a function named [inflate] with as many temporaries
    as the split one. *)
Definition has_split_inflate (tp : Clight.program) : bool :=
  existsb (fun d => match d with
                    | (id, Gfun (Internal f)) =>
                        Pos.eqb id inflate_clight._inflate
                        && Nat.eqb (length (fn_temps f))
                             (length (fn_temps SplitMade.f_inflate_split))
                    | _ => false
                    end) (prog_defs tp).

(** Both apply.  The result keeps all 106 definitions, has the split
    [inflate] in it, and every variable of it is within the reach of a
    pointer. *)
Example both_apply :
  option_map (fun tp => (length (prog_defs tp), has_split_inflate tp,
                         variables_within_reach tp)) both
  = Some (106%nat, true, true).
Proof. vm_compute. reflexivity. Qed.
