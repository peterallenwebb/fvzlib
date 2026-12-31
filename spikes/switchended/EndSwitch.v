(** * A [break] at the end of every [switch] of the named functions

    VST's rule for a [switch] lets its cases leave by [break], and gives
    no way out of a last case that runs off its end.  This
    transformation ends the last case of a [switch] with a [break],
    where that case does not already end by leaving, in the functions
    that are named.

    This file contains the transformation only.  That the program so
    changed behaves as the program written is proven in
    [EndSwitchSound.v]. *)

From compcert Require Import Coqlib AST Ctypes Clight.
From Stdlib Require Import List.
Import ListNotations.

(** Whether a statement ends by leaving: its last statement is a
    [break], a [return], a [continue] or a jump.  This is read off the
    text and may answer [false] for a statement that always leaves, as
    an [if] whose two arms both do.  A last case for which it answers
    [false] is given a [break]. *)
Fixpoint leaves (s : statement) : bool :=
  match s with
  | Sbreak | Scontinue | Sreturn _ | Sgoto _ => true
  | Ssequence _ b => leaves b
  | _ => false
  end.

(** A statement, with the last case of each [switch] in it ended. *)
Fixpoint end_stmt (s : statement) : statement :=
  match s with
  | Ssequence a b => Ssequence (end_stmt a) (end_stmt b)
  | Sifthenelse c a b => Sifthenelse c (end_stmt a) (end_stmt b)
  | Sloop a b => Sloop (end_stmt a) (end_stmt b)
  | Sswitch e ls => Sswitch e (end_cases ls)
  | Slabel l a => Slabel l (end_stmt a)
  | _ => s
  end
with end_cases (ls : labeled_statements) : labeled_statements :=
  match ls with
  | LSnil => LSnil
  | LScons c s rest =>
      match rest with
      | LSnil =>
          LScons c (if leaves s then end_stmt s
                    else Ssequence (end_stmt s) Sbreak) LSnil
      | LScons _ _ _ => LScons c (end_stmt s) (end_cases rest)
      end
  end.

Definition end_fun (f : function) : function :=
  {| fn_return := fn_return f;
     fn_callconv := fn_callconv f;
     fn_params := fn_params f;
     fn_vars := fn_vars f;
     fn_temps := fn_temps f;
     fn_body := end_stmt (fn_body f) |}.

Definition end_fundef (fd : Clight.fundef) : Clight.fundef :=
  match fd with
  | Internal f => Internal (end_fun f)
  | External _ _ _ _ => fd
  end.

(** [which] names the functions to change. *)
Definition end_globdef (which : list ident)
    (d : ident * globdef Clight.fundef type)
  : ident * globdef Clight.fundef type :=
  match d with
  | (id, Gfun fd) =>
      (id, Gfun (if in_dec ident_eq id which then end_fundef fd else fd))
  | (id, Gvar v) => d
  end.

(** The program with every [switch] of the named functions ended. *)
Definition end_program (which : list ident) (p : Clight.program)
  : Clight.program :=
  {| prog_defs := map (end_globdef which) (prog_defs p);
     prog_public := prog_public p;
     prog_main := prog_main p;
     prog_types := prog_types p;
     prog_comp_env := prog_comp_env p;
     prog_comp_env_eq := prog_comp_env_eq p |}.
