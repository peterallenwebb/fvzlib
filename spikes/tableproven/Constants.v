(** * The program's own constant tables hold the model's values

    The contract of [inflate_table] asks for memory at [lbase] and
    [lext], or at [dbase] and [dext], that holds the model's tables of
    base values and extra bits.  Here the translated program is
    computed to give its four tables those values to begin with, to
    mark them constant, and to have them among its definitions.

    Nothing here is about memory at the time of a call.  That is for a
    proof of a whole program. *)
From compcert Require Import Coqlib Integers AST Ctypes Clight.
From Stdlib Require Import List ZArith.
Require Import inftrees_clight.
Require Table.
Import ListNotations.

Definition as_init (l : list Z) : list init_data :=
  map (fun z => Init_int16 (Int.repr z)) l.

Example lbase_is : gvar_init v_lbase = as_init Table.lbase.
Proof. reflexivity. Qed.
Example lext_is : gvar_init v_lext = as_init Table.lext.
Proof. reflexivity. Qed.
Example dbase_is : gvar_init v_dbase = as_init Table.dbase.
Proof. reflexivity. Qed.
Example dext_is : gvar_init v_dext = as_init Table.dext.
Proof. reflexivity. Qed.

Example the_four_are_constant :
  map (@gvar_readonly type) [v_lbase; v_lext; v_dbase; v_dext]
  = [true; true; true; true]
  /\ map (@gvar_volatile type) [v_lbase; v_lext; v_dbase; v_dext]
     = [false; false; false; false].
Proof. split; reflexivity. Qed.

Example the_four_are_the_programs :
  In (_lbase, Gvar v_lbase) (prog_defs prog) /\
  In (_lext, Gvar v_lext) (prog_defs prog) /\
  In (_dbase, Gvar v_dbase) (prog_defs prog) /\
  In (_dext, Gvar v_dext) (prog_defs prog).
Proof. vm_compute. tauto. Qed.
