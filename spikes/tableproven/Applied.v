(** * The function with its [switch] ended is the transformation's

    [Ended.v] writes the function with a [break] at the end of its
    [switch] by hand.  It is what the transformation of
    [../switchended] makes of zlib's function with its structure copies
    split.  That transformation is proven there to keep the behaviour
    of a whole program. *)

From compcert Require Import Coqlib AST Ctypes Clight.
Require Import SplitMade.
Require Import Ended.
Require Import EndSwitch.

Example ended_is_the_transformation :
  end_fun SplitMade.f_inflate_table_split = Ended.f_inflate_table_ended.
Proof. vm_compute. reflexivity. Qed.
