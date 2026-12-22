(** * The real functions, held to the removal that is proven

    [proofs/lib/Jumps.v] is the removal the theorem is about.  It checks
    two things more than the removal the spikes have used, which is
    [transform_function'] of [../forwardjumps/Leave.v].  This file shows
    that the functions the spikes are about pass those checks, and are
    the functions the proven removal computes.

    Each result is computed by Rocq from the function clightgen gives.

    What this does not show.  No program that has [inflate] in it is
    taken through the theorem here.  The theorem is about a whole
    program, with a [main], and [inflate.c] has none. *)

From compcert Require Import Coqlib AST Ctypes Clight.
From Stdlib Require Import List ZArith.
From fvzlib.proofs.lib Require Import Jumps.
Require inflate_clight infback_clight inffast_clight Made.
Import ListNotations.

(** ** [inflate] *)

(** The proven removal gives the function that [../forwardjumps] made,
    which every later spike starts from. *)
Example inflate_is_removed :
  remove_jumps inflate_clight._inf_leave inflate_clight.f_inflate
  = Some Made.f_inflate_leave.
Proof. vm_compute. reflexivity. Qed.

(** The four checks, one by one: the code at the label is closed, it
    returns on every path, no statement before the label has a label of
    that name in it, and no jump is left. *)
Definition checks (L : label) (f : function) : option (list bool) :=
  match find_tail L (fn_body f) with
  | Some tail =>
      Some [closed tail; always_returns tail; label_first L (fn_body f);
            goto_free (drop_label L (subst_goto L tail (fn_body f)))]
  | None => None
  end.

Example inflate_checks :
  checks inflate_clight._inf_leave inflate_clight.f_inflate
  = Some [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

(** Whether a statement follows the labelled one.  It does. *)
Definition more_after_label (L : label) (f : function) : option bool :=
  option_map (fun x => match snd x with Some _ => true | None => false end)
             (label_parts L (fn_body f)).

Example inflate_label : more_after_label inflate_clight._inf_leave
                          inflate_clight.f_inflate = Some true.
Proof. vm_compute. reflexivity. Qed.

(** The removal applies to the whole of [inflate.c] as a program, with
    [inflate] the one function named.  It keeps all 106 definitions, and
    [inflate] in it is the function above. *)
Definition inflate_unit_removed : option Clight.program :=
  remove_jumps_program [(inflate_clight._inflate, inflate_clight._inf_leave)]
    inflate_clight.prog.

Example inflate_unit :
  option_map (fun tp => length (prog_defs tp)) inflate_unit_removed
  = Some 106%nat /\
  length (prog_defs inflate_clight.prog) = 106%nat.
Proof. split; vm_compute; reflexivity. Qed.

Example inflate_in_unit :
  option_map
    (fun tp =>
       existsb (fun d => match d with
                         | (id, Gfun (Internal f)) =>
                             Pos.eqb id inflate_clight._inflate
                             && Nat.eqb (length (fn_temps f))
                                        (length (fn_temps Made.f_inflate_leave))
                             && goto_free (fn_body f)
                         | _ => false
                         end) (prog_defs tp))
    inflate_unit_removed
  = Some true.
Proof. vm_compute. reflexivity. Qed.

(** ** [inflateBack] *)

Example back_is_removed :
  remove_jumps infback_clight._inf_leave infback_clight.f_inflateBack
  = Some Made.f_inflateBack_leave.
Proof. vm_compute. reflexivity. Qed.

Example back_checks :
  checks infback_clight._inf_leave infback_clight.f_inflateBack
  = Some [true; true; true; true].
Proof. vm_compute. reflexivity. Qed.

Example back_label : more_after_label infback_clight._inf_leave
                       infback_clight.f_inflateBack = Some true.
Proof. vm_compute. reflexivity. Qed.

(** ** [inflate_fast]

    Its two labels are inside loops and its two jumps go backward.  The
    removal refuses it for either label, as the one before it did.  It
    is for the removal of backward jumps, which has no theorem. *)
Example fast_refused :
  (remove_jumps inffast_clight._dolen inffast_clight.f_inflate_fast,
   remove_jumps inffast_clight._dodist inffast_clight.f_inflate_fast)
  = (None, None).
Proof. vm_compute. reflexivity. Qed.
