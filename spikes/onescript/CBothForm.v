(** * The internal combine function with its guard and with ticks

    No proof in [proofs/adler32] is about this form.  It is made here by
    adding ticks to the guarded function, with the instrumentation of
    [proofs/lib/Ticks.v].  It is the form that a function of inflate
    would be proven in, if one proof were to carry both the cost and the
    arithmetic that VST does not check. *)

From compcert Require Import Coqlib Integers AST Ctypes Clight Clightdefs.
From fvzlib.proofs.lib Require Import Ticks Guard.
From fvzlib.proofs.adler32 Require Import adler32_clight Ticked CombineGuarded.

Definition f_adler32_combine__both : function :=
  ltac:(instrument f_adler32_combine__guarded).

(** It is what the instrumentation gives. *)
Example both_is_the_instrumentation :
  f_adler32_combine__both = instrument_function f_adler32_combine__guarded.
Proof. reflexivity. Qed.

(** Removing the ticks gives back the guarded function, and removing the
    guards from that gives back the original. *)
Example erase_ticks_of_both :
  erase_ticks (fn_body f_adler32_combine__both)
  = fn_body f_adler32_combine__guarded.
Proof. reflexivity. Qed.
Example erase_guards_then :
  erase_guards (erase_ticks (fn_body f_adler32_combine__both))
  = fn_body f_adler32_combine_.
Proof. vm_compute. reflexivity. Qed.
