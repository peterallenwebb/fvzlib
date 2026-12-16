(** * The transformation, run on [inflate_fast]

    Each result here is computed by Rocq from the function that clightgen
    gives, and checked when this file is compiled. *)

From compcert Require Import Coqlib AST Integers Ctypes Clight Clightdefs.
From Stdlib Require Import List ZArith String.
Require Import GotoElim Leave Made Loopify.
Require Import inffast_clight.
Import ListNotations.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

(** The two flags: one for each label. *)
Definition _leave_dist : ident := $"leave_dist".
Definition _leave_len : ident := $"leave_len".

(** ** Before *)

(** The code at each label: statements, jumps, labels, loops, loops that
    run once, [switch]es, returns, calls.  The code at [dolen] holds the
    code at [dodist]. *)
Example code_at_labels :
  (map census (code_at _dolen (fn_body f_inflate_fast)),
   map census (code_at _dodist (fn_body f_inflate_fast)))
  = ([[248; 2; 1; 6; 0; 0; 0; 0]], [[197; 1; 0; 6; 0; 0; 0; 0]]).
Proof. vm_compute. reflexivity. Qed.

(** ** The order

    The label inside goes first.  The other order is refused: the code
    at [dolen] would hold a label. *)
Example outer_first_refused :
  loop_ok _dolen _leave_len f_inflate_fast = false.
Proof. vm_compute. reflexivity. Qed.

Example inner_first_ok :
  loop_ok _dodist _leave_dist f_inflate_fast = true.
Proof. vm_compute. reflexivity. Qed.

(** [inflate_fast] with the jump to [dodist] made into a loop.  It is
    computed so that the names in it stay names, which VST needs. *)
Definition f_inflate_fast_dist : function :=
  ltac:(let r := eval cbv beta iota zeta delta
            [loop_function loop_at loop_at_cases made inside inside_cases
             set_flag Pos.eqb _dolen _dodist f_inflate_fast
             fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
          in (loop_function _dodist _leave_dist f_inflate_fast) in
        exact r).

Example made_dist :
  loop_function _dodist _leave_dist f_inflate_fast = f_inflate_fast_dist.
Proof. vm_compute. reflexivity. Qed.

Example then_outer_ok :
  loop_ok _dolen _leave_len f_inflate_fast_dist = true.
Proof. vm_compute. reflexivity. Qed.

(** [inflate_fast] with both jumps made into loops. *)
Definition f_inflate_fast_loops : function :=
  ltac:(let r := eval cbv beta iota zeta delta
            [loop_function loop_at loop_at_cases made inside inside_cases
             set_flag Pos.eqb _dolen _dodist f_inflate_fast_dist
             fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
          in (loop_function _dolen _leave_len f_inflate_fast_dist) in
        exact r).

Example made_loops :
  loop_function _dolen _leave_len
    (loop_function _dodist _leave_dist f_inflate_fast)
  = f_inflate_fast_loops.
Proof. vm_compute. reflexivity. Qed.

(** ** After *)

(** No jump and no label is left, and there are two more loops.  The
    statements: two labels fewer, seven more for each new loop, and one
    more for each of five flagged breaks.  308 - 2 + 14 + 5 = 325. *)
Example fast_after :
  (census (fn_body f_inflate_fast),
   census (fn_body f_inflate_fast_loops))
  = ([308; 2; 2; 7; 0; 0; 1; 0], [325; 0; 0; 9; 0; 0; 1; 0]).
Proof. vm_compute. reflexivity. Qed.

Example fast_no_jump :
  (goto_free (fn_body f_inflate_fast_loops),
   label_free (fn_body f_inflate_fast_loops)) = (true, true).
Proof. vm_compute. reflexivity. Qed.

(** How often each flag is set, to 0 and to 1.  The code at [dodist] had
    two breaks that would leave it.  The code at [dolen] had four: those
    two, which now leave by the test of the first flag, and two more. *)
Definition sets (flag : ident) (n : Z) (s : statement) : Z :=
  match s with
  | Sset i (Econst_int v _) =>
      if Pos.eqb i flag && Z.eqb (Int.unsigned v) n then 1 else 0
  | _ => 0
  end.

Example flags_set :
  (count (sets _leave_dist 0) (fn_body f_inflate_fast_loops),
   count (sets _leave_dist 1) (fn_body f_inflate_fast_loops),
   count (sets _leave_len 0) (fn_body f_inflate_fast_loops),
   count (sets _leave_len 1) (fn_body f_inflate_fast_loops))
  = (1, 2, 1, 3).
Proof. vm_compute. reflexivity. Qed.

(** The breaks and the [continue]s, before and after. *)
Example breaks_and_continues :
  (count is_break (fn_body f_inflate_fast),
   count is_continue (fn_body f_inflate_fast),
   count is_break (fn_body f_inflate_fast_loops),
   count is_continue (fn_body f_inflate_fast_loops))
  = (11, 0, 15, 2).
Proof. vm_compute. reflexivity. Qed.

(** The two flags are new names, and the function has two more
    temporaries. *)
Example flags_are_fresh :
  (fresh _leave_dist f_inflate_fast, fresh _leave_len f_inflate_fast_dist,
   Zlength (fn_temps f_inflate_fast), Zlength (fn_temps f_inflate_fast_loops))
  = (true, true, 101, 103).
Proof. vm_compute. reflexivity. Qed.
