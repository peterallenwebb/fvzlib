(** * The pieces of [inflate]: the cases of its [switch], and the cleanup

    Each piece is a statement, taken out of the function by Rocq.  The
    function is [inflate] with its jumps removed and its structure
    copies split. *)

From compcert Require Import Coqlib AST Ctypes Clight Integers.
From Stdlib Require Import List ZArith.
Require Import Leave Made Split SplitMade.
Require Import inflate_clight.
Import ListNotations.
Local Open Scope Z_scope.

(** The cases of the first [switch] of a statement. *)
Fixpoint first_switch (s : statement) : option labeled_statements :=
  match s with
  | Ssequence a b =>
      match first_switch a with Some c => Some c | None => first_switch b end
  | Sifthenelse _ a b =>
      match first_switch a with Some c => Some c | None => first_switch b end
  | Sloop a b =>
      match first_switch a with Some c => Some c | None => first_switch b end
  | Sswitch _ cases => Some cases
  | _ => None
  end.

(** The statement of the case with a given number. *)
Fixpoint case_of (n : Z) (cases : labeled_statements) : option statement :=
  match cases with
  | LSnil => None
  | LScons (Some k) s rest => if Z.eqb k n then Some s else case_of n rest
  | LScons None _ rest => case_of n rest
  end.

(** The cases of the [switch] over the mode.  They are computed so that
    the names in them stay names, which VST needs. *)
Definition split_body : statement :=
  ltac:(let r := eval simpl in (fn_body f_inflate_split) in exact r).

Example split_body_is_the_body : fn_body f_inflate_split = split_body.
Proof. reflexivity. Qed.

Definition mode_cases : labeled_statements :=
  ltac:(let r := eval cbv beta iota zeta delta [first_switch split_body]
                 in (first_switch split_body) in
        lazymatch r with Some ?c => exact c end).

Ltac the_case n :=
  let r := eval cbv beta iota zeta delta
             [case_of mode_cases Z.eqb Pos.eqb]
           in (case_of n mode_cases) in
  lazymatch r with Some ?s => exact s end.

Definition case_type : statement := ltac:(the_case 16191).
Definition case_typedo : statement := ltac:(the_case 16192).
Definition case_stored : statement := ltac:(the_case 16193).
Definition case_copy_ : statement := ltac:(the_case 16194).
Definition case_copy : statement := ltac:(the_case 16195).
Definition case_check : statement := ltac:(the_case 16206).
Definition case_length : statement := ltac:(the_case 16207).
Definition case_done : statement := ltac:(the_case 16208).
Definition case_bad : statement := ltac:(the_case 16209).

(** The cleanup code: what is left of the case DONE after it sets the
    answer.  The case BAD is the same code after another answer. *)
Definition cleanup : statement :=
  ltac:(let r := eval cbv delta [case_done] in case_done in
        lazymatch r with Ssequence _ ?t => exact t end).

(** What each of the two cases does before it: it sets the answer. *)
Definition set_done : statement :=
  ltac:(let r := eval cbv delta [case_done] in case_done in
        lazymatch r with Ssequence ?a _ => exact a end).
Definition set_bad : statement :=
  ltac:(let r := eval cbv delta [case_bad] in case_bad in
        lazymatch r with Ssequence ?a _ => exact a end).

Lemma done_is : case_done = Ssequence set_done cleanup.
Proof. reflexivity. Qed.
Lemma bad_is : case_bad = Ssequence set_bad cleanup.
Proof. reflexivity. Qed.

(** The body of the loop that holds the [switch] over the mode: the first
    loop of the function with a [switch] in it. *)
Fixpoint switch_loop (s : statement) : option statement :=
  match s with
  | Ssequence a b =>
      match switch_loop a with Some c => Some c | None => switch_loop b end
  | Sifthenelse _ a b =>
      match switch_loop a with Some c => Some c | None => switch_loop b end
  | Sloop a _ =>
      match first_switch a with Some _ => Some a | None => None end
  | _ => None
  end.

Definition loop_body : statement :=
  ltac:(let r := eval cbv beta iota zeta delta
                   [switch_loop first_switch split_body]
                 in (switch_loop split_body) in
        lazymatch r with Some ?c => exact c end).

Example loop_body_has_the_switch : first_switch loop_body = Some mode_cases.
Proof. reflexivity. Qed.

(** How many statements each piece has.  The function has 5049. *)
Example sizes :
  map (count is_any)
      [case_type; case_typedo; case_stored; case_copy_; case_copy;
       case_check; case_length; case_done; case_bad; cleanup]
  = [99; 240; 222; 1; 115; 156; 133; 95; 95; 94].
Proof. vm_compute. reflexivity. Qed.

Example size_of_the_function :
  count is_any (fn_body f_inflate_split) = 5049.
Proof. vm_compute. reflexivity. Qed.

(** ** What runs when the mode is a given number

    The case with that number, and then the cases after it: a case that
    does not end by a [break] or a [return] runs on into the next. *)
Definition run_from (n : Z) : statement :=
  seq_of_labeled_statement (select_switch n mode_cases).

Lemma run_type : run_from 16191 = Ssequence case_type (run_from 16192).
Proof. reflexivity. Qed.
Lemma run_typedo : run_from 16192 = Ssequence case_typedo (run_from 16193).
Proof. reflexivity. Qed.
Lemma run_stored : run_from 16193 = Ssequence case_stored (run_from 16194).
Proof. reflexivity. Qed.
Lemma run_copy_ : run_from 16194 = Ssequence case_copy_ (run_from 16195).
Proof. reflexivity. Qed.
Lemma run_copy : run_from 16195 = Ssequence case_copy (run_from 16196).
Proof. reflexivity. Qed.
Lemma run_check : run_from 16206 = Ssequence case_check (run_from 16207).
Proof. reflexivity. Qed.
Lemma run_length : run_from 16207 = Ssequence case_length (run_from 16208).
Proof. reflexivity. Qed.
Lemma run_done : run_from 16208 = Ssequence case_done (run_from 16209).
Proof. reflexivity. Qed.
Lemma run_bad : run_from 16209 = Ssequence case_bad (run_from 16210).
Proof. reflexivity. Qed.
