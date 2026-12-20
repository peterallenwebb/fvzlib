(** * The largest case of the [switch]: the one that reads the code lengths *)

From compcert Require Import Coqlib AST Ctypes Clight Integers.
From Stdlib Require Import List ZArith.
Require Import Leave Made Split SplitMade.
Require Import inflate_clight.
Require Import Pieces.
Import ListNotations.
Local Open Scope Z_scope.

Definition case_codelens : statement := ltac:(the_case 16198).

Example size_of_the_largest : count is_any case_codelens = 671.
Proof. vm_compute. reflexivity. Qed.

Lemma run_codelens :
  run_from 16198 = Ssequence case_codelens (run_from 16199).
Proof. reflexivity. Qed.

(** What the case does where it needs a byte of input and there is none:
    the first copy of the cleanup code in it. *)
Definition leave_copy : statement :=
  ltac:(let r := eval cbv delta [case_codelens] in case_codelens in
        lazymatch r with
        | Ssequence
            (Sloop
               (Ssequence _
                  (Ssequence
                     (Sloop
                        (Ssequence Sskip
                           (Ssequence _
                              (Ssequence _
                                 (Sloop (Ssequence (Sifthenelse _ ?c _) _) _))))
                        _) _)) _) _ => exact c
        end).

Lemma leave_copy_is_the_cleanup : leave_copy = cleanup.
Proof. reflexivity. Qed.
