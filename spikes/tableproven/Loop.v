(** The pieces of [inflate_table], taken out of the function with its
    structure copies split. *)
From compcert Require Import Coqlib AST Ctypes Clight Integers.
From Stdlib Require Import List ZArith.
Require Import Leave Made Split SplitMade.
Require Import inftrees_clight.
Import ListNotations.
Local Open Scope Z_scope.

Definition split_body : statement :=
  ltac:(let r := eval simpl in (fn_body f_inflate_table_split) in exact r).

Example split_body_is_the_body : fn_body f_inflate_table_split = split_body.
Proof. reflexivity. Qed.

(** The loops of a statement that stand in its sequence, in order. *)
Fixpoint top_loops (s : statement) : list statement :=
  match s with
  | Ssequence a b => top_loops a ++ top_loops b
  | Sloop _ _ => [s]
  | _ => []
  end.

Definition loops : list statement :=
  ltac:(let r := eval cbv beta iota zeta delta [top_loops split_body app]
                 in (top_loops split_body) in exact r).

(** Eight, and the loop that makes the entries is the last. *)
Example eight_loops : length loops = 8%nat.
Proof. reflexivity. Qed.

Definition main_loop : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [loops nth]
                 in (nth 7 loops Sskip) in exact r).

Definition main_body : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [main_loop]
                 in (match main_loop with Sloop a _ => a | _ => Sskip end)
        in exact r).
