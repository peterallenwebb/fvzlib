(** The body of the loop that makes the entries, cut in four; what
    follows the loop; and what stands before it. *)
From compcert Require Import Coqlib AST Ctypes Clight Integers.
From Stdlib Require Import List ZArith.
Require Import Loop.

Fixpoint with_tail (n : nat) (s more : statement) : statement :=
  match n, s with
  | O, _ => more
  | S n', Ssequence a b => Ssequence a (with_tail n' b more)
  | _, _ => s
  end.

Fixpoint tail_at (n : nat) (s : statement) : statement :=
  match n, s with
  | O, _ => s
  | S n', Ssequence _ b => tail_at n' b
  | _, _ => Sskip
  end.

(** Make the entry and write it in each of its places. *)
Definition part_a (more : statement) : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [with_tail main_body]
                 in (with_tail 7 main_body more) in exact r).
Definition rest_a : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [tail_at main_body]
                 in (tail_at 7 main_body) in exact r).
(** "backwards increment the len-bit code huff". *)
Definition part_b (more : statement) : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [with_tail rest_a]
                 in (with_tail 3 rest_a more) in exact r).
Definition rest_b : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [tail_at rest_a]
                 in (tail_at 3 rest_a) in exact r).
(** "go to next symbol, update count, len". *)
Definition part_c (more : statement) : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [with_tail rest_b]
                 in (with_tail 2 rest_b more) in exact r).
(** "create new sub-table if needed". *)
Definition part_d : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [tail_at rest_b]
                 in (tail_at 2 rest_b) in exact r).

Example the_parts : main_body = part_a (part_b (part_c part_d)).
Proof. reflexivity. Qed.

(** After the loop: the marker entry of an incomplete code, and the
    values returned. *)
Definition the_tail_stmt : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [tail_at split_body]
                 in (tail_at 29 split_body) in exact r).
(** From the choice of the tables of base values to the first check of
    the room. *)
Definition set_up (more : statement) : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [with_tail tail_at split_body]
                 in (with_tail 11 (tail_at 17 split_body) more) in exact r).
Example from_set_up :
  tail_at 17 split_body = set_up (Ssequence main_loop the_tail_stmt).
Proof. reflexivity. Qed.

(** The choice of the tables of base values, and what follows it up to
    the first check of the room. *)
Definition the_switch : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [set_up]
                 in (match set_up Sskip with Ssequence a _ => a | _ => Sskip end)
        in exact r).
Definition set_rest (more : statement) : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [with_tail tail_at split_body]
                 in (with_tail 10 (tail_at 18 split_body) more) in exact r).
Example set_up_is more : set_up more = Ssequence the_switch (set_rest more).
Proof. reflexivity. Qed.

(** The same choice with a [break] at the end of its last case.  VST's
    rule for a [switch] gives no way out of a last case that runs off
    its end. *)
Fixpoint end_cases (ls : labeled_statements) : labeled_statements :=
  match ls with
  | LSnil => LSnil
  | LScons l s LSnil => LScons l (Ssequence s Sbreak) LSnil
  | LScons l s rest => LScons l s (end_cases rest)
  end.
Definition the_switch_ended : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [the_switch end_cases]
                 in (match the_switch with
                     | Sswitch e ls => Sswitch e (end_cases ls)
                     | s => s
                     end)
        in exact r).
