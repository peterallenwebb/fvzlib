(** * A prefix code as a binary tree (Layer 1)

    RFC 1951, section 3.2.1, defines a prefix code by a tree:

    "We define a prefix code in terms of a binary tree in which the two
    edges descending from each non-leaf node are labeled 0 and 1 and in
    which the leaf nodes correspond one-for-one with (are labeled with)
    the symbols of the alphabet; then the code for a symbol is the
    sequence of 0's and 1's on the edges leading from the root to the leaf
    labeled with that symbol."

    This file writes that sentence down as it stands.

    [Deflate.v] has no tree.  It gives each symbol the code that the
    algorithm of section 3.2.2 computes from the list of code lengths.
    Nothing in [Deflate.v] depends on this file, so a mistake here cannot
    change which bytes are a stream.  What rests on this file is the
    meaning of one theorem, [full_code_is_a_tree] in [PrefixTreeFacts.v]:
    the codes of a full list of lengths are the codes of such a tree.

    This file may depend on the Rocq standard library only. *)

From Stdlib Require Import List.
Import ListNotations.

(** "a binary tree in which the two edges descending from each non-leaf
    node are labeled 0 and 1".  A node that is not a leaf has exactly two
    edges below it.  The first is the one labeled 0.  A leaf is labeled
    with a symbol, which is a number, as in [Deflate.v]. *)
Inductive tree : Type :=
| Leaf (symbol : nat)
| Node (zero one : tree).

(** "the code for a symbol is the sequence of 0's and 1's on the edges
    leading from the root to the leaf labeled with that symbol".

    [tree_code t s bits]: the edges labeled [bits] lead from the root of
    [t] to a leaf labeled [s].  A bit is a [bool], and [true] is 1, as in
    [Deflate.v]. *)
Inductive tree_code : tree -> nat -> list bool -> Prop :=
| code_leaf (s : nat) :
    tree_code (Leaf s) s []
| code_zero (zero one : tree) (s : nat) (bits : list bool) :
    tree_code zero s bits -> tree_code (Node zero one) s (false :: bits)
| code_one (zero one : tree) (s : nat) (bits : list bool) :
    tree_code one s bits -> tree_code (Node zero one) s (true :: bits).

(** The labels of the leaves, from the side of the edges labeled 0. *)
Fixpoint labels (t : tree) : list nat :=
  match t with
  | Leaf s => [s]
  | Node zero one => labels zero ++ labels one
  end.

(** "the leaf nodes correspond one-for-one with (are labeled with) the
    symbols of the alphabet".  No two leaves have the same label, and the
    labels are exactly the symbols of the alphabet. *)
Definition tree_for (alphabet : nat -> Prop) (t : tree) : Prop :=
  NoDup (labels t) /\ forall s, In s (labels t) <-> alphabet s.
