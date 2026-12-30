(** What an entry of a table means to inflate, and what it is for a
    lookup to give what the specification reads. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode.
Require Import Table.
Import ListNotations.
Open Scope Z_scope.

Inductive meaning : Type :=
| Literal (v : Z)
| End_block
| Invalid_code
| Base (v extra : Z).

Definition means (e : entry) : meaning :=
  match e with
  | (op, _, val) =>
      if op =? 0 then Literal val
      else if Z.testbit op 5 then End_block
      else if Z.testbit op 6 then Invalid_code
      else Base val (Z.land op 15)
  end.

Definition meaning_eqb (a b : meaning) : bool :=
  match a, b with
  | Literal v, Literal w => v =? w
  | End_block, End_block => true
  | Invalid_code, Invalid_code => true
  | Base v x, Base w y => (v =? w) && (x =? y)
  | _, _ => false
  end.

Lemma meaning_eqb_eq a b : meaning_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn; try discriminate; auto.
  - intro H. apply Z.eqb_eq in H. now subst.
  - intro H. apply andb_prop in H. destruct H as [H1 H2].
    apply Z.eqb_eq in H1, H2. now subst.
Qed.

(** ** What a lookup is to give

    [agrees ty codes t root bits]: the lookup in the table gives what
    the specification's reading of a symbol gives.  Where that reads a
    symbol, the lookup finds an entry that means what the entry made
    for the symbol means, and takes the code's bits.  Where that wants
    more bits, so does the lookup.  The specification never calls the
    bits bad: these codes are complete. *)
Definition agrees (ty : codetype) (codes : list (nat * option (list bool)))
    (t : table) (root : nat) (bits : list bool) : Prop :=
  match read_symbol codes bits with
  | Ok (s, rest) =>
      exists e, look t root bits = Found e (length bits - length rest) rest
                /\ means e = means (entry_for ty s 0)
  | Short => look t root bits = More
  | Bad => False
  end.
