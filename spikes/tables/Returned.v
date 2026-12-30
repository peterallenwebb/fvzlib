(** What is returned fits.

    Enough.v shows that the loop does not stop for want of room, for the
    codes and roots inflate asks for.  This is the other side: whatever
    the list and the root, a table that is returned is no longer than
    the room, 852 entries for literals and lengths and 592 for
    distances; so the two together are at most 1,444, which is the room
    zlib's state has for both.  It is of the model only.  It does not
    say that the length is the count the search of Room.v bounds.

    The proofs are the collaborator's, from the review of 2026-12-30,
    as given. *)
From Stdlib Require Import List Bool ZArith Lia.
Require Import Table Single Filled Multi.
Open Scope Z_scope.

Lemma make_fits fuel ty lens work root mx :
  forall s t r, Z.of_nat (length (tbl s)) = used s ->
    too_much ty (used s) = false ->
    make fuel ty lens work root mx s = Built t r ->
    too_much ty (Z.of_nat (length t)) = false.
Proof.
  induction fuel as [|fuel IH]; intros s t r L B H; [discriminate|].
  cbn [make] in H.
  repeat match type of H with
  | (if ?c then _ else _) = _ => destruct c eqn:? in H
  end; try discriminate;
    try (eapply IH; [| |exact H]; cbn [tbl used];
            [rewrite ?set_at_length, ?length_app, fill_length, ?repeat_length,
                     ?Nat2Z.inj_add, ?nat_pow_Z, L; reflexivity |assumption]).
  all: injection H as <- <-;
       match goal with
       | |- context [length (if ?b then _ else _)] => destruct b
       end; rewrite ?set_at_length, fill_length, L; exact B.
Qed.

Theorem built_fits ty lens bits t r :
  inflate_table ty lens bits = Built t r ->
  too_much ty (Z.of_nat (length t)) = false.
Proof.
  unfold inflate_table. cbv zeta. intro H.
  destruct (max_from (counts lens) MAXBITS =? 0)%nat.
  - injection H as <- <-. destruct ty; reflexivity.
  - destruct (left_from (counts lens) 1 MAXBITS 1); [|discriminate].
    match type of H with context [if ?x then Invalid else _] => destruct x end; [discriminate|].
    match type of H with context [if ?x then Not_enough else _] => destruct x eqn:E end; [discriminate|].
    eapply make_fits; [| |exact H]; cbn [tbl used].
    + rewrite repeat_length. apply nat_pow_Z.
    + exact E.
Qed.

Theorem combined_size ll dl lb db lt dt lr dr :
  inflate_table LENS ll lb = Built lt lr ->
  inflate_table DISTS dl db = Built dt dr ->
  (length lt <= 852 /\ length dt <= 592 /\ length (lt ++ dt) <= 1444)%nat.
Proof.
  intros A B. apply built_fits in A, B.
  unfold too_much, ENOUGH_LENS, ENOUGH_DISTS in A, B.
  apply Z.ltb_ge in A, B. rewrite length_app. lia.
Qed.
