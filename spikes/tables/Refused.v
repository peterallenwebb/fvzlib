(** The lists that are refused, said without the function.

    `refused` is the predicate of the scratch proof about zlib's C: no
    code is not refused; an over-subscribed list is; an incomplete one
    is, unless it is one code of one bit for literals and lengths or
    for distances.  `refusal_exact` shows it picks out exactly the
    lists the model answers Invalid for, at any root.  A proof about
    the C that is stated with `refused` is so stated of the model.

    The proof is the collaborator's, from the review of 2026-12-30, as
    given. *)
From Stdlib Require Import List Bool ZArith Lia.
Require Import Table Accepts.
Open Scope Z_scope.
Definition refused (ty : Table.codetype) (lens : list nat) : Prop :=
  let count := Table.counts lens in
  let max := Table.max_from count 15 in
  max <> 0%nat /\
  (Table.left_from count 1 15 1 = None \/
   exists lft, Table.left_from count 1 15 1 = Some lft /\ 0 < lft /\
               (ty = Table.CODES \/ max <> 1%nat)).


Theorem refusal_exact ty lens bits :
  refused ty lens <-> inflate_table ty lens bits = Invalid.
Proof.
  unfold refused, inflate_table, MAXBITS. cbv zeta.
  set (m := max_from (counts lens) 15).
  destruct (m =? 0)%nat eqn:M.
  - apply Nat.eqb_eq in M. split; [intros [H _]; contradiction | discriminate].
  - apply Nat.eqb_neq in M.
    destruct (left_from (counts lens) 1 15 1) as [n|] eqn:E.
    2: { split; [trivial|intro H; split; [exact M|now left]]. }
    destruct ((0 <? n) && (match ty with CODES => true | _ => false end
                           || negb (m =? 1)%nat)) eqn:C.
    + apply andb_true_iff in C. destruct C as [N K].
      split; [trivial|intros _; split; [exact M|right; exists n]].
      split; [reflexivity|]. split; [now apply Z.ltb_lt|].
      apply orb_true_iff in K. destruct K as [K|K].
      * left. destruct ty; congruence.
      * right. apply Nat.eqb_neq. now apply negb_true_iff.
    + split.
      * intros [_ [H|[lft [A [N K]]]]]; [discriminate|].
        injection A as ->. exfalso. apply Bool.diff_false_true.
        rewrite <- C. apply andb_true_iff. split; [now apply Z.ltb_lt|].
        apply orb_true_iff. destruct K as [->|K]; [now left|].
        right. apply negb_true_iff. now apply Nat.eqb_neq.
      * intro H. exfalso.
        match type of H with context[if ?x then _ else _] => destruct x end;
          [discriminate|exact (make_not_invalid _ _ _ _ _ _ _ H)].
Qed.
