(** Which lists of lengths the model of inflate_table refuses. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateCodeFacts.
Require Import Table.
Import ListNotations.
Open Scope Z_scope.

(** ** The count of each length *)

Lemma counts_nth lens l :
  (l <= 15)%nat -> nth l (counts lens) 0%nat = count_occ Nat.eq_dec lens l.
Proof.
  intro H. unfold counts, MAXBITS.
  do 16 (destruct l as [|l]; [reflexivity|]). lia.
Qed.

(** ** What is left: the check for too many codes and too few *)

(** The room that the codes of lengths [l], [l+1], ... take, [n] lengths
    of them, in units of one code of the last of those lengths.  [f]
    gives the number of codes of a length. *)
Fixpoint taken (f : nat -> nat) (l n : nat) : Z :=
  match n with
  | O => 0
  | S n' => 2 ^ Z.of_nat n' * Z.of_nat (f l) + taken f (S l) n'
  end.

Lemma taken_nonneg f l n : 0 <= taken f l n.
Proof.
  revert l. induction n as [|n IH]; intro l; cbn [taken]; [lia|].
  specialize (IH (S l)).
  assert (0 <= 2 ^ Z.of_nat n) by (apply Z.pow_nonneg; lia). nia.
Qed.

Lemma taken_ext f g l n :
  (forall k, (l <= k < l + n)%nat -> f k = g k) -> taken f l n = taken g l n.
Proof.
  revert l. induction n as [|n IH]; intros l H; [reflexivity|].
  cbn [taken]. rewrite (H l) by lia. rewrite (IH (S l)); [reflexivity|].
  intros k K. apply H. lia.
Qed.

Definition of_list (count : list nat) : nat -> nat := fun l => nth l count 0%nat.

Lemma left_some count l n left L :
  0 <= left -> left_from count l n left = Some L ->
  L = 2 ^ Z.of_nat n * left - taken (of_list count) l n /\ 0 <= L.
Proof.
  revert l left. induction n as [|n IH]; intros l left P H.
  - cbn in H. injection H as <-. cbn [taken]. change (Z.of_nat 0) with 0.
    rewrite Z.pow_0_r. lia.
  - cbn [left_from] in H.
    destruct (2 * left - Z.of_nat (nth l count 0%nat) <? 0) eqn:C; [discriminate|].
    apply Z.ltb_ge in C. destruct (IH _ _ C H) as [E Q]. split; [|exact Q].
    rewrite E. cbn [taken]. unfold of_list at 2.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Lemma left_none count l n left :
  0 <= left -> left_from count l n left = None ->
  2 ^ Z.of_nat n * left < taken (of_list count) l n.
Proof.
  revert l left. induction n as [|n IH]; intros l left P H; [discriminate|].
  cbn [left_from] in H. cbn [taken]. unfold of_list at 1.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  assert (0 < 2 ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
  pose proof (taken_nonneg (of_list count) (S l) n).
  destruct (2 * left - Z.of_nat (nth l count 0%nat) <? 0) eqn:C.
  - apply Z.ltb_lt in C. nia.
  - apply Z.ltb_ge in C. specialize (IH _ _ C H). nia.
Qed.

(** One more symbol of length [a] takes the room of one code of that
    length, if the length is among those counted. *)
Lemma taken_one_more a (c : nat -> nat) l n :
  taken (fun k => if Nat.eq_dec a k then S (c k) else c k) l n
  = taken c l n
    + (if (l <=? a)%nat && (a <? l + n)%nat
       then 2 ^ Z.of_nat (l + n - 1 - a) else 0).
Proof.
  revert l. induction n as [|n IH]; intro l.
  - cbn [taken]. destruct ((l <=? a)%nat && (a <? l + 0)%nat) eqn:C; [|lia].
    apply andb_prop in C. destruct C as [C1 C2].
    apply Nat.leb_le in C1. apply Nat.ltb_lt in C2. lia.
  - cbn [taken]. rewrite IH.
    destruct (Nat.eq_dec a l) as [->|N].
    + replace ((S l <=? l)%nat && (l <? S l + n)%nat) with false
        by (symmetry; apply andb_false_iff; left; apply Nat.leb_gt; lia).
      replace ((l <=? l)%nat && (l <? l + S n)%nat) with true
        by (symmetry; apply andb_true_iff; split;
            [apply Nat.leb_le|apply Nat.ltb_lt]; lia).
      replace (l + S n - 1 - l)%nat with n by lia.
      rewrite Nat2Z.inj_succ. lia.
    + assert (E : ((S l <=? a)%nat && (a <? S l + n)%nat)
                  = ((l <=? a)%nat && (a <? l + S n)%nat)).
      { destruct ((l <=? a)%nat && (a <? l + S n)%nat) eqn:C.
        - apply andb_prop in C. destruct C as [C1 C2].
          apply Nat.leb_le in C1. apply Nat.ltb_lt in C2.
          apply andb_true_iff. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia.
        - apply andb_false_iff in C. apply andb_false_iff.
          destruct C as [C|C]; [left; apply Nat.leb_gt in C; apply Nat.leb_gt
                               |right; apply Nat.ltb_ge in C; apply Nat.ltb_ge]; lia. }
      rewrite E. replace (S l + n - 1 - a)%nat with (l + S n - 1 - a)%nat by lia.
      lia.
Qed.

(** The room taken, counted length by length, is the specification's
    [space_used]. *)
Lemma taken_is_space lens :
  Forall (fun l => (l <= 15)%nat) lens ->
  taken (of_list (counts lens)) 1 15 = Z.of_nat (space_used 15 lens).
Proof.
  intro F.
  rewrite (taken_ext _ (count_occ Nat.eq_dec lens))
    by (intros k K; unfold of_list; apply counts_nth; lia).
  induction F as [|a lens Ha F IH].
  - reflexivity.
  - rewrite space_used_weight in *. cbn [map]. rewrite list_sum_cons.
    rewrite Nat2Z.inj_add, <- IH. clear IH.
    change (count_occ Nat.eq_dec (a :: lens))
      with (fun k => if Nat.eq_dec a k then S (count_occ Nat.eq_dec lens k)
                     else count_occ Nat.eq_dec lens k).
    rewrite taken_one_more.
    destruct a as [|a].
    + change ((1 <=? 0)%nat) with false. cbn [andb weight].
      change (Z.of_nat 0) with 0. lia.
    + replace ((1 <=? S a)%nat && (S a <? 1 + 15)%nat) with true
        by (symmetry; apply andb_true_iff; split;
            [apply Nat.leb_le|apply Nat.ltb_lt]; lia).
      cbn [weight]. rewrite Nat2Z.inj_pow. change (Z.of_nat 2) with 2.
      replace (1 + 15 - 1 - S a)%nat with (15 - S a)%nat by lia. lia.
Qed.

(** **What the check leaves.**  Too many codes and nothing is left: the
    table is refused there.  Otherwise what is left is the room that no
    code takes. *)
Theorem left_is lens :
  Forall (fun l => (l <= 15)%nat) lens ->
  match left_from (counts lens) 1 15 1 with
  | Some L => L = 2 ^ 15 - Z.of_nat (space_used 15 lens) /\ 0 <= L
  | None => 2 ^ 15 < Z.of_nat (space_used 15 lens)
  end.
Proof.
  intro F. destruct (left_from (counts lens) 1 15 1) as [L|] eqn:E.
  - assert (P1 : 0 <= 1) by lia.
    destruct (left_some _ _ _ _ _ P1 E) as [H P].
    rewrite taken_is_space in H by exact F. split; [|exact P].
    rewrite H, Z.mul_1_r. reflexivity.
  - assert (P1 : 0 <= 1) by lia.
    pose proof (left_none _ _ _ _ P1 E) as H.
    rewrite taken_is_space in H by exact F. rewrite Z.mul_1_r in H. exact H.
Qed.

(** ** The longest length *)

Lemma max_from_at_least count n l :
  (l <= n)%nat -> nth l count 0%nat <> 0%nat -> (l <= max_from count n)%nat.
Proof.
  induction n as [|n IH]; intros L H.
  - lia.
  - cbn [max_from]. destruct (nth (S n) count 0 =? 0)%nat eqn:C.
    + apply Nat.eqb_eq in C.
      destruct (Nat.eq_dec l (S n)) as [->|N]; [contradiction|]. apply IH; [lia|exact H].
    + exact L.
Qed.

Lemma max_from_has count n :
  max_from count n <> 0%nat ->
  nth (max_from count n) count 0%nat <> 0%nat /\ (max_from count n <= n)%nat.
Proof.
  induction n as [|n IH]; intro H.
  - cbn in H. contradiction.
  - cbn [max_from] in *. destruct (nth (S n) count 0 =? 0)%nat eqn:C.
    + destruct (IH H). split; [assumption|lia].
    + apply Nat.eqb_neq in C. split; [exact C|lia].
Qed.

Lemma count_occ_some lens l :
  count_occ Nat.eq_dec lens l <> 0%nat <-> In l lens.
Proof.
  split; intro H.
  - apply (count_occ_In Nat.eq_dec). lia.
  - apply (count_occ_In Nat.eq_dec) in H. lia.
Qed.

(** The longest length is nought exactly when no symbol has a code. *)
Lemma no_longest lens :
  Forall (fun l => (l <= 15)%nat) lens ->
  max_from (counts lens) 15 = 0%nat <-> Forall (fun l => l = 0%nat) lens.
Proof.
  intro F. split; intro H.
  - rewrite Forall_forall in *. intros l I.
    destruct (Nat.eq_dec l 0) as [E|N]; [exact E|exfalso].
    assert (l <= max_from (counts lens) 15)%nat.
    { apply max_from_at_least; [exact (F _ I)|].
      rewrite counts_nth by exact (F _ I). now apply count_occ_some. }
    lia.
  - destruct (Nat.eq_dec (max_from (counts lens) 15) 0) as [E|N]; [exact E|exfalso].
    destruct (max_from_has _ _ N) as [C L].
    rewrite counts_nth in C by exact L. apply count_occ_some in C.
    rewrite Forall_forall in H. apply N. exact (H _ C).
Qed.

(** ** The loop never refuses *)

Lemma make_not_invalid fuel ty lens work root max s :
  make fuel ty lens work root max s <> Invalid.
Proof.
  revert s. induction fuel as [|fuel IH]; intro s; [discriminate|].
  cbn [make].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         end; try discriminate; apply IH.
Qed.

(** ** What is refused *)

(** **Too many codes: refused.** *)
Theorem too_many_refused ty lens bits :
  Forall (fun l => (l <= 15)%nat) lens ->
  (2 ^ 15 < space_used 15 lens)%nat ->
  inflate_table ty lens bits = Invalid.
Proof.
  intros F H. unfold inflate_table.
  destruct (max_from (counts lens) MAXBITS =? 0)%nat eqn:M.
  - exfalso. apply Nat.eqb_eq in M. apply (no_longest lens F) in M.
    assert (space_used 15 lens = 0%nat).
    { rewrite space_used_weight. clear F H.
      induction M as [|a l -> M IH]; [reflexivity|]. cbn [map]. now rewrite list_sum_cons, IH. }
    rewrite H0 in H. cbn in H. lia.
  - pose proof (left_is lens F) as L. unfold MAXBITS.
    destruct (left_from (counts lens) 1 15 1) as [L0|]; [|reflexivity].
    exfalso. destruct L as [E P].
    assert (Z.of_nat (2 ^ 15) < Z.of_nat (space_used 15 lens)) by lia.
    rewrite Nat2Z.inj_pow in H0. change (Z.of_nat 2) with 2 in H0.
    change (Z.of_nat 15) with 15 in H0. lia.
Qed.

(** **A full code is not refused.** *)
Theorem full_not_refused ty lens bits :
  full 15 lens -> inflate_table ty lens bits <> Invalid.
Proof.
  intros [F S]. unfold inflate_table.
  destruct (max_from (counts lens) MAXBITS =? 0)%nat; [discriminate|].
  pose proof (left_is lens F) as L. unfold MAXBITS.
  destruct (left_from (counts lens) 1 15 1) as [L0|].
  - destruct L as [E P]. rewrite S in E. rewrite Nat2Z.inj_pow in E.
    change (Z.of_nat 2) with 2 in E. change (Z.of_nat 15) with 15 in E.
    assert (L0 = 0) by lia. subst L0. cbn [Z.ltb Z.compare andb].
    destruct (too_much ty _); [discriminate|]. apply make_not_invalid.
  - exfalso. rewrite S in L. rewrite Nat2Z.inj_pow in L.
    change (Z.of_nat 2) with 2 in L. change (Z.of_nat 15) with 15 in L. lia.
Qed.

(** **Too few codes, with a code longer than one bit: refused.** *)
Theorem too_few_refused ty lens bits l :
  Forall (fun l => (l <= 15)%nat) lens ->
  (space_used 15 lens < 2 ^ 15)%nat ->
  In l lens -> (2 <= l)%nat ->
  inflate_table ty lens bits = Invalid.
Proof.
  intros F H I Hl. unfold inflate_table.
  assert (Ll : (l <= 15)%nat) by (rewrite Forall_forall in F; exact (F _ I)).
  assert (Mx : (l <= max_from (counts lens) 15)%nat).
  { apply max_from_at_least; [exact Ll|]. rewrite counts_nth by exact Ll.
    now apply count_occ_some. }
  unfold MAXBITS.
  destruct (max_from (counts lens) 15 =? 0)%nat eqn:M;
    [apply Nat.eqb_eq in M; lia|].
  pose proof (left_is lens F) as L.
  destruct (left_from (counts lens) 1 15 1) as [L0|]; [|reflexivity].
  destruct L as [E P].
  assert (Z.of_nat (space_used 15 lens) < Z.of_nat (2 ^ 15)) by lia.
  rewrite Nat2Z.inj_pow in H0. change (Z.of_nat 2) with 2 in H0.
  change (Z.of_nat 15) with 15 in H0.
  assert (Q : (0 <? L0) = true) by (apply Z.ltb_lt; lia). rewrite Q.
  assert (R : negb (max_from (counts lens) 15 =? 1)%nat = true).
  { apply negb_true_iff. apply Nat.eqb_neq. lia. }
  rewrite R, orb_true_r. reflexivity.
Qed.

(** **Too few codes, for the code of the code lengths: refused.** *)
Theorem too_few_codes_refused lens bits l :
  Forall (fun l => (l <= 15)%nat) lens ->
  (space_used 15 lens < 2 ^ 15)%nat ->
  In l lens -> (1 <= l)%nat ->
  inflate_table CODES lens bits = Invalid.
Proof.
  intros F H I Hl. unfold inflate_table.
  assert (Ll : (l <= 15)%nat) by (rewrite Forall_forall in F; exact (F _ I)).
  assert (Mx : (l <= max_from (counts lens) 15)%nat).
  { apply max_from_at_least; [exact Ll|]. rewrite counts_nth by exact Ll.
    now apply count_occ_some. }
  unfold MAXBITS.
  destruct (max_from (counts lens) 15 =? 0)%nat eqn:M;
    [apply Nat.eqb_eq in M; lia|].
  pose proof (left_is lens F) as L.
  destruct (left_from (counts lens) 1 15 1) as [L0|]; [|reflexivity].
  destruct L as [E P].
  assert (Z.of_nat (space_used 15 lens) < Z.of_nat (2 ^ 15)) by lia.
  rewrite Nat2Z.inj_pow in H0. change (Z.of_nat 2) with 2 in H0.
  change (Z.of_nat 15) with 15 in H0.
  assert (Q : (0 <? L0) = true) by (apply Z.ltb_lt; lia). rewrite Q.
  reflexivity.
Qed.

(** **No codes at all: a table of two entries that mark an invalid
    code.** *)
Theorem no_codes_table ty lens bits :
  Forall (fun l => l = 0%nat) lens ->
  inflate_table ty lens bits = Built [Some (64, 1, 0); Some (64, 1, 0)] 1.
Proof.
  intro Z0. unfold inflate_table.
  assert (F : Forall (fun l => (l <= 15)%nat) lens)
    by (eapply Forall_impl; [|exact Z0]; cbn; intros; lia).
  apply (no_longest lens F) in Z0. unfold MAXBITS. rewrite Z0. reflexivity.
Qed.
