(** The counts of code lengths, as the C keeps them: a list of 16
    numbers.  And the model's counts, which are the same. *)
Require Import VST.floyd.proofauto.
Require Table.

(** How many times [l] stands in [ls]. *)
Definition occ (ls : list Z) (l : Z) : Z := Z.of_nat (count_occ Z.eq_dec ls l).

Definition lengths16 : list Z := map Z.of_nat (seq 0 16).

(** count[0..15] after the lengths [ls] have been counted. *)
Definition cnts (ls : list Z) : list Z := map (occ ls) lengths16.

Lemma Zlength_cnts ls : Zlength (cnts ls) = 16.
Proof. unfold cnts. rewrite Zlength_map. reflexivity. Qed.

Lemma Znth_lengths16 j : 0 <= j < 16 -> Znth j lengths16 = j.
Proof.
  intro H. assert (E : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/
                       j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/
                       j = 12 \/ j = 13 \/ j = 14 \/ j = 15) by lia.
  repeat (destruct E as [-> | E]; [reflexivity|]). subst j. reflexivity.
Qed.

Lemma Znth_cnts ls j : 0 <= j < 16 -> Znth j (cnts ls) = occ ls j.
Proof.
  intro H. unfold cnts. rewrite Znth_map by (change (Zlength lengths16) with 16; lia).
  now rewrite Znth_lengths16.
Qed.

Lemma occ_snoc ls x l :
  occ (ls ++ [x]) l = occ ls l + (if Z.eq_dec x l then 1 else 0).
Proof.
  unfold occ. rewrite count_occ_app. cbn [count_occ].
  destruct (Z.eq_dec x l); lia.
Qed.

Lemma occ_bounds ls l : 0 <= occ ls l <= Zlength ls.
Proof.
  unfold occ. rewrite Zlength_correct.
  pose proof (count_occ_bound Z.eq_dec l ls). lia.
Qed.

Lemma cnts_nil : cnts [] = Zrepeat 0 16.
Proof. reflexivity. Qed.

(** count[x]++ *)
Lemma cnts_snoc ls x :
  0 <= x < 16 -> cnts (ls ++ [x]) = upd_Znth x (cnts ls) (occ ls x + 1).
Proof.
  intro H. apply Znth_eq_ext.
  - rewrite upd_Znth_Zlength; rewrite !Zlength_cnts; lia.
  - intros j Hj. rewrite Zlength_cnts in Hj.
    rewrite Znth_cnts by lia. rewrite occ_snoc.
    destruct (Z.eq_dec j x) as [-> | N].
    + rewrite upd_Znth_same by (rewrite Zlength_cnts; lia).
      destruct (Z.eq_dec x x); [reflexivity | contradiction].
    + rewrite upd_Znth_diff by (rewrite ?Zlength_cnts; lia).
      rewrite Znth_cnts by lia.
      destruct (Z.eq_dec x j); [congruence | lia].
Qed.

(** ** The model's counts are these *)

Lemma occ_model lens l :
  occ (map Z.of_nat lens) (Z.of_nat l)
  = Z.of_nat (count_occ Nat.eq_dec lens l).
Proof.
  unfold occ. f_equal. induction lens as [|a lens IH]; [reflexivity|].
  cbn [map count_occ].
  destruct (Z.eq_dec (Z.of_nat a) (Z.of_nat l)) as [E | N];
    destruct (Nat.eq_dec a l) as [E' | N']; try lia; now rewrite IH.
Qed.

Lemma nth_counts lens l :
  (l < 16)%nat ->
  nth l (Table.counts lens) 0%nat = count_occ Nat.eq_dec lens l.
Proof.
  intro H. unfold Table.counts.
  rewrite (nth_indep _ 0%nat (count_occ Nat.eq_dec lens 0%nat))
    by (rewrite length_map, length_seq; exact H).
  rewrite (map_nth (fun l0 => count_occ Nat.eq_dec lens l0)).
  rewrite seq_nth by exact H. reflexivity.
Qed.

Lemma Znth_cnts_model lens l :
  (l < 16)%nat ->
  Znth (Z.of_nat l) (cnts (map Z.of_nat lens))
  = Z.of_nat (nth l (Table.counts lens) 0%nat).
Proof.
  intro H. rewrite Znth_cnts by lia. rewrite occ_model, nth_counts by exact H.
  reflexivity.
Qed.
