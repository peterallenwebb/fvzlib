(** What the start of [inflate_table] needs: the lengths and counts as
    the C has them, and the model's loops a step at a time. *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe Accepts Final.
Require Import CountsZ.
Require Import Bridge.

(** The lengths, as the C has them, and the counts. *)
Definition lenz (lens : list nat) : list Z := map Z.of_nat lens.
Definition lenv (lens : list nat) : list val :=
  map (fun l => Vint (Int.repr l)) (lenz lens).
Definition cntv (ls : list Z) : list val :=
  map (fun c => Vint (Int.repr c)) (cnts ls).

Lemma Zlength_lenz lens : Zlength (lenz lens) = Zlength lens.
Proof. unfold lenz. apply Zlength_map. Qed.

Lemma Znth_lenz lens i :
  Forall (fun l => (l <= 15)%nat) lens -> 0 <= i < Zlength lens ->
  0 <= Znth i (lenz lens) <= 15.
Proof.
  intros F H. unfold lenz. rewrite Znth_map by lia.
  assert (In (Znth i lens) lens) by (apply Znth_In; lia).
  rewrite Forall_forall in F. specialize (F _ H0). lia.
Qed.

Lemma Znth_lenv lens i :
  0 <= i < Zlength lens ->
  Znth i (lenv lens) = Vint (Int.repr (Znth i (lenz lens))).
Proof.
  intro H. unfold lenv. rewrite Znth_map by (rewrite Zlength_lenz; lia).
  reflexivity.
Qed.

Lemma Znth_cntv ls j :
  0 <= j < 16 -> Znth j (cntv ls) = Vint (Int.repr (occ ls j)).
Proof.
  intro H. unfold cntv. rewrite Znth_map by (rewrite Zlength_cnts; lia).
  now rewrite Znth_cnts.
Qed.

Lemma cntv_nil : cntv [] = Zrepeat (Vint (Int.repr 0)) 16.
Proof. reflexivity. Qed.

(** count[x]++, as the C stores it. *)
Lemma cntv_snoc ls x :
  0 <= x < 16 -> Zlength ls < 65535 ->
  upd_Znth x (cntv ls)
    (Vint (Int.zero_ext 16 (Int.repr (occ ls x + 1))))
  = cntv (ls ++ [x]).
Proof.
  intros H L. unfold cntv. rewrite cnts_snoc by exact H.
  rewrite <- upd_Znth_map. f_equal.
  pose proof (occ_bounds ls x).
  rewrite zero_ext_inrange; [reflexivity|].
  rewrite Int.unsigned_repr by rep_lia. simpl. lia.
Qed.

(** ** The model's loops, a step at a time *)

Lemma occ_count lens m :
  0 <= m < 16 ->
  occ (lenz lens) m = Z.of_nat (nth (Z.to_nat m) (Table.counts lens) 0%nat).
Proof.
  intro H. unfold lenz. rewrite <- (Z2Nat.id m) at 1 by lia.
  rewrite occ_model, nth_counts by lia. reflexivity.
Qed.

Lemma max_found count m :
  (1 <= m)%nat -> nth m count 0%nat <> 0%nat -> Table.max_from count m = m.
Proof.
  intros H N. destruct m as [|m]; [lia|]. cbn [Table.max_from].
  destruct (Nat.eqb_spec (nth (S m) count 0%nat) 0); [contradiction | reflexivity].
Qed.

Lemma max_skip count m :
  nth (S m) count 0%nat = 0%nat ->
  Table.max_from count (S m) = Table.max_from count m.
Proof. intro E. cbn [Table.max_from]. rewrite E. reflexivity. Qed.

Lemma left_step count l n L :
  Table.left_from count l (S n) L
  = (if 2 * L - Z.of_nat (nth l count 0%nat) <? 0 then None
     else Table.left_from count (S l) n (2 * L - Z.of_nat (nth l count 0%nat))).
Proof. reflexivity. Qed.

Lemma max_le count m : (Table.max_from count m <= m)%nat.
Proof.
  induction m as [|m IH]; [apply Nat.le_refl|]. cbn [Table.max_from].
  destruct (nth (S m) count 0%nat =? 0)%nat; lia.
Qed.

Lemma count_fits lens m :
  Zlength lens <= 65535 -> 0 <= occ (lenz lens) m <= 65535.
Proof.
  intro L. pose proof (occ_bounds (lenz lens) m) as B.
  rewrite Zlength_lenz in B. lia.
Qed.

Lemma count_nonzero lens m :
  0 <= m < 16 -> Zlength lens <= 65535 ->
  Int.repr (occ (lenz lens) m) <> Int.repr 0 ->
  nth (Z.to_nat m) (Table.counts lens) 0%nat <> 0%nat.
Proof.
  intros H L N E. apply N. rewrite occ_count by exact H. rewrite E. reflexivity.
Qed.

Lemma count_zero lens m :
  0 <= m < 16 -> Zlength lens <= 65535 ->
  Int.repr (occ (lenz lens) m) = Int.repr 0 ->
  nth (Z.to_nat m) (Table.counts lens) 0%nat = 0%nat.
Proof.
  intros H L E. pose proof (count_fits lens m L) as B.
  apply repr_inj_unsigned in E; [| rep_lia | rep_lia].
  rewrite occ_count in E by exact H. lia.
Qed.

Lemma left_next count l L c :
  1 <= l <= 15 -> c = Z.of_nat (nth (Z.to_nat l) count 0%nat) ->
  0 <= 2 * L - c ->
  Table.left_from count (Z.to_nat l) (Z.to_nat (16 - l)) L
  = Table.left_from count (Z.to_nat (l + 1)) (Z.to_nat (16 - (l + 1)))
      (2 * L - c).
Proof.
  intros H -> P.
  replace (Z.to_nat (16 - l)) with (S (Z.to_nat (16 - (l + 1)))) by lia.
  rewrite left_step.
  destruct (Z.ltb_spec (2 * L - Z.of_nat (nth (Z.to_nat l) count 0%nat)) 0);
    [lia|].
  replace (S (Z.to_nat l)) with (Z.to_nat (l + 1)) by lia. reflexivity.
Qed.

Lemma shl_one L : Int.shl (Int.repr L) (Int.repr 1) = Int.repr (2 * L).
Proof.
  rewrite Int.shl_mul_two_p.
  change (two_p (Int.unsigned (Int.repr 1))) with 2.
  rewrite mul_repr. f_equal. lia.
Qed.


(** ** The two ways of writing the lengths and the counts agree *)
Lemma lenv_natv lens : lenv lens = natv lens.
Proof. unfold lenv, lenz, natv. rewrite map_map. reflexivity. Qed.

Lemma Zlength_natv' (l : list nat) : Zlength (natv l) = Zlength l.
Proof. unfold natv. apply Zlength_map. Qed.

Lemma length_counts lens : length (Table.counts lens) = 16%nat.
Proof. reflexivity. Qed.

Lemma cntv_natv lens : cntv (lenz lens) = natv (Table.counts lens).
Proof.
  apply (@Znth_eq_ext val Inhabitant_val).
  - unfold cntv. rewrite Zlength_map, Zlength_cnts, Zlength_natv'.
    rewrite Zlength_correct, length_counts. reflexivity.
  - unfold cntv at 1. rewrite Zlength_map, Zlength_cnts. intros j Hj.
    rewrite Znth_cntv by lia. rewrite occ_count by lia.
    unfold natv. rewrite Znth_map
      by (rewrite Zlength_correct, length_counts; simpl; lia).
    rewrite <- nth_Znth
      by (rewrite Zlength_correct, length_counts; simpl; lia).
    reflexivity.
Qed.

(** ** The shortest length in use, a step at a time *)
Lemma min_step count mx l f :
  (l < mx)%nat -> nth l count 0%nat = 0%nat ->
  Table.min_from count mx l (S f) = Table.min_from count mx (S l) f.
Proof.
  intros H E. cbn [Table.min_from].
  destruct (Nat.leb_spec mx l); [lia|]. rewrite E. reflexivity.
Qed.
Lemma min_found count mx l f :
  (l < mx)%nat -> nth l count 0%nat <> 0%nat ->
  Table.min_from count mx l (S f) = l.
Proof.
  intros H E. cbn [Table.min_from].
  destruct (Nat.leb_spec mx l); [lia|].
  destruct (Nat.eqb_spec (nth l count 0%nat) 0); [contradiction | reflexivity].
Qed.
Lemma min_end count mx l f :
  (mx <= l)%nat -> Table.min_from count mx l (S f) = mx.
Proof.
  intros H. cbn [Table.min_from].
  destruct (Nat.leb_spec mx l); [reflexivity | lia].
Qed.
