(** The sorted symbols of the model of inflate_table, and the table of
    a complete code that has no code longer than the root as a walk
    along them. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateCodeFacts.
Require Import Table Lemmas Accepts Single.
Import ListNotations.
Open Scope Z_scope.

(** The symbols of one length, in symbol order. *)
Definition chunk (lens : list nat) (l : nat) : list nat :=
  filter (fun s => (nth s lens 0 =? l)%nat) (seq 0 (length lens)).

Lemma sorted_is lens : sorted lens = flat_map (chunk lens) (seq 1 15).
Proof. reflexivity. Qed.

Lemma in_chunk lens l s :
  In s (chunk lens l) <-> (s < length lens)%nat /\ lenof lens s = l.
Proof.
  unfold chunk, lenof. rewrite filter_In, in_seq, Nat.eqb_eq. lia.
Qed.

Lemma in_sorted lens s :
  In s (sorted lens)
  <-> (s < length lens)%nat /\ (1 <= lenof lens s <= 15)%nat.
Proof.
  rewrite sorted_is, in_flat_map. split.
  - intros (l & Hl & Hs). apply in_seq in Hl. apply in_chunk in Hs. lia.
  - intros (Hs & Hl). exists (lenof lens s). split.
    + apply in_seq. lia.
    + apply in_chunk. split; [exact Hs|reflexivity].
Qed.

Lemma map_lenof_seq lens : map (lenof lens) (seq 0 (length lens)) = lens.
Proof.
  apply (nth_ext _ _ 0%nat 0%nat).
  - now rewrite length_map, length_seq.
  - intros n H. rewrite length_map, length_seq in H.
    rewrite (nth_indep _ 0%nat (lenof lens 0))
      by (now rewrite length_map, length_seq).
    rewrite map_nth, seq_nth by exact H. reflexivity.
Qed.

Lemma count_filter (f : nat -> nat) xs l :
  count_occ Nat.eq_dec (map f xs) l
  = length (filter (fun x => (f x =? l)%nat) xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. cbn [map count_occ filter].
  destruct (Nat.eq_dec (f x) l) as [E|N].
  - rewrite (proj2 (Nat.eqb_eq _ _) E). cbn [length]. now rewrite IH.
  - rewrite (proj2 (Nat.eqb_neq _ _) N). exact IH.
Qed.

Lemma length_chunk lens l :
  length (chunk lens l) = count_occ Nat.eq_dec lens l.
Proof.
  transitivity (count_occ Nat.eq_dec (map (lenof lens) (seq 0 (length lens))) l).
  - symmetry. apply count_filter.
  - now rewrite map_lenof_seq.
Qed.

Lemma lenof_le_max lens s :
  (lenof lens s <= 15)%nat ->
  (lenof lens s <= max_from (counts lens) 15)%nat.
Proof.
  intro H. destruct (Nat.eq_dec (lenof lens s) 0) as [E|N]; [lia|].
  apply max_from_at_least; [exact H|]. rewrite counts_nth by exact H.
  apply count_occ_some. unfold lenof in *.
  destruct (Nat.lt_ge_cases s (length lens)) as [L|G].
  - now apply nth_In.
  - rewrite nth_overflow in N by exact G. contradiction.
Qed.

(** ** The lengths go up along the sorted symbols *)

Lemma ascending_same (xs : list nat) v :
  (forall x, In x xs -> x = v) -> ascending xs.
Proof.
  induction xs as [|x xs IH]; intro H; [exact I|]. split.
  - intros y Hy. rewrite (H x), (H y); [lia|now right|now left].
  - apply IH. intros y Hy. apply H. now right.
Qed.

Lemma ascending_app xs ys :
  ascending xs -> ascending ys ->
  (forall x y, In x xs -> In y ys -> (x <= y)%nat) ->
  ascending (xs ++ ys).
Proof.
  induction xs as [|x xs IH]; intros A B H; [exact B|].
  destruct A as [A1 A2]. cbn [app ascending]. split.
  - intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy|Hy].
    + now apply A1.
    + apply H; [now left|exact Hy].
  - apply IH; [exact A2|exact B|]. intros a b Ha Hb. apply H; [now right|exact Hb].
Qed.

Lemma lenof_chunk lens l y :
  In y (map (lenof lens) (chunk lens l)) -> y = l.
Proof.
  intro H. apply in_map_iff in H. destruct H as (s & <- & Hs).
  now apply in_chunk in Hs.
Qed.

Lemma lenof_chunks lens l m y :
  In y (map (lenof lens) (flat_map (chunk lens) (seq l m))) ->
  (l <= y < l + m)%nat.
Proof.
  intro H. apply in_map_iff in H. destruct H as (s & <- & Hs).
  apply in_flat_map in Hs. destruct Hs as (l' & Hl & Hs).
  apply in_seq in Hl. apply in_chunk in Hs. lia.
Qed.

Lemma chunks_ascending lens m l :
  ascending (map (lenof lens) (flat_map (chunk lens) (seq l m))).
Proof.
  revert l. induction m as [|m IH]; intro l; [exact I|].
  cbn [seq flat_map]. rewrite map_app. apply ascending_app.
  - apply (ascending_same _ l). apply lenof_chunk.
  - apply IH.
  - intros x y Hx Hy. apply lenof_chunk in Hx. apply lenof_chunks in Hy. lia.
Qed.

(** ** How many of each length are to come *)

Lemma count_same (xs : list nat) v l :
  (forall x, In x xs -> x = v) ->
  count_occ Nat.eq_dec xs l = if Nat.eq_dec v l then length xs else 0%nat.
Proof.
  induction xs as [|x xs IH]; intro H.
  - now destruct (Nat.eq_dec v l).
  - cbn [count_occ length]. rewrite IH by (intros y Hy; apply H; now right).
    rewrite (H x) by now left.
    destruct (Nat.eq_dec v l); reflexivity.
Qed.

Lemma count_chunks lens l ls :
  NoDup ls ->
  count_occ Nat.eq_dec (map (lenof lens) (flat_map (chunk lens) ls)) l
  = if in_dec Nat.eq_dec l ls then count_occ Nat.eq_dec lens l else 0%nat.
Proof.
  induction ls as [|l' ls IH]; intro N; [reflexivity|].
  inversion N as [|? ? Nin N']. subst.
  cbn [flat_map]. rewrite map_app, count_occ_app, (IH N').
  rewrite (count_same _ l' l) by apply lenof_chunk.
  rewrite length_map, length_chunk.
  destruct (Nat.eq_dec l' l) as [->|D].
  - destruct (in_dec Nat.eq_dec l ls) as [I|_]; [contradiction|].
    destruct (in_dec Nat.eq_dec l (l :: ls)) as [_|X]; [lia|].
    exfalso. apply X. now left.
  - destruct (in_dec Nat.eq_dec l ls) as [I|NI];
      destruct (in_dec Nat.eq_dec l (l' :: ls)) as [I'|NI']; try reflexivity.
    + exfalso. apply NI'. now right.
    + destruct I' as [E|I']; [congruence|contradiction].
Qed.

Lemma count_sorted lens l :
  (1 <= l <= 15)%nat ->
  count_occ Nat.eq_dec (map (lenof lens) (sorted lens)) l
  = count_occ Nat.eq_dec lens l.
Proof.
  intro H. rewrite sorted_is, count_chunks by apply seq_NoDup.
  destruct (in_dec Nat.eq_dec l (seq 1 15)) as [_|N]; [reflexivity|].
  exfalso. apply N. apply in_seq. lia.
Qed.

(** ** The first of the sorted symbols has the shortest length *)

Lemma first_is_min lens a rest m l :
  (1 <= l)%nat -> (l + m = 16)%nat ->
  flat_map (chunk lens) (seq l m) = a :: rest ->
  lenof lens a
  = min_from (counts lens) (max_from (counts lens) 15) l m.
Proof.
  revert l. induction m as [|m IH]; intros l L1 Lm E; [discriminate|].
  assert (Ia : In (lenof lens a)
                 (map (lenof lens) (flat_map (chunk lens) (seq l (S m)))))
    by (rewrite E; left; reflexivity).
  apply lenof_chunks in Ia.
  pose proof (lenof_le_max lens a ltac:(lia)) as Lmax.
  cbn [min_from].
  destruct (Nat.leb_spec (max_from (counts lens) 15) l) as [G|G]; [lia|].
  rewrite counts_nth by lia. rewrite <- length_chunk.
  cbn [seq flat_map] in E.
  destruct (chunk lens l) as [|c cs] eqn:C.
  - cbn [length Nat.eqb]. apply IH; [lia|lia|exact E].
  - cbn [length Nat.eqb]. cbn [app] in E. injection E as <- _.
    assert (I : In c (chunk lens l)) by (rewrite C; now left).
    now apply in_chunk in I.
Qed.

(** ** The table of a complete code with no code longer than the root *)

Lemma pow_le_512 n : (n <= 9)%nat -> 2 ^ Z.of_nat n <= 512.
Proof.
  intro H. change 512 with (2 ^ 9). apply Z.pow_le_mono_r; lia.
Qed.

Lemma too_much_small ty n : (n <= 9)%nat -> too_much ty (2 ^ Z.of_nat n) = false.
Proof.
  intro H. pose proof (pow_le_512 n H). unfold too_much, ENOUGH_LENS, ENOUGH_DISTS.
  destruct ty; [reflexivity| |]; apply Z.ltb_ge; lia.
Qed.

(** **The table is the walk.**  For a complete code whose longest code
    is no longer than the root bits asked for, and no longer than nine
    bits, the model's table is what the walk along the sorted symbols
    leaves, with as many root bits as the longest code. *)
Theorem table_is_walk ty lens bits max :
  full 15 lens ->
  max = max_from (counts lens) 15 ->
  (max <= bits)%nat -> (max <= 9)%nat ->
  inflate_table ty lens bits
  = let '(tF, hF) := single ty lens max (sorted lens) 0
                       (repeat None (2 ^ max)) in
    Built (if hF =? 0 then tF
           else set_at (Z.to_nat hF) (Some (64, Z.of_nat max, 0)) tF) max.
Proof.
  intros [F Sp] Emax Hb H9.
  assert (M0 : max <> 0%nat).
  { intro Z0. rewrite Emax in Z0. apply (no_longest lens F) in Z0.
    assert (space_used 15 lens = 0%nat).
    { rewrite space_used_weight. clear F Sp Emax.
      induction Z0 as [|a l -> Z0 IH]; [reflexivity|].
      cbn [map]. now rewrite list_sum_cons, IH. }
    rewrite H in Sp. cbn in Sp. lia. }
  (* the sorted symbols are not empty *)
  destruct (max_from_has (counts lens) 15 ltac:(rewrite <- Emax; exact M0))
    as [Cm Lm]. rewrite <- Emax in Cm, Lm.
  rewrite counts_nth in Cm by exact Lm. apply count_occ_some in Cm.
  destruct (In_nth lens max 0%nat Cm) as (sm & Hsm & Esm).
  assert (Ism : In sm (sorted lens)).
  { apply in_sorted. unfold lenof. rewrite Esm. lia. }
  destruct (sorted lens) as [|a rest] eqn:W; [contradiction|].
  assert (Emin : lenof lens a = min_from (counts lens) max 1 15).
  { rewrite Emax. apply (first_is_min lens a rest 15 1); [lia|lia|].
    rewrite <- sorted_is. exact W. }
  assert (Rng : forall y, In y (map (lenof lens) (a :: rest)) -> (1 <= y <= max)%nat).
  { intros y Hy. rewrite <- W in Hy. apply in_map_iff in Hy.
    destruct Hy as (s & <- & Hs). apply in_sorted in Hs.
    pose proof (lenof_le_max lens s ltac:(lia)). lia. }
  unfold inflate_table, MAXBITS. rewrite <- Emax.
  replace (max =? 0)%nat with false by (symmetry; now apply Nat.eqb_neq).
  rewrite <- Emin. rewrite (Nat.min_r bits max Hb).
  assert (La : (1 <= lenof lens a <= max)%nat) by (apply Rng; now left).
  rewrite (Nat.max_l max (lenof lens a)) by lia.
  pose proof (left_is lens F) as L.
  destruct (left_from (counts lens) 1 15 1) as [L0|].
  2:{ exfalso. rewrite Sp, Nat2Z.inj_pow in L. change (Z.of_nat 2) with 2 in L.
      change (Z.of_nat 15) with 15 in L. lia. }
  destruct L as [EL _]. rewrite Sp, Nat2Z.inj_pow in EL.
  change (Z.of_nat 2) with 2 in EL. change (Z.of_nat 15) with 15 in EL.
  assert (L0 = 0) by lia. subst L0. cbn [Z.ltb Z.compare andb].
  rewrite too_much_small by exact H9. rewrite W.
  apply (make_single ty lens (a :: rest) max max ltac:(lia) ltac:(lia)
           rest [] a 0 (repeat None (2 ^ max)) (counts lens)
           (2 ^ Z.of_nat max) (S (length (a :: rest)))).
  - reflexivity.
  - rewrite <- W, sorted_is. apply chunks_ascending.
  - exact Rng.
  - apply in_map_iff. exists sm. split; [exact Esm|exact Ism].
  - reflexivity.
  - intros l Hl. rewrite counts_nth by lia. rewrite <- W.
    symmetry. now apply count_sorted.
  - cbn [length]. lia.
Qed.
