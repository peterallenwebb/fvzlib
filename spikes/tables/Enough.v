(** **The room is enough.**  The model of inflate_table never answers
    "not enough room" for a code of at most 286 symbols with a root of
    nine bits, or of at most 30 symbols with a root of six.  So for a
    complete code it builds a table, and a lookup in that table gives
    exactly what the specification reads. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Exact Count Opens Lengths.
Require Room Total Final.
Import ListNotations.
Open Scope Z_scope.

Lemma closes_nonneg lens root l : 0 <= closes lens root l.
Proof.
  induction l as [|s r IH]; cbn [closes]; [lia|].
  destruct (root <? lenof lens s)%nat; [|lia].
  assert (0 < 2 ^ Z.of_nat (lenof lens s - root)) by (apply Z.pow_pos_nonneg; lia).
  nia.
Qed.

Lemma closes_none lens root l :
  (forall s, In s l -> (lenof lens s <= root)%nat) -> closes lens root l = 0.
Proof.
  induction l as [|a l IH]; intro H; cbn [closes]; [reflexivity|].
  replace (root <? lenof lens a)%nat with false
    by (symmetry; apply Nat.ltb_ge; apply H; now left).
  rewrite IH; [reflexivity|]. intros s I. apply H. now right.
Qed.

(** ** What "not enough room" means, for a complete code *)

Lemma not_enough_count ty lens bits :
  full 15 lens ->
  inflate_table ty lens bits = Not_enough ->
  exists a rest,
    sorted lens = a :: rest
    /\ (forall s, In s (sorted lens) ->
          (lenof lens a <= lenof lens s <= max_from (counts lens) 15)%nat)
    /\ too_much ty
         (2 ^ Z.of_nat (Nat.max (Nat.min bits (max_from (counts lens) 15))
                          (lenof lens a))
          + closes lens (Nat.max (Nat.min bits (max_from (counts lens) 15))
                           (lenof lens a)) (sorted lens)) = true.
Proof.
  intros Fu NE. pose proof Fu as [F Sp].
  set (max := max_from (counts lens) 15) in *.
  assert (Emax : max = max_from (counts lens) 15) by reflexivity.
  assert (M0 : max <> 0%nat).
  { intro Z0. rewrite Emax in Z0. apply (no_longest lens F) in Z0.
    assert (H : space_used 15 lens = 0%nat).
    { rewrite space_used_weight. clear F Sp Emax Fu NE.
      induction Z0 as [|a l -> Z0 IH]; [reflexivity|].
      cbn [map]. now rewrite list_sum_cons, IH. }
    rewrite H in Sp. cbn in Sp. lia. }
  destruct (max_from_has (counts lens) 15 ltac:(rewrite <- Emax; exact M0))
    as [Cm Lm]. rewrite <- Emax in Cm, Lm.
  rewrite counts_nth in Cm by exact Lm. apply count_occ_some in Cm.
  destruct (In_nth lens max 0%nat Cm) as (sm & Hsm & Esm).
  assert (Ism : In sm (sorted lens)).
  { apply in_sorted. unfold lenof. rewrite Esm. lia. }
  assert (W : exists a rest, sorted lens = a :: rest).
  { destruct (sorted lens) as [|a rest]; [contradiction|]. now exists a, rest. }
  destruct W as (a & rest & W).
  assert (Emin : lenof lens a = min_from (counts lens) max 1 15).
  { rewrite Emax. apply (first_is_min lens a rest 15 1); [lia|lia|].
    rewrite <- sorted_is. exact W. }
  assert (Hmax : forall s, In s (sorted lens) -> (lenof lens s <= max)%nat).
  { intros s Hs. apply in_sorted in Hs. apply lenof_le_max. lia. }
  exists a, rest. split; [exact W|]. split.
  { intros s Is. split; [|apply Hmax; exact Is].
    rewrite W in Is. destruct Is as [<-|Is]; [lia|].
    pose proof (sorted_ascending lens) as A. rewrite W in A. cbn [map] in A.
    apply (ascending_head _ _ _ A). apply in_map. exact Is. }
  revert NE. unfold inflate_table, MAXBITS. fold max.
  replace (max =? 0)%nat with false by (symmetry; now apply Nat.eqb_neq).
  rewrite <- Emin.
  set (root := Nat.max (Nat.min bits max) (lenof lens a)).
  pose proof (left_is lens F) as L.
  destruct (left_from (counts lens) 1 15 1) as [L0|].
  2:{ exfalso. rewrite Sp, Nat2Z.inj_pow in L. change (Z.of_nat 2) with 2 in L.
      change (Z.of_nat 15) with 15 in L. lia. }
  destruct L as [EL _]. rewrite Sp, Nat2Z.inj_pow in EL.
  change (Z.of_nat 2) with 2 in EL. change (Z.of_nat 15) with 15 in EL.
  assert (L0 = 0) by lia. subst L0. cbn [Z.ltb Z.compare andb].
  destruct (too_much ty (2 ^ Z.of_nat root)) eqn:T0.
  { intros _. apply (too_much_more ty (2 ^ Z.of_nat root)); [|exact T0].
    pose proof (closes_nonneg lens root (sorted lens)). lia. }
  cbv zeta. intro NE.
  assert (Hrv : Multi.rv lens a = 0).
  { rewrite <- (huff_at lens [] a rest W). reflexivity. }
  assert (Im : In max (map (lenof lens) (a :: rest))).
  { rewrite <- W. apply in_map_iff. exists sm. split; [exact Esm|exact Ism]. }
  assert (Cnt : forall l, (1 <= l <= 15)%nat ->
            nth l (counts lens) 0%nat
            = count_occ Nat.eq_dec (map (lenof lens) (a :: rest)) l).
  { intros l Hl. rewrite counts_nth by lia. rewrite <- W.
    symmetry. now apply count_sorted. }
  assert (At : at_ lens root a 0 (-1)).
  { left. split; [reflexivity|]. split; [reflexivity|]. unfold root.
    apply Nat.le_max_r. }
  assert (Fl : (length rest < S (length (sorted lens)))%nat)
    by (rewrite W; cbn [length]; lia).
  pose proof (make_count ty lens root max Fu Hmax Lm rest [] a 0 root 0%nat (-1)
                (2 ^ Z.of_nat root) (counts lens) (repeat None (2 ^ root))
                (S (length (sorted lens))) W Im eq_refl Cnt At Fl) as K.
  rewrite Hrv in K. cbn [length] in K.
  match type of K with
  | match ?m with _ => _ end =>
      match type of NE with
      | ?g = _ => change g with m in NE
      end
  end.
  rewrite NE in K.
  pose proof (opens_closes lens root Fu rest [] a 0%nat (-1) W At) as OC.
  assert (Sh : (root <? lenof lens a)%nat = false).
  { apply Nat.ltb_ge. unfold root. apply Nat.le_max_r. }
  unfold carry in OC. rewrite Sh in OC.
  rewrite W. cbn [closes]. rewrite Sh.
  rewrite Z.add_0_l, <- OC, Z.add_0_r. exact K.
Qed.

(** ** Codes with no short code have many symbols *)

Lemma no_short lens a i :
  (forall s, In s (sorted lens) -> (lenof lens a <= lenof lens s)%nat) ->
  (1 <= i < lenof lens a)%nat -> (lenof lens a <= 15)%nat ->
  count_occ Nat.eq_dec lens i = 0%nat.
Proof.
  intros Hs Hi A15.
  destruct (Nat.eq_dec (count_occ Nat.eq_dec lens i) 0) as [E|N]; [exact E|exfalso].
  apply count_occ_some in N.
  destruct (In_nth lens i 0%nat N) as (s & Hl & Es).
  assert (Ls : lenof lens s = i) by exact Es.
  assert (Is : In s (sorted lens)) by (apply in_sorted; lia).
  pose proof (Hs s Is) as L. lia.
Qed.

Lemma skip_zeros lens : forall k m l left n,
  (forall i, (l <= i < l + k)%nat -> count_occ Nat.eq_dec lens i = 0%nat) ->
  Room.completes (cs_from lens l (k + m)) n left ->
  Room.completes (cs_from lens (l + k) m) n (2 ^ Z.of_nat k * left).
Proof.
  induction k as [|k IH]; intros m l left n Z0 C.
  - rewrite Nat.add_0_r. change (2 ^ Z.of_nat 0) with 1. rewrite Z.mul_1_l.
    exact C.
  - unfold cs_from in C. cbn [Nat.add seq map Room.completes] in C.
    fold (cs_from lens (S l) (k + m)) in C.
    rewrite (Z0 l) in C by lia. change (Z.of_nat 0) with 0 in C.
    rewrite !Z.sub_0_r in C. destruct C as (_ & _ & C).
    assert (Z1 : forall i, (S l <= i < S l + k)%nat ->
              count_occ Nat.eq_dec lens i = 0%nat)
      by (intros i Hi; apply Z0; lia).
    pose proof (IH m (S l) (2 * left) n Z1 C) as C2.
    replace (l + S k)%nat with (S l + k)%nat by lia.
    replace (2 ^ Z.of_nat (S k) * left) with (2 ^ Z.of_nat k * (2 * left)).
    + exact C2.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

(** ** The two theorems *)

Theorem lens_enough lens :
  full 15 lens -> (length lens <= 286)%nat ->
  inflate_table LENS lens 9 <> Not_enough.
Proof.
  intros Fu Hn NE.
  destruct (not_enough_count LENS lens 9 Fu NE) as (a & rest & W & Hs & T).
  set (max := max_from (counts lens) 15) in *.
  set (root := Nat.max (Nat.min 9 max) (lenof lens a)) in *.
  unfold too_much, ENOUGH_LENS in T. apply Z.ltb_lt in T.
  assert (Ia : In a (sorted lens)) by (rewrite W; now left).
  assert (A15 : (1 <= lenof lens a <= 15)%nat) by (apply in_sorted in Ia; lia).
  pose proof (Hs a Ia) as [_ Am].
  assert (R9 : (9 <= 15)%nat) by lia.
  pose proof (completes_from lens 9 Fu R9 15 1 2 (le_n 1) eq_refl (inv_first lens))
    as C.
  pose proof (total_counts lens 1 15) as Tn.
  destruct (Nat.le_gt_cases max 9) as [Small|Big].
  - (* no code is longer than the root *)
    rewrite closes_none in T.
    2:{ intros s Is. destruct (Hs s Is). unfold root. lia. }
    assert (P : 2 ^ Z.of_nat root <= 2 ^ 9)
      by (apply Z.pow_le_mono_r; unfold root; lia).
    change (2 ^ 9) with 512 in P. lia.
  - destruct (Nat.le_gt_cases (lenof lens a) 9) as [A9|A10].
    + (* the root is nine bits *)
      assert (R : root = 9%nat) by (unfold root; lia).
      rewrite R, (closes_reckon lens 9 Fu R9) in T.
      assert (Len : length (cs_from lens 1 15) = 15%nat) by reflexivity.
      assert (N286 : total (cs_from lens 1 15) <= 286) by lia.
      pose proof (Room.lens_room _ _ Len C N286) as B.
      unfold Room.reckon in B. change (Z.of_nat 9) with 9 in T. lia.
    + (* no code of nine bits or fewer: too many symbols *)
      assert (Z0 : forall i, (1 <= i < 1 + 9)%nat ->
                count_occ Nat.eq_dec lens i = 0%nat).
      { intros i Hi. apply (no_short lens a i); [|lia|lia].
        intros s Is. now destruct (Hs s Is). }
      pose proof (skip_zeros lens 9 6 1 2 _ Z0 C) as C2.
      assert (NEl : cs_from lens (1 + 9) 6 <> []) by (cbn; discriminate).
      pose proof (Room.completes_between _ _ _ NEl C2) as [Lo _].
      change (2 ^ Z.of_nat 9 * 2) with 1024 in Lo. lia.
Qed.

Theorem dists_enough lens :
  full 15 lens -> (length lens <= 30)%nat ->
  inflate_table DISTS lens 6 <> Not_enough.
Proof.
  intros Fu Hn NE.
  destruct (not_enough_count DISTS lens 6 Fu NE) as (a & rest & W & Hs & T).
  set (max := max_from (counts lens) 15) in *.
  set (root := Nat.max (Nat.min 6 max) (lenof lens a)) in *.
  unfold too_much, ENOUGH_DISTS in T. apply Z.ltb_lt in T.
  assert (Ia : In a (sorted lens)) by (rewrite W; now left).
  assert (A15 : (1 <= lenof lens a <= 15)%nat) by (apply in_sorted in Ia; lia).
  pose proof (Hs a Ia) as [_ Am].
  assert (R6 : (6 <= 15)%nat) by lia.
  pose proof (completes_from lens 6 Fu R6 15 1 2 (le_n 1) eq_refl (inv_first lens))
    as C.
  pose proof (total_counts lens 1 15) as Tn.
  destruct (Nat.le_gt_cases max 6) as [Small|Big].
  - rewrite closes_none in T.
    2:{ intros s Is. destruct (Hs s Is). unfold root. lia. }
    assert (P : 2 ^ Z.of_nat root <= 2 ^ 6)
      by (apply Z.pow_le_mono_r; unfold root; lia).
    change (2 ^ 6) with 64 in P. lia.
  - destruct (Nat.le_gt_cases (lenof lens a) 6) as [A6|A7].
    + assert (R : root = 6%nat) by (unfold root; lia).
      rewrite R, (closes_reckon lens 6 Fu R6) in T.
      assert (Len : length (cs_from lens 1 15) = 15%nat) by reflexivity.
      assert (N30 : total (cs_from lens 1 15) <= 30) by lia.
      pose proof (Room.dists_room _ _ Len C N30) as B.
      unfold Room.reckon in B. change (Z.of_nat 6) with 6 in T. lia.
    + assert (Z0 : forall i, (1 <= i < 1 + 6)%nat ->
                count_occ Nat.eq_dec lens i = 0%nat).
      { intros i Hi. apply (no_short lens a i); [|lia|lia].
        intros s Is. now destruct (Hs s Is). }
      pose proof (skip_zeros lens 6 9 1 2 _ Z0 C) as C2.
      assert (NEl : cs_from lens (1 + 6) 9 <> []) by (cbn; discriminate).
      pose proof (Room.completes_between _ _ _ NEl C2) as [Lo _].
      change (2 ^ Z.of_nat 6 * 2) with 128 in Lo. lia.
Qed.

(** **For any lengths at all,** complete or not: the model never says
    there is not room enough, for the two tables of a block. *)
Theorem lens_room_is_enough lens :
  Forall (fun l => (l <= 15)%nat) lens -> (length lens <= 286)%nat ->
  inflate_table LENS lens 9 <> Not_enough.
Proof.
  intros Fa Hn NE. pose proof (Total.model_answers LENS lens 9 Fa) as M.
  rewrite NE in M. destruct M as [Fu _]. exact (lens_enough lens Fu Hn NE).
Qed.

Theorem dists_room_is_enough lens :
  Forall (fun l => (l <= 15)%nat) lens -> (length lens <= 30)%nat ->
  inflate_table DISTS lens 6 <> Not_enough.
Proof.
  intros Fa Hn NE. pose proof (Total.model_answers DISTS lens 6 Fa) as M.
  rewrite NE in M. destruct M as [Fu _]. exact (dists_enough lens Fu Hn NE).
Qed.

(** **So a complete code gets its table,** at the root that inflate asks
    for, and a lookup in it gives exactly what the specification reads:
    the entry of the symbol, the bits of its code taken and no more. *)
Theorem lens_table_built lens :
  full 15 lens -> (length lens <= 286)%nat ->
  exists t root, inflate_table LENS lens 9 = Built t root
    /\ forall b, Final.agrees_exactly LENS lens root t b.
Proof.
  intros Fu Hn.
  pose proof (Final.inflate_table_decodes_exactly LENS lens 9 Fu) as K.
  pose proof (lens_enough lens Fu Hn) as NE.
  destruct (inflate_table LENS lens 9) as [t r| | |];
    [now exists t, r|contradiction|now contradiction NE|contradiction].
Qed.

Theorem dists_table_built lens :
  full 15 lens -> (length lens <= 30)%nat ->
  exists t root, inflate_table DISTS lens 6 = Built t root
    /\ forall b, Final.agrees_exactly DISTS lens root t b.
Proof.
  intros Fu Hn.
  pose proof (Final.inflate_table_decodes_exactly DISTS lens 6 Fu) as K.
  pose proof (dists_enough lens Fu Hn) as NE.
  destruct (inflate_table DISTS lens 6) as [t r| | |];
    [now exists t, r|contradiction|now contradiction NE|contradiction].
Qed.
