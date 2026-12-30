(** What the writes of the walk leave in the table, and facts about the
    number that bits make. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk.
Import ListNotations.
Open Scope Z_scope.

Lemma pow2_nat_Z n : Z.of_nat (2 ^ n) = 2 ^ Z.of_nat n.
Proof. rewrite Nat2Z.inj_pow. reflexivity. Qed.

(** ** One write *)

Lemma fill_length n here incr : forall at_ t,
  length (fill n at_ incr here t) = length t.
Proof.
  induction n as [|n IH]; intros at_ t; [reflexivity|].
  cbn [fill]. now rewrite IH, set_at_length.
Qed.

Lemma fill_some n here incr : forall at_ t j e,
  0 <= at_ -> 0 <= incr ->
  nth j (fill n at_ incr here t) None = Some e ->
  (e = here /\ exists k, (k < n)%nat /\ Z.of_nat j = at_ + Z.of_nat k * incr)
  \/ nth j t None = Some e.
Proof.
  induction n as [|n IH]; intros at_ t j e A I H; [now right|].
  cbn [fill] in H. apply IH in H; [|lia|lia].
  destruct H as [(E & k & K & J)|H].
  - left. split; [exact E|]. exists (S k). split; [lia|].
    rewrite Nat2Z.inj_succ. lia.
  - rewrite nth_set_at in H.
    destruct ((j =? Z.to_nat at_)%nat && (Z.to_nat at_ <? length t)%nat) eqn:C.
    + left. apply andb_prop in C. destruct C as [C _]. apply Nat.eqb_eq in C.
      split; [congruence|]. exists 0%nat. split; [lia|]. subst j.
      rewrite Z2Nat.id by exact A. lia.
    + now right.
Qed.

Lemma fill_keeps n here incr : forall at_ t j,
  nth j t None = Some here -> nth j (fill n at_ incr here t) None = Some here.
Proof.
  induction n as [|n IH]; intros at_ t j H; [exact H|].
  cbn [fill]. apply IH. rewrite nth_set_at.
  destruct ((j =? Z.to_nat at_)%nat && (Z.to_nat at_ <? length t)%nat);
    [reflexivity|exact H].
Qed.

Lemma fill_not_none n here incr : forall at_ t j,
  nth j t None <> None -> nth j (fill n at_ incr here t) None <> None.
Proof.
  induction n as [|n IH]; intros at_ t j H; [exact H|].
  cbn [fill]. apply IH. rewrite nth_set_at.
  destruct ((j =? Z.to_nat at_)%nat && (Z.to_nat at_ <? length t)%nat);
    [discriminate|exact H].
Qed.

Lemma fill_hit n here incr : forall at_ t j k,
  0 <= at_ -> 0 <= incr -> (k < n)%nat ->
  Z.of_nat j = at_ + Z.of_nat k * incr -> (j < length t)%nat ->
  nth j (fill n at_ incr here t) None = Some here.
Proof.
  induction n as [|n IH]; intros at_ t j k A I K J L; [lia|].
  cbn [fill]. destruct k as [|k].
  - apply fill_keeps. rewrite nth_set_at.
    assert (E : j = Z.to_nat at_) by lia. subst j.
    rewrite Nat.eqb_refl.
    replace (Z.to_nat at_ <? length t)%nat with true
      by (symmetry; now apply Nat.ltb_lt).
    reflexivity.
  - apply (IH (at_ + incr) _ j k); [lia|lia|lia| |now rewrite set_at_length].
    rewrite Nat2Z.inj_succ in J. lia.
Qed.

(** A write of the walk: every place below [2 ^ root] whose low [l]
    bits are [h]. *)
Lemma fill_low here l root h t j :
  0 <= h < 2 ^ Z.of_nat l -> (l <= root)%nat ->
  (j < 2 ^ root)%nat -> length t = (2 ^ root)%nat ->
  Z.of_nat j mod 2 ^ Z.of_nat l = h ->
  nth j (fill (2 ^ (root - l)) h (2 ^ Z.of_nat l) here t) None = Some here.
Proof.
  intros Hh Hl Hj Ht Hm.
  assert (P : 0 < 2 ^ Z.of_nat l) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod (Z.of_nat j) (2 ^ Z.of_nat l) ltac:(lia)) as D.
  assert (Q : 0 <= Z.of_nat j / 2 ^ Z.of_nat l) by (apply Z.div_pos; lia).
  apply (fill_hit _ _ _ _ _ _ (Z.to_nat (Z.of_nat j / 2 ^ Z.of_nat l)));
    [lia|lia| | |lia].
  - apply Nat2Z.inj_lt. rewrite Z2Nat.id by exact Q. rewrite pow2_nat_Z.
    apply Z.div_lt_upper_bound; [exact P|].
    rewrite <- Z.pow_add_r by lia.
    replace (Z.of_nat l + Z.of_nat (root - l)) with (Z.of_nat root) by lia.
    rewrite <- pow2_nat_Z. lia.
  - rewrite Z2Nat.id by exact Q. lia.
Qed.

(** ** All the writes *)

Section Writes.
Context (ty : codetype) (lens : list nat) (root : nat).

Let lo (p : nat * Z) : nat := lenof lens (fst p).

Lemma writes_length ws : forall t,
  length (fold_left (write ty lens root) ws t) = length t.
Proof.
  induction ws as [|p ws IH]; intro t; [reflexivity|].
  cbn [fold_left]. rewrite IH. apply fill_length.
Qed.

Lemma writes_keep ws : forall t j,
  nth j t None <> None ->
  nth j (fold_left (write ty lens root) ws t) None <> None.
Proof.
  induction ws as [|p ws IH]; intros t j H; [exact H|].
  cbn [fold_left]. apply IH. now apply fill_not_none.
Qed.

(** What is found in a place was written there by a write whose low
    bits the place has, or was there before. *)
Lemma writes_sound ws : forall t j e,
  (forall p, In p ws -> 0 <= snd p < 2 ^ Z.of_nat (lo p)) ->
  nth j (fold_left (write ty lens root) ws t) None = Some e ->
  nth j t None = Some e
  \/ exists p, In p ws /\ e = entry_for ty (fst p) (Z.of_nat (lo p))
               /\ Z.of_nat j mod 2 ^ Z.of_nat (lo p) = snd p.
Proof.
  induction ws as [|p ws IH]; intros t j e B H; [now left|].
  cbn [fold_left] in H.
  apply IH in H; [|intros q Hq; apply B; now right].
  destruct H as [H|(q & Hq & E & M)].
  - pose proof (B p ltac:(now left)) as Bp.
    assert (P : 0 < 2 ^ Z.of_nat (lo p)) by (apply Z.pow_pos_nonneg; lia).
    apply fill_some in H; [|lia|lia].
    destruct H as [(E & k & _ & J)|H]; [|now left].
    right. exists p. split; [now left|]. split; [exact E|].
    rewrite J. unfold lo. rewrite Z.mod_add by (unfold lo in P; lia).
    apply Z.mod_small. exact Bp.
  - right. exists q. split; [now right|]. split; assumption.
Qed.

(** A place whose low bits a write has is written. *)
Lemma writes_hit ws : forall t j p,
  In p ws -> 0 <= snd p < 2 ^ Z.of_nat (lo p) -> (lo p <= root)%nat ->
  (j < 2 ^ root)%nat -> length t = (2 ^ root)%nat ->
  Z.of_nat j mod 2 ^ Z.of_nat (lo p) = snd p ->
  nth j (fold_left (write ty lens root) ws t) None <> None.
Proof.
  induction ws as [|q ws IH]; intros t j p I B L J T M; [contradiction|].
  cbn [fold_left]. destruct I as [->|I].
  - apply writes_keep. unfold write.
    rewrite (fill_low _ (lo p) root (snd p) t j B L J T M). discriminate.
  - apply (IH _ j p I B L J); [|exact M].
    unfold write. now rewrite fill_length.
Qed.

End Writes.

(** ** The number that bits make *)

Lemma number_of_mod l : forall n bits,
  (l <= n)%nat ->
  number_of n bits mod 2 ^ Z.of_nat l = number_of l bits.
Proof.
  induction l as [|l IH]; intros n bits H.
  - change (2 ^ Z.of_nat 0) with 1. now rewrite Z.mod_1_r.
  - destruct n as [|n]; [lia|]. destruct bits as [|b bits].
    + cbn [number_of]. apply Z.mod_0_l.
      apply Z.pow_nonzero; lia.
    + cbn [number_of]. rewrite <- (IH n bits ltac:(lia)).
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      set (P := 2 ^ Z.of_nat l). set (X := number_of n bits).
      assert (0 < P) by (apply Z.pow_pos_nonneg; lia).
      pose proof (Z.div_mod X P ltac:(lia)) as D.
      pose proof (Z.mod_pos_bound X P ltac:(lia)) as Bd.
      symmetry. apply (Z.mod_unique _ _ (X / P)); [left; destruct b; lia|].
      destruct b; lia.
Qed.

Lemma number_of_app_exact c rest : forall l,
  length c = l -> number_of l (c ++ rest) = number_of l c.
Proof.
  induction c as [|b c IH]; intros l H; subst l; [reflexivity|].
  cbn [length app number_of]. now rewrite (IH (length c) eq_refl).
Qed.

Lemma number_of_inj l : forall x y,
  length x = l -> length y = l ->
  number_of l x = number_of l y -> x = y.
Proof.
  induction l as [|l IH]; intros x y Hx Hy E.
  - destruct x, y; try discriminate. reflexivity.
  - destruct x as [|a x], y as [|b y]; try discriminate.
    cbn [length] in Hx, Hy. cbn [number_of] in E.
    assert (a = b /\ number_of l x = number_of l y) as [-> E']
      by (destruct a, b; lia).
    f_equal. apply IH; [lia|lia|exact E'].
Qed.

Lemma number_of_zeros n k : number_of n (repeat false k) = 0.
Proof.
  revert k. induction n as [|n IH]; intro k; [reflexivity|].
  destruct k as [|k]; [reflexivity|]. cbn [repeat number_of]. rewrite IH. lia.
Qed.

Lemma number_of_pad n : forall bits k,
  number_of n (bits ++ repeat false k) = number_of n bits.
Proof.
  induction n as [|n IH]; intros bits k; [reflexivity|].
  destruct bits as [|b bits].
  - cbn [app]. rewrite number_of_zeros. reflexivity.
  - cbn [app number_of]. now rewrite IH.
Qed.

Lemma number_of_firstn n : forall bits,
  number_of n (firstn n bits) = number_of n bits.
Proof.
  induction n as [|n IH]; intro bits; [reflexivity|].
  destruct bits as [|b bits]; [reflexivity|].
  cbn [firstn number_of]. now rewrite IH.
Qed.

(** [bits] made [l] long: cut, or filled out with noughts as zlib's bit
    buffer is. *)
Definition pad (l : nat) (bits : list bool) : list bool :=
  firstn l (bits ++ repeat false l).

Lemma pad_length l bits : length (pad l bits) = l.
Proof.
  unfold pad. rewrite length_firstn, length_app, repeat_length. lia.
Qed.

Lemma number_of_pad_is l bits : number_of l (pad l bits) = number_of l bits.
Proof. unfold pad. now rewrite number_of_firstn, number_of_pad. Qed.

Lemma number_of_value n : forall bits,
  length bits = n -> number_of n bits = Z.of_nat (value_of bits).
Proof.
  induction n as [|n IH]; intros bits H.
  - destruct bits; [reflexivity|discriminate].
  - destruct bits as [|b bits]; [discriminate|]. cbn [length] in H.
    cbn [number_of value_of]. rewrite (IH bits) by lia.
    destruct b; cbn [Nat.b2n]; lia.
Qed.

Lemma number_of_range n bits : 0 <= number_of n bits < 2 ^ Z.of_nat n.
Proof. apply number_of_bound. Qed.
