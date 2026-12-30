(** Lemmas about the pieces of the model of inflate_table. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
Require Import Table.
Import ListNotations.
Open Scope Z_scope.

(** ** The number that bits make *)

Lemma number_of_bound n bits : 0 <= number_of n bits < 2 ^ Z.of_nat n.
Proof.
  revert bits. induction n as [|n IH]; intro bits.
  - cbn [number_of]. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. lia.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    assert (0 < 2 ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
    destruct bits as [|b bits].
    + cbn [number_of]. lia.
    + cbn [number_of]. specialize (IH bits). destruct b; lia.
Qed.

Lemma number_of_snoc c b :
  number_of (S (length c)) (c ++ [b])
  = number_of (length c) c + (if b then 2 ^ Z.of_nat (length c) else 0).
Proof.
  induction c as [|x c IH].
  - cbn. destruct b; reflexivity.
  - cbn [length app]. change (number_of (S (S (length c))) (x :: c ++ [b]))
      with ((if x then 1 else 0) + 2 * number_of (S (length c)) (c ++ [b])).
    rewrite IH. cbn [number_of]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    destruct b; lia.
Qed.

(** ** The backward increment *)

Lemma back_increment_low j h h' :
  h mod 2 ^ Z.of_nat j = h' mod 2 ^ Z.of_nat j ->
  back_increment j h = back_increment j h'.
Proof.
  revert h h'. induction j as [|j IH]; intros h h' E; [reflexivity|].
  cbn [back_increment].
  rewrite Nat2Z.inj_succ in E.
  assert (Eb : Z.testbit h (Z.of_nat j) = Z.testbit h' (Z.of_nat j)).
  { rewrite <- (Z.mod_pow2_bits_low h (Z.succ (Z.of_nat j)) (Z.of_nat j)) by lia.
    rewrite <- (Z.mod_pow2_bits_low h' (Z.succ (Z.of_nat j)) (Z.of_nat j)) by lia.
    now rewrite E. }
  assert (El : h mod 2 ^ Z.of_nat j = h' mod 2 ^ Z.of_nat j).
  { assert (P : 2 ^ Z.succ (Z.of_nat j) = 2 ^ Z.of_nat j * 2)
      by (rewrite Z.pow_succ_r by lia; lia).
    rewrite P in E.
    assert (Q : forall x, x mod 2 ^ Z.of_nat j
                     = (x mod (2 ^ Z.of_nat j * 2)) mod 2 ^ Z.of_nat j).
    { intro x. rewrite Z.rem_mul_r by lia.
      rewrite (Z.mul_comm (2 ^ Z.of_nat j)), Z.mod_add by lia.
      now rewrite Z.mod_mod by lia. }
    rewrite (Q h), (Q h'), E. reflexivity. }
  rewrite Eb. destruct (Z.testbit h' (Z.of_nat j)).
  - now apply IH.
  - change (2 ^ Z.of_nat j - 1) with (Z.pred (2 ^ Z.of_nat j)).
    rewrite <- Z.ones_equiv, !Z.land_ones by lia. now rewrite El.
Qed.

(** The next code of the same length, on the bits of the value from
    the lowest: add one, and all noughts when it overflows. *)
Fixpoint add_one (low_first : list bool) : list bool :=
  match low_first with
  | [] => []
  | false :: r => true :: r
  | true :: r => false :: add_one r
  end.

Lemma add_one_length l : length (add_one l) = length l.
Proof. induction l as [|[|] l IH]; cbn; auto. Qed.

(** A code's bits in the order of the stream begin with the highest bit
    of its value.  The next code, in that order. *)
Definition next_code_bits (c : list bool) : list bool := rev (add_one (rev c)).

Lemma next_code_bits_length c : length (next_code_bits c) = length c.
Proof. unfold next_code_bits. now rewrite length_rev, add_one_length, length_rev. Qed.

(** **The backward increment of zlib is the next code.**  [huff] is the
    number the code's bits make, the first bit of the stream lowest. *)
Theorem back_increment_next c :
  back_increment (length c) (number_of (length c) c)
  = number_of (length c) (next_code_bits c).
Proof.
  induction c as [|b c IH] using rev_ind; [reflexivity|].
  rewrite length_app, Nat.add_1_r. cbn [back_increment].
  rewrite number_of_snoc.
  pose proof (number_of_bound (length c) c) as Bd.
  set (n := number_of (length c) c) in *. set (P := 2 ^ Z.of_nat (length c)) in *.
  unfold next_code_bits. rewrite rev_app_distr. cbn [rev app].
  destruct b.
  - (* the bit is set: carry *)
    assert (T : Z.testbit (n + P) (Z.of_nat (length c)) = true).
    { unfold P. rewrite Z.add_comm.
      replace (2 ^ Z.of_nat (length c) + n) with (n + 1 * 2 ^ Z.of_nat (length c)) by lia.
      rewrite Z.testbit_eqb by lia.
      rewrite Z.div_add by lia. rewrite Z.div_small by lia. reflexivity. }
    rewrite T. cbn [add_one rev].
    rewrite (back_increment_low (length c) (n + P) n).
    + rewrite IH. unfold next_code_bits.
      set (d := rev (add_one (rev c))).
      assert (Ld : length d = length c)
        by (unfold d; now rewrite length_rev, add_one_length, length_rev).
      rewrite <- Ld. rewrite number_of_snoc. lia.
    + unfold P. replace (n + 2 ^ Z.of_nat (length c))
        with (n + 1 * 2 ^ Z.of_nat (length c)) by lia.
      now rewrite Z.mod_add by lia.
  - (* the bit is clear: set it, and the lower bits of the value go to nought *)
    rewrite Z.add_0_r.
    assert (T : Z.testbit n (Z.of_nat (length c)) = false).
    { rewrite Z.testbit_eqb by lia. rewrite Z.div_small by (unfold P in Bd; lia).
      reflexivity. }
    rewrite T. cbn [add_one rev]. rewrite rev_involutive.
    rewrite number_of_snoc. fold n. fold P.
    change (P - 1) with (Z.pred P). unfold P at 1.
    rewrite <- Z.ones_equiv, Z.land_ones by lia. fold P.
    rewrite Z.mod_small by lia. reflexivity.
Qed.
