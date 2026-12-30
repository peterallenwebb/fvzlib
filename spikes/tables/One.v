(** The two codes that are not complete and that zlib takes: one symbol
    of one bit, and no symbol at all.  The specification allows both
    for distances (Deflate.v, single_code and no_code). *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Final.
Import ListNotations.
Open Scope nat_scope.

Lemma only_one {A : Type} (l : list A) (n : A) :
  NoDup l -> (forall s, In s l <-> s = n) -> l = [n].
Proof.
  intros N H. destruct l as [|x [|y r]].
  - exfalso. apply (proj2 (H n) eq_refl).
  - f_equal. apply H. now left.
  - exfalso. assert (x = n) by (apply H; now left).
    assert (y = n) by (apply H; right; now left).
    subst. inversion N as [|? ? Nin _]. apply Nin. now left.
Qed.

Lemma flat_map_nil {A B : Type} (f : A -> list B) xs :
  (forall x, In x xs -> f x = []) -> flat_map f xs = [].
Proof.
  induction xs as [|x xs IH]; intro H; [reflexivity|]. cbn [flat_map].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
  intros y Hy. apply H. now right.
Qed.

Lemma no_space : forall r,
  (forall m, nth m r 0 = 0) -> list_sum (map (weight 15) r) = 0.
Proof.
  induction r as [|a r IH]; intro H; [reflexivity|].
  cbn [map]. rewrite list_sum_cons, IH.
  - pose proof (H 0) as H0. cbn [nth] in H0. now rewrite H0.
  - intro m. exact (H (S m)).
Qed.

Lemma one_space : forall lens n,
  nth n lens 0 = 1 -> (forall m, m <> n -> nth m lens 0 = 0) ->
  list_sum (map (weight 15) lens) = 2 ^ 14.
Proof.
  induction lens as [|a r IH]; intros n One Rest.
  - destruct n; discriminate.
  - cbn [map]. rewrite list_sum_cons. destruct n as [|n].
    + cbn [nth] in One. subst a. rewrite no_space; [reflexivity|].
      intro m. exact (Rest (S m) ltac:(discriminate)).
    + pose proof (Rest 0 ltac:(discriminate)) as A0. cbn [nth] in A0. subst a.
      rewrite (IH n); [reflexivity|exact One|].
      intros m Hm. apply (Rest (S m)). congruence.
Qed.

(** A lookup that comes to an entry that is not a link. *)
Lemma look_direct (t : table) root b op bts val :
  nth (Z.to_nat (number_of root b)) t None = Some (op, bts, val) ->
  negb (op =? 0)%Z && (Z.land op 240 =? 0)%Z = false ->
  Z.to_nat bts <= length b ->
  look t root b = Found (op, bts, val) (Z.to_nat bts) (skipn (Z.to_nat bts) b).
Proof.
  intros N C L. unfold look. rewrite N, C.
  replace (length b <? Z.to_nat bts) with false
    by (symmetry; apply Nat.ltb_ge; lia).
  reflexivity.
Qed.

Section Within.
Variables (lens : list nat) (n : nat).
Hypothesis One : nth n lens 0 = 1.
Hypothesis Rest : forall m, m <> n -> nth m lens 0 = 0.

Lemma n_in : n < length lens.
Proof.
  destruct (Nat.lt_ge_cases n (length lens)) as [H|H]; [exact H|].
  rewrite nth_overflow in One by exact H. discriminate.
Qed.

Lemma all_small : Forall (fun l => l <= 15) lens.
Proof.
  apply Forall_forall. intros l Hl.
  destruct (In_nth lens l 0 Hl) as (i & _ & <-).
  destruct (Nat.eq_dec i n) as [->|N]; [rewrite One; lia|rewrite (Rest i N); lia].
Qed.

Lemma sorted_one : sorted lens = [n].
Proof.
  rewrite sorted_is. change (seq 1 15) with (1 :: seq 2 14). cbn [flat_map].
  rewrite (flat_map_nil (chunk lens) (seq 2 14)).
  - rewrite app_nil_r. apply only_one.
    + unfold chunk. apply NoDup_filter, seq_NoDup.
    + intro s. rewrite in_chunk. unfold lenof. split.
      * intros [_ E]. destruct (Nat.eq_dec s n) as [->|N]; [reflexivity|].
        rewrite (Rest s N) in E. discriminate.
      * intros ->. split; [exact n_in|exact One].
  - intros l Hl. apply in_seq in Hl.
    destruct (chunk lens l) as [|s r] eqn:E; [reflexivity|]. exfalso.
    assert (I : In s (chunk lens l)) by (rewrite E; now left).
    apply in_chunk in I. destruct I as [_ I]. unfold lenof in I.
    destruct (Nat.eq_dec s n) as [->|N];
      [rewrite One in I|rewrite (Rest s N) in I]; lia.
Qed.

Lemma space_one : space_used 15 lens = 2 ^ 14.
Proof. rewrite space_used_weight. exact (one_space lens n One Rest). Qed.

Lemma fits_one : fits 15 lens.
Proof.
  split; [exact all_small|]. rewrite space_one. apply Nat.pow_le_mono_r; lia.
Qed.

Lemma max_one : max_from (counts lens) 15 = 1.
Proof.
  assert (L1 : 1 <= max_from (counts lens) 15).
  { apply max_from_at_least; [lia|]. rewrite counts_nth by lia.
    apply count_occ_some. rewrite <- One. apply nth_In. exact n_in. }
  assert (M0 : max_from (counts lens) 15 <> 0) by lia.
  destruct (max_from_has (counts lens) 15 M0) as [Cm Lm].
  rewrite counts_nth in Cm by exact Lm. apply count_occ_some in Cm.
  destruct (In_nth lens _ 0 Cm) as (i & _ & E).
  destruct (Nat.eq_dec i n) as [->|N];
    [rewrite One in E|rewrite (Rest i N) in E]; lia.
Qed.

Lemma value_one : code_value lens n = 0.
Proof.
  pose proof (value_before lens [] n [] sorted_one) as V.
  unfold U, wsum in V. cbn [map list_sum] in V.
  apply Nat.eq_mul_0 in V. destruct V as [V|V]; [exact V|].
  exfalso. revert V. apply Nat.pow_nonzero. lia.
Qed.

(** **The table for one symbol of one bit:** the symbol's entry where
    the bit is 0, and zlib's mark of an invalid code where it is 1. *)
Theorem single_code_table ty bits :
  ty <> CODES ->
  inflate_table ty lens bits
  = Built [Some (entry_for ty n 1%Z); Some (64, 1, 0)%Z] 1.
Proof.
  intro Ty. unfold inflate_table, MAXBITS. cbv zeta. rewrite max_one.
  change (1 =? 0) with false. cbv iota.
  change (min_from (counts lens) 1 1 15) with 1.
  replace (Nat.max (Nat.min bits 1) 1) with 1 by lia.
  pose proof (left_is lens all_small) as L.
  destruct (left_from (counts lens) 1 15 1) as [L0|].
  2:{ exfalso. rewrite space_one, Nat2Z.inj_pow in L.
      change (Z.of_nat 2) with 2%Z in L. change (Z.of_nat 14) with 14%Z in L. lia. }
  replace ((0 <? L0)%Z && (match ty with CODES => true | _ => false end
                           || negb (1 =? 1)))
    with false
    by (destruct ty; [contradiction| |]; cbn; now rewrite Bool.andb_false_r).
  rewrite (too_much_small ty 1) by lia.
  pose proof (make_single ty lens (sorted lens) 1 1 (le_n 1)) as K.
  assert (K15 : 1 <= 15) by lia. specialize (K K15 [] [] n 0%Z
    (repeat None (2 ^ 1)) (counts lens) (2 ^ Z.of_nat 1)%Z
    (S (length (sorted lens))) sorted_one).
  assert (Ln : lenof lens n = 1) by exact One.
  assert (K1 : ascending (map (lenof lens) [n])) by (split; [intros y []|exact I]).
  specialize (K K1).
  assert (K2 : forall y, In y (map (lenof lens) [n]) -> 1 <= y <= 1).
  { intros y [<-|[]]. rewrite Ln. lia. }
  specialize (K K2).
  assert (K3 : In 1 (map (lenof lens) [n])) by (left; exact Ln).
  specialize (K K3 eq_refl).
  assert (K4 : forall l, 1 <= l <= 15 ->
            nth l (counts lens) 0
            = count_occ Nat.eq_dec (map (lenof lens) [n]) l).
  { intros l Hl. rewrite counts_nth by lia. rewrite <- sorted_one.
    symmetry. now apply count_sorted. }
  specialize (K K4).
  assert (K5 : length (@nil nat) < S (length (sorted lens))) by (cbn; lia).
  specialize (K K5).
  cbn [single length] in K. rewrite Ln in K.
  match goal with
  | |- ?g = _ => match type of K with ?m = _ => change g with m end
  end.
  rewrite K. change (Z.of_nat 1) with 1%Z.
  generalize (entry_for ty n 1%Z). intro e. reflexivity.
Qed.

(** **What a lookup in it gives,** beside the specification's reader. *)
Theorem single_code_decodes ty bits :
  ty <> CODES ->
  exists t, inflate_table ty lens bits = Built t 1 /\
  forall b,
    match read_symbol (code_table lens) b with
    | Ok (s, rest) =>
        exists e, look t 1 b = Found e (length b - length rest) rest
                  /\ means e = means (entry_for ty s 0%Z)
    | Short => look t 1 b = More
    | Bad => exists e rest, look t 1 b = Found e 1 rest
                            /\ means e = Invalid_code
    end.
Proof.
  intro Ty. exists [Some (entry_for ty n 1%Z); Some (64, 1, 0)%Z].
  split; [now apply single_code_table|]. intro b.
  assert (In_s : In n (sorted lens)) by (rewrite sorted_one; now left).
  assert (Ln : lenof lens n = 1) by exact One.
  assert (Cb : code_bits (lenof lens n) (code_value lens n) = [false]).
  { rewrite Ln, value_one. reflexivity. }
  destruct (entry_shape ty n 1%Z) as (op & val & Ee & Cond & Mn).
  rewrite Ee.
  destruct b as [|[|] r].
  - (* no bits: both want more *)
    destruct (read_is lens [] n fits_one In_s) as [_ RS].
    { rewrite Cb, Ln. reflexivity. }
    rewrite RS by (rewrite Ln; cbn; lia). reflexivity.
  - (* the bit is 1: no code, and the mark of an invalid code *)
    assert (RB : read_symbol (code_table lens) (true :: r) = Bad).
    { unfold read_symbol.
      destruct (find (code_starts (true :: r)) (code_table lens))
        as [[s0 [c0|]]|] eqn:Fd.
      - exfalso. apply find_some in Fd. destruct Fd as [I0 St].
        apply code_table_ok in I0. unfold code_starts in St. cbn [snd] in St.
        symmetry in I0. apply code_some in I0. destruct I0 as [Nz ->].
        destruct (Nat.eq_dec s0 n) as [->|N];
          [|apply Nz; apply Rest; exact N].
        rewrite One, value_one in St. vm_compute in St. discriminate.
      - reflexivity.
      - destruct (existsb (begins_a_code (true :: r)) (code_table lens)) eqn:Ex;
          [|reflexivity].
        exfalso. apply existsb_exists in Ex. destruct Ex as ([s0 c0] & I0 & Bg).
        apply code_table_ok in I0. unfold begins_a_code in Bg. cbn [snd] in Bg.
        destruct c0 as [c0|]; [|discriminate].
        symmetry in I0. apply code_some in I0. destruct I0 as [Nz ->].
        destruct (Nat.eq_dec s0 n) as [->|N];
          [|apply Nz; apply Rest; exact N].
        rewrite One, value_one in Bg. vm_compute in Bg. discriminate. }
    rewrite RB. exists (64, 1, 0)%Z, r. split; reflexivity.
  - (* the bit is 0: the symbol *)
    destruct (read_is lens (false :: r) n fits_one In_s) as [RS _].
    { rewrite Cb, Ln. reflexivity. }
    rewrite RS by (rewrite Ln; cbn [length]; lia). rewrite Ln.
    exists (op, 1%Z, val). split; [|exact Mn].
    cbn [skipn length].
    replace (S (length r) - length r) with 1 by lia.
    apply (look_direct _ 1 (false :: r) op 1%Z val);
      [reflexivity|exact Cond|cbn; lia].
Qed.

End Within.

(** **The specification's one-symbol code is this.** *)
Theorem single_code_is lens ty bits :
  single_code lens -> ty <> CODES ->
  exists t, inflate_table ty lens bits = Built t 1 /\
  forall b,
    match read_symbol (code_table lens) b with
    | Ok (s, rest) =>
        exists e, look t 1 b = Found e (length b - length rest) rest
                  /\ means e = means (entry_for ty s 0%Z)
    | Short => look t 1 b = More
    | Bad => exists e rest, look t 1 b = Found e 1 rest
                            /\ means e = Invalid_code
    end.
Proof.
  intros (n & One & Rest) Ty. exact (single_code_decodes lens n One Rest ty bits Ty).
Qed.

(** **No symbol at all:** the specification's reader finds no code in
    any bits, and every lookup of one bit or more comes to zlib's mark
    of an invalid code. *)
Theorem no_code_decodes ty lens bits :
  Forall (fun l => l = 0) lens ->
  exists t, inflate_table ty lens bits = Built t 1 /\
  means (64, 1, 0)%Z = Invalid_code /\
  forall b,
    read_symbol (code_table lens) b = Bad
    /\ (b <> [] -> exists rest, look t 1 b = Found (64, 1, 0)%Z 1 rest).
Proof.
  intro Z0. exists [Some (64, 1, 0)%Z; Some (64, 1, 0)%Z].
  split; [now apply no_codes_table|]. split; [reflexivity|]. intro b.
  assert (No : forall s c, In (s, c) (code_table lens) -> c = None).
  { intros s c I0. apply code_table_ok in I0. subst c. unfold code.
    destruct (Nat.lt_ge_cases s (length lens)) as [H|H].
    - rewrite Forall_forall in Z0. rewrite (Z0 _ (nth_In lens 0 H)). reflexivity.
    - rewrite nth_overflow by exact H. reflexivity. }
  split.
  - unfold read_symbol.
    destruct (find (code_starts b) (code_table lens)) as [[s0 [c0|]]|] eqn:Fd.
    + apply find_some in Fd. destruct Fd as [I0 _]. apply No in I0. discriminate.
    + reflexivity.
    + destruct (existsb (begins_a_code b) (code_table lens)) eqn:Ex; [|reflexivity].
      exfalso. apply existsb_exists in Ex. destruct Ex as ([s0 c0] & I0 & Bg).
      apply No in I0. subst c0. discriminate.
  - intro Nb. destruct b as [|[|] r]; [contradiction| |]; exists r; reflexivity.
Qed.
