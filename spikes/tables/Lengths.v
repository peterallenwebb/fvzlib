(** The sub-tables counted code by code are the count made length by
    length. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Exact Count Opens.
Require Room.
Import ListNotations.
Open Scope Z_scope.

(** ** Arithmetic *)

Lemma neg_div S K x :
  0 < S ->
  (S * K - x) / S = K - x / S - (if x mod S =? 0 then 0 else 1)
  /\ ((S * K - x) mod S =? 0) = (x mod S =? 0).
Proof.
  intro HS. assert (NZ : S <> 0) by lia.
  pose proof (Z.div_mod x S NZ) as D.
  pose proof (Z.mod_pos_bound x S HS) as B.
  set (q := x / S) in *. set (r := x mod S) in *.
  destruct (Z.eqb_spec r 0) as [E|N].
  - assert (Q : K - q = (S * K - x) / S)
      by (apply (Z.div_unique_pos _ S (K - q) 0); [lia|nia]).
    assert (M : 0 = (S * K - x) mod S)
      by (apply (Z.mod_unique_pos _ S (K - q) 0); [lia|nia]).
    rewrite <- Q, <- M. split; [lia|reflexivity].
  - assert (Q : K - q - 1 = (S * K - x) / S)
      by (apply (Z.div_unique_pos _ S (K - q - 1) (S - r)); [lia|nia]).
    assert (M : S - r = (S * K - x) mod S)
      by (apply (Z.mod_unique_pos _ S (K - q - 1) (S - r)); [lia|nia]).
    rewrite <- Q, <- M. split; [lia|]. apply Z.eqb_neq. lia.
Qed.

(** One length's share of the count, with what is carried from the
    length before and to the length after. *)
Lemma incr_step S K N C :
  0 < S ->
  Room.incr_at S (S * K - N) C + (if N mod S =? 0 then 0 else S)
  = S * ((N + C) / S - N / S) + (if (N + C) mod S =? 0 then 0 else 2 * S).
Proof.
  intro HS. unfold Room.incr_at.
  replace (S =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (neg_div S K N HS) as [D1 M1].
  replace (S * K - N - C) with (S * K - (N + C)) by lia.
  destruct (neg_div S K (N + C) HS) as [D2 M2].
  rewrite D1, D2, M2.
  destruct (N mod S =? 0); destruct ((N + C) mod S =? 0); cbv iota; ring.
Qed.

Lemma units b k N S W :
  0 < W -> 0 < S -> Z.of_nat b = N * W -> Z.of_nat k = S * W ->
  Z.of_nat (b / k) = N / S /\ (b mod k =? 0)%nat = (N mod S =? 0).
Proof.
  intros HW HS Eb Ek. split.
  - rewrite Nat2Z.inj_div, Eb, Ek. apply Z.div_mul_cancel_r; lia.
  - assert (M : Z.of_nat (b mod k) = (N mod S) * W).
    { rewrite Nat2Z.inj_mod, Eb, Ek. apply Z.mul_mod_distr_r; lia. }
    pose proof (Z.mod_pos_bound N S HS) as Bd.
    destruct (Nat.eqb_spec (b mod k) 0) as [E|E];
      destruct (Z.eqb_spec (N mod S) 0) as [E'|E']; try reflexivity; exfalso; nia.
Qed.

Section Within.
Variables (lens : list nat) (root : nat).
Hypothesis F : full 15 lens.
Hypothesis R15 : (root <= 15)%nat.

Local Abbreviation lo := (lenof lens) (only parsing).
Local Abbreviation U := (Order.U lens) (only parsing).
Local Abbreviation wt := (Order.wt lens) (only parsing).
Local Abbreviation blk := (Exact.blk root) (only parsing).
Local Abbreviation closes := (Opens.closes lens root) (only parsing).

(** ** Code by code to length by length *)

(** The entries of the sub-tables that end at length [l]. *)
Definition term (l : nat) : Z :=
  if (root <? l)%nat
  then 2 ^ Z.of_nat (l - root)
       * Z.of_nat (below 15 lens (S l) / blk - below 15 lens l / blk)
  else 0.

Fixpoint midsum (l m : nat) : Z :=
  match m with
  | O => 0
  | S m' => term l + midsum (S l) m'
  end.

Lemma closes_app xs ys : closes (xs ++ ys) = closes xs + closes ys.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [app Opens.closes]. rewrite IH. lia.
Qed.

(** Codes of one length, one after another from the place [B]. *)
Lemma tele l w : forall xs B,
  (forall x, In x xs -> lo x = l /\ wt x = w) ->
  (forall P a R, xs = P ++ a :: R -> U a = (B + length P * w)%nat) ->
  closes xs
  = if (root <? l)%nat
    then 2 ^ Z.of_nat (l - root)
         * Z.of_nat ((B + length xs * w) / blk - B / blk)
    else 0.
Proof.
  induction xs as [|a xs IH]; intros B H1 H2.
  - cbn [Opens.closes length]. rewrite Nat.mul_0_l, Nat.add_0_r, Nat.sub_diag.
    destruct (root <? l)%nat; [change (Z.of_nat 0) with 0; lia|reflexivity].
  - cbn [Opens.closes].
    destruct (H1 a (or_introl eq_refl)) as [La Wa].
    pose proof (H2 [] a xs eq_refl) as Ua. cbn [length] in Ua.
    rewrite Nat.mul_0_l, Nat.add_0_r in Ua.
    rewrite (IH (B + w)%nat).
    + rewrite La. unfold ended. rewrite Ua, Wa.
      destruct (root <? l)%nat; [|reflexivity].
      cbn [length].
      replace (B + S (length xs) * w)%nat with (B + w + length xs * w)%nat by lia.
      assert (L1 : (B <= B + w)%nat) by lia.
      assert (L2 : (B + w <= B + w + length xs * w)%nat) by lia.
      pose proof (Nat.Div0.div_le_mono _ _ blk L1) as M1.
      pose proof (Nat.Div0.div_le_mono _ _ blk L2) as M2.
      rewrite <- Z.mul_add_distr_l. f_equal. lia.
    + intros x Hx. apply H1. now right.
    + intros P a' R E. rewrite (H2 (a :: P) a' R) by (rewrite E; reflexivity).
      cbn [length]. lia.
Qed.

Lemma below_step l :
  (1 <= l)%nat ->
  below 15 lens (S l)
  = (below 15 lens l + count_occ Nat.eq_dec lens l * 2 ^ (15 - l))%nat.
Proof.
  intro H. rewrite below_S. unfold bl_count. destruct l; [lia|reflexivity].
Qed.

Lemma closes_chunk l0 m :
  (1 <= l0)%nat -> (l0 + S m = 16)%nat ->
  closes (chunk lens l0) = term l0.
Proof.
  intros H1 H16.
  assert (Wl : weight 15 l0 = (2 ^ (15 - l0))%nat)
    by (destruct l0; [lia|reflexivity]).
  rewrite (tele l0 (2 ^ (15 - l0))%nat (chunk lens l0) (below 15 lens l0)).
  - unfold term. rewrite (below_step l0 H1), length_chunk. reflexivity.
  - intros x Hx. apply in_chunk in Hx. destruct Hx as [_ Lx]. split; [exact Lx|].
    unfold Order.wt. rewrite Lx. exact Wl.
  - intros P a R E.
    assert (E2 : flat_map (chunk lens) (seq l0 (S m))
                 = P ++ a :: (R ++ flat_map (chunk lens) (seq (S l0) m))).
    { cbn [seq flat_map]. rewrite E, <- app_assoc. reflexivity. }
    rewrite (value_before_gen lens (S m) l0 P a _ H1 H16 E2).
    rewrite (wsum_same lens l0 P H1); [reflexivity|].
    intros x Hx.
    assert (Ix : In x (chunk lens l0)) by (rewrite E; apply in_or_app; now left).
    now apply in_chunk in Ix.
Qed.

Lemma closes_chunks : forall m l0,
  (1 <= l0)%nat -> (l0 + m = 16)%nat ->
  closes (flat_map (chunk lens) (seq l0 m)) = midsum l0 m.
Proof.
  induction m as [|m IH]; intros l0 H1 H16; [reflexivity|].
  cbn [seq flat_map midsum].
  rewrite closes_app, (closes_chunk l0 m H1 H16), IH by lia. reflexivity.
Qed.

(** ** Length by length, as the search counts *)

Definition cs_from (l m : nat) : list Z :=
  map (fun l => Z.of_nat (count_occ Nat.eq_dec lens l)) (seq l m).

(** What a sub-table not yet ended will be counted at the next length. *)
Definition extra (l : nat) : Z :=
  if (below 15 lens l mod blk =? 0)%nat then 0 else 2 ^ Z.of_nat (l - root).

Lemma whole : (2 ^ 15 = 2 ^ root * blk)%nat.
Proof.
  unfold Exact.blk. rewrite <- Nat.pow_add_r. f_equal. lia.
Qed.

Lemma below_16 : below 15 lens 16 = (2 ^ 15)%nat.
Proof.
  destruct F as [Fa Fs]. rewrite below_all; [exact Fs|].
  eapply Forall_impl; [|exact Fa]. cbn. intros a Ha. lia.
Qed.

Lemma below_mult : forall l,
  (l <= S root)%nat -> exists k, below 15 lens l = (k * blk)%nat.
Proof.
  induction l as [|l IH]; intro H.
  - exists 0%nat. now rewrite below_0.
  - assert (H' : (l <= S root)%nat) by lia.
    destruct (IH H') as [k Hk]. rewrite below_S, Hk.
    exists (k + bl_count lens l * 2 ^ (root - l))%nat.
    unfold Exact.blk. rewrite Nat.mul_add_distr_r, <- Nat.mul_assoc, <- Nat.pow_add_r.
    replace (root - l + (15 - root))%nat with (15 - l)%nat by lia. reflexivity.
Qed.

Lemma extra_none l : (l <= S root)%nat -> extra l = 0.
Proof.
  intro H. unfold extra. destruct (below_mult l H) as [k ->].
  rewrite Nat.Div0.mod_mul. reflexivity.
Qed.

Definition inv (l : nat) (left : Z) : Prop :=
  left * 2 ^ Z.of_nat (16 - l) = 2 ^ 16 - 2 * Z.of_nat (below 15 lens l).

Lemma inv_next l left :
  (1 <= l <= 15)%nat -> inv l left ->
  inv (S l) (2 * (left - Z.of_nat (count_occ Nat.eq_dec lens l))).
Proof.
  unfold inv. intros H I. rewrite (below_step l) by lia.
  rewrite Nat2Z.inj_add, Nat2Z.inj_mul, nat_pow_Z.
  replace (Z.of_nat (16 - l)) with (Z.of_nat (15 - l) + 1) in I by lia.
  rewrite Z.pow_add_r, Z.pow_1_r in I by lia.
  replace (16 - S l)%nat with (15 - l)%nat by lia.
  set (W := 2 ^ Z.of_nat (15 - l)) in *. nia.
Qed.

Lemma step_identity l left :
  (1 <= l <= 15)%nat -> inv l left ->
  Room.incr (Z.of_nat root) (Z.of_nat l) left
    (Z.of_nat (count_occ Nat.eq_dec lens l)) + extra l
  = term l + extra (S l).
Proof.
  intros H I. destruct (Nat.le_gt_cases l root) as [Le|Gt].
  - rewrite !extra_none by lia. unfold term.
    replace (root <? l)%nat with false by (symmetry; apply Nat.ltb_ge; exact Le).
    unfold Room.incr, Room.size.
    replace (Z.of_nat l <=? Z.of_nat root) with true
      by (symmetry; apply Z.leb_le; lia).
    reflexivity.
  - set (c := count_occ Nat.eq_dec lens l).
    set (nc := next_code lens l).
    set (W := 2 ^ Z.of_nat (15 - l)).
    set (Sz := 2 ^ Z.of_nat (l - root)).
    set (K := 2 ^ Z.of_nat root).
    assert (HW : 0 < W) by (apply Z.pow_pos_nonneg; lia).
    assert (HS : 0 < Sz) by (apply Z.pow_pos_nonneg; lia).
    assert (Bl : Z.of_nat (below 15 lens l) = Z.of_nat nc * W).
    { rewrite <- (next_code_below 15 lens l) by lia.
      rewrite Nat2Z.inj_mul, nat_pow_Z. reflexivity. }
    assert (Bs : Z.of_nat (below 15 lens (S l)) = (Z.of_nat nc + Z.of_nat c) * W).
    { rewrite (below_step l) by lia.
      rewrite Nat2Z.inj_add, Nat2Z.inj_mul, nat_pow_Z, Bl. fold c W. ring. }
    assert (Bk : Z.of_nat blk = Sz * W).
    { unfold Exact.blk, Sz, W. rewrite nat_pow_Z, <- Z.pow_add_r by lia.
      f_equal. lia. }
    assert (Lf : left = Sz * K - Z.of_nat nc).
    { unfold inv in I. rewrite Bl in I.
      replace (Z.of_nat (16 - l)) with (Z.of_nat (15 - l) + 1) in I by lia.
      rewrite Z.pow_add_r, Z.pow_1_r in I by lia. fold W in I.
      assert (P : 2 ^ 16 = 2 * (Sz * K * W)).
      { unfold Sz, K, W. rewrite <- !Z.pow_add_r by lia.
        replace (Z.of_nat (l - root) + Z.of_nat root + Z.of_nat (15 - l)) with 15
          by lia.
        reflexivity. }
      rewrite P in I. nia. }
    destruct (units (below 15 lens l) blk (Z.of_nat nc) Sz W HW HS Bl Bk)
      as [D1 M1].
    destruct (units (below 15 lens (S l)) blk (Z.of_nat nc + Z.of_nat c) Sz W
                HW HS Bs Bk) as [D2 M2].
    assert (Mono : (below 15 lens l / blk <= below 15 lens (S l) / blk)%nat).
    { apply Nat.Div0.div_le_mono. apply below_mono. lia. }
    unfold extra, term. rewrite M1, M2.
    replace (root <? l)%nat with true by (symmetry; apply Nat.ltb_lt; exact Gt).
    rewrite (Nat2Z.inj_sub _ _ Mono), D1, D2.
    replace (2 ^ Z.of_nat (S l - root)) with (2 * Sz).
    2:{ unfold Sz. replace (S l - root)%nat with (S (l - root)) by lia.
        rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
    fold Sz.
    unfold Room.incr, Room.size.
    replace (Z.of_nat l <=? Z.of_nat root) with false
      by (symmetry; apply Z.leb_gt; lia).
    replace (Z.of_nat l - Z.of_nat root) with (Z.of_nat (l - root)) by lia.
    fold Sz. rewrite Lf. apply incr_step. exact HS.
Qed.

Lemma reckon_mid : forall m l left,
  (1 <= l)%nat -> (l + m = 16)%nat -> inv l left ->
  Room.reckon_from (Z.of_nat root) (Z.of_nat l) left (cs_from l m) + extra l
  = midsum l m.
Proof.
  induction m as [|m IH]; intros l left H1 H16 I.
  - cbn [cs_from seq map Room.reckon_from midsum]. unfold extra.
    replace l with 16%nat by lia.
    rewrite below_16, whole, Nat.Div0.mod_mul. reflexivity.
  - unfold cs_from. cbn [seq map]. fold (cs_from (S l) m).
    cbn [Room.reckon_from midsum].
    replace (Z.of_nat l + 1) with (Z.of_nat (S l)) by lia.
    assert (Hl : (1 <= l <= 15)%nat) by lia.
    pose proof (step_identity l left Hl I) as St.
    pose proof (inv_next l left Hl I) as I'.
    assert (H1' : (1 <= S l)%nat) by lia.
    assert (H16' : (S l + m = 16)%nat) by lia.
    pose proof (IH (S l) _ H1' H16' I') as K.
    lia.
Qed.

Lemma inv_first : inv 1 2.
Proof.
  unfold inv. change 1%nat with (S 0). rewrite below_S, below_0. cbn. reflexivity.
Qed.

(** **The sub-tables' entries, counted at each sub-table's last code,
    are the count the search bounds.** *)
Theorem closes_reckon :
  closes (sorted lens)
  = Room.reckon_from (Z.of_nat root) 1 2 (cs_from 1 15).
Proof.
  rewrite sorted_is, (closes_chunks 15 1) by lia.
  pose proof (reckon_mid 15 1 2 (le_n 1) eq_refl inv_first) as K.
  rewrite extra_none in K by lia. change (Z.of_nat 1) with 1 in K. lia.
Qed.

(** ** The counts are those of a complete code *)

Fixpoint total (cs : list Z) : Z :=
  match cs with
  | [] => 0
  | c :: r => c + total r
  end.

Lemma total_nonneg l m : 0 <= total (cs_from l m).
Proof.
  revert l. induction m as [|m IH]; intro l; [cbn; lia|].
  unfold cs_from. cbn [seq map total]. fold (cs_from (S l) m).
  specialize (IH (S l)). lia.
Qed.

Lemma completes_from : forall m l left,
  (1 <= l)%nat -> (l + m = 16)%nat -> inv l left ->
  Room.completes (cs_from l m) (total (cs_from l m)) left.
Proof.
  induction m as [|m IH]; intros l left H1 H16 I.
  - cbn. split; [reflexivity|]. unfold inv in I.
    replace l with 16%nat in I by lia. rewrite below_16 in I.
    change (Z.of_nat (16 - 16)) with 0 in I.
    change (Z.of_nat (2 ^ 15)) with (2 ^ 15) in I.
    rewrite Z.pow_0_r in I. lia.
  - unfold cs_from. cbn [seq map total Room.completes]. fold (cs_from (S l) m).
    assert (Hl : (1 <= l <= 15)%nat) by lia.
    pose proof (inv_next l left Hl I) as I'.
    pose proof (total_nonneg (S l) m) as T.
    set (c := Z.of_nat (count_occ Nat.eq_dec lens l)) in *.
    assert (Cl : c <= left).
    { unfold inv in I'.
      pose proof (below_le_space 15 lens (S l)) as B.
      destruct F as [_ Fs]. rewrite Fs in B.
      assert (Bz : Z.of_nat (below 15 lens (S l)) <= 2 ^ 15).
      { change (2 ^ 15) with (Z.of_nat (2 ^ 15)). lia. }
      assert (P : 0 < 2 ^ Z.of_nat (16 - S l)) by (apply Z.pow_pos_nonneg; lia).
      nia. }
    split; [unfold c; lia|]. split; [lia|].
    replace (c + total (cs_from (S l) m) - c) with (total (cs_from (S l) m)) by lia.
    apply IH; [lia|lia|exact I'].
Qed.

End Within.

(** No more symbols have a code than there are symbols. *)
Lemma one_length x : forall m l0,
  let s := total (map (fun l => if Nat.eq_dec x l then 1 else 0) (seq l0 m)) in
  0 <= s <= 1 /\ ((x < l0)%nat -> s = 0).
Proof.
  induction m as [|m IH]; intro l0; cbv zeta; [cbn; lia|].
  cbn [seq map total]. specialize (IH (S l0)). cbv zeta in IH.
  destruct IH as [B Z0]. destruct (Nat.eq_dec x l0) as [->|N].
  - rewrite Z0 by lia. lia.
  - split; [lia|]. intro L. rewrite Z0 by lia. lia.
Qed.

Lemma total_counts : forall lens l0 m,
  total (cs_from lens l0 m) <= Z.of_nat (length lens).
Proof.
  induction lens as [|x lens IH]; intros l0 m.
  - unfold cs_from. cbn [count_occ length]. clear.
    revert l0. induction m as [|m IH]; intro l0; [cbn; lia|].
    cbn [seq map total]. specialize (IH (S l0)). cbn in *. lia.
  - assert (E : total (cs_from (x :: lens) l0 m)
                = total (cs_from lens l0 m)
                  + total (map (fun l => if Nat.eq_dec x l then 1 else 0)
                             (seq l0 m))).
    { unfold cs_from. clear IH. revert l0.
      induction m as [|m IHm]; intro l0; [reflexivity|].
      cbn [seq map total]. rewrite (IHm (S l0)). cbn [count_occ].
      destruct (Nat.eq_dec x l0); lia. }
    rewrite E. pose proof (one_length x m l0) as O. cbv zeta in O.
    specialize (IH l0 m). cbn [length]. lia.
Qed.
