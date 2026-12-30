(** The sub-tables inflate_table opens, counted where each one ends
    instead of where it begins. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Exact Count.
Import ListNotations.
Open Scope Z_scope.

Section Within.
Variables (lens : list nat) (root : nat).
Hypothesis F : full 15 lens.

Local Abbreviation lo := (lenof lens) (only parsing).
Local Abbreviation work := (sorted lens) (only parsing).
Local Abbreviation lowof := (Order.lowof lens root) (only parsing).
Local Abbreviation U := (Order.U lens) (only parsing).
Local Abbreviation wt := (Order.wt lens) (only parsing).
Local Abbreviation top := (Order.top lens root) (only parsing).
Local Abbreviation deep := (Exact.deep lens root) (only parsing).
Local Abbreviation opens := (Count.opens lens root) (only parsing).
Local Abbreviation blk := (Exact.blk root) (only parsing).
Local Abbreviation H15 := (le_n 15) (only parsing).

(** 1 where the code [s] ends a share of the space, 0 where it does
    not: the shares begun before its end, less those begun before it. *)
Definition ended (s : nat) : nat := ((U s + wt s) / blk - U s / blk)%nat.

(** The entries of the sub-tables, each counted at its last code. *)
Fixpoint closes (l : list nat) : Z :=
  match l with
  | [] => 0
  | s :: r =>
      (if (root <? lo s)%nat
       then 2 ^ Z.of_nat (lo s - root) * Z.of_nat (ended s) else 0)
      + closes r
  end.

(** The sub-table that [a] is in and does not end. *)
Definition carry (a : nat) (rest : list nat) : Z :=
  if (root <? lo a)%nat
  then if ((U a + wt a) mod blk =? 0)%nat then 0
       else 2 ^ Z.of_nat (deep (lowof a) rest - root)
  else 0.

Lemma ends_or_not s :
  In s work -> (root < lo s)%nat ->
  (((U s + wt s) mod blk = 0 /\ ended s = 1)
   \/ ((U s + wt s) mod blk <> 0 /\ ended s = 0))%nat.
Proof.
  intros I R.
  assert (L15 : (lo s <= 15)%nat) by (apply in_sorted in I; lia).
  pose proof (stays_in_share lens root 15 H15 s I R) as St.
  rewrite (top_is lens root s) in St by lia.
  change (2 ^ (15 - root))%nat with (Exact.blk root) in St.
  pose proof (blk_pos root 15 H15) as Bp.
  destruct (wt_positive lens s I) as [_ Wp].
  unfold ended.
  set (u := U s) in *. set (w := wt s) in *. set (B := blk) in *.
  pose proof (Nat.div_mod_eq u B) as D.
  pose proof (Nat.mod_upper_bound u B ltac:(lia)) as Ub.
  set (q := (u / B)%nat) in *. set (r := (u mod B)%nat) in *.
  destruct (Nat.eq_dec (u + w) ((q + 1) * B)) as [E|N].
  - left. rewrite E. split; [apply Nat.Div0.mod_mul|].
    rewrite Nat.div_mul by lia. lia.
  - right.
    assert (Q : ((u + w) / B = q)%nat).
    { symmetry. apply (Nat.div_unique (u + w) B q (u + w - q * B)); nia. }
    assert (M : ((u + w) mod B = u + w - q * B)%nat).
    { symmetry. apply (Nat.mod_unique (u + w) B q); nia. }
    split; [rewrite M; nia|rewrite Q; lia].
Qed.

(** After a code that ends its share, no code begins as it does. *)
Lemma after_ended pre b rest :
  work = pre ++ b :: rest -> (root < lo b)%nat ->
  ((U b + wt b) mod blk = 0)%nat ->
  forall s, In s rest -> lowof s <> lowof b.
Proof.
  intros W R E s Is Low.
  destruct (in_split s rest Is) as (mid & tail & ->).
  assert (W2 : work = (pre ++ b :: mid) ++ s :: tail)
    by (rewrite W, <- app_assoc; reflexivity).
  assert (Ib : In b work) by (rewrite W; apply in_or_app; right; now left).
  assert (Is' : In s work) by (rewrite W2; apply in_or_app; right; now left).
  assert (Ibp : In b (pre ++ b :: mid)) by (apply in_or_app; right; now left).
  pose proof (before_shorter lens _ s tail b W2 Ibp) as Lbs.
  pose proof (before_le lens _ s tail b W2 Ibp) as Ubs.
  assert (Lb : (lo b <= 15)%nat) by (apply in_sorted in Ib; lia).
  assert (Ls : (lo s <= 15)%nat) by (apply in_sorted in Is'; lia).
  assert (R1 : (root <= lo s)%nat) by lia.
  assert (R2 : (root <= lo b)%nat) by lia.
  pose proof (same_low lens root s b (full_fits 15 lens F) Is' Ib R1 R2 Low) as T.
  rewrite !top_is in T by lia.
  change (2 ^ (15 - root))%nat with (Exact.blk root) in T.
  destruct (ends_or_not b Ib R) as [[_ E2]|[E1 _]]; [|contradiction].
  unfold ended in E2.
  pose proof (Nat.Div0.div_le_mono _ _ (Exact.blk root) Ubs) as Mono. lia.
Qed.

Lemma deep_none lw l :
  (forall s, In s l -> lowof s <> lw) -> deep lw l = 0%nat.
Proof.
  induction l as [|x l IH]; intro H; [reflexivity|]. cbn [Exact.deep].
  destruct (Z.eqb_spec (lowof x) lw) as [E|N].
  - exfalso. apply (H x); [now left|exact E].
  - apply IH. intros s I. apply H. now right.
Qed.

Lemma whole_space pre a :
  work = pre ++ [a] -> (root <= 15)%nat ->
  ((U a + wt a) mod blk = 0)%nat.
Proof.
  intros W R.
  assert (T : (U a + wt a = 2 ^ root * blk)%nat).
  { rewrite (value_before lens pre a [] W).
    pose proof (wsum_sorted lens 15 F H15) as Tot.
    rewrite W, wsum_app, wsum_cons in Tot.
    change (Order.wsum lens []) with 0%nat in Tot.
    unfold Exact.blk. rewrite <- Nat.pow_add_r.
    replace (root + (15 - root))%nat with 15%nat by lia. lia. }
  rewrite T. apply Nat.Div0.mod_mul.
Qed.

(** A sub-table's size, at the code it is opened for: that code's own
    if the code ends it, and otherwise what is carried on. *)
Lemma long_step pre b rest :
  work = pre ++ b :: rest -> (root < lo b)%nat ->
  2 ^ Z.of_nat (deep (lowof b) (b :: rest) - root)
  = 2 ^ Z.of_nat (lo b - root) * Z.of_nat (ended b) + carry b rest.
Proof.
  intros W R.
  assert (Ib : In b work) by (rewrite W; apply in_or_app; right; now left).
  assert (Lb : (lo b <= 15)%nat) by (apply in_sorted in Ib; lia).
  unfold carry.
  replace (root <? lo b)%nat with true by (symmetry; apply Nat.ltb_lt; exact R).
  destruct (ends_or_not b Ib R) as [[E1 E2]|[E1 E2]]; rewrite E2.
  - replace ((U b + wt b) mod blk =? 0)%nat with true
      by (symmetry; apply Nat.eqb_eq; exact E1).
    assert (Dq : deep (lowof b) (b :: rest) = lo b).
    { cbn [Exact.deep]. rewrite Z.eqb_refl, (deep_none (lowof b) rest).
      - apply Nat.max_0_r.
      - exact (after_ended pre b rest W R E1). }
    rewrite Dq. change (Z.of_nat 1) with 1. lia.
  - replace ((U b + wt b) mod blk =? 0)%nat with false
      by (symmetry; apply Nat.eqb_neq; exact E1).
    assert (Dq : deep (lowof b) (b :: rest) = deep (lowof b) rest).
    { cbn [Exact.deep]. rewrite Z.eqb_refl.
      destruct rest as [|c rest'].
      - exfalso. apply E1. apply (whole_space pre b W). lia.
      - assert (Uc : Order.U lens c = (U b + wt b)%nat)
          by exact (U_next lens 15 H15 pre b c rest' W).
        assert (Nc : (Order.U lens c mod blk)%nat <> 0%nat)
          by (rewrite Uc; exact E1).
        pose proof (alike_if lens root 15 H15 pre b c rest' W R Nc) as Tp.
        assert (W' : work = (pre ++ [b]) ++ c :: rest')
          by (rewrite W, <- app_assoc; reflexivity).
        assert (Ibp : In b (pre ++ [b])) by (apply in_or_app; right; now left).
        pose proof (before_shorter lens _ c rest' b W' Ibp) as Lbc.
        assert (R1 : (root <= lo b)%nat) by lia.
        assert (R2 : (root <= lo c)%nat) by lia.
        pose proof (top_low lens root b c R1 R2 Tp) as Lw.
        pose proof (deep_ge lens root 15 H15 (lowof b) (c :: rest') c
                      (or_introl eq_refl) (eq_sym Lw)) as D.
        lia. }
    rewrite Dq. change (Z.of_nat 0) with 0. lia.
Qed.

(** **The sub-tables counted where they open are those counted where
    they close.** *)
Lemma opens_closes : forall rest pre a dr lw,
  work = pre ++ a :: rest -> at_ lens root a dr lw ->
  opens lw rest + carry a rest = closes rest.
Proof.
  induction rest as [|b rest IH]; intros pre a dr lw W Ph.
  - cbn [Count.opens closes]. unfold carry.
    destruct (Nat.ltb_spec root (lo a)) as [R|R]; [|reflexivity].
    assert (Ia : In a work) by (rewrite W; apply in_or_app; right; now left).
    assert (La : (lo a <= 15)%nat) by (apply in_sorted in Ia; lia).
    rewrite (whole_space pre a W) by lia. reflexivity.
  - assert (W' : work = (pre ++ [a]) ++ b :: rest)
      by (rewrite W, <- app_assoc; reflexivity).
    assert (Ia : In a work) by (rewrite W; apply in_or_app; right; now left).
    assert (Ib : In b work) by (rewrite W'; apply in_or_app; right; now left).
    assert (Iap : In a (pre ++ [a])) by (apply in_or_app; right; now left).
    pose proof (before_shorter lens _ b rest a W' Iap) as Lab.
    pose proof (lowof_range lens root b) as Rb.
    cbn [Count.opens closes].
    destruct (Nat.ltb_spec root (lo b)) as [Hb|Hb]; cbn [andb].
    + pose proof (long_step (pre ++ [a]) b rest W' Hb) as LS.
      destruct (Z.eqb_spec (lowof b) lw) as [E|N]; cbn [negb].
      * destruct Ph as [(_ & Lw & _)|(Dr & Ra & Lw)]; [lia|].
        assert (Low : lowof a = lowof b) by congruence.
        pose proof (alike_only_if lens root 15 F H15 pre a b rest W Ra Low) as Nb.
        rewrite (U_next lens 15 H15 pre a b rest W) in Nb.
        unfold carry.
        replace (root <? lo a)%nat with true
          by (symmetry; apply Nat.ltb_lt; exact Ra).
        replace ((U a + wt a) mod blk =? 0)%nat with false
          by (symmetry; apply Nat.eqb_neq; exact Nb).
        assert (At : at_ lens root b root lw).
        { right. split; [reflexivity|]. split; [exact Hb|]. now symmetry. }
        pose proof (IH (pre ++ [a]) b root lw W' At) as K.
        rewrite Low, LS. fold (carry b rest). lia.
      * assert (C0 : carry a (b :: rest) = 0).
        { unfold carry. destruct (Nat.ltb_spec root (lo a)) as [Ra|Ra]; [|reflexivity].
          destruct Ph as [(_ & _ & La')|(_ & _ & Lw)]; [lia|].
          assert (Zb : (Order.U lens b mod blk)%nat = 0%nat).
          { apply (opened_at_share lens root 15 H15 pre a b rest W Hb).
            right. split; [exact Ra|]. rewrite <- Lw. intro X. apply N.
            now symmetry. }
          rewrite (U_next lens 15 H15 pre a b rest W) in Zb. rewrite Zb.
          reflexivity. }
        assert (At : at_ lens root b root (lowof b)).
        { right. split; [reflexivity|]. split; [exact Hb|reflexivity]. }
        pose proof (IH (pre ++ [a]) b root (lowof b) W' At) as K.
        rewrite C0, LS. lia.
    + assert (C0 : carry a (b :: rest) = 0).
      { unfold carry.
        replace (root <? lo a)%nat with false; [reflexivity|].
        symmetry. apply Nat.ltb_ge. lia. }
      assert (At : at_ lens root b 0 lw).
      { left. split; [reflexivity|]. split; [|exact Hb].
        destruct Ph as [(_ & Lw & _)|(_ & Ra & _)]; [exact Lw|lia]. }
      pose proof (IH (pre ++ [a]) b 0%nat lw W' At) as K.
      assert (C1 : carry b rest = 0).
      { unfold carry.
        replace (root <? lo b)%nat with false; [reflexivity|].
        symmetry. apply Nat.ltb_ge. lia. }
      rewrite C0. rewrite C1 in K. lia.
Qed.

End Within.
