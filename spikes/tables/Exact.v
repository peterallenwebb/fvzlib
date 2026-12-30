(** A sub-table of inflate_table is no larger than its longest code
    needs. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General.
Import ListNotations.
Open Scope nat_scope.

(** ** "determine length of next table" stops as soon as it may *)

Lemma grow_no_more (Ls cnt : list nat) (max root : nat) :
  max <= 15 ->
  (forall l, 1 <= l <= 15 -> nth l cnt 0 = count_occ Nat.eq_dec Ls l) ->
  forall fuel c (left : Z),
  1 <= c ->
  (root + c <= 15 ->
   (left * 2 ^ Z.of_nat (15 - root - c) + Z.of_nat (below 15 Ls (root + c))
    = 2 ^ Z.of_nat (15 - root))%Z) ->
  let c' := grow fuel cnt max root c left in
  c' = c \/ (c < c' /\ c' + root <= max
             /\ below 15 Ls (root + c') < 2 ^ (15 - root)).
Proof.
  intros M C. induction fuel as [|fuel IH]; intros c left C1 I.
  - cbn. now left.
  - cbn [grow]. destruct (c + root <? max) eqn:T; [|now left].
    apply Nat.ltb_lt in T. specialize (I ltac:(lia)).
    assert (K : nth (c + root) cnt 0 = bl_count Ls (root + c)).
    { rewrite C by lia. unfold bl_count. replace (root + c) with (c + root) by lia.
      destruct (c + root) eqn:Z0; [lia|reflexivity]. }
    set (k := nth (c + root) cnt 0) in *.
    assert (P : 15 - root - c = S (15 - root - S c)) by lia.
    assert (B : below 15 Ls (S (root + c))
                = below 15 Ls (root + c) + k * 2 ^ (15 - (root + c)))
      by (rewrite below_S, K; reflexivity).
    replace (15 - (root + c)) with (S (15 - root - S c)) in B by lia.
    rewrite P, Nat2Z.inj_succ, Z.pow_succ_r in I by lia.
    set (p := (2 ^ Z.of_nat (15 - root - S c))%Z) in *.
    assert (Pp : (0 < p)%Z) by (apply Z.pow_pos_nonneg; lia).
    assert (Bz : Z.of_nat (below 15 Ls (S (root + c)))
                 = (Z.of_nat (below 15 Ls (root + c)) + Z.of_nat k * (2 * p))%Z).
    { rewrite B, Nat2Z.inj_add, Nat2Z.inj_mul, Nat.pow_succ_r', Nat2Z.inj_mul,
        Nat2Z.inj_pow. reflexivity. }
    destruct (left - Z.of_nat k <=? 0)%Z eqn:L; [now left|].
    apply Z.leb_gt in L. right.
    assert (Small : below 15 Ls (root + S c) < 2 ^ (15 - root)).
    { replace (root + S c) with (S (root + c)) by lia.
      apply Nat2Z.inj_lt. rewrite Bz, Nat2Z.inj_pow. change (Z.of_nat 2) with 2%Z.
      nia. }
    destruct (IH (S c) (2 * (left - Z.of_nat k))%Z) as [G|(G1 & G2 & G3)]; [lia| |  |].
    + intros _. replace (root + S c) with (S (root + c)) by lia.
      fold p. rewrite Bz. nia.
    + rewrite G. split; [lia|]. split; [lia|exact Small].
    + split; [lia|]. split; [exact G2|exact G3].
Qed.

Section Within.
Variables (lens : list nat) (root max : nat).
Hypothesis F : full 15 lens.
Hypothesis Hmax : forall s, In s (sorted lens) -> lenof lens s <= max.
Hypothesis Hm15 : max <= 15.

Local Abbreviation lo := (lenof lens) (only parsing).
Local Abbreviation work := (sorted lens) (only parsing).
Local Abbreviation lowof := (Order.lowof lens root) (only parsing).
Local Abbreviation U := (Order.U lens) (only parsing).
Local Abbreviation wt := (Order.wt lens) (only parsing).
Local Abbreviation wsum := (Order.wsum lens) (only parsing).
Local Abbreviation top := (Order.top lens root) (only parsing).

(** The share of the space that begins with one string of [root] bits. *)
Definition blk : nat := 2 ^ (15 - root).

Lemma blk_pos : 0 < blk.
Proof. unfold blk. apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia. Qed.

(** ** The weights of a complete code are the whole space *)

Lemma chunks_sum m : forall l0,
  1 <= l0 -> l0 + m = 16 ->
  below 15 lens l0 + wsum (flat_map (chunk lens) (seq l0 m)) = below 15 lens 16.
Proof.
  induction m as [|m IH]; intros l0 H1 H16.
  - cbn. replace l0 with 16 by lia. unfold Order.wsum. cbn. lia.
  - cbn [seq flat_map]. rewrite wsum_app, Nat.add_assoc.
    assert (Step : below 15 lens (S l0)
                   = below 15 lens l0 + wsum (chunk lens l0)).
    { rewrite below_S, (wsum_same lens l0).
      - rewrite length_chunk. unfold bl_count. destruct l0; [lia|reflexivity].
      - exact H1.
      - intros x Hx. now apply in_chunk in Hx. }
    rewrite <- Step. apply IH; lia.
Qed.

Lemma wsum_sorted : wsum work = 2 ^ 15.
Proof.
  rewrite sorted_is. pose proof (chunks_sum 15 1 ltac:(lia) ltac:(lia)) as H.
  change 1 with (S 0) in H at 1. rewrite below_S, below_0 in H. cbn [bl_count] in H.
  destruct F as [Fa Fs]. rewrite below_all in H.
  - rewrite Fs in H. lia.
  - eapply Forall_impl; [|exact Fa]. cbn. intros a Ha. lia.
Qed.

(** ** Where a code begins, and the first [root] bits *)

Lemma U_next pre a b rest :
  work = pre ++ a :: b :: rest -> U b = U a + wt a.
Proof.
  intro E. rewrite (value_before lens _ _ _ E).
  replace (pre ++ a :: b :: rest) with ((pre ++ [a]) ++ b :: rest) in E
    by (rewrite <- app_assoc; reflexivity).
  rewrite (value_before lens _ _ _ E), wsum_app. unfold Order.wsum at 2.
  cbn. lia.
Qed.

Lemma U_is s : In s work -> U s = code_value lens s * wt s /\ wt s = 2 ^ (15 - lo s).
Proof.
  intro I. destruct (wt_positive lens s I) as [W _]. unfold Order.U.
  rewrite W. split; reflexivity.
Qed.

Lemma top_low s s' :
  root <= lo s -> root <= lo s' -> top s = top s' -> lowof s = lowof s'.
Proof. intros H H' E. rewrite !lowof_top by assumption. now rewrite E. Qed.

(** A code longer than the root ends within the share it begins in. *)
Lemma stays_in_share s :
  In s work -> root < lo s -> U s + wt s <= (top s + 1) * blk.
Proof.
  intros I R. destruct (U_is s I) as [Us Ws].
  assert (L15 : lo s <= 15) by (apply in_sorted in I; lia).
  rewrite top_is by lia. fold blk.
  assert (Bq : blk = wt s * 2 ^ (lo s - root)).
  { unfold blk. rewrite Ws, <- Nat.pow_add_r. f_equal. lia. }
  set (q := 2 ^ (lo s - root)) in *. set (w := wt s) in *.
  set (cv := code_value lens s) in *.
  assert (Wp : 0 < w) by (unfold w; apply (wt_positive lens s I)).
  assert (Qp : 0 < q) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  rewrite Us, Bq.
  assert (D : cv * w / (w * q) = cv / q).
  { rewrite (Nat.mul_comm cv w). apply Nat.div_mul_cancel_l; lia. }
  rewrite D.
  pose proof (Nat.div_mod_eq cv q) as E.
  pose proof (Nat.mod_upper_bound cv q ltac:(lia)) as Ub.
  nia.
Qed.

(** Two codes one after the other, the first longer than the root:
    they begin alike exactly when the second does not begin a share. *)
Lemma alike_if pre a b rest :
  work = pre ++ a :: b :: rest -> root < lo a ->
  U b mod blk <> 0 -> top a = top b.
Proof.
  intros E R N.
  assert (Ia : In a work) by (rewrite E; apply in_or_app; right; now left).
  assert (Ib : In b work) by (rewrite E; apply in_or_app; right; right; now left).
  assert (La : lo a <= 15) by (apply in_sorted in Ia; lia).
  assert (Lb : lo b <= 15) by (apply in_sorted in Ib; lia).
  assert (Lab : lo a <= lo b).
  { apply (before_shorter lens (pre ++ [a]) b rest a).
    - rewrite <- app_assoc. exact E.
    - apply in_or_app. right. now left. }
  pose proof (stays_in_share a Ia R) as St.
  rewrite <- (U_next _ _ _ _ E) in St.
  rewrite (top_is lens root b) by lia.
  rewrite (top_is lens root a) in * by lia. fold blk in *.
  pose proof blk_pos as Bp.
  set (P := U a / blk) in *.
  assert (Lo : P * blk <= U b).
  { assert (Da : U a = blk * P + U a mod blk) by (unfold P; apply Nat.div_mod_eq).
    pose proof (U_next _ _ _ _ E) as Un. rewrite Un, Da at 1. nia. }
  assert (Hi : U b < (P + 1) * blk).
  { destruct (Nat.eq_dec (U b) ((P + 1) * blk)) as [Eq|Ne]; [|lia].
    exfalso. apply N. rewrite Eq. apply Nat.Div0.mod_mul. }
  apply (Nat.div_unique (U b) blk P (U b - P * blk)); lia.
Qed.

Lemma alike_only_if pre a b rest :
  work = pre ++ a :: b :: rest -> root < lo a ->
  lowof a = lowof b -> U b mod blk <> 0.
Proof.
  intros E R Low N.
  assert (Ia : In a work) by (rewrite E; apply in_or_app; right; now left).
  assert (Ib : In b work) by (rewrite E; apply in_or_app; right; right; now left).
  assert (La : lo a <= 15) by (apply in_sorted in Ia; lia).
  assert (Lb : lo b <= 15) by (apply in_sorted in Ib; lia).
  assert (Lab : lo a <= lo b).
  { apply (before_shorter lens (pre ++ [a]) b rest a).
    - rewrite <- app_assoc. exact E.
    - apply in_or_app. right. now left. }
  apply (same_low lens root a b (full_fits _ _ F) Ia Ib) in Low; [|lia|lia].
  rewrite (top_is lens root b), (top_is lens root a) in Low by lia. fold blk in Low.
  pose proof blk_pos as Bp.
  pose proof (U_next _ _ _ _ E) as Un.
  destruct (wt_positive lens a Ia) as [_ Wp].
  pose proof (Nat.div_mod_eq (U b) blk) as Db. rewrite N in Db.
  pose proof (Nat.div_mod_eq (U a) blk) as Da.
  rewrite Low in Da. nia.
Qed.

(** The code that a sub-table is opened for begins a share. *)
Lemma opened_at_share pre a b rest :
  work = pre ++ a :: b :: rest -> root < lo b ->
  lo a <= root \/ (root < lo a /\ lowof a <> lowof b) ->
  U b mod blk = 0.
Proof.
  intros E Rb H.
  assert (Ia : In a work) by (rewrite E; apply in_or_app; right; now left).
  assert (Ib : In b work) by (rewrite E; apply in_or_app; right; right; now left).
  assert (La : 1 <= lo a <= 15) by (apply in_sorted in Ia; lia).
  assert (Lb : lo b <= 15) by (apply in_sorted in Ib; lia).
  assert (Lab : lo a <= lo b).
  { apply (before_shorter lens (pre ++ [a]) b rest a).
    - rewrite <- app_assoc. exact E.
    - apply in_or_app. right. now left. }
  destruct H as [Ra|[Ra N]].
  - rewrite (U_next _ _ _ _ E). destruct (U_is a Ia) as [Us Ws].
    rewrite Us.
    assert (W : wt a = 2 ^ (root - lo a) * blk).
    { rewrite Ws. unfold blk. rewrite <- Nat.pow_add_r. f_equal. lia. }
    rewrite W.
    replace (code_value lens a * (2 ^ (root - lo a) * blk) + 2 ^ (root - lo a) * blk)
      with ((code_value lens a * 2 ^ (root - lo a) + 2 ^ (root - lo a)) * blk) by lia.
    apply Nat.Div0.mod_mul.
  - destruct (Nat.eq_dec (U b mod blk) 0) as [Z0|NZ]; [exact Z0|exfalso].
    apply N. apply top_low; [lia|lia|]. now apply (alike_if pre a b rest).
Qed.

(** ** The deepest code that begins as a sub-table's code does *)

Fixpoint deep (lw : Z) (l : list nat) : nat :=
  match l with
  | [] => 0
  | s :: r => if (lowof s =? lw)%Z then Nat.max (lo s) (deep lw r) else deep lw r
  end.

Lemma deep_ge lw l s : In s l -> lowof s = lw -> lo s <= deep lw l.
Proof.
  induction l as [|x l IH]; [intros []|]. intros [->|I] E; cbn [deep].
  - rewrite E, Z.eqb_refl. lia.
  - specialize (IH I E). destruct (lowof x =? lw)%Z; lia.
Qed.

Lemma deep_le lw l M :
  (forall s, In s l -> lowof s = lw -> lo s <= M) -> deep lw l <= M.
Proof.
  induction l as [|x l IH]; intro H; cbn [deep]; [lia|].
  assert (IH' : deep lw l <= M) by (apply IH; intros s I E; apply H; [now right|exact E]).
  destruct (Z.eqb_spec (lowof x) lw) as [E|N]; [|exact IH'].
  pose proof (H x (or_introl eq_refl) E). lia.
Qed.

(** The codes shorter than [L] come first. *)
Lemma shorter_first L : forall l,
  ascending (map lo l) ->
  exists short long, l = short ++ long
    /\ (forall s, In s short -> lo s < L) /\ (forall s, In s long -> L <= lo s).
Proof.
  induction l as [|x l IH]; intro A.
  - exists [], []. repeat split; intros s [].
  - destruct (Nat.lt_ge_cases (lo x) L) as [Lt|Ge].
    + cbn [map] in A. destruct A as [_ A]. destruct (IH A) as (sh & lg & -> & H1 & H2).
      exists (x :: sh), lg. split; [reflexivity|]. split; [|exact H2].
      intros s [<-|I]; [exact Lt|now apply H1].
    + exists [], (x :: l). split; [reflexivity|]. split; [intros s []|].
      intros s [<-|I]; [exact Ge|].
      cbn [map] in A. pose proof (ascending_head (lo x) (map lo l) (lo s) A) as K.
      specialize (K (in_map _ _ _ I)). lia.
Qed.

Lemma below_short L xs :
  (forall s, In s xs -> In s work) ->
  (forall s, In s xs -> lo s < L) -> below 15 (map lo xs) L = wsum xs.
Proof.
  intros W H. induction xs as [|x xs IH]; [reflexivity|].
  cbn [map]. change (lo x :: map lo xs) with ([lo x] ++ map lo xs).
  rewrite below_app, wsum_cons, IH;
    [|intros s I; apply W; now right|intros s I; apply H; now right].
  f_equal. unfold below. cbn [map list_sum fold_right].
  replace (lo x <? L) with true
    by (symmetry; apply Nat.ltb_lt; apply H; now left).
  unfold Order.wt. lia.
Qed.

(** **The sub-table is as large as its deepest code needs, and no
    larger.** *)
Lemma grow_exact cnt pre a b rest :
  work = pre ++ a :: b :: rest ->
  root < lo b ->
  lo a <= root \/ (root < lo a /\ lowof a <> lowof b) ->
  (forall l, 1 <= l <= 15 ->
     nth l cnt 0 = count_occ Nat.eq_dec (map lo (b :: rest)) l) ->
  grow 15 cnt max root (lo b - root) (2 ^ Z.of_nat (lo b - root))
  = deep (lowof b) (b :: rest) - root.
Proof.
  intros E Rb Op C.
  assert (E' : work = (pre ++ [a]) ++ b :: rest)
    by (rewrite E, <- app_assoc; reflexivity).
  assert (Ib : In b work) by (rewrite E'; apply in_or_app; right; now left).
  assert (Lb : lo b <= 15) by (apply in_sorted in Ib; lia).
  assert (Asc : ascending (map lo (b :: rest))).
  { pose proof (sorted_ascending lens) as A. rewrite E', map_app in A.
    now apply ascending_tail in A. }
  set (c1 := grow 15 cnt max root (lo b - root) (2 ^ Z.of_nat (lo b - root))).
  assert (Up : deep (lowof b) (b :: rest) <= c1 + root).
  { apply deep_le. intros s I Low.
    pose proof (sub_table_enough lens root max cnt (pre ++ [a]) b rest
                  (full_fits _ _ F) Hm15 E' Rb Hmax C s I Low) as K.
    fold c1 in K. lia. }
  assert (Db : lo b <= deep (lowof b) (b :: rest))
    by (apply deep_ge; [now left|reflexivity]).
  enough (Dn : c1 + root <= deep (lowof b) (b :: rest)) by lia.
  destruct (grow_no_more (map lo (b :: rest)) cnt max root Hm15 C 15 (lo b - root)
              (2 ^ Z.of_nat (lo b - root))) as [G|(G1 & G2 & G3)]; [lia| | |].
  { intros _. replace (root + (lo b - root)) with (lo b) by lia.
    rewrite below_none.
    - change (Z.of_nat 0) with 0%Z. rewrite Z.add_0_r, <- Z.pow_add_r by lia.
      f_equal. lia.
    - intros l Il. cbn [map] in Il. destruct Il as [<-|Il]; [lia|].
      now apply (ascending_head _ _ _ Asc). }
  { fold c1 in G. lia. }
  fold c1 in G1, G2, G3. fold blk in G3.
  destruct (shorter_first (root + c1) (b :: rest) Asc) as (sh & lg & Sp & Hs & Hl).
  assert (InW : forall s, In s (b :: rest) -> In s work)
    by (intros s I; rewrite E'; apply in_or_app; now right).
  assert (Ws : wsum sh < blk).
  { rewrite Sp, map_app, below_app in G3.
    rewrite (below_none _ (map lo lg)) in G3.
    - rewrite Nat.add_0_r, below_short in G3; [exact G3| |exact Hs].
      intros s I. apply InW. rewrite Sp. apply in_or_app. now left.
    - intros l Il. apply in_map_iff in Il. destruct Il as (s & <- & Is).
      now apply Hl. }
  pose proof (opened_at_share pre a b rest E Rb Op) as Bd.
  pose proof blk_pos as Bp.
  assert (Ub : U b = wsum (pre ++ [a])) by exact (value_before lens _ _ _ E').
  assert (Tb : top b < 2 ^ root)
    by (apply (top_bound lens root b (full_fits _ _ F) Ib); lia).
  assert (Tis : top b = U b / blk) by (apply top_is; lia).
  assert (Whole : 2 ^ 15 = 2 ^ root * blk).
  { unfold blk. rewrite <- Nat.pow_add_r. f_equal. lia. }
  assert (Ue : U b = top b * blk).
  { pose proof (Nat.div_mod_eq (U b) blk) as D. rewrite Bd, <- Tis in D. lia. }
  destruct lg as [|s lg].
  - exfalso. rewrite app_nil_r in Sp.
    pose proof wsum_sorted as Tot. rewrite E', wsum_app, <- Ub, Sp in Tot. nia.
  - assert (Is : In s (b :: rest)) by (rewrite Sp; apply in_or_app; right; now left).
    assert (Ls : root + c1 <= lo s) by (apply Hl; now left).
    assert (Is' : In s work) by now apply InW.
    assert (L15 : lo s <= 15) by (apply in_sorted in Is'; lia).
    assert (Us : U s = U b + wsum sh).
    { assert (E2 : work = ((pre ++ [a]) ++ sh) ++ s :: lg)
        by (rewrite E', Sp, <- !app_assoc; reflexivity).
      rewrite (value_before lens _ _ _ E2), wsum_app, <- Ub. reflexivity. }
    assert (Same : top s = top b).
    { rewrite (top_is lens root s) by lia. fold blk. rewrite Tis.
      rewrite Us, Ue. rewrite (Nat.mul_comm (top b) blk) at 1.
      rewrite Nat.add_comm, Nat.mul_comm, Nat.div_add by lia.
      rewrite (Nat.div_small (wsum sh)) by exact Ws.
      rewrite Nat.div_mul by lia. lia. }
    pose proof (deep_ge (lowof b) (b :: rest) s Is
                  (top_low s b ltac:(lia) ltac:(lia) Same)). lia.
Qed.

End Within.
