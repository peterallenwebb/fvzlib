(** The order of the codes, as numbers: where each code begins in the
    space of 15-bit strings, and what follows for the sub-tables of
    inflate_table. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes.
Import ListNotations.
Open Scope nat_scope.

Section Ordering.
Variable lens : list nat.

Local Abbreviation lo := (lenof lens) (only parsing).

(** The share of the space that a symbol's code takes, the whole being
    2^15; the sum for a list of symbols; and where a symbol's code
    begins. *)
Definition wt (s : nat) : nat := weight 15 (lo s).
Definition wsum (xs : list nat) : nat := list_sum (map wt xs).
Definition U (s : nat) : nat := code_value lens s * 2 ^ (15 - lo s).

Lemma wsum_app xs ys : wsum (xs ++ ys) = wsum xs + wsum ys.
Proof. unfold wsum. now rewrite map_app, list_sum_app. Qed.

Lemma wsum_cons x xs : wsum (x :: xs) = wt x + wsum xs.
Proof. reflexivity. Qed.

Lemma wsum_same l xs :
  1 <= l -> (forall x, In x xs -> lo x = l) ->
  wsum xs = length xs * 2 ^ (15 - l).
Proof.
  intros L H. induction xs as [|x xs IH]; [reflexivity|].
  rewrite wsum_cons, IH by (intros y Hy; apply H; now right).
  unfold wt. rewrite (H x) by now left.
  destruct l; [lia|]. cbn [weight length]. lia.
Qed.

(** **Where a code begins is the sum of what comes before it.** *)
Lemma value_before_gen m : forall l0 P a rest,
  1 <= l0 -> l0 + m = 16 ->
  flat_map (chunk lens) (seq l0 m) = P ++ a :: rest ->
  U a = below 15 lens l0 + wsum P.
Proof.
  induction m as [|m IH]; intros l0 P a rest H1 H16 E.
  - cbn in E. destruct P; discriminate.
  - cbn [seq flat_map] in E.
    assert (Step : below 15 lens (S l0)
                   = below 15 lens l0 + wsum (chunk lens l0)).
    { rewrite below_S, (wsum_same l0).
      - rewrite length_chunk. unfold bl_count. destruct l0; [lia|reflexivity].
      - exact H1.
      - intros x Hx. now apply in_chunk in Hx. }
    apply app_eq_app in E. destruct E as [l [[E1 E2]|[E1 E2]]].
    + destruct l as [|a0 l].
      * cbn in E2. rewrite app_nil_r in E1. subst P.
        rewrite (IH (S l0) [] a rest); [|lia|lia|symmetry; exact E2].
        rewrite Step. cbn. lia.
      * cbn in E2. injection E2 as E0 E2. subst a0.
        assert (Ia : In a (chunk lens l0))
          by (rewrite E1; apply in_or_app; right; now left).
        apply in_chunk in Ia. destruct Ia as [_ La].
        assert (V : code_value lens a = next_code lens l0 + length P).
        { rewrite <- (nth_chunk_value lens l0 (length P)).
          - rewrite E1. now rewrite nth_middle.
          - rewrite E1, length_app. cbn. lia. }
        unfold U. rewrite La, V, Nat.mul_add_distr_r.
        rewrite (next_code_below 15 lens l0) by lia.
        rewrite (wsum_same l0 P); [reflexivity|lia|].
        intros x Hx.
        assert (Ix : In x (chunk lens l0))
          by (rewrite E1; apply in_or_app; now left).
        now apply in_chunk in Ix.
    + subst P. rewrite wsum_app.
      rewrite (IH (S l0) l a rest); [|lia|lia|exact E2]. rewrite Step. lia.
Qed.

Theorem value_before P a rest :
  sorted lens = P ++ a :: rest -> U a = wsum P.
Proof.
  intro E. rewrite sorted_is in E.
  rewrite (value_before_gen 15 1 P a rest); [|lia|lia|exact E].
  change 1 with (S 0). rewrite below_S, below_0. cbn. lia.
Qed.

Lemma before_le P a rest s :
  sorted lens = P ++ a :: rest -> In s P -> U s + wt s <= U a.
Proof.
  intros E I. apply in_split in I. destruct I as (p1 & p2 & ->).
  rewrite (value_before _ _ _ E).
  rewrite <- app_assoc in E. cbn in E.
  rewrite (value_before _ _ _ E), wsum_app, wsum_cons. lia.
Qed.

Lemma wt_positive s : In s (sorted lens) -> wt s = 2 ^ (15 - lo s) /\ 0 < wt s.
Proof.
  intro I. apply in_sorted in I. destruct I as [_ I]. unfold wt.
  destruct (lo s) as [|l] eqn:E; [lia|]. cbn [weight]. split; [reflexivity|].
  apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia.
Qed.

(** ** The first [root] bits of a code *)

Lemma code_bits_S n v : code_bits (S n) v = code_bits n (Nat.div2 v) ++ [Nat.odd v].
Proof. unfold code_bits. rewrite number_bits_S. reflexivity. Qed.

Lemma top_bits root d : forall v,
  firstn root (code_bits (d + root) v) = code_bits root (v / 2 ^ d).
Proof.
  induction d as [|d IH]; intro v.
  - cbn [Nat.add Nat.pow]. rewrite Nat.div_1_r.
    apply firstn_all2. rewrite code_bits_length. lia.
  - cbn [Nat.add]. rewrite code_bits_S, firstn_app, code_bits_length.
    replace (root - (d + root)) with 0 by lia. cbn [firstn].
    rewrite app_nil_r, IH, Nat.div2_div, Nat.Div0.div_div, Nat.pow_succ_r'.
    reflexivity.
Qed.

Lemma code_bits_inj n x y :
  x < 2 ^ n -> y < 2 ^ n -> code_bits n x = code_bits n y -> x = y.
Proof.
  intros X Y E. unfold code_bits in E. apply (f_equal (@rev bool)) in E.
  rewrite !rev_involutive in E. unfold number_bits in E.
  apply Nat.bits_inj. intro i.
  destruct (Nat.lt_ge_cases i n) as [L|G].
  - rewrite map_ext_in_iff in E. apply E. apply in_seq. lia.
  - rewrite <- (Nat.mod_small x (2 ^ n)), <- (Nat.mod_small y (2 ^ n)) by assumption.
    now rewrite !Nat.mod_pow2_bits_high.
Qed.

(** The number that the first [root] bits of a symbol's code make, the
    first bit the highest. *)
Definition top (root s : nat) : nat := code_value lens s / 2 ^ (lo s - root).

Lemma top_is root s : root <= lo s <= 15 -> top root s = U s / 2 ^ (15 - root).
Proof.
  intro H. unfold top, U.
  replace (15 - root) with ((lo s - root) + (15 - lo s)) by lia.
  rewrite Nat.pow_add_r, Nat.div_mul_cancel_r; [reflexivity| |];
    apply Nat.pow_nonzero; lia.
Qed.

Lemma top_bound root s :
  fits 15 lens -> In s (sorted lens) -> root <= lo s -> top root s < 2 ^ root.
Proof.
  intros F I H. apply in_sorted in I. destruct I as [_ I]. unfold top.
  apply Nat.div_lt_upper_bound; [apply Nat.pow_nonzero; lia|].
  rewrite <- Nat.pow_add_r. replace (lo s - root + root) with (lo s) by lia.
  apply (code_value_bound 15); [exact F|]. unfold lenof in I. lia.
Qed.

Lemma top_mono root s s' :
  root <= lo s <= 15 -> root <= lo s' <= 15 -> U s <= U s' ->
  top root s <= top root s'.
Proof.
  intros H H' L. rewrite !top_is by assumption.
  apply Nat.div_le_mono; [apply Nat.pow_nonzero; lia|exact L].
Qed.

Lemma top_jump root s s' :
  root <= lo s <= 15 -> root <= lo s' <= 15 ->
  U s + 2 ^ (15 - root) <= U s' -> top root s < top root s'.
Proof.
  intros H H' L. rewrite !top_is by assumption.
  assert (N : 2 ^ (15 - root) <> 0) by (apply Nat.pow_nonzero; lia).
  apply (Nat.div_le_mono _ _ _ N) in L.
  replace (U s + 2 ^ (15 - root)) with (U s + 1 * 2 ^ (15 - root)) in L by lia.
  rewrite Nat.div_add in L by exact N. lia.
Qed.

(** What zlib calls low: the low [root] bits of the code as zlib holds
    it, the first bit of the stream the lowest. *)
Definition lowof (root s : nat) : Z :=
  (R (lo s) (code_value lens s) mod 2 ^ Z.of_nat root)%Z.

Lemma lowof_top root s :
  root <= lo s ->
  lowof root s = number_of root (code_bits root (top root s)).
Proof.
  intro H. unfold lowof, R, top.
  rewrite number_of_mod by exact H.
  rewrite <- number_of_firstn.
  replace (lo s) with ((lo s - root) + root) at 1 by lia.
  now rewrite top_bits.
Qed.

Lemma same_low root s s' :
  fits 15 lens -> In s (sorted lens) -> In s' (sorted lens) ->
  root <= lo s -> root <= lo s' ->
  lowof root s = lowof root s' -> top root s = top root s'.
Proof.
  intros F I I' H H' E. rewrite !lowof_top in E by assumption.
  apply number_of_inj in E; try apply code_bits_length.
  apply code_bits_inj in E; [exact E| |]; now apply top_bound.
Qed.

Lemma lowof_range root s : (0 <= lowof root s < 2 ^ Z.of_nat root)%Z.
Proof. unfold lowof. apply Z.mod_pos_bound. lia. Qed.

(** **No code begins another,** as zlib holds the codes. *)
Lemma no_prefix s s' :
  full 15 lens -> In s (sorted lens) -> In s' (sorted lens) ->
  lo s <= lo s' ->
  (R (lo s') (code_value lens s') mod 2 ^ Z.of_nat (lo s)
   = R (lo s) (code_value lens s))%Z ->
  s = s'.
Proof.
  intros F I I' L E. unfold R in E. rewrite number_of_mod in E by exact L.
  rewrite <- number_of_firstn in E.
  apply number_of_inj in E;
    [|rewrite firstn_length, code_bits_length; lia|apply code_bits_length].
  apply (prefix_free 15 lens s s' _ _
           (skipn (lo s) (code_bits (lo s') (code_value lens s')))
           (full_fits _ _ F) (code_of lens s I) (code_of lens s' I')).
  rewrite <- E. symmetry. apply firstn_skipn.
Qed.

(** ** The lengths go up *)

Lemma ascending_tail (xs ys : list nat) : ascending (xs ++ ys) -> ascending ys.
Proof.
  induction xs as [|x xs IH]; [auto|]. cbn. intros [_ H]. now apply IH.
Qed.

Lemma ascending_head (x : nat) xs y : ascending (x :: xs) -> In y xs -> x <= y.
Proof. cbn. intros [H _] I. now apply H. Qed.

Lemma sorted_ascending : ascending (map lo (sorted lens)).
Proof. rewrite sorted_is. apply chunks_ascending. Qed.

Lemma below_app max xs ys L :
  below max (xs ++ ys) L = below max xs L + below max ys L.
Proof. unfold below. now rewrite map_app, list_sum_app. Qed.

Lemma below_none max xs L : (forall l, In l xs -> L <= l) -> below max xs L = 0.
Proof.
  intro H. induction xs as [|x xs IH]; [reflexivity|].
  change (x :: xs) with ([x] ++ xs).
  rewrite below_app, IH by (intros l I; apply H; now right).
  unfold below. cbn [map].
  replace (x <? L) with false; [reflexivity|].
  symmetry. apply Nat.ltb_ge. apply H. now left.
Qed.

Lemma below_le_wsum xs L : below 15 (map lo xs) L <= wsum xs.
Proof.
  induction xs as [|x xs IH]; [cbn; lia|].
  cbn [map]. change (lo x :: map lo xs) with ([lo x] ++ map lo xs).
  rewrite below_app, wsum_cons. unfold below at 1. cbn [map list_sum].
  unfold wt. destruct (lo x <? L); unfold list_sum; cbn [fold_right]; lia.
Qed.

(** ** "determine length of next table" *)

Lemma grow_enough (Ls cnt : list nat) (max root : nat) :
  max <= 15 ->
  (forall l, 1 <= l <= 15 -> nth l cnt 0 = count_occ Nat.eq_dec Ls l) ->
  forall fuel c (left : Z),
  1 <= c -> 16 <= fuel + c ->
  (root + c <= 15 ->
   (left * 2 ^ Z.of_nat (15 - root - c) + Z.of_nat (below 15 Ls (root + c))
    = 2 ^ Z.of_nat (15 - root))%Z) ->
  let c' := grow fuel cnt max root c left in
  c <= c' /\ (max <= c' + root \/ 2 ^ (15 - root) <= below 15 Ls (S (root + c'))).
Proof.
  intros M C. induction fuel as [|fuel IH]; intros c left C1 Fu I.
  - cbn. split; [lia|left; lia].
  - cbn [grow]. destruct (c + root <? max) eqn:T.
    + apply Nat.ltb_lt in T. specialize (I ltac:(lia)).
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
      destruct (left - Z.of_nat k <=? 0)%Z eqn:L.
      * apply Z.leb_le in L. split; [lia|right].
        apply Nat2Z.inj_le. rewrite Bz, Nat2Z.inj_pow. change (Z.of_nat 2) with 2%Z.
        nia.
      * apply Z.leb_gt in L.
        destruct (IH (S c) (2 * (left - Z.of_nat k))%Z) as [G1 G2]; [lia|lia| |].
        -- intros _. replace (root + S c) with (S (root + c)) by lia.
           fold p. rewrite Bz. nia.
        -- split; [lia|exact G2].
    + apply Nat.ltb_ge in T. split; [lia|left; lia].
Qed.

(** **The sub-table is large enough** for every code that begins with
    the same [root] bits as the code it is opened for. *)
Lemma sub_table_enough root max cnt P b rest :
  fits 15 lens -> max <= 15 ->
  sorted lens = P ++ b :: rest ->
  root < lo b ->
  (forall s, In s (sorted lens) -> lo s <= max) ->
  (forall l, 1 <= l <= 15 ->
     nth l cnt 0 = count_occ Nat.eq_dec (map lo (b :: rest)) l) ->
  forall s', In s' (b :: rest) -> lowof root s' = lowof root b ->
  lo s' - root <= grow 15 cnt max root (lo b - root) (2 ^ Z.of_nat (lo b - root)).
Proof.
  intros F M E Rb Mx C s' I' Low.
  assert (Asc : ascending (map lo (b :: rest))).
  { pose proof sorted_ascending as A. rewrite E, map_app in A.
    now apply ascending_tail in A. }
  assert (Ib : In b (sorted lens)) by (rewrite E; apply in_or_app; right; now left).
  assert (Lb : lo b <= 15) by (apply in_sorted in Ib; lia).
  destruct (grow_enough (map lo (b :: rest)) cnt max root M C 15 (lo b - root)
              (2 ^ Z.of_nat (lo b - root))) as [G1 G2]; [lia|lia| |].
  { intros _. replace (root + (lo b - root)) with (lo b) by lia.
    rewrite below_none.
    - change (Z.of_nat 0) with 0%Z. rewrite Z.add_0_r, <- Z.pow_add_r by lia.
      f_equal. lia.
    - intros l Il. cbn [map] in Il. destruct Il as [<-|Il]; [lia|].
      now apply (ascending_head _ _ _ Asc). }
  set (c' := grow 15 cnt max root (lo b - root) (2 ^ Z.of_nat (lo b - root))) in *.
  assert (Is' : In s' (sorted lens)) by (rewrite E; apply in_or_app; now right).
  destruct G2 as [G2|G2]; [specialize (Mx s' Is'); lia|].
  destruct (Nat.le_gt_cases (lo s' - root) c') as [Le|Gt]; [exact Le|exfalso].
  destruct I' as [<-|I']; [lia|].
  apply in_split in I'. destruct I' as (mid & tail & ->).
  assert (Ls' : lo s' <= 15) by (apply in_sorted in Is'; lia).
  assert (Us : U s' = U b + wsum (b :: mid)).
  { rewrite (value_before _ _ _ E).
    replace (P ++ b :: mid ++ s' :: tail) with ((P ++ b :: mid) ++ s' :: tail) in E
      by (rewrite <- app_assoc; reflexivity).
    rewrite (value_before _ _ _ E), wsum_app. reflexivity. }
  assert (Bl : below 15 (map lo (b :: mid ++ s' :: tail)) (S (root + c'))
               <= wsum (b :: mid)).
  { change (b :: mid ++ s' :: tail) with ((b :: mid) ++ s' :: tail).
    rewrite map_app, below_app, (below_none _ (map lo (s' :: tail))).
    - rewrite Nat.add_0_r. apply below_le_wsum.
    - change (b :: mid ++ s' :: tail) with ((b :: mid) ++ s' :: tail) in Asc.
      rewrite map_app in Asc. apply ascending_tail in Asc.
      intros l Il. cbn [map] in Il. destruct Il as [<-|Il]; [lia|].
      pose proof (ascending_head _ _ _ Asc Il). lia. }
  assert (J : top root b < top root s') by (apply top_jump; lia).
  apply same_low in Low; try assumption; lia.
Qed.

(** **A beginning of [root] bits does not come back** once the codes
    have left it. *)
Lemma no_return root P b rest s a :
  fits 15 lens -> sorted lens = P ++ b :: rest ->
  In s P -> In a P -> U s <= U a ->
  root <= lo s -> root <= lo a -> root <= lo b ->
  lowof root a <> lowof root b -> lowof root s <> lowof root b.
Proof.
  intros F E Is Ia L Hs Ha Hb N Eq. apply N.
  assert (Ss : In s (sorted lens)) by (rewrite E; apply in_or_app; now left).
  assert (Sa : In a (sorted lens)) by (rewrite E; apply in_or_app; now left).
  assert (Sb : In b (sorted lens)) by (rewrite E; apply in_or_app; right; now left).
  pose proof (proj2 (proj1 (in_sorted lens s) Ss)).
  pose proof (proj2 (proj1 (in_sorted lens a) Sa)).
  pose proof (proj2 (proj1 (in_sorted lens b) Sb)).
  apply same_low in Eq; try assumption.
  pose proof (top_mono root s a ltac:(lia) ltac:(lia) L).
  pose proof (before_le _ _ _ _ E Ia).
  pose proof (top_mono root a b ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite !lowof_top by assumption. f_equal. f_equal. lia.
Qed.

End Ordering.
