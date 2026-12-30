(** The model of inflate_table where no code is longer than the root:
    one table, no sub-tables.

    Part 1: the loop is then a walk along the sorted symbols. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateCodeFacts.
Require Import Table Lemmas Accepts.
Import ListNotations.
Open Scope Z_scope.

(** ** Setting a place *)

Lemma set_at_length {A : Type} i (v : A) l : length (set_at i v l) = length l.
Proof.
  revert i. induction l as [|x l IH]; intros [|i]; cbn; auto.
Qed.

Lemma nth_set_at {A : Type} i (v : A) l j d :
  nth j (set_at i v l) d
  = if (j =? i)%nat && (i <? length l)%nat then v else nth j l d.
Proof.
  revert i j. induction l as [|x l IH]; intros i j.
  - destruct i, j; cbn; rewrite ?andb_false_r; reflexivity.
  - destruct i as [|i], j as [|j]; cbn [set_at nth length]; try reflexivity.
    rewrite IH. reflexivity.
Qed.

(** ** The walk *)

Definition lenof (lens : list nat) (s : nat) : nat := nth s lens 0%nat.

(** One symbol after another: write the symbol's entry at every place
    whose low bits are [h], and take the next code. *)
Fixpoint single (ty : codetype) (lens : list nat) (root : nat)
    (work : list nat) (h : Z) (t : table) : table * Z :=
  match work with
  | [] => (t, h)
  | s :: r =>
      single ty lens root r (back_increment (lenof lens s) h)
        (fill (2 ^ (root - lenof lens s)) h (2 ^ Z.of_nat (lenof lens s))
           (entry_for ty s (Z.of_nat (lenof lens s))) t)
  end.

Fixpoint ascending (l : list nat) : Prop :=
  match l with
  | [] => True
  | x :: r => (forall y, In y r -> (x <= y)%nat) /\ ascending r
  end.

(** One turn of the loop, where the code is the last. *)
Lemma make_last fuel ty lens work root l h i u cnt t :
  nth l cnt 0%nat = 1%nat ->
  make (S fuel) ty lens work root l
    {| huff := h; sym := i; len := l; next := 0; curr := root; drop := 0;
       low := -1; used := u; count := cnt; tbl := t |}
  = let t1 := fill (2 ^ (root - l)) h (2 ^ Z.of_nat l)
                (entry_for ty (nth i work 0%nat) (Z.of_nat l)) t in
    let h1 := back_increment l h in
    Built (if h1 =? 0 then t1
           else set_at (Z.to_nat h1) (Some (64, Z.of_nat l, 0)) t1) root.
Proof.
  intro H. cbn [make huff sym len next curr drop low used count tbl].
  rewrite H. change (1 - 1 =? 0)%nat with true. cbv iota.
  rewrite Nat.eqb_refl, !Nat.sub_0_r. change (Z.of_nat 0) with 0.
  rewrite Z.shiftr_0_r, !Z.add_0_l. reflexivity.
Qed.

(** One turn of the loop, where another code follows and it is no
    longer than the root. *)
Lemma make_next fuel ty lens work root max l h i u cnt t len1 :
  (len1 <= root)%nat ->
  ((nth l cnt 0 - 1 = 0)%nat /\ l <> max
     /\ len1 = nth (nth (S i) work 0%nat) lens 0%nat)
  \/ ((nth l cnt 0 - 1 <> 0)%nat /\ len1 = l) ->
  make (S fuel) ty lens work root max
    {| huff := h; sym := i; len := l; next := 0; curr := root; drop := 0;
       low := -1; used := u; count := cnt; tbl := t |}
  = make fuel ty lens work root max
      {| huff := back_increment l h; sym := S i; len := len1; next := 0;
         curr := root; drop := 0; low := -1; used := u;
         count := set_at l (nth l cnt 0 - 1)%nat cnt;
         tbl := fill (2 ^ (root - l)) h (2 ^ Z.of_nat l)
                  (entry_for ty (nth i work 0%nat) (Z.of_nat l)) t |}.
Proof.
  intros Hr H. cbn [make huff sym len next curr drop low used count tbl].
  rewrite !Nat.sub_0_r. change (Z.of_nat 0) with 0.
  rewrite Z.shiftr_0_r, !Z.add_0_l.
  destruct H as [(C & N & E)|(C & E)].
  - rewrite C. cbn [Nat.eqb]. cbv iota.
    replace (l =? max)%nat with false by (symmetry; now apply Nat.eqb_neq).
    cbv iota. rewrite <- E.
    replace (root <? len1)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
    cbn [andb]. cbv iota. reflexivity.
  - replace (nth l cnt 0 - 1 =? 0)%nat with false
      by (symmetry; now apply Nat.eqb_neq).
    cbv iota. subst len1.
    replace (root <? l)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
    cbn [andb]. cbv iota. reflexivity.
Qed.

Lemma count_occ_ge_1 (l : list nat) x :
  In x l -> (1 <= count_occ Nat.eq_dec l x)%nat.
Proof. intro H. apply (count_occ_In Nat.eq_dec) in H. lia. Qed.

(** **The loop is the walk,** where the lengths go up, none is longer
    than the root, and [cnt] counts what is still to come. *)
Lemma make_single ty lens work root max :
  (max <= root)%nat -> (max <= 15)%nat ->
  forall rest pre a h t cnt u fuel,
  work = pre ++ a :: rest ->
  ascending (map (lenof lens) (a :: rest)) ->
  (forall y, In y (map (lenof lens) (a :: rest)) -> (1 <= y <= max)%nat) ->
  In max (map (lenof lens) (a :: rest)) ->
  length cnt = 16%nat ->
  (forall l, (1 <= l <= 15)%nat ->
     nth l cnt 0%nat = count_occ Nat.eq_dec (map (lenof lens) (a :: rest)) l) ->
  (length rest < fuel)%nat ->
  make fuel ty lens work root max
    {| huff := h; sym := length pre; len := lenof lens a; next := 0;
       curr := root; drop := 0; low := -1; used := u; count := cnt; tbl := t |}
  = let '(tF, hF) := single ty lens root (a :: rest) h t in
    Built (if hF =? 0 then tF
           else set_at (Z.to_nat hF) (Some (64, Z.of_nat max, 0)) tF) root.
Proof.
  intros Hmr Hm15. induction rest as [|b rest IH];
    intros pre a h t cnt u fuel W Asc Rng Inm Lc Cnt Fuel.
  - destruct fuel as [|fuel]; [cbn in Fuel; lia|].
    assert (E : lenof lens a = max).
    { cbn in Inm. destruct Inm as [E|[]]. exact E. }
    assert (C : nth max cnt 0%nat = 1%nat).
    { rewrite Cnt by (specialize (Rng max Inm); lia). cbn [map count_occ].
      rewrite E. destruct (Nat.eq_dec max max); [reflexivity|contradiction]. }
    rewrite E. rewrite (make_last fuel ty lens work root max h (length pre) u cnt t C).
    cbn [single]. rewrite E.
    assert (A : nth (length pre) work 0%nat = a) by (rewrite W; apply nth_middle).
    rewrite A. reflexivity.
  - destruct fuel as [|fuel]; [cbn in Fuel; lia|].
    set (la := lenof lens a) in *. set (lb := lenof lens b) in *.
    assert (A : nth (length pre) work 0%nat = a) by (rewrite W; apply nth_middle).
    assert (B : nth (S (length pre)) work 0%nat = b).
    { rewrite W. replace (pre ++ a :: b :: rest) with ((pre ++ [a]) ++ b :: rest)
        by (rewrite <- app_assoc; reflexivity).
      replace (S (length pre)) with (length (pre ++ [a]))
        by (rewrite length_app; cbn; lia).
      apply nth_middle. }
    cbn [map] in Asc, Rng, Inm, Cnt. fold la lb in Asc, Rng, Inm, Cnt.
    destruct Asc as [Ale Asc].
    assert (Ra : (1 <= la <= max)%nat) by (apply Rng; left; reflexivity).
    assert (Rb : (1 <= lb <= max)%nat) by (apply Rng; right; left; reflexivity).
    assert (Ca : nth la cnt 0%nat
                 = S (count_occ Nat.eq_dec (lb :: map (lenof lens) rest) la)).
    { rewrite Cnt by lia. cbn [count_occ].
      destruct (Nat.eq_dec la la); [reflexivity|contradiction]. }
    assert (Step : ((nth la cnt 0 - 1 = 0)%nat /\ la <> max
                    /\ lb = nth (nth (S (length pre)) work 0%nat) lens 0%nat)
                   \/ ((nth la cnt 0 - 1 <> 0)%nat /\ lb = la)).
    { destruct (Nat.eq_dec (count_occ Nat.eq_dec (lb :: map (lenof lens) rest) la) 0)
        as [Z0|NZ].
      - left. split; [lia|]. split; [|rewrite B; reflexivity].
        intro Em. apply (count_occ_not_In Nat.eq_dec) in Z0. apply Z0.
        (* every length to come is at least la = max and at most max *)
        left. assert (la <= lb)%nat by (apply Ale; left; reflexivity). lia.
      - right. split; [lia|].
        assert (I : In la (lb :: map (lenof lens) rest))
          by (apply (count_occ_In Nat.eq_dec); lia).
        cbn [ascending] in Asc. destruct Asc as [Ble _].
        assert (la <= lb)%nat by (apply Ale; left; reflexivity).
        destruct I as [I|I]; [lia|]. specialize (Ble la I). lia. }
    rewrite (make_next fuel ty lens work root max la h (length pre) u cnt t lb
               ltac:(lia) Step).
    rewrite A.
    replace (S (length pre)) with (length (pre ++ [a]))
      by (rewrite length_app; cbn; lia).
    rewrite (IH (pre ++ [a]) b).
    + cbn [single]. fold la lb. reflexivity.
    + rewrite W, <- app_assoc. reflexivity.
    + exact Asc.
    + intros y Hy. apply Rng. right. exact Hy.
    + destruct Inm as [Em|Inm]; [|exact Inm].
      (* la = max: then lb = max too *)
      left. assert (la <= lb)%nat by (apply Ale; left; reflexivity). lia.
    + rewrite set_at_length. exact Lc.
    + intros l Hl. rewrite nth_set_at, Lc.
      destruct (Nat.eqb_spec l la) as [->|N].
      * replace (la <? 16)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
        cbn [andb]. rewrite Ca. cbn [map]. fold lb. lia.
      * cbn [andb]. rewrite Cnt by exact Hl. cbn [count_occ].
        destruct (Nat.eq_dec la l); [congruence|reflexivity].
    + cbn [length] in Fuel. lia.
Qed.
