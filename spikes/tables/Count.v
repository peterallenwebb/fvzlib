(** The count of entries that inflate_table's loop comes to, for a
    complete code: it says "not enough room" only when the count the
    sub-tables need is over the limit. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Exact.
Import ListNotations.
Open Scope Z_scope.

Lemma too_much_more ty x y : x <= y -> too_much ty x = true -> too_much ty y = true.
Proof.
  intros L. destruct ty; cbn; [congruence| |]; rewrite !Z.ltb_lt; lia.
Qed.

Section Within.
Variables (ty : codetype) (lens : list nat) (root max : nat).
Hypothesis F : full 15 lens.
Hypothesis Hmax : forall s, In s (sorted lens) -> (lenof lens s <= max)%nat.
Hypothesis Hm15 : (max <= 15)%nat.

Local Abbreviation lo := (lenof lens) (only parsing).
Local Abbreviation work := (sorted lens) (only parsing).
Local Abbreviation lowof := (Order.lowof lens root) (only parsing).
Local Abbreviation rv := (Multi.rv lens) (only parsing).
Local Abbreviation deep := (Exact.deep lens root) (only parsing).

(** The entries of the sub-tables still to be opened, [lw] being the
    first [root] bits of the sub-table the loop is in, or -1. *)
Fixpoint opens (lw : Z) (l : list nat) : Z :=
  match l with
  | [] => 0
  | b :: rest =>
      if (root <? lo b)%nat && negb (lowof b =? lw)
      then 2 ^ Z.of_nat (deep (lowof b) (b :: rest) - root) + opens (lowof b) rest
      else opens lw rest
  end.

Lemma opens_nonneg : forall l lw, 0 <= opens lw l.
Proof.
  induction l as [|b rest IH]; intro lw; cbn [opens]; [lia|].
  destruct (_ && _); [|apply IH].
  pose proof (IH (lowof b)).
  assert (0 < 2 ^ Z.of_nat (deep (lowof b) (b :: rest) - root))
    by (apply Z.pow_pos_nonneg; lia).
  lia.
Qed.

(** Where the loop is: in the root table, or in a sub-table. *)
Definition at_ (a dr : nat) (lw : Z) : Prop :=
  (dr = 0%nat /\ lw = -1 /\ (lo a <= root)%nat)
  \/ (dr = root /\ (root < lo a)%nat /\ lw = lowof a).

Lemma make_count : forall rest pre a nx cu dr lw u cnt (t : table) fuel,
  work = pre ++ a :: rest ->
  In max (map lo (a :: rest)) ->
  length cnt = 16%nat ->
  (forall l, (1 <= l <= 15)%nat ->
     nth l cnt 0%nat = count_occ Nat.eq_dec (map lo (a :: rest)) l) ->
  at_ a dr lw ->
  (length rest < fuel)%nat ->
  match make fuel ty lens work root max
          {| huff := rv a; sym := length pre; len := lo a; next := nx;
             curr := cu; drop := dr; low := lw; used := u; count := cnt;
             tbl := t |} with
  | Built _ _ => True
  | Not_enough => too_much ty (u + opens lw rest) = true
  | _ => False
  end.
Proof.
  induction rest as [|b rest IH];
    intros pre a nx cu dr lw u cnt t fuel W Inm Lc Cnt Ph Fuel;
    (destruct fuel as [|fuel]; [cbn in Fuel; lia|]).
  - (* the last symbol *)
    assert (A : nth (length pre) work 0%nat = a) by (rewrite W; apply nth_middle).
    assert (E : lo a = max). { cbn in Inm. destruct Inm as [E|[]]. exact E. }
    assert (Ia : In a work) by (rewrite W; apply in_or_app; right; now left).
    assert (Ra : (1 <= lo a <= 15)%nat) by (apply in_sorted in Ia; lia).
    assert (C : nth (lo a) cnt 0%nat = 1%nat).
    { rewrite Cnt by lia. cbn [map count_occ].
      destruct (Nat.eq_dec (lo a) (lo a)); [reflexivity|contradiction]. }
    rewrite make_unfold. cbn [huff sym len next curr drop low used count tbl].
    cbv zeta. rewrite A.
    replace (nth (lo a) cnt 0 - 1 =? 0)%nat with true by (rewrite C; reflexivity).
    replace (lo a =? max)%nat with true by (symmetry; apply Nat.eqb_eq; exact E).
    exact I.
  - (* a symbol with one after it *)
    assert (A : nth (length pre) work 0%nat = a) by (rewrite W; apply nth_middle).
    assert (W' : work = (pre ++ [a]) ++ b :: rest)
      by (rewrite W, <- app_assoc; reflexivity).
    assert (B : nth (S (length pre)) work 0%nat = b).
    { rewrite W'. replace (S (length pre)) with (length (pre ++ [a]))
        by (rewrite length_app; cbn; lia).
      apply nth_middle. }
    assert (Ia : In a work) by (rewrite W; apply in_or_app; right; now left).
    assert (Ib : In b work) by (rewrite W'; apply in_or_app; right; now left).
    assert (Ra : (1 <= lo a <= 15)%nat) by (apply in_sorted in Ia; lia).
    assert (Rb : (1 <= lo b <= 15)%nat) by (apply in_sorted in Ib; lia).
    pose proof (Hmax a Ia) as Ma. pose proof (Hmax b Ib) as Mb.
    assert (Lab : (lo a <= lo b)%nat).
    { apply (before_shorter lens (pre ++ [a]) b rest a W').
      apply in_or_app. right. now left. }
    assert (Asc : ascending (map lo (b :: rest))).
    { pose proof (sorted_ascending lens) as As. rewrite W', map_app in As.
      now apply ascending_tail in As. }
    assert (Ca : nth (lo a) cnt 0%nat
                 = S (count_occ Nat.eq_dec (map lo (b :: rest)) (lo a))).
    { rewrite Cnt by lia. cbn [map count_occ].
      destruct (Nat.eq_dec (lo a) (lo a)); [reflexivity|contradiction]. }
    set (cnt1 := set_at (lo a) (nth (lo a) cnt 0 - 1)%nat cnt).
    assert (Lc1 : length cnt1 = 16%nat)
      by (unfold cnt1; rewrite set_at_length; exact Lc).
    assert (Cnt1 : forall l, (1 <= l <= 15)%nat ->
              nth l cnt1 0%nat = count_occ Nat.eq_dec (map lo (b :: rest)) l).
    { intros l Hl. unfold cnt1. rewrite nth_set_at, Lc.
      destruct (Nat.eqb_spec l (lo a)) as [->|N].
      - replace (lo a <? 16)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
        cbn [andb]. rewrite Ca. lia.
      - cbn [andb]. rewrite Cnt by exact Hl. cbn [map count_occ].
        destruct (Nat.eq_dec (lo a) l); [congruence|reflexivity]. }
    assert (Inm' : In max (map lo (b :: rest))).
    { cbn [map] in Inm. destruct Inm as [Em|Inm]; [|exact Inm].
      cbn [map]. left. lia. }
    assert (Step : ((nth (lo a) cnt 0 - 1 = 0)%nat /\ lo a <> max
                    /\ lo b = nth (nth (S (length pre)) work 0%nat) lens 0%nat)
                   \/ ((nth (lo a) cnt 0 - 1 <> 0)%nat /\ lo b = lo a)).
    { destruct (Nat.eq_dec (count_occ Nat.eq_dec (map lo (b :: rest)) (lo a)) 0)
        as [Z0|NZ].
      - left. split; [lia|]. split; [|rewrite B; reflexivity].
        intro Em. apply (count_occ_not_In Nat.eq_dec) in Z0. apply Z0.
        cbn [map]. left. lia.
      - right. split; [lia|].
        assert (I0 : In (lo a) (map lo (b :: rest)))
          by (apply (count_occ_In Nat.eq_dec); lia).
        cbn [map] in I0. destruct I0 as [I0|I0]; [exact I0|].
        pose proof (ascending_head (lo b) (map lo rest) (lo a) Asc I0). lia. }
    pose proof (lowof_range lens root b) as Rlb.
    assert (Sym : S (length pre) = length (pre ++ [a]))
      by (rewrite length_app; cbn; lia).
    assert (Cont : forall T1,
              match go_to ty lens root max fuel (length pre) nx cu dr lw u T1
                      (rv b) cnt1 (lo b)
              with
              | Built _ _ => True
              | Not_enough => too_much ty (u + opens lw (b :: rest)) = true
              | _ => False
              end).
    { intro T1. unfold go_to. rewrite !land_low.
      change (rv b mod 2 ^ Z.of_nat root) with (lowof b).
      cbn [opens].
      destruct (Nat.ltb_spec root (lo b)) as [Hlt|Hge]; cbn [andb].
      - destruct (Z.eqb_spec (lowof b) lw) as [Elw|Nlw]; cbn [negb]; cbv zeta.
        + (* the same sub-table *)
          rewrite Sym.
          apply (IH (pre ++ [a]) b nx cu dr lw u cnt1 T1 fuel);
            [exact W'|exact Inm'|exact Lc1|exact Cnt1| |cbn in Fuel; lia].
          destruct Ph as [(_ & L1 & _)|(Dr & La & Lw)]; [lia|].
          right. split; [exact Dr|]. split; [exact Hlt|now symmetry].
        + (* a new sub-table *)
          assert (Dr1 : (if (dr =? 0)%nat then root else dr) = root).
          { destruct Ph as [(-> & _)|(-> & _)]; [reflexivity|].
            destruct (root =? 0)%nat; reflexivity. }
          rewrite Dr1. change MAXBITS with 15%nat.
          assert (Ex : grow 15 cnt1 max root (lo b - root)
                         (2 ^ Z.of_nat (lo b - root))
                       = (deep (lowof b) (b :: rest) - root)%nat).
          { apply (grow_exact lens root max F Hmax Hm15 cnt1 pre a b rest);
              [exact W|exact Hlt| |exact Cnt1].
            destruct Ph as [(_ & _ & La)|(_ & La & Lw)]; [now left|].
            right. split; [exact La|]. rewrite <- Lw. intro X. apply Nlw.
            now symmetry. }
          rewrite Ex.
          set (c1 := (deep (lowof b) (b :: rest) - root)%nat).
          pose proof (opens_nonneg rest (lowof b)) as On.
          destruct (too_much ty (u + 2 ^ Z.of_nat c1)) eqn:TM.
          * apply (too_much_more ty (u + 2 ^ Z.of_nat c1)); [lia|exact TM].
          * rewrite Sym, Z.add_assoc.
            apply (IH (pre ++ [a]) b (nx + 2 ^ Z.of_nat cu) c1 root (lowof b)
                     (u + 2 ^ Z.of_nat c1) cnt1 _ fuel);
              [exact W'|exact Inm'|exact Lc1|exact Cnt1| |cbn in Fuel; lia].
            right. split; [reflexivity|]. split; [exact Hlt|reflexivity].
      - (* the root table still *)
        rewrite Sym.
        apply (IH (pre ++ [a]) b nx cu dr lw u cnt1 T1 fuel);
          [exact W'|exact Inm'|exact Lc1|exact Cnt1| |cbn in Fuel; lia].
        destruct Ph as [(Dr & Lw & La)|(_ & La & _)]; [|lia].
        left. split; [exact Dr|]. split; [exact Lw|lia]. }
    rewrite make_unfold. cbn [huff sym len next curr drop low used count tbl].
    cbv zeta. rewrite A, (huff_next lens pre a b rest W).
    destruct Step as [(C & N & Elb)|(C & Elb)].
    + replace (nth (lo a) cnt 0 - 1 =? 0)%nat with true by (rewrite C; reflexivity).
      replace (lo a =? max)%nat with false by (symmetry; now apply Nat.eqb_neq).
      rewrite <- Elb. apply Cont.
    + replace (nth (lo a) cnt 0 - 1 =? 0)%nat with false
        by (symmetry; now apply Nat.eqb_neq).
      match goal with
      | |- context [go_to _ _ _ _ _ _ _ _ _ _ _ ?T _ _ _] =>
          pose proof (Cont T) as C2
      end.
      rewrite Elb in C2. exact C2.
Qed.

End Within.
