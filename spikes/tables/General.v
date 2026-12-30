(** The loop of inflate_table, with sub-tables, for every complete
    code: the table it builds holds every symbol's entry where a lookup
    comes to it. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi.
Import ListNotations.
Open Scope Z_scope.

Lemma land_low x n : Z.land x (2 ^ Z.of_nat n - 1) = x mod 2 ^ Z.of_nat n.
Proof.
  replace (2 ^ Z.of_nat n - 1) with (Z.ones (Z.of_nat n))
    by (rewrite Z.ones_equiv; lia).
  apply Z.land_ones. lia.
Qed.

Lemma grow_le : forall fuel cnt max drop curr lft,
  (grow fuel cnt max drop curr lft <= Nat.max curr (max - drop))%nat.
Proof.
  induction fuel as [|fuel IH]; intros cnt max drop curr lft; cbn [grow]; [lia|].
  destruct (Nat.ltb_spec (curr + drop) max) as [H|H]; [|lia].
  destruct (lft - Z.of_nat (nth (curr + drop) cnt 0%nat) <=? 0); [lia|].
  pose proof (IH cnt max drop (S curr)
                (2 * (lft - Z.of_nat (nth (curr + drop) cnt 0%nat)))). lia.
Qed.

Section Within.
Variables (ty : codetype) (lens : list nat) (root max : nat).
Hypothesis F : full 15 lens.
Hypothesis Hmax : forall s, In s (sorted lens) -> (lenof lens s <= max)%nat.
Hypothesis Hm15 : (max <= 15)%nat.

Local Abbreviation lo := (lenof lens) (only parsing).
Local Abbreviation work := (sorted lens) (only parsing).
Local Abbreviation lowof := (Order.lowof lens root) (only parsing).
Local Abbreviation ent := (Multi.ent ty lens root) (only parsing).
Local Abbreviation rv := (Multi.rv lens) (only parsing).

(** What the loop does after an entry is made, for the next length
    [len1]: "create new sub-table if needed". *)
Definition go_to (fuel : nat) (i : nat) (nx : Z) (cu dr : nat) (lw u : Z)
    (t1 : table) (huff1 : Z) (count1 : list nat) (len1 : nat) : built :=
  if (root <? len1)%nat && negb (Z.land huff1 (2 ^ Z.of_nat root - 1) =? lw)
  then
    let drop1 := if (dr =? 0)%nat then root else dr in
    let next1 := nx + 2 ^ Z.of_nat cu in
    let curr1 := grow MAXBITS count1 max drop1 (len1 - drop1)
                   (2 ^ Z.of_nat (len1 - drop1)) in
    let used1 := u + 2 ^ Z.of_nat curr1 in
    if too_much ty used1 then Not_enough
    else
      let low1 := Z.land huff1 (2 ^ Z.of_nat root - 1) in
      let t2 := set_at (Z.to_nat low1)
                  (Some (Z.of_nat curr1, Z.of_nat root, next1))
                  (t1 ++ repeat None (2 ^ curr1)) in
      make fuel ty lens work root max
        {| huff := huff1; sym := S i; len := len1; next := next1;
           curr := curr1; drop := drop1; low := low1; used := used1;
           count := count1; tbl := t2 |}
  else
    make fuel ty lens work root max
      {| huff := huff1; sym := S i; len := len1; next := nx;
         curr := cu; drop := dr; low := lw; used := u;
         count := count1; tbl := t1 |}.

Lemma make_unfold fuel (s : state) :
  make (S fuel) ty lens work root max s =
  let t1 := fill (2 ^ (curr s - (len s - drop s)))
              (next s + Z.shiftr (huff s) (Z.of_nat (drop s)))
              (2 ^ Z.of_nat (len s - drop s))
              (entry_for ty (nth (sym s) work 0%nat) (Z.of_nat (len s - drop s)))
              (tbl s) in
  let huff1 := back_increment (len s) (huff s) in
  let c := (nth (len s) (count s) 0 - 1)%nat in
  let count1 := set_at (len s) c (count s) in
  if (c =? 0)%nat then
    if (len s =? max)%nat then
      Built (if huff1 =? 0 then t1
             else set_at (Z.to_nat (next s + huff1))
                    (Some (64, Z.of_nat (len s - drop s), 0)) t1) root
    else go_to fuel (sym s) (next s) (curr s) (drop s) (low s) (used s) t1
           huff1 count1 (nth (nth (S (sym s)) work 0%nat) lens 0%nat)
  else go_to fuel (sym s) (next s) (curr s) (drop s) (low s) (used s) t1
         huff1 count1 (len s).
Proof. reflexivity. Qed.

(** A table is good when it holds every symbol's entry. *)
Definition good (t : table) : Prop :=
  exists nx cu lw, forall s, In s work -> ent t nx cu lw s.

(** Where the loop is: in the root table, or in a sub-table that is
    linked and is large enough for the codes still to come to it. *)
Definition phase (a : nat) (rest : list nat) (nx : Z) (cu dr : nat) (lw : Z)
    (t : table) : Prop :=
  (dr = 0%nat /\ nx = 0 /\ cu = root /\ lw = -1 /\ (lo a <= root)%nat)
  \/ (dr = root /\ (root < lo a)%nat /\ lw = lowof a
      /\ 2 ^ Z.of_nat root <= nx
      /\ nth (Z.to_nat lw) t None = Some (Z.of_nat cu, Z.of_nat root, nx)
      /\ (forall s', In s' (a :: rest) -> lowof s' = lw ->
            (lo s' - root <= cu)%nat)
      /\ (cu <= 15)%nat).

Lemma filled_keeps pre a rest nx cu dr lw (t : table) :
  work = pre ++ a :: rest -> nx + 2 ^ Z.of_nat cu = Z.of_nat (length t) ->
  phase a rest nx cu dr lw t ->
  (forall s, In s pre -> ent t nx cu lw s) ->
  let t1 := fill (2 ^ (cu - (lo a - dr))) (nx + Z.shiftr (rv a) (Z.of_nat dr))
              (2 ^ Z.of_nat (lo a - dr))
              (entry_for ty a (Z.of_nat (lo a - dr))) t in
  length t1 = length t
  /\ (forall s, In s (pre ++ [a]) -> ent t1 nx cu lw s)
  /\ ((root < lo a)%nat ->
      nth (Z.to_nat lw) t1 None = Some (Z.of_nat cu, Z.of_nat root, nx)).
Proof.
  intros W Un Ph H t1. split; [apply fill_length|].
  destruct Ph as [(-> & -> & -> & -> & La)|(-> & La & -> & Nx & Lk & En & C15)].
  - unfold t1. rewrite !Nat.sub_0_r. change (Z.of_nat 0) with 0.
    rewrite Z.shiftr_0_r, Z.add_0_l. split; [|lia].
    apply (fill_A ty lens root F pre a rest t W La); [|exact H].
    apply Nat2Z.inj. rewrite nat_pow_Z. lia.
  - unfold t1. rewrite Z.shiftr_div_pow2 by lia.
    pose proof (fill_B ty lens root F pre a rest t nx cu W La Nx Un Lk
                  (conj (En a (or_introl eq_refl) eq_refl) C15) H) as K.
    cbv zeta in K. destruct K as [L1 E1].
    split; [exact E1|intros _; exact L1].
Qed.

Lemma make_general : forall rest pre a nx cu dr lw u cnt (t : table) fuel,
  work = pre ++ a :: rest ->
  In max (map lo (a :: rest)) ->
  length cnt = 16%nat ->
  (forall l, (1 <= l <= 15)%nat ->
     nth l cnt 0%nat = count_occ Nat.eq_dec (map lo (a :: rest)) l) ->
  Z.of_nat (length t) = u ->
  nx + 2 ^ Z.of_nat cu = u ->
  phase a rest nx cu dr lw t ->
  (forall s, In s pre -> ent t nx cu lw s) ->
  (length rest < fuel)%nat ->
  match make fuel ty lens work root max
          {| huff := rv a; sym := length pre; len := lo a; next := nx;
             curr := cu; drop := dr; low := lw; used := u; count := cnt;
             tbl := t |} with
  | Built t' r => r = root /\ good t'
  | Not_enough => True
  | _ => False
  end.
Proof.
  induction rest as [|b rest IH];
    intros pre a nx cu dr lw u cnt t fuel W Inm Lc Cnt Lt Un Ph H Fuel;
    (destruct fuel as [|fuel]; [cbn in Fuel; lia|]).
  - (* the last symbol *)
    assert (A : nth (length pre) work 0%nat = a) by (rewrite W; apply nth_middle).
    assert (E : lo a = max). { cbn in Inm. destruct Inm as [E|[]]. exact E. }
    assert (Ia : In a work) by (rewrite W; apply in_or_app; right; now left).
    assert (Ra : (1 <= lo a <= 15)%nat) by (apply in_sorted in Ia; lia).
    assert (C : nth (lo a) cnt 0%nat = 1%nat).
    { rewrite Cnt by lia. cbn [map count_occ].
      destruct (Nat.eq_dec (lo a) (lo a)); [reflexivity|contradiction]. }
    assert (Un' : nx + 2 ^ Z.of_nat cu = Z.of_nat (length t)) by (rewrite Lt; exact Un).
    pose proof (filled_keeps pre a [] nx cu dr lw t W Un' Ph H) as K.
    cbv zeta in K. destruct K as (FT & FE & _).
    rewrite make_unfold. cbn [huff sym len next curr drop low used count tbl].
    cbv zeta. rewrite A.
    replace (nth (lo a) cnt 0 - 1 =? 0)%nat with true by (rewrite C; reflexivity).
    replace (lo a =? max)%nat with true by (symmetry; apply Nat.eqb_eq; exact E).
    rewrite (huff_last lens F pre a W). change (0 =? 0) with true. cbv iota.
    split; [reflexivity|]. exists nx, cu, lw. intros s Is. apply FE.
    rewrite W in Is. exact Is.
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
        assert (I : In (lo a) (map lo (b :: rest)))
          by (apply (count_occ_In Nat.eq_dec); lia).
        cbn [map] in I. destruct I as [I|I]; [exact I|].
        pose proof (ascending_head (lo b) (map lo rest) (lo a) Asc I). lia. }
    assert (Un' : nx + 2 ^ Z.of_nat cu = Z.of_nat (length t)) by (rewrite Lt; exact Un).
    pose proof (filled_keeps pre a (b :: rest) nx cu dr lw t W Un' Ph H) as K.
    cbv zeta in K. destruct K as (FT & FE & FL).
    set (T1 := fill (2 ^ (cu - (lo a - dr))) (nx + Z.shiftr (rv a) (Z.of_nat dr))
                 (2 ^ Z.of_nat (lo a - dr))
                 (entry_for ty a (Z.of_nat (lo a - dr))) t) in *.
    assert (LT1 : Z.of_nat (length T1) = u) by (rewrite FT; exact Lt).
    pose proof (lowof_range lens root b) as Rlb.
    assert (Big : 2 ^ Z.of_nat root <= nx + 2 ^ Z.of_nat cu).
    { destruct Ph as [(_ & -> & -> & _)|(_ & _ & _ & Nx & _)]; [lia|].
      assert (0 < 2 ^ Z.of_nat cu) by (apply Z.pow_pos_nonneg; lia). lia. }
    assert (Sym : S (length pre) = length (pre ++ [a]))
      by (rewrite length_app; cbn; lia).
    assert (Cont : match go_to fuel (length pre) nx cu dr lw u T1 (rv b) cnt1 (lo b)
                   with
                   | Built t' r => r = root /\ good t'
                   | Not_enough => True
                   | _ => False
                   end).
    { unfold go_to. rewrite !land_low.
      change (rv b mod 2 ^ Z.of_nat root) with (lowof b).
      destruct (Nat.ltb_spec root (lo b)) as [Hlt|Hge]; cbn [andb].
      - destruct (Z.eqb_spec (lowof b) lw) as [Elw|Nlw]; cbn [negb]; cbv zeta.
        + (* the same sub-table *)
          rewrite Sym.
          apply (IH (pre ++ [a]) b nx cu dr lw u cnt1 T1 fuel);
            [exact W'|exact Inm'|exact Lc1|exact Cnt1|exact LT1|exact Un|
            |exact FE|cbn in Fuel; lia].
          destruct Ph as [(_ & _ & _ & L1 & _)|(Dr & La & Lw & Nx & Lk & En & C15)];
            [lia|].
          right. split; [exact Dr|]. split; [exact Hlt|].
          split; [now symmetry|]. split; [exact Nx|]. split; [exact (FL La)|].
          split; [|exact C15].
          intros s' Is' Es'. apply En; [now right|exact Es'].
        + (* a new sub-table *)
          assert (Dr1 : (if (dr =? 0)%nat then root else dr) = root).
          { destruct Ph as [(-> & _)|(-> & _)]; [reflexivity|].
            destruct (root =? 0)%nat; reflexivity. }
          rewrite Dr1. change MAXBITS with 15%nat.
          set (c1 := grow 15 cnt1 max root (lo b - root)
                       (2 ^ Z.of_nat (lo b - root))).
          destruct (too_much ty (u + 2 ^ Z.of_nat c1)); [exact I|].
          set (t2 := set_at (Z.to_nat (lowof b))
                       (Some (Z.of_nat c1, Z.of_nat root, nx + 2 ^ Z.of_nat cu))
                       (T1 ++ repeat None (2 ^ c1))).
          rewrite Sym.
          apply (IH (pre ++ [a]) b (nx + 2 ^ Z.of_nat cu) c1 root (lowof b)
                   (u + 2 ^ Z.of_nat c1) cnt1 t2 fuel);
            [exact W'|exact Inm'|exact Lc1|exact Cnt1| | | | |cbn in Fuel; lia].
          * unfold t2. rewrite set_at_length, length_app, repeat_length,
              Nat2Z.inj_add, nat_pow_Z. f_equal. exact LT1.
          * lia.
          * right. split; [reflexivity|]. split; [exact Hlt|].
            split; [reflexivity|]. split; [exact Big|]. split; [|split].
            -- unfold t2. rewrite nth_set_at, Nat.eqb_refl.
               replace (Z.to_nat (lowof b) <? length (T1 ++ repeat None (2 ^ c1)))%nat
                 with true; [reflexivity|].
               symmetry. apply Nat.ltb_lt. rewrite length_app.
               apply Nat2Z.inj_lt. rewrite Nat2Z.inj_add, Z2Nat.id by lia. lia.
            -- apply (sub_table_enough lens root max cnt1 (pre ++ [a]) b rest
                        (full_fits _ _ F) Hm15 W' Hlt Hmax Cnt1).
            -- pose proof (grow_le 15 cnt1 max root (lo b - root)
                             (2 ^ Z.of_nat (lo b - root))) as G.
               fold c1 in G. lia.
          * intros s Is. unfold t2.
            apply (new_table ty lens root (pre ++ [a]) T1 nx cu lw (lowof b) c1);
              [ | |exact Rlb| | |exact FE|exact Is].
            -- apply Nat2Z.inj_le. rewrite nat_pow_Z. lia.
            -- lia.
            -- intros s0 Is0 Ls0 Eq.
               change (lowof b) with (rv b mod 2 ^ Z.of_nat root) in Eq.
               rewrite mod_pow_mod in Eq by lia.
               apply (clash lens F (pre ++ [a]) b rest s0 W' Is0); [lia|exact Eq].
            -- intros s0 Is0 Ls0.
               assert (Sh : (lo s0 <= lo a)%nat /\ (U lens s0 <= U lens a)%nat).
               { pose proof Is0 as I2. apply in_app_or in I2.
                 destruct I2 as [I2|[<-|[]]]; [|lia].
                 pose proof (before_shorter lens pre a (b :: rest) s0 W I2).
                 pose proof (before_le lens pre a (b :: rest) s0 W I2). lia. }
               destruct Ph as [(_ & _ & _ & _ & La)|(_ & La & Lw & _)]; [lia|].
               apply (no_return lens root (pre ++ [a]) b rest s0 a
                        (full_fits _ _ F) W' Is0);
                 [apply in_or_app; right; now left|lia|lia|lia|lia|].
               rewrite <- Lw. intro X. apply Nlw. now symmetry.
      - (* the root table still *)
        rewrite Sym.
        apply (IH (pre ++ [a]) b nx cu dr lw u cnt1 T1 fuel);
          [exact W'|exact Inm'|exact Lc1|exact Cnt1|exact LT1|exact Un|
          |exact FE|cbn in Fuel; lia].
        destruct Ph as [(Dr & Nx & Cu & Lw & La)|(_ & La & _)]; [|lia].
        left. repeat split; assumption. }
    rewrite make_unfold. cbn [huff sym len next curr drop low used count tbl].
    cbv zeta. rewrite A, (huff_next lens pre a b rest W).
    destruct Step as [(C & N & Elb)|(C & Elb)].
    + replace (nth (lo a) cnt 0 - 1 =? 0)%nat with true by (rewrite C; reflexivity).
      replace (lo a =? max)%nat with false by (symmetry; now apply Nat.eqb_neq).
      rewrite <- Elb. exact Cont.
    + replace (nth (lo a) cnt 0 - 1 =? 0)%nat with false
        by (symmetry; now apply Nat.eqb_neq).
      rewrite Elb in Cont. exact Cont.
Qed.

End Within.
