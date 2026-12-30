(** The model of inflate_table never does one of the quiet things where
    zlib's C would do harm, for a complete code: every place it writes
    is in the table, no count goes below nought, no exponent goes below
    nought, every shift is of 15 bits at most, and every symbol is
    within zlib's tables of base values. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Final One Total.
Import ListNotations.
Open Scope Z_scope.

(** How many symbols each call of zlib's has at most: 19 code-length
    codes, and [lbase] and [dbase] end at symbols 287 and 31. *)
Definition syms (ty : codetype) : nat :=
  match ty with CODES => 19 | LENS => 288 | DISTS => 32 end%nat.

(** With that many symbols [extra] and [base] are read within their
    tables: for CODES they are never read at all. *)
Lemma within_tables ty w :
  (w < syms ty)%nat -> (match_of ty <= w)%nat ->
  (w - match_of ty < length (extra_of ty))%nat
  /\ (w - match_of ty < length (base_of ty))%nat.
Proof.
  destruct ty; unfold syms, match_of; intros H1 H2.
  - lia.
  - change (length (extra_of LENS)) with 31%nat.
    change (length (base_of LENS)) with 31%nat. lia.
  - change (length (extra_of DISTS)) with 32%nat.
    change (length (base_of DISTS)) with 32%nat. lia.
Qed.

Section Loop.
Variables (ty : codetype) (lens : list nat) (root max : nat).

Local Abbreviation work := (sorted lens) (only parsing).

(** What zlib's C needs of the state at the head of the loop.  In the
    order of the C: [work[sym]] is read within [work], and is a symbol
    within the tables; [len - drop] and [curr - (len - drop)] do not go
    below nought; the shifts are of 15 bits at most; [count[len]] is
    within [count] and is not nought before it is taken one from;
    and the last place "replicate" writes, the highest, is in the
    table, with none before the table.  The table is as long as
    [used] says: so a write in the model's table is a write below
    [used], which zlib has checked against ENOUGH for lengths and
    distances. *)
Definition step_ok (s : state) : Prop :=
  Z.of_nat (length (tbl s)) = used s
  /\ (sym s < length work)%nat
  /\ (nth (sym s) work 0 < syms ty)%nat
  /\ (drop s <= len s)%nat
  /\ (len s - drop s <= curr s)%nat
  /\ (1 <= len s <= 15)%nat
  /\ (curr s <= 15)%nat
  /\ length (count s) = 16%nat
  /\ (1 <= nth (len s) (count s) 0)%nat
  /\ 0 <= next s
  /\ 0 <= huff s
  /\ next s + Z.shiftr (huff s) (Z.of_nat (drop s)) + 2 ^ Z.of_nat (curr s)
       - 2 ^ Z.of_nat (len s - drop s) < Z.of_nat (length (tbl s)).

(** "create new sub-table if needed": the new [curr] is 15 at most, the
    new [drop] is not above the length, and the link is written in the
    table as it was. *)
Definition safe_to (safe : state -> Prop) (i : nat) (nx : Z) (cu dr : nat)
    (lw u : Z) (t1 : table) (huff1 : Z) (count1 : list nat) (len1 : nat)
  : Prop :=
  if (root <? len1)%nat && negb (Z.land huff1 (2 ^ Z.of_nat root - 1) =? lw)
  then
    let drop1 := if (dr =? 0)%nat then root else dr in
    let next1 := nx + 2 ^ Z.of_nat cu in
    let curr1 := grow MAXBITS count1 max drop1 (len1 - drop1)
                   (2 ^ Z.of_nat (len1 - drop1)) in
    let used1 := u + 2 ^ Z.of_nat curr1 in
    (drop1 <= len1)%nat /\ (curr1 <= 15)%nat
    /\ (if too_much ty used1 then True
        else
          let low1 := Z.land huff1 (2 ^ Z.of_nat root - 1) in
          let t2 := set_at (Z.to_nat low1)
                      (Some (Z.of_nat curr1, Z.of_nat root, next1))
                      (t1 ++ repeat None (2 ^ curr1)) in
          0 <= low1 < Z.of_nat (length t1)
          /\ safe {| huff := huff1; sym := S i; len := len1; next := next1;
                     curr := curr1; drop := drop1; low := low1; used := used1;
                     count := count1; tbl := t2 |})
  else
    safe {| huff := huff1; sym := S i; len := len1; next := nx;
            curr := cu; drop := dr; low := lw; used := u;
            count := count1; tbl := t1 |}.

(** The whole loop, as [make] runs it.  At the end, "fill in remaining
    table entry if code is incomplete" writes in the table. *)
Fixpoint safe (fuel : nat) (s : state) : Prop :=
  match fuel with
  | O => True
  | S fuel' =>
      step_ok s
      /\ (let t1 := fill (2 ^ (curr s - (len s - drop s)))
                      (next s + Z.shiftr (huff s) (Z.of_nat (drop s)))
                      (2 ^ Z.of_nat (len s - drop s))
                      (entry_for ty (nth (sym s) work 0%nat)
                         (Z.of_nat (len s - drop s)))
                      (tbl s) in
          let huff1 := back_increment (len s) (huff s) in
          let c := (nth (len s) (count s) 0 - 1)%nat in
          let count1 := set_at (len s) c (count s) in
          if (c =? 0)%nat then
            if (len s =? max)%nat then
              huff1 = 0 \/ 0 <= next s + huff1 < Z.of_nat (length t1)
            else
              (S (sym s) < length work)%nat
              /\ (nth (S (sym s)) work 0 < length lens)%nat
              /\ safe_to (safe fuel') (sym s) (next s) (curr s) (drop s)
                   (low s) (used s) t1 huff1 count1
                   (nth (nth (S (sym s)) work 0%nat) lens 0%nat)
          else safe_to (safe fuel') (sym s) (next s) (curr s) (drop s)
                 (low s) (used s) t1 huff1 count1 (len s))
  end.

Lemma safe_unfold fuel (s : state) :
  safe (S fuel) s =
  (step_ok s
   /\ (let t1 := fill (2 ^ (curr s - (len s - drop s)))
                   (next s + Z.shiftr (huff s) (Z.of_nat (drop s)))
                   (2 ^ Z.of_nat (len s - drop s))
                   (entry_for ty (nth (sym s) work 0%nat)
                      (Z.of_nat (len s - drop s)))
                   (tbl s) in
       let huff1 := back_increment (len s) (huff s) in
       let c := (nth (len s) (count s) 0 - 1)%nat in
       let count1 := set_at (len s) c (count s) in
       if (c =? 0)%nat then
         if (len s =? max)%nat then
           huff1 = 0 \/ 0 <= next s + huff1 < Z.of_nat (length t1)
         else
           (S (sym s) < length work)%nat
           /\ (nth (S (sym s)) work 0 < length lens)%nat
           /\ safe_to (safe fuel) (sym s) (next s) (curr s) (drop s)
                (low s) (used s) t1 huff1 count1
                (nth (nth (S (sym s)) work 0%nat) lens 0%nat)
       else safe_to (safe fuel) (sym s) (next s) (curr s) (drop s)
              (low s) (used s) t1 huff1 count1 (len s))).
Proof. reflexivity. Qed.

(** **The walk is not cut short by its fuel.**  Where [make] does not
    run out with some fuel, it gives the same with more, and [safe]
    with that fuel is [safe] with more: so [safe] with the fuel
    [inflate_table] gives says it of every pass of the loop. *)
Lemma go_to_more fuel i nx cu dr lw u t1 huff1 count1 len1 :
  (forall s, make fuel ty lens work root max s <> Stuck ->
     make (S fuel) ty lens work root max s = make fuel ty lens work root max s) ->
  go_to ty lens root max fuel i nx cu dr lw u t1 huff1 count1 len1 <> Stuck ->
  go_to ty lens root max (S fuel) i nx cu dr lw u t1 huff1 count1 len1
  = go_to ty lens root max fuel i nx cu dr lw u t1 huff1 count1 len1.
Proof.
  intro IH. unfold go_to. cbv zeta.
  destruct ((root <? len1)%nat
            && negb (Z.land huff1 (2 ^ Z.of_nat root - 1) =? lw));
    [|apply IH].
  destruct (too_much ty _); [reflexivity|apply IH].
Qed.

Lemma make_more : forall fuel s,
  make fuel ty lens work root max s <> Stuck ->
  make (S fuel) ty lens work root max s = make fuel ty lens work root max s.
Proof.
  induction fuel as [|fuel IH]; intros s NS; [exfalso; apply NS; reflexivity|].
  rewrite (make_unfold ty lens root max (S fuel)).
  rewrite (make_unfold ty lens root max fuel) in NS |- *.
  cbv zeta in NS |- *.
  destruct (nth (len s) (count s) 0 - 1 =? 0)%nat.
  - destruct (len s =? max)%nat; [reflexivity|].
    apply go_to_more; [exact IH|exact NS].
  - apply go_to_more; [exact IH|exact NS].
Qed.

Lemma safe_to_more fuel i nx cu dr lw u t1 huff1 count1 len1 :
  (forall s, make fuel ty lens work root max s <> Stuck ->
     safe fuel s -> safe (S fuel) s) ->
  go_to ty lens root max fuel i nx cu dr lw u t1 huff1 count1 len1 <> Stuck ->
  safe_to (safe fuel) i nx cu dr lw u t1 huff1 count1 len1 ->
  safe_to (safe (S fuel)) i nx cu dr lw u t1 huff1 count1 len1.
Proof.
  intro IH. unfold go_to, safe_to. cbv zeta.
  destruct ((root <? len1)%nat
            && negb (Z.land huff1 (2 ^ Z.of_nat root - 1) =? lw));
    [|apply IH].
  intros NS (D1 & D2 & Sf). split; [exact D1|]. split; [exact D2|].
  destruct (too_much ty _); [exact I|].
  destruct Sf as [L Sf]. split; [exact L|]. now apply IH.
Qed.

Lemma safe_more : forall fuel s,
  make fuel ty lens work root max s <> Stuck -> safe fuel s -> safe (S fuel) s.
Proof.
  induction fuel as [|fuel IH]; intros s NS Sf; [exfalso; apply NS; reflexivity|].
  rewrite (make_unfold ty lens root max fuel) in NS.
  rewrite (safe_unfold fuel) in Sf. rewrite (safe_unfold (S fuel)).
  destruct Sf as [Ok Sf]. split; [exact Ok|].
  cbv zeta in NS, Sf |- *.
  destruct (nth (len s) (count s) 0 - 1 =? 0)%nat.
  - destruct (len s =? max)%nat; [exact Sf|].
    destruct Sf as (S1 & S2 & Sf). split; [exact S1|]. split; [exact S2|].
    now apply safe_to_more.
  - now apply safe_to_more.
Qed.

Theorem safe_with_more : forall k fuel s,
  make fuel ty lens work root max s <> Stuck -> safe fuel s ->
  safe (k + fuel) s.
Proof.
  induction k as [|k IH]; intros fuel s NS Sf; [exact Sf|].
  cbn [Nat.add]. apply safe_more; [|now apply IH].
  clear IH Sf. induction k as [|k IHk]; [exact NS|].
  cbn [Nat.add]. rewrite make_more; exact IHk.
Qed.

Hypothesis F : full 15 lens.
Hypothesis Hmax : forall s, In s (sorted lens) -> (lenof lens s <= max)%nat.
Hypothesis Hm15 : (max <= 15)%nat.
Hypothesis Hroot : (root <= 15)%nat.
Hypothesis Hsyms : (length lens <= syms ty)%nat.

Local Abbreviation lo := (lenof lens) (only parsing).
Local Abbreviation lowof := (Order.lowof lens root) (only parsing).
Local Abbreviation ent := (Multi.ent ty lens root) (only parsing).
Local Abbreviation rv := (Multi.rv lens) (only parsing).
Local Abbreviation phase := (General.phase lens root) (only parsing).

(** The invariant of [General.v] gives what the C needs at the head of
    the loop. *)
Lemma step_ok_here pre a rest nx cu dr lw u cnt (t : table) :
  work = pre ++ a :: rest ->
  length cnt = 16%nat ->
  (forall l, (1 <= l <= 15)%nat ->
     nth l cnt 0%nat = count_occ Nat.eq_dec (map lo (a :: rest)) l) ->
  Z.of_nat (length t) = u ->
  nx + 2 ^ Z.of_nat cu = u ->
  phase a rest nx cu dr lw t ->
  step_ok {| huff := rv a; sym := length pre; len := lo a; next := nx;
             curr := cu; drop := dr; low := lw; used := u; count := cnt;
             tbl := t |}.
Proof.
  intros W Lc Cnt Lt Un Ph.
  assert (A : nth (length pre) work 0%nat = a) by (rewrite W; apply nth_middle).
  assert (Ia : In a work) by (rewrite W; apply in_or_app; right; now left).
  pose proof Ia as Ra. apply in_sorted in Ra. destruct Ra as [Al Ra].
  pose proof (rv_range lens a) as Rv.
  assert (C : (1 <= nth (lo a) cnt 0)%nat).
  { rewrite Cnt by lia. cbn [map count_occ].
    destruct (Nat.eq_dec (lo a) (lo a)); [lia|contradiction]. }
  assert (P : (dr <= lo a)%nat /\ (lo a - dr <= cu)%nat /\ (cu <= 15)%nat
              /\ 0 <= nx).
  { destruct Ph as [(-> & -> & -> & _ & La)|(-> & La & Lw & Nx & _ & En & C15)].
    - repeat split; lia.
    - assert (0 < 2 ^ Z.of_nat root) by (apply Z.pow_pos_nonneg; lia).
      pose proof (En a (or_introl eq_refl) (eq_sym Lw)).
      repeat split; lia. }
  destruct P as (P1 & P2 & P3 & P4).
  unfold step_ok. cbn [huff sym len next curr drop low used count tbl].
  rewrite A. split; [exact Lt|].
  split; [rewrite W, length_app; cbn [length]; lia|].
  split; [lia|]. split; [exact P1|]. split; [exact P2|]. split; [exact Ra|].
  split; [exact P3|]. split; [exact Lc|]. split; [exact C|].
  split; [exact P4|]. split; [lia|].
  rewrite Z.shiftr_div_pow2 by lia.
  assert (D : rv a / 2 ^ Z.of_nat dr < 2 ^ Z.of_nat (lo a - dr)).
  { apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia|].
    rewrite <- Z.pow_add_r by lia.
    replace (Z.of_nat dr + Z.of_nat (lo a - dr)) with (Z.of_nat (lo a)) by lia.
    lia. }
  lia.
Qed.

Lemma safe_general : forall rest pre a nx cu dr lw u cnt (t : table) fuel,
  work = pre ++ a :: rest ->
  In max (map lo (a :: rest)) ->
  length cnt = 16%nat ->
  (forall l, (1 <= l <= 15)%nat ->
     nth l cnt 0%nat = count_occ Nat.eq_dec (map lo (a :: rest)) l) ->
  Z.of_nat (length t) = u ->
  nx + 2 ^ Z.of_nat cu = u ->
  phase a rest nx cu dr lw t ->
  (forall s, In s pre -> ent t nx cu lw s) ->
  safe fuel {| huff := rv a; sym := length pre; len := lo a; next := nx;
               curr := cu; drop := dr; low := lw; used := u; count := cnt;
               tbl := t |}.
Proof.
  induction rest as [|b rest IH];
    intros pre a nx cu dr lw u cnt t fuel W Inm Lc Cnt Lt Un Ph H;
    (destruct fuel as [|fuel]; [exact I|]).
  - (* the last symbol *)
    assert (A : nth (length pre) work 0%nat = a) by (rewrite W; apply nth_middle).
    assert (E : lo a = max). { cbn in Inm. destruct Inm as [E|[]]. exact E. }
    assert (Ia : In a work) by (rewrite W; apply in_or_app; right; now left).
    assert (Ra : (1 <= lo a <= 15)%nat) by (apply in_sorted in Ia; lia).
    assert (C : nth (lo a) cnt 0%nat = 1%nat).
    { rewrite Cnt by lia. cbn [map count_occ].
      destruct (Nat.eq_dec (lo a) (lo a)); [reflexivity|contradiction]. }
    rewrite safe_unfold.
    split; [exact (step_ok_here pre a [] nx cu dr lw u cnt t W Lc Cnt Lt Un Ph)|].
    cbn [huff sym len next curr drop low used count tbl]. cbv zeta.
    replace (nth (lo a) cnt 0 - 1 =? 0)%nat with true by (rewrite C; reflexivity).
    replace (lo a =? max)%nat with true by (symmetry; apply Nat.eqb_eq; exact E).
    left. exact (huff_last lens F pre a W).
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
    assert (Bl : (b < length lens)%nat) by (apply in_sorted in Ib; lia).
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
    pose proof (filled_keeps ty lens root max F Hm15 pre a (b :: rest) nx cu dr lw t
                  W Un' Ph H) as K.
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
    assert (Cont : safe_to (safe fuel) (length pre) nx cu dr lw u T1 (rv b) cnt1
                     (lo b)).
    { unfold safe_to. rewrite !land_low.
      change (rv b mod 2 ^ Z.of_nat root) with (lowof b).
      destruct (Nat.ltb_spec root (lo b)) as [Hlt|Hge]; cbn [andb].
      - destruct (Z.eqb_spec (lowof b) lw) as [Elw|Nlw]; cbn [negb]; cbv zeta.
        + (* the same sub-table *)
          rewrite Sym.
          apply (IH (pre ++ [a]) b nx cu dr lw u cnt1 T1 fuel);
            [exact W'|exact Inm'|exact Lc1|exact Cnt1|exact LT1|exact Un|
            |exact FE].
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
          assert (G15 : (c1 <= 15)%nat).
          { pose proof (grow_le 15 cnt1 max root (lo b - root)
                          (2 ^ Z.of_nat (lo b - root))) as G.
            fold c1 in G. lia. }
          split; [lia|]. split; [exact G15|].
          destruct (too_much ty (u + 2 ^ Z.of_nat c1)); [exact I|].
          split; [lia|].
          set (t2 := set_at (Z.to_nat (lowof b))
                       (Some (Z.of_nat c1, Z.of_nat root, nx + 2 ^ Z.of_nat cu))
                       (T1 ++ repeat None (2 ^ c1))).
          rewrite Sym.
          apply (IH (pre ++ [a]) b (nx + 2 ^ Z.of_nat cu) c1 root (lowof b)
                   (u + 2 ^ Z.of_nat c1) cnt1 t2 fuel);
            [exact W'|exact Inm'|exact Lc1|exact Cnt1| | | | ].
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
            -- exact G15.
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
          |exact FE].
        destruct Ph as [(Dr & Nx & Cu & Lw & La)|(_ & La & _)]; [|lia].
        left. repeat split; assumption. }
    rewrite safe_unfold.
    split; [exact (step_ok_here pre a (b :: rest) nx cu dr lw u cnt t W Lc Cnt Lt
                     Un Ph)|].
    cbn [huff sym len next curr drop low used count tbl].
    cbv zeta. rewrite A, (huff_next lens pre a b rest W).
    destruct Step as [(C & N & Elb)|(C & Elb)].
    + replace (nth (lo a) cnt 0 - 1 =? 0)%nat with true by (rewrite C; reflexivity).
      replace (lo a =? max)%nat with false by (symmetry; now apply Nat.eqb_neq).
      split; [rewrite W', length_app; cbn [length]; lia|].
      split; [rewrite B; exact Bl|].
      rewrite <- Elb. exact Cont.
    + replace (nth (lo a) cnt 0 - 1 =? 0)%nat with false
        by (symmetry; now apply Nat.eqb_neq).
      rewrite Elb in Cont. exact Cont.
Qed.

End Loop.

(** ** The whole function

    Where [inflate_table] comes to its loop, and the state it begins
    it in. *)
Definition max_of (lens : list nat) : nat := max_from (counts lens) MAXBITS.
Definition root_of (lens : list nat) (bits : nat) : nat :=
  Nat.max (Nat.min bits (max_of lens))
    (min_from (counts lens) (max_of lens) 1 MAXBITS).
Definition start (lens : list nat) (bits : nat) : state :=
  {| huff := 0; sym := 0;
     len := min_from (counts lens) (max_of lens) 1 MAXBITS; next := 0;
     curr := root_of lens bits; drop := 0; low := -1;
     used := 2 ^ Z.of_nat (root_of lens bits); count := counts lens;
     tbl := repeat None (2 ^ root_of lens bits) |}.

(** [inflate_table] is this, by its text: the only loop it runs is
    [make] from [start]. *)
Lemma inflate_table_runs ty lens bits :
  inflate_table ty lens bits =
  if (max_of lens =? 0)%nat then Built [Some (64, 1, 0); Some (64, 1, 0)] 1
  else
    match left_from (counts lens) 1 MAXBITS 1 with
    | None => Invalid
    | Some lft =>
        if (0 <? lft) && (match ty with CODES => true | _ => false end
                           || negb (max_of lens =? 1)%nat)
        then Invalid
        else if too_much ty (2 ^ Z.of_nat (root_of lens bits)) then Not_enough
        else make (S (length (sorted lens))) ty lens (sorted lens)
               (root_of lens bits) (max_of lens) (start lens bits)
    end.
Proof. reflexivity. Qed.

(** **For a complete code** of no more symbols than zlib's tables
    have, the loop is safe from its start. *)
Theorem full_code_safe ty lens bits :
  full 15 lens -> (length lens <= syms ty)%nat ->
  safe ty lens (root_of lens bits) (max_of lens) (S (length (sorted lens)))
    (start lens bits).
Proof.
  intros Fu Hs. pose proof Fu as [F Sp].
  unfold start, root_of, max_of, MAXBITS.
  set (max := max_from (counts lens) 15).
  assert (Emax : max = max_from (counts lens) 15) by reflexivity.
  assert (M0 : max <> 0%nat).
  { intro Z0. rewrite Emax in Z0. apply (no_longest lens F) in Z0.
    assert (H : space_used 15 lens = 0%nat).
    { rewrite space_used_weight. clear F Sp Emax Fu Hs.
      induction Z0 as [|a l -> Z0 IH]; [reflexivity|].
      cbn [map]. now rewrite list_sum_cons, IH. }
    rewrite H in Sp. cbn in Sp. lia. }
  assert (M0' : max_from (counts lens) 15 <> 0%nat) by (rewrite <- Emax; exact M0).
  destruct (max_from_has (counts lens) 15 M0') as [Cm Lm].
  rewrite <- Emax in Cm, Lm.
  rewrite counts_nth in Cm by exact Lm. apply count_occ_some in Cm.
  destruct (In_nth lens max 0%nat Cm) as (sm & Hsm & Esm).
  assert (Ism : In sm (sorted lens)).
  { apply in_sorted. unfold lenof. rewrite Esm. lia. }
  assert (W : exists a rest, sorted lens = a :: rest).
  { destruct (sorted lens) as [|a rest]; [contradiction|]. now exists a, rest. }
  destruct W as (a & rest & W).
  assert (Emin : lenof lens a = min_from (counts lens) max 1 15).
  { rewrite Emax. apply (first_is_min lens a rest 15 1); [lia|lia|].
    rewrite <- sorted_is. exact W. }
  assert (Hmax : forall s, In s (sorted lens) -> (lenof lens s <= max)%nat).
  { intros s Hs0. apply in_sorted in Hs0. apply lenof_le_max. lia. }
  rewrite <- Emin.
  set (root := Nat.max (Nat.min bits max) (lenof lens a)).
  assert (Ia : In a (sorted lens)) by (rewrite W; now left).
  assert (Hroot : (root <= 15)%nat).
  { pose proof (Hmax a Ia). unfold root. lia. }
  assert (Hrv : Multi.rv lens a = 0).
  { rewrite <- (huff_at lens [] a rest W). reflexivity. }
  pose proof (safe_general ty lens root max Fu Hmax Lm Hroot Hs rest [] a 0 root
                0%nat (-1) (2 ^ Z.of_nat root) (counts lens)
                (repeat None (2 ^ root)) (S (length (sorted lens)))) as K.
  rewrite Hrv in K. cbn [length app] in K.
  apply K; clear K.
  - exact W.
  - rewrite <- W. apply in_map_iff. exists sm. split; [exact Esm|exact Ism].
  - reflexivity.
  - intros l Hl. rewrite counts_nth by lia. rewrite <- W.
    symmetry. now apply count_sorted.
  - rewrite repeat_length. apply nat_pow_Z.
  - reflexivity.
  - left. repeat split. unfold root. apply Nat.le_max_r.
  - intros s [].
Qed.

(** **For one symbol of one bit,** the code that is not complete and
    that zlib takes for lengths and distances: safe too, and the entry
    "fill in remaining table entry" writes is the table's second. *)
Theorem single_code_safe ty lens n bits :
  nth n lens 0%nat = 1%nat ->
  (forall m, m <> n -> nth m lens 0%nat = 0%nat) ->
  (length lens <= syms ty)%nat ->
  safe ty lens (root_of lens bits) (max_of lens) (S (length (sorted lens)))
    (start lens bits).
Proof.
  intros One Rest Hs.
  pose proof (sorted_one lens n One Rest) as So.
  pose proof (n_in lens n One) as Ni.
  assert (C1 : nth 1 (counts lens) 0%nat = 1%nat).
  { rewrite counts_nth by lia. rewrite <- (count_sorted lens 1) by lia.
    rewrite So. cbn [map count_occ]. unfold lenof. rewrite One.
    destruct (Nat.eq_dec 1 1); [reflexivity|contradiction]. }
  unfold start, root_of, max_of, MAXBITS. rewrite (max_one lens n One Rest).
  change (min_from (counts lens) 1 1 15) with 1%nat.
  replace (Nat.max (Nat.min bits 1) 1) with 1%nat by lia.
  rewrite safe_unfold. cbn [huff sym len next curr drop low used count tbl].
  split.
  - unfold step_ok. cbn [huff sym len next curr drop low used count tbl].
    rewrite So, C1, repeat_length. cbn [length nth].
    repeat split; lia.
  - cbv zeta. rewrite C1. change (1 - 1 =? 0)%nat with true.
    change (1 =? 1)%nat with true. cbv iota. right.
    rewrite fill_length, repeat_length. cbn. lia.
Qed.

(** **Every run of the loop.**  Whatever list of lengths of 15 bits
    at most, of no more symbols than zlib's tables have: where the
    model does not refuse the list, and the list has some code so that
    the loop is run at all, the loop is safe.  By [model_answers] such
    a list is a complete code or one symbol of one bit. *)
Theorem every_run_safe ty lens bits :
  Forall (fun l => (l <= 15)%nat) lens ->
  (length lens <= syms ty)%nat ->
  inflate_table ty lens bits <> Invalid ->
  ~ Forall (fun l => l = 0%nat) lens ->
  safe ty lens (root_of lens bits) (max_of lens) (S (length (sorted lens)))
    (start lens bits).
Proof.
  intros F Hs NI NZ. pose proof (model_answers ty lens bits F) as K.
  destruct (inflate_table ty lens bits) as [t r| | |].
  - destruct K as [[Fu _]|[[(n & One & Rest) _]|[Z0 _]]].
    + now apply full_code_safe.
    + now apply (single_code_safe ty lens n bits).
    + contradiction.
  - contradiction.
  - destruct K as [Fu _]. now apply full_code_safe.
  - contradiction.
Qed.

(** **The code of the code lengths.**  zlib makes no check of room
    for it.  With lengths of 7 at most and a root of 7, which is what
    [inflate] passes, a table the model builds is one table, of 128
    entries at most: far below the 1,444 that [inflate] has for it. *)
Theorem code_lengths_room lens t root :
  Forall (fun l => (l <= 7)%nat) lens ->
  inflate_table CODES lens 7 = Built t root ->
  (length t <= 128)%nat.
Proof.
  intros F7 E.
  assert (F15 : Forall (fun l => (l <= 15)%nat) lens).
  { rewrite Forall_forall in *. intros l Hl. pose proof (F7 l Hl). lia. }
  pose proof (model_answers CODES lens 7 F15) as K. rewrite E in K.
  destruct K as [[Fu _]|[(_ & Ty & _)|(_ & _ & ->)]].
  - set (max := max_from (counts lens) 15).
    assert (M7 : (max <= 7)%nat).
    { destruct (Nat.eq_dec max 0) as [Z0|NZ]; [lia|].
      destruct (max_from_has (counts lens) 15 NZ) as [Cm Lm]. fold max in Cm, Lm.
      rewrite counts_nth in Cm by exact Lm. apply count_occ_some in Cm.
      rewrite Forall_forall in F7. exact (F7 _ Cm). }
    assert (M9 : (max <= 9)%nat) by lia.
    pose proof (table_of_full CODES lens 7 max Fu eq_refl M7 M9) as T.
    rewrite E in T. injection T as -> ->.
    unfold walked. rewrite writes_length, repeat_length.
    change 128%nat with (2 ^ 7)%nat. apply Nat.pow_le_mono_r; lia.
  - contradiction.
  - cbn [length]. lia.
Qed.

(** ** That [safe] can fail

    A count of nought where a code is taken, and a write past the
    table, are each not safe. *)
Example a_count_of_nought_is_not_safe :
  ~ safe CODES [1; 1]%nat 1 1 1
      {| huff := 0; sym := 0; len := 1; next := 0; curr := 1; drop := 0;
         low := -1; used := 2; count := repeat 0%nat 16;
         tbl := repeat None 2 |}.
Proof.
  rewrite safe_unfold. intros [(_ & _ & _ & _ & _ & _ & _ & _ & C & _) _].
  cbn in C. lia.
Qed.

Example a_write_past_the_table_is_not_safe :
  ~ safe CODES [1; 1]%nat 1 1 1
      {| huff := 1; sym := 1; len := 1; next := 0; curr := 1; drop := 0;
         low := -1; used := 2; count := counts [1; 1]%nat;
         tbl := [None] |}.
Proof.
  rewrite safe_unfold.
  intros [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C) _].
  cbn in C. lia.
Qed.
