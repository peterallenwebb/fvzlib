(** Every entry of a table that a lookup reads was written: the whole
    of the first table, and the whole of each second table that the
    first links to.  Of the model of inflate_table, for every list it
    builds a table for.

    This is the property that spikes/writtenentries asked for and
    tested: zlib's decoder copies an entry of a table, and the copy
    written field by field has a step only where the entry was
    written. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Final One Total.
Import ListNotations.
Open Scope Z_scope.

(** The bits of a number, the lowest first: what zlib's bit buffer
    holds. *)
Fixpoint lsb (n : nat) (x : Z) : list bool :=
  match n with
  | O => []
  | S n' => Z.odd x :: lsb n' (Z.div2 x)
  end.

Lemma lsb_length n : forall x, length (lsb n x) = n.
Proof. induction n as [|n IH]; intro x; cbn [lsb length]; [reflexivity|now rewrite IH]. Qed.

Lemma number_of_lsb n : forall x,
  0 <= x < 2 ^ Z.of_nat n -> number_of n (lsb n x) = x.
Proof.
  induction n as [|n IH]; intros x H.
  - change (2 ^ Z.of_nat 0) with 1 in H. cbn [lsb number_of]. lia.
  - cbn [lsb number_of]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in H by lia.
    pose proof (Z.div2_odd x) as E. rewrite IH.
    + destruct (Z.odd x); cbn [Z.b2z] in E; lia.
    + rewrite Z.div2_div. split; [apply Z.div_pos; lia|].
      apply Z.div_lt_upper_bound; lia.
Qed.

Lemma number_of_app xs : forall m ys,
  number_of (length xs + m) (xs ++ ys)
  = number_of (length xs) xs + 2 ^ Z.of_nat (length xs) * number_of m ys.
Proof.
  induction xs as [|x xs IH]; intros m ys.
  - cbn [length app Nat.add]. change (number_of 0 []) with 0.
    change (2 ^ Z.of_nat 0) with 1. lia.
  - cbn [length app Nat.add number_of].
    rewrite IH, Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

(** What [look] reads: the entry of the first table at the first [root]
    bits; and where that is a link and its bits are there, the entry at
    the link's place and the bits that follow. *)
Lemma look_reads_first (t : table) root b :
  look t root b <> Unwritten ->
  nth (Z.to_nat (number_of root b)) t None <> None.
Proof. unfold look. intros H E. rewrite E in H. now apply H. Qed.

Lemma look_reads_second (t : table) root b op bts val :
  nth (Z.to_nat (number_of root b)) t None = Some (op, bts, val) ->
  negb (op =? 0) && (Z.land op 240 =? 0) = true ->
  (Z.to_nat bts <= length b)%nat ->
  look t root b <> Unwritten ->
  nth (Z.to_nat (val + Z.shiftr (number_of (Z.to_nat (bts + op)) b) bts)) t None
  <> None.
Proof.
  intros E L Len H N. apply H. unfold look. rewrite E.
  replace (length b <? Z.to_nat bts)%nat with false
    by (symmetry; apply Nat.ltb_ge; lia).
  rewrite L, N. reflexivity.
Qed.

(** A table of two entries that are not links. *)
Lemma two_entries_read op1 val1 op2 val2 b :
  negb (op1 =? 0) && (Z.land op1 240 =? 0) = false ->
  negb (op2 =? 0) && (Z.land op2 240 =? 0) = false ->
  look [Some (op1, 1, val1); Some (op2, 1, val2)] 1 b <> Unwritten.
Proof.
  intros C1 C2. pose proof (number_of_range 1 b) as R.
  change (2 ^ Z.of_nat 1) with 2 in R. unfold look.
  assert (D : Z.to_nat (number_of 1 b) = 0%nat \/ Z.to_nat (number_of 1 b) = 1%nat)
    by lia.
  destruct D as [D|D]; rewrite D; cbn [nth].
  - destruct (length b <? Z.to_nat 1)%nat; [discriminate|].
    rewrite C1. discriminate.
  - destruct (length b <? Z.to_nat 1)%nat; [discriminate|].
    rewrite C2. discriminate.
Qed.

(** The proof of [Final.v] ends in [good]: said here of the function,
    by the same steps. *)
Lemma inflate_table_good ty lens bits :
  full 15 lens ->
  match inflate_table ty lens bits with
  | Built t root => good ty lens root t
  | Not_enough => True
  | _ => False
  end.
Proof.
  intros Fu. pose proof Fu as [F Sp].
  set (max := max_from (counts lens) 15).
  assert (Emax : max = max_from (counts lens) 15) by reflexivity.
  assert (M0 : max <> 0%nat).
  { intro Z0. rewrite Emax in Z0. apply (no_longest lens F) in Z0.
    assert (H : space_used 15 lens = 0%nat).
    { rewrite space_used_weight. clear F Sp Emax Fu.
      induction Z0 as [|a l -> Z0 IH]; [reflexivity|].
      cbn [map]. now rewrite list_sum_cons, IH. }
    rewrite H in Sp. cbn in Sp. lia. }
  destruct (max_from_has (counts lens) 15 ltac:(rewrite <- Emax; exact M0))
    as [Cm Lm]. rewrite <- Emax in Cm, Lm.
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
  { intros s Hs. apply in_sorted in Hs. apply lenof_le_max. lia. }
  unfold inflate_table, MAXBITS. fold max.
  replace (max =? 0)%nat with false by (symmetry; now apply Nat.eqb_neq).
  rewrite <- Emin.
  set (root := Nat.max (Nat.min bits max) (lenof lens a)).
  pose proof (left_is lens F) as L.
  destruct (left_from (counts lens) 1 15 1) as [L0|].
  2:{ exfalso. rewrite Sp, Nat2Z.inj_pow in L. change (Z.of_nat 2) with 2 in L.
      change (Z.of_nat 15) with 15 in L. lia. }
  destruct L as [EL _]. rewrite Sp, Nat2Z.inj_pow in EL.
  change (Z.of_nat 2) with 2 in EL. change (Z.of_nat 15) with 15 in EL.
  assert (L0 = 0) by lia. subst L0. cbn [Z.ltb Z.compare andb].
  destruct (too_much ty (2 ^ Z.of_nat root)); [exact I|].
  cbv zeta.
  assert (Hrv : Multi.rv lens a = 0).
  { rewrite <- (huff_at lens [] a rest W). reflexivity. }
  pose proof (make_general ty lens root max Fu Hmax Lm rest [] a 0 root 0%nat (-1)
                (2 ^ Z.of_nat root) (counts lens) (repeat None (2 ^ root))
                (S (length (sorted lens)))) as K.
  rewrite Hrv in K. cbn [length] in K.
  assert (K' := K W).
  clear K. rename K' into K.
  assert (Im : In max (map (lenof lens) (a :: rest))).
  { rewrite <- W. apply in_map_iff. exists sm. split; [exact Esm|exact Ism]. }
  specialize (K Im). specialize (K eq_refl).
  assert (Cnt : forall l, (1 <= l <= 15)%nat ->
            nth l (counts lens) 0%nat
            = count_occ Nat.eq_dec (map (lenof lens) (a :: rest)) l).
  { intros l Hl. rewrite counts_nth by lia. rewrite <- W.
    symmetry. now apply count_sorted. }
  specialize (K Cnt).
  assert (Lt : Z.of_nat (length (repeat (@None entry) (2 ^ root))) = 2 ^ Z.of_nat root).
  { rewrite repeat_length. apply nat_pow_Z. }
  specialize (K Lt). specialize (K eq_refl).
  assert (Ph : phase lens root a rest 0 root 0 (-1) (repeat None (2 ^ root))).
  { left. repeat split. unfold root. apply Nat.le_max_r. }
  specialize (K Ph).
  assert (E0 : forall s, In s [] -> Multi.ent ty lens root (repeat None (2 ^ root)) 0 root (-1) s)
    by (intros s []).
  specialize (K E0).
  assert (Fl : (length rest < S (length (sorted lens)))%nat)
    by (rewrite W; cbn [length]; lia).
  specialize (K Fl).
  match goal with
  | |- match ?g with _ => _ end =>
      match type of K with
      | match ?m with _ => _ end => change g with m
      end
  end.
  revert K.
  match goal with
  | |- match ?m with _ => _ end -> _ => destruct m as [t r| | |]
  end; intro K; try exact K.
  destruct K as [-> G]. exact G.
Qed.

(** **What the first table holds, at every place:** the entry of a
    symbol whose code is no longer than the root, which is no link; or
    a link of 1 to 15 bits that says [root] for its bits, to a place
    past the first table. *)
Lemma first_table_entries ty lens root (t : table) i :
  full 15 lens -> good ty lens root t -> (i < 2 ^ root)%nat ->
  (exists s, In s (sorted lens) /\ (lenof lens s <= root)%nat
     /\ nth i t None = Some (entry_for ty s (Z.of_nat (lenof lens s))))
  \/ (exists c off, (1 <= c <= 15)%nat /\ 2 ^ Z.of_nat root <= off
        /\ nth i t None = Some (Z.of_nat c, Z.of_nat root, off)).
Proof.
  intros Fu (nx & cu & lw & G) Hi.
  set (b := lsb root (Z.of_nat i)).
  set (mx := max_from (counts lens) 15).
  destruct (every_string lens mx (pad mx b) Fu eq_refl (pad_length mx b))
    as (s & Is & C0).
  assert (Rs : (1 <= lenof lens s <= 15)%nat) by (apply in_sorted in Is; lia).
  assert (Ls : (lenof lens s <= mx)%nat) by (apply lenof_le_max; lia).
  assert (N : number_of (lenof lens s) b = Multi.rv lens s).
  { unfold Multi.rv, R. rewrite <- C0, number_of_firstn. unfold pad.
    rewrite (number_of_firstn_le _ _ _ Ls). symmetry. apply number_of_pad. }
  assert (Nb : number_of root b = Z.of_nat i).
  { apply number_of_lsb. split; [lia|]. rewrite <- nat_pow_Z. lia. }
  destruct (G s Is) as [E1 E2].
  destruct (Nat.le_gt_cases (lenof lens s) root) as [Lr|Lr].
  - left. exists s. split; [exact Is|]. split; [exact Lr|].
    apply E1; [exact Lr|exact Hi|].
    rewrite <- Nb. rewrite number_of_mod by exact Lr. exact N.
  - right. destruct (E2 Lr) as (c & off & Lk & Dc & Off & _).
    exists c, off. split; [lia|]. split; [exact Off|].
    assert (N1 : Order.lowof lens root s = Z.of_nat i).
    { change (Order.lowof lens root s) with (Multi.rv lens s mod 2 ^ Z.of_nat root).
      rewrite <- N, <- Nb. apply number_of_mod. lia. }
    rewrite N1, Nat2Z.id in Lk. exact Lk.
Qed.

Section Tables.
Variables (ty : codetype) (lens : list nat) (bits : nat) (t : table)
  (root : nat).
Hypothesis F : Forall (fun l => (l <= 15)%nat) lens.
Hypothesis B : inflate_table ty lens bits = Built t root.

(** **No lookup reads an entry that was not written,** whatever the
    bits and however few. *)
Theorem never_unwritten b : look t root b <> Unwritten.
Proof.
  pose proof (model_answers ty lens bits F) as K. rewrite B in K.
  destruct K as [[Fu A]|[(_ & _ & R1 & n & _ & Et)|(_ & R1 & Et)]].
  - pose proof (A b) as Ab. unfold agrees_exactly in Ab.
    destruct (read_symbol (code_table lens) b) as [[s rest]| |].
    + cbv zeta in Ab.
      destruct Ab as [E|(c & off & _ & _ & _ & _ & E)]; rewrite E; discriminate.
    + rewrite Ab. discriminate.
    + contradiction.
  - subst root t.
    destruct (entry_shape ty n 1) as (op & val & Ee & Cond & _).
    rewrite Ee. apply two_entries_read; [exact Cond|reflexivity].
  - subst root t. apply two_entries_read; reflexivity.
Qed.

(** **The whole of the first table was written.** *)
Theorem first_table_written i : (i < 2 ^ root)%nat -> nth i t None <> None.
Proof.
  intro H. pose proof (never_unwritten (lsb root (Z.of_nat i))) as N.
  apply look_reads_first in N. rewrite number_of_lsb, Nat2Z.id in N; [exact N|].
  split; [lia|]. rewrite <- nat_pow_Z. lia.
Qed.

(** **Every link in the first table says [root] for its bits.**  A
    link is an entry that [inflate] follows: its [op] is not nought and
    has none of its four high bits. *)
Theorem links_say_root i op bts off :
  (i < 2 ^ root)%nat ->
  nth i t None = Some (op, bts, off) ->
  negb (op =? 0) && (Z.land op 240 =? 0) = true ->
  bts = Z.of_nat root.
Proof.
  intros Hi E L.
  pose proof (model_answers ty lens bits F) as K. rewrite B in K.
  destruct K as [[Fu _]|[(_ & _ & R1 & n & _ & Et)|(_ & R1 & Et)]].
  - pose proof (inflate_table_good ty lens bits Fu) as G. rewrite B in G.
    destruct (first_table_entries ty lens root t i Fu G Hi)
      as [(s & _ & _ & Es)|(c & off' & _ & _ & Es)].
    + destruct (entry_shape ty s (Z.of_nat (lenof lens s)))
        as (op' & val' & Ee & Cond & _).
      rewrite Es, Ee in E. injection E as <- _ _. rewrite Cond in L. discriminate.
    + rewrite Es in E. now injection E as _ <- _.
  - subst root t. destruct (entry_shape ty n 1) as (op' & val' & Ee & Cond & _).
    change (2 ^ 1)%nat with 2%nat in Hi.
    destruct i as [|[|i]]; [| |lia]; cbn [nth] in E.
    + rewrite Ee in E. injection E as <- _ _. rewrite Cond in L. discriminate.
    + injection E as <- _ _. discriminate L.
  - subst root t. change (2 ^ 1)%nat with 2%nat in Hi.
    destruct i as [|[|i]]; [| |lia]; cbn [nth] in E;
      injection E as <- _ _; discriminate L.
Qed.

(** **The whole of each second table was written:** where an entry of
    the first table is a link of [op] bits to the place [off], each of
    the [2 ^ op] entries from [off] was written. *)
Theorem second_tables_written i op bts off j :
  (i < 2 ^ root)%nat ->
  nth i t None = Some (op, bts, off) ->
  negb (op =? 0) && (Z.land op 240 =? 0) = true ->
  0 <= j < 2 ^ op ->
  nth (Z.to_nat (off + j)) t None <> None.
Proof.
  intros Hi E0 L Hj.
  pose proof (links_say_root i op bts off Hi E0 L) as Eb.
  assert (E : nth i t None = Some (op, Z.of_nat root, off))
    by (rewrite <- Eb; exact E0).
  clear E0 Eb bts.
  assert (Op : 0 < op).
  { destruct (Z.ltb_spec 0 op) as [P|P]; [exact P|exfalso].
    destruct (Z.eq_dec op 0) as [->|N]; [discriminate L|].
    rewrite Z.pow_neg_r in Hj by lia. lia. }
  assert (Ri : 0 <= Z.of_nat i < 2 ^ Z.of_nat root)
    by (split; [lia|]; rewrite <- nat_pow_Z; lia).
  assert (Rj : 0 <= j < 2 ^ Z.of_nat (Z.to_nat op)) by (rewrite Z2Nat.id; lia).
  set (b := lsb root (Z.of_nat i) ++ lsb (Z.to_nat op) j).
  assert (N1 : number_of root b = Z.of_nat i).
  { unfold b. pose proof (number_of_app (lsb root (Z.of_nat i)) 0
                            (lsb (Z.to_nat op) j)) as A.
    rewrite lsb_length, Nat.add_0_r in A. rewrite A.
    rewrite number_of_lsb by exact Ri.
    replace (number_of 0 (lsb (Z.to_nat op) j)) with 0; [lia|].
    destruct (lsb (Z.to_nat op) j); reflexivity. }
  assert (N2 : number_of (Z.to_nat (Z.of_nat root + op)) b
               = Z.of_nat i + 2 ^ Z.of_nat root * j).
  { unfold b. replace (Z.to_nat (Z.of_nat root + op)) with (root + Z.to_nat op)%nat
      by lia.
    pose proof (number_of_app (lsb root (Z.of_nat i)) (Z.to_nat op)
                  (lsb (Z.to_nat op) j)) as A.
    rewrite lsb_length in A. rewrite A.
    rewrite !number_of_lsb by assumption. reflexivity. }
  assert (E' : nth (Z.to_nat (number_of root b)) t None
               = Some (op, Z.of_nat root, off))
    by (rewrite N1, Nat2Z.id; exact E).
  assert (Len : (Z.to_nat (Z.of_nat root) <= length b)%nat).
  { unfold b. rewrite length_app, !lsb_length. lia. }
  pose proof (look_reads_second t root b op (Z.of_nat root) off E' L Len
                (never_unwritten b)) as K.
  rewrite N2, Z.shiftr_div_pow2 in K by lia.
  replace ((Z.of_nat i + 2 ^ Z.of_nat root * j) / 2 ^ Z.of_nat root) with j in K;
    [exact K|].
  rewrite (Z.mul_comm (2 ^ Z.of_nat root) j), Z.div_add by lia.
  rewrite Z.div_small by lia. lia.
Qed.

End Tables.

(** **[look] can come to an entry that was not written:** in a table
    no one wrote, and in a table whose link goes to a place no one
    wrote. *)
Example an_unwritten_first_entry : look [None; None] 1 [true] = Unwritten.
Proof. reflexivity. Qed.

Example an_unwritten_second_entry :
  look [Some (1, 1, 2); Some (64, 1, 0); None; None] 1 [false; true]
  = Unwritten.
Proof. reflexivity. Qed.
