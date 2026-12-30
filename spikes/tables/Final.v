(** A lookup in the table the model of inflate_table builds, for any
    complete code, agrees with the specification's code: with one
    table or with sub-tables. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General.
Import ListNotations.
Open Scope Z_scope.

Lemma small_is_link c :
  (1 <= c <= 15)%nat ->
  negb (Z.of_nat c =? 0) && (Z.land (Z.of_nat c) 240 =? 0) = true.
Proof.
  intro H.
  do 16 (destruct c as [|c]; [first [reflexivity | exfalso; lia]|]).
  exfalso; lia.
Qed.

Lemma max_from_le count n : (max_from count n <= n)%nat.
Proof.
  induction n as [|n IH]; [apply Nat.le_refl|]. cbn [max_from].
  destruct (nth (S n) count 0 =? 0)%nat; lia.
Qed.

(** What the specification reads, when the bits begin with the code of
    [s], or would if there were more of them. *)
Lemma read_is lens b s :
  fits 15 lens -> In s (sorted lens) ->
  pad (lenof lens s) b = code_bits (lenof lens s) (code_value lens s) ->
  ((lenof lens s <= length b)%nat ->
     read_symbol (code_table lens) b = Ok (s, skipn (lenof lens s) b))
  /\ ((length b < lenof lens s)%nat ->
     read_symbol (code_table lens) b = Short).
Proof.
  intros Fits Is P.
  pose proof (code_of lens s Is) as C.
  set (l := lenof lens s) in *. set (c := code_bits l (code_value lens s)) in *.
  assert (Lc : length c = l) by apply code_bits_length.
  split.
  - intro Le.
    assert (Eb : b = c ++ skipn l b).
    { rewrite <- P. unfold pad. rewrite firstn_app.
      replace (l - length b)%nat with 0%nat by lia.
      cbn [firstn]. rewrite app_nil_r. symmetry. apply firstn_skipn. }
    pose proof (read_symbol_complete 15 lens s c (skipn l b) Fits C) as RS.
    rewrite <- Eb in RS. exact RS.
  - intro Gt.
    assert (Eb : c = b ++ repeat false (l - length b)).
    { rewrite <- P. unfold pad. rewrite firstn_app, firstn_all2 by lia.
      f_equal. apply firstn_zeros. lia. }
    assert (In_table : In (s, Some c) (code_table lens))
      by (now apply code_in_table).
    unfold read_symbol.
    destruct (find (code_starts b) (code_table lens)) as [[s0 [c0|]]|] eqn:Fd.
    + exfalso. apply find_some in Fd. destruct Fd as [I0 St].
      apply code_table_ok in I0. unfold code_starts in St. cbn [snd] in St.
      apply starts_with_ok in St.
      destruct (next_symbol_unique 15 lens s0 s c0 c
                  (skipn (length c0) b ++ repeat false (l - length b)) []
                  Fits (eq_sym I0) C) as [Es _].
      { rewrite app_assoc, <- St, app_nil_r. now symmetry. }
      subst s0. rewrite C in I0. injection I0 as ->.
      apply (f_equal (@length bool)) in St. rewrite length_app, Lc in St. lia.
    + exfalso. apply find_some in Fd. destruct Fd as [_ St].
      unfold code_starts in St. cbn [snd] in St. discriminate.
    + assert (Ex : existsb (begins_a_code b) (code_table lens) = true).
      { apply existsb_exists. exists (s, Some c). split; [exact In_table|].
        unfold begins_a_code. cbn [snd]. rewrite Eb.
        apply DeflateDecodeComplete.starts_with_app. }
      rewrite Ex. reflexivity.
Qed.

Section Within.
Variables (ty : codetype) (lens : list nat) (root : nat).
Hypothesis F : full 15 lens.

Local Abbreviation lo := (lenof lens) (only parsing).
Local Abbreviation rv := (Multi.rv lens) (only parsing).

(** **Exactly:** where the specification reads a symbol, the lookup
    finds the very entry that zlib makes for that symbol, with the bits
    it takes written in it: by one entry of the root table; or by a
    link in the root table, of 1 to 15 bits, to a place past the root
    table, and there the symbol's entry with the bits past the root. *)
Definition agrees_exactly (t : table) (b : list bool) : Prop :=
  match read_symbol (code_table lens) b with
  | Ok (s, rest) =>
      let n := (length b - length rest)%nat in
      look t root b = Found (entry_for ty s (Z.of_nat n)) n rest
      \/ (exists c off,
            (root < n)%nat /\ (1 <= c <= 15)%nat /\ 2 ^ Z.of_nat root <= off
            /\ nth (Z.to_nat (number_of root b)) t None
               = Some (Z.of_nat c, Z.of_nat root, off)
            /\ look t root b
               = Found (entry_for ty s (Z.of_nat (n - root))) n rest)
  | Short => look t root b = More
  | Bad => False
  end.

Theorem good_agrees_exactly (t : table) b :
  good ty lens root t -> agrees_exactly t b.
Proof.
  intros (nx & cu & lw & G).
  pose proof (full_fits _ _ F) as Fits.
  set (mx := max_from (counts lens) 15).
  destruct (every_string lens mx (pad mx b) F eq_refl (pad_length mx b))
    as (s & Is & C0).
  assert (Ls : (lo s <= mx)%nat).
  { apply lenof_le_max. apply in_sorted in Is. lia. }
  assert (N : number_of (lo s) b = rv s).
  { unfold Multi.rv, R. rewrite <- C0, number_of_firstn. unfold pad.
    rewrite (number_of_firstn_le _ _ _ Ls). symmetry. apply number_of_pad. }
  assert (P : pad (lo s) b = code_bits (lo s) (code_value lens s)).
  { apply (number_of_inj (lo s));
      [apply pad_length|apply code_bits_length|].
    rewrite number_of_pad_is. exact N. }
  destruct (read_is lens b s Fits Is P) as [ROk RShort].
  destruct (G s Is) as [E1 E2].
  pose proof (number_of_range root b) as NR.
  assert (P2 : 0 < 2 ^ Z.of_nat root) by (apply Z.pow_pos_nonneg; lia).
  unfold agrees_exactly.
  destruct (Nat.le_gt_cases (lo s) root) as [Lr|Lr].
  - (* one lookup *)
    assert (N1 : nth (Z.to_nat (number_of root b)) t None
                 = Some (entry_for ty s (Z.of_nat (lo s)))).
    { apply E1; [exact Lr| |].
      - apply Nat2Z.inj_lt. rewrite Z2Nat.id, nat_pow_Z by lia. lia.
      - rewrite Z2Nat.id by lia. rewrite number_of_mod by exact Lr. exact N. }
    destruct (entry_shape ty s (Z.of_nat (lo s))) as (op & val & Ee & Cond & Mn).
    destruct (Nat.le_gt_cases (lo s) (length b)) as [Le|Gt].
    + rewrite (ROk Le). cbv zeta. rewrite length_skipn.
      replace (length b - (length b - lo s))%nat with (lo s) by lia. left.
      unfold look. rewrite N1, Ee, Nat2Z.id.
      replace (length b <? lo s)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
      rewrite Cond. reflexivity.
    + rewrite (RShort Gt). unfold look. rewrite N1, Ee, Nat2Z.id.
      replace (length b <? lo s)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
      reflexivity.
  - (* a link, and a lookup in the sub-table *)
    destruct (E2 Lr) as (c & off & Lk & Dc & Off & Ents & _).
    assert (N1 : number_of root b = Order.lowof lens root s).
    { change (Order.lowof lens root s) with (rv s mod 2 ^ Z.of_nat root).
      rewrite <- N. symmetry. apply number_of_mod. lia. }
    set (d := (lo s - root)%nat) in *.
    set (j2 := number_of (root + c) b / 2 ^ Z.of_nat root).
    assert (J2 : 0 <= j2 < 2 ^ Z.of_nat c).
    { pose proof (number_of_range (root + c) b) as R2. unfold j2.
      split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
      rewrite <- Z.pow_add_r by lia. rewrite <- Nat2Z.inj_add. lia. }
    assert (M2 : j2 mod 2 ^ Z.of_nat d = rv s / 2 ^ Z.of_nat root).
    { pose proof (split_mod (number_of (root + c) b) root d) as S0.
      replace (root + d)%nat with (lo s) in S0 by lia.
      rewrite number_of_mod in S0 by lia. rewrite N in S0. fold j2 in S0.
      apply (Z.div_unique_pos _ _ _
               (number_of (root + c) b mod 2 ^ Z.of_nat root));
        [apply Z.mod_pos_bound; lia|lia]. }
    assert (N2 : nth (Z.to_nat (off + j2)) t None
                 = Some (entry_for ty s (Z.of_nat d))).
    { specialize (Ents (Z.to_nat j2)). rewrite Z2Nat.id in Ents by lia.
      apply Ents; [|exact M2].
      apply Nat2Z.inj_lt. rewrite Z2Nat.id, nat_pow_Z by lia. lia. }
    destruct (entry_shape ty s (Z.of_nat d)) as (op & val & Ee & Cond & Mn).
    assert (C1 : (1 <= c <= 15)%nat) by lia.
    assert (LK : look t root b
                 = if (length b <? root)%nat then More
                   else if (length b <? lo s)%nat then More
                   else Found (op, Z.of_nat d, val) (lo s) (skipn (lo s) b)).
    { unfold look. rewrite N1, Lk, Nat2Z.id.
      destruct (length b <? root)%nat; [reflexivity|].
      rewrite (small_is_link c C1). cbv zeta.
      rewrite <- Nat2Z.inj_add, Nat2Z.id, Z.shiftr_div_pow2 by lia.
      fold j2. rewrite N2, Ee.
      rewrite <- Nat2Z.inj_add, Nat2Z.id.
      replace (root + d)%nat with (lo s) by lia. reflexivity. }
    destruct (Nat.le_gt_cases (lo s) (length b)) as [Le|Gt].
    + rewrite (ROk Le). cbv zeta. rewrite length_skipn.
      replace (length b - (length b - lo s))%nat with (lo s) by lia. right.
      exists c, off. split; [exact Lr|]. split; [exact C1|]. split; [exact Off|].
      split; [rewrite N1; exact Lk|].
      fold d. rewrite Ee, LK.
      replace (length b <? root)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
      replace (length b <? lo s)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
      reflexivity.
    + rewrite (RShort Gt), LK. destruct (length b <? root)%nat; [reflexivity|].
      replace (length b <? lo s)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
      reflexivity.
Qed.

(** The exact statement gives the one about meanings. *)
Lemma exactly_agrees (t : table) b :
  agrees_exactly t b -> agrees ty (code_table lens) t root b.
Proof.
  unfold agrees_exactly, agrees.
  destruct (read_symbol (code_table lens) b) as [[s rest]| |]; [|easy|easy].
  cbv zeta. intros [E|(c & off & _ & _ & _ & _ & E)].
  - destruct (entry_shape ty s (Z.of_nat (length b - length rest)))
      as (op & val & Ee & _ & Mn).
    exists (op, Z.of_nat (length b - length rest), val).
    split; [now rewrite <- Ee|exact Mn].
  - destruct (entry_shape ty s (Z.of_nat (length b - length rest - root)))
      as (op & val & Ee & _ & Mn).
    exists (op, Z.of_nat (length b - length rest - root), val).
    split; [now rewrite <- Ee|exact Mn].
Qed.

Theorem good_agrees (t : table) b :
  good ty lens root t -> agrees ty (code_table lens) t root b.
Proof. intro G. now apply exactly_agrees, good_agrees_exactly. Qed.

End Within.

(** **The theorem.**  For a complete code, the model of inflate_table
    either says there is not enough room, or builds a table in which
    every lookup agrees with the specification's code. *)
Theorem inflate_table_decodes_exactly ty lens bits :
  full 15 lens ->
  match inflate_table ty lens bits with
  | Built t root => forall b, agrees_exactly ty lens root t b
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
  destruct K as [-> G]. intro b. now apply good_agrees_exactly.
Qed.

Theorem inflate_table_decodes ty lens bits :
  full 15 lens ->
  match inflate_table ty lens bits with
  | Built t root => forall b, agrees ty (code_table lens) t root b
  | Not_enough => True
  | _ => False
  end.
Proof.
  intro Fu. pose proof (inflate_table_decodes_exactly ty lens bits Fu) as K.
  destruct (inflate_table ty lens bits) as [t r| | |]; try exact K.
  intro b. apply exactly_agrees, K.
Qed.
