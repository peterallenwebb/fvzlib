(** The table that the model of inflate_table builds for a complete
    code with no code longer than the root decodes the specification's
    code. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees.
Import ListNotations.
Open Scope Z_scope.

(** ** The table *)

Definition walked (ty : codetype) (lens : list nat) (max : nat) : table :=
  fold_left (write ty lens max)
    (map (fun s => (s, R (lenof lens s) (code_value lens s))) (sorted lens))
    (repeat None (2 ^ max)).

Theorem table_of_full ty lens bits max :
  full 15 lens -> max = max_from (counts lens) 15 ->
  (max <= bits)%nat -> (max <= 9)%nat ->
  inflate_table ty lens bits = Built (walked ty lens max) max.
Proof.
  intros Fu E Hb H9. rewrite (table_is_walk ty lens bits max Fu E Hb H9).
  rewrite single_trace. destruct (sorted_trace lens) as [T _].
  rewrite T, (full_ends_at_nought lens Fu). reflexivity.
Qed.

(** ** An entry *)

Lemma extra_ok ty k :
  negb (nth k (extra_of ty) 0 =? 0)
  && (Z.land (nth k (extra_of ty) 0) 240 =? 0) = false.
Proof.
  destruct (Nat.lt_ge_cases k (length (extra_of ty))) as [L|G].
  - assert (F : Forall (fun op => negb (op =? 0) && (Z.land op 240 =? 0) = false)
                  (extra_of ty))
      by (destruct ty; vm_compute; repeat constructor).
    rewrite Forall_forall in F. apply F. now apply nth_In.
  - rewrite nth_overflow by exact G. reflexivity.
Qed.

(** The entry made for a symbol: it has the bits it was given, it is no
    pointer to a sub-table, and what it means does not depend on the
    bits. *)
Lemma entry_shape ty w bts :
  exists op val, entry_for ty w bts = (op, bts, val)
    /\ negb (op =? 0) && (Z.land op 240 =? 0) = false
    /\ means (op, bts, val) = means (entry_for ty w 0).
Proof.
  unfold entry_for. destruct (w + 1 <? match_of ty)%nat.
  - exists 0, (Z.of_nat w). repeat split.
  - destruct (match_of ty <=? w)%nat.
    + exists (nth (w - match_of ty) (extra_of ty) 0),
             (nth (w - match_of ty) (base_of ty) 0).
      split; [reflexivity|]. split; [apply extra_ok|reflexivity].
    + exists 96, 0. repeat split.
Qed.

(** ** What is found at a place *)

Lemma nth_none n j : nth j (repeat (@None entry) n) None = None.
Proof.
  revert j. induction n as [|n IH]; intros [|j]; cbn; auto.
Qed.

Lemma number_of_firstn_le l : forall n y,
  (l <= n)%nat -> number_of l (firstn n y) = number_of l y.
Proof.
  induction l as [|l IH]; intros n y H; [reflexivity|].
  destruct n as [|n]; [lia|]. destruct y as [|b y]; [reflexivity|].
  cbn [firstn number_of]. rewrite IH by lia. reflexivity.
Qed.

Lemma firstn_zeros k : forall n,
  (k <= n)%nat -> firstn k (repeat false n) = repeat false k.
Proof.
  induction k as [|k IH]; intros n H; [reflexivity|].
  destruct n as [|n]; [lia|]. cbn [repeat firstn]. rewrite IH by lia. reflexivity.
Qed.

Lemma code_of lens s :
  In s (sorted lens) ->
  code lens s = Some (code_bits (lenof lens s) (code_value lens s)).
Proof.
  intro H. apply in_sorted in H. destruct H as [_ H].
  unfold code, lenof in *. destruct (nth s lens 0%nat); [lia|reflexivity].
Qed.

(** **At the place that the bits name there is the entry of a symbol
    whose code the bits begin with,** the bits filled out with noughts
    where they are too few. *)
Lemma place_written ty lens max b :
  full 15 lens -> max = max_from (counts lens) 15 ->
  exists s, In s (sorted lens)
    /\ nth (Z.to_nat (number_of max b)) (walked ty lens max) None
       = Some (entry_for ty s (Z.of_nat (lenof lens s)))
    /\ pad (lenof lens s) b = code_bits (lenof lens s) (code_value lens s).
Proof.
  intros Fu E.
  set (ws := map (fun s => (s, R (lenof lens s) (code_value lens s)))
               (sorted lens)).
  assert (WB : forall p, In p ws ->
             0 <= snd p < 2 ^ Z.of_nat (lenof lens (fst p))).
  { intros p Hp. apply in_map_iff in Hp. destruct Hp as (s & <- & _).
    cbn [fst snd]. apply R_bound. }
  pose proof (number_of_range max b) as NR.
  set (j := Z.to_nat (number_of max b)).
  assert (Ej : Z.of_nat j = number_of max b) by (unfold j; apply Z2Nat.id; lia).
  assert (Jb : (j < 2 ^ max)%nat).
  { apply Nat2Z.inj_lt. rewrite Ej, pow2_nat_Z. lia. }
  assert (Low : forall l, (l <= max)%nat ->
            Z.of_nat j mod 2 ^ Z.of_nat l = number_of l b).
  { intros l Hl. rewrite Ej. now apply number_of_mod. }
  (* some symbol's code begins the bits *)
  destruct (every_string lens max (pad max b) Fu E (pad_length max b))
    as (s0 & I0 & C0).
  assert (L0 : (lenof lens s0 <= max)%nat).
  { rewrite E. apply lenof_le_max. apply in_sorted in I0. lia. }
  assert (H0 : Z.of_nat j mod 2 ^ Z.of_nat (lenof lens s0)
               = R (lenof lens s0) (code_value lens s0)).
  { rewrite (Low _ L0). unfold R. rewrite <- C0.
    rewrite number_of_firstn. unfold pad.
    rewrite (number_of_firstn_le _ _ _ L0). now rewrite number_of_pad. }
  assert (Hit : nth j (walked ty lens max) None <> None).
  { apply (writes_hit ty lens max ws _ j
             (s0, R (lenof lens s0) (code_value lens s0))).
    - apply in_map_iff. exists s0. split; [reflexivity|exact I0].
    - cbn [fst snd]. apply R_bound.
    - exact L0.
    - exact Jb.
    - apply repeat_length.
    - exact H0. }
  destruct (nth j (walked ty lens max) None) as [e|] eqn:N; [|contradiction].
  apply (writes_sound ty lens max ws _ j e WB) in N.
  destruct N as [N|(p & Hp & Ee & M)].
  { rewrite nth_none in N. discriminate. }
  apply in_map_iff in Hp. destruct Hp as (s & <- & Is).
  cbn [fst snd] in Ee, M.
  assert (Ls : (lenof lens s <= max)%nat).
  { rewrite E. apply lenof_le_max. apply in_sorted in Is. lia. }
  exists s. split; [exact Is|]. split; [now rewrite Ee|].
  rewrite (Low _ Ls) in M.
  apply (number_of_inj (lenof lens s)).
  - apply pad_length.
  - apply code_bits_length.
  - rewrite number_of_pad_is. exact M.
Qed.

(** ** The lookup *)

(** **The lookup in the table gives what the specification reads.** *)
Theorem walked_decodes ty lens max b :
  full 15 lens -> max = max_from (counts lens) 15 ->
  agrees ty (code_table lens) (walked ty lens max) max b.
Proof.
  intros Fu E.
  assert (Fits : fits 15 lens).
  { destruct Fu as [F S]. split; [exact F|]. rewrite S. apply Nat.le_refl. }
  destruct (place_written ty lens max b Fu E) as (s & Is & N & P).
  pose proof (code_of lens s Is) as C.
  set (l := lenof lens s) in *. set (c := code_bits l (code_value lens s)) in *.
  assert (Lc : length c = l) by apply code_bits_length.
  destruct (entry_shape ty s (Z.of_nat l)) as (op & val & Ee & Cond & Mn).
  unfold agrees.
  destruct (Nat.le_gt_cases l (length b)) as [Le|Gt].
  - (* the bits hold the code *)
    assert (Eb : b = c ++ skipn l b).
    { rewrite <- P. unfold pad. rewrite firstn_app.
      replace (l - length b)%nat with 0%nat by lia.
      cbn [firstn]. rewrite app_nil_r. symmetry. apply firstn_skipn. }
    pose proof (read_symbol_complete 15 lens s c (skipn l b) Fits C) as RS.
    rewrite <- Eb in RS. rewrite RS.
    exists (op, Z.of_nat l, val). split; [|exact Mn].
    unfold look. rewrite N, Ee, Nat2Z.id.
    replace (length b <? l)%nat with false by (symmetry; apply Nat.ltb_ge; lia).
    rewrite Cond, length_skipn.
    replace (length b - (length b - l))%nat with l by lia. reflexivity.
  - (* the bits run out before the code does *)
    assert (Eb : c = b ++ repeat false (l - length b)).
    { rewrite <- P. unfold pad. rewrite firstn_app, firstn_all2 by lia.
      f_equal. apply firstn_zeros. lia. }
    assert (In_table : In (s, Some c) (code_table lens))
      by (now apply code_in_table).
    unfold read_symbol.
    destruct (find (code_starts b) (code_table lens)) as [[s0 [c0|]]|] eqn:F.
    + exfalso. apply find_some in F. destruct F as [I0 St].
      apply code_table_ok in I0. unfold code_starts in St. cbn [snd] in St.
      apply starts_with_ok in St.
      destruct (next_symbol_unique 15 lens s0 s c0 c
                  (skipn (length c0) b ++ repeat false (l - length b)) []
                  Fits (eq_sym I0) C) as [Es _].
      { rewrite app_assoc, <- St, app_nil_r. now symmetry. }
      subst s0. rewrite C in I0. injection I0 as ->.
      apply (f_equal (@length bool)) in St. rewrite length_app, Lc in St. lia.
    + exfalso. apply find_some in F. destruct F as [_ St].
      unfold code_starts in St. cbn [snd] in St. discriminate.
    + assert (Ex : existsb (begins_a_code b) (code_table lens) = true).
      { apply existsb_exists. exists (s, Some c). split; [exact In_table|].
        unfold begins_a_code. cbn [snd]. rewrite Eb.
        apply DeflateDecodeComplete.starts_with_app. }
      rewrite Ex. unfold look. rewrite N, Ee, Nat2Z.id.
      replace (length b <? l)%nat with true by (symmetry; apply Nat.ltb_lt; lia).
      reflexivity.
Qed.

(** ** The theorems *)

(** **A complete code with no code longer than the root bits asked for,
    and none longer than nine bits:** the model of [inflate_table]
    builds a table, with as many root bits as the longest code, and a
    lookup in it gives what the specification reads, for every string
    of bits. *)
Theorem single_level_decodes ty lens bits max :
  full 15 lens -> max = max_from (counts lens) 15 ->
  (max <= bits)%nat -> (max <= 9)%nat ->
  exists t, inflate_table ty lens bits = Built t max
    /\ forall b, agrees ty (code_table lens) t max b.
Proof.
  intros Fu E Hb H9. exists (walked ty lens max). split.
  - now apply table_of_full.
  - intro b. now apply walked_decodes.
Qed.

(** **The code of the code lengths.**  Its lengths are three bits each,
    so none is over seven, and zlib asks for seven root bits.  For
    every complete such code the model's table decodes the
    specification's code. *)
Theorem code_lengths_decode lens :
  Forall (fun l => (l <= 7)%nat) lens -> full 15 lens ->
  exists t root, inflate_table CODES lens 7 = Built t root
    /\ forall b, agrees CODES (code_table lens) t root b.
Proof.
  intros F7 Fu. set (max := max_from (counts lens) 15).
  assert (M7 : (max <= 7)%nat).
  { destruct (Nat.eq_dec max 0) as [Z0|NZ]; [lia|].
    destruct (max_from_has (counts lens) 15 NZ) as [Cm Lm]. fold max in Cm, Lm.
    rewrite counts_nth in Cm by exact Lm. apply count_occ_some in Cm.
    rewrite Forall_forall in F7. exact (F7 _ Cm). }
  destruct (single_level_decodes CODES lens 7 max Fu eq_refl M7 ltac:(lia))
    as (t & B & D).
  exists t, max. split; assumption.
Qed.

(** ** Two codes the theorem covers: the format's fixed codes *)

Example fixed_dist_by_theorem :
  exists t, inflate_table DISTS fixed_dist 5 = Built t 5
    /\ forall b, agrees DISTS (code_table fixed_dist) t 5 b.
Proof.
  apply (single_level_decodes DISTS fixed_dist 5 5);
    [apply fullb_ok; vm_compute; reflexivity|vm_compute; reflexivity|lia|lia].
Qed.

Example fixed_litlen_by_theorem :
  exists t, inflate_table LENS fixed_litlen 9 = Built t 9
    /\ forall b, agrees LENS (code_table fixed_litlen) t 9 b.
Proof.
  apply (single_level_decodes LENS fixed_litlen 9 9);
    [apply fullb_ok; vm_compute; reflexivity|vm_compute; reflexivity|lia|lia].
Qed.
