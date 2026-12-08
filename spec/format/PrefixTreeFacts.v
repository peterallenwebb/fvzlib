(** * The codes of the format are the codes of a tree (Layer 1)

    RFC 1951, section 3.2.1, defines a prefix code by a binary tree, and
    [PrefixTree.v] writes that definition down.  [Deflate.v] does not use
    it: it gives each symbol the code that the algorithm of section 3.2.2
    computes from the list of code lengths.

    This file ties the two.  The theorem is [full_code_is_a_tree]: if a
    list of code lengths is [full], there is a tree, with one leaf for
    each symbol that has a code, in which the code of each symbol is the
    code that [Deflate.code] gives it.

    The condition is [full], and not [fits] as for [prefix_free].  In a
    tree of the RFC every node that is not a leaf has two edges below it,
    so no code is left unused.  Lengths that leave a code unused have no
    such tree: [PrefixTreeTests.v] has the smallest case.

    The proof makes the tree.  A node is a number of bits [d] and a value
    [u] below [2 ^ d], which stand for the bits [code_bits d u] that lead
    to it.  If a symbol has exactly that code the node is a leaf.  If not
    it has two nodes below it, for [2 * u] and [2 * u + 1] in [d + 1]
    bits.  At [max] bits a node has to be a leaf, and that is where [full]
    is needed: the codes take up the whole space, so every value of [max]
    bits begins with the code of some symbol.  That is [covered].

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateCodeFacts PrefixTree.
Import ListNotations.

(** ** Every value begins with the code of some symbol *)

(** With no length above [max], the codes shorter than [max + 1] are all
    the codes. *)
Lemma below_all (max : nat) (lens : list nat) :
  Forall (fun l => l <= max) lens ->
  below max lens (S max) = space_used max lens.
Proof.
  intro H. rewrite space_used_weight. unfold below.
  induction H as [|l lens Hl _ IH]; [reflexivity|].
  cbn [map]. rewrite !list_sum_cons, IH.
  assert (E : (l <? S max) = true) by (apply Nat.ltb_lt; lia).
  now rewrite E.
Qed.

(** A value below the space of the codes shorter than [M] lies in the
    space of the codes of one length [L]. *)
Lemma length_of_value (max : nat) (lens : list nat) (v : nat) :
  forall M, v < below max lens M ->
  exists L, L < M /\ below max lens L <= v /\ v < below max lens (S L).
Proof.
  induction M as [|M IH]; intro H.
  - rewrite below_0 in H. lia.
  - destruct (Nat.lt_ge_cases v (below max lens M)) as [Hlt|Hge].
    + destruct (IH Hlt) as [L [HL HR]]. exists L. split; [lia | exact HR].
    + exists M. split; [lia|]. split; assumption.
Qed.

(** Among the symbols of length [L], there is one with [k] others before
    it, for every [k] below their number. *)
Lemma symbol_by_count (lens : list nat) (L : nat) :
  forall k, k < count_occ Nat.eq_dec lens L ->
  exists n, n < length lens /\ nth n lens 0 = L /\
            count_occ Nat.eq_dec (firstn n lens) L = k.
Proof.
  induction lens as [|l lens IH]; intros k Hk; [cbn in Hk; lia|].
  cbn [count_occ] in Hk. destruct (Nat.eq_dec l L) as [E|N].
  - destruct k as [|k].
    + exists 0. cbn [length nth firstn count_occ].
      repeat split; [lia | exact E].
    + destruct (IH k ltac:(lia)) as [n [Hn [Hnth Hc]]].
      exists (S n). cbn [length nth firstn count_occ].
      destruct (Nat.eq_dec l L); [|contradiction].
      repeat split; [lia | exact Hnth | lia].
  - destruct (IH k Hk) as [n [Hn [Hnth Hc]]].
    exists (S n). cbn [length nth firstn count_occ].
    destruct (Nat.eq_dec l L); [contradiction|].
    repeat split; [lia | exact Hnth | exact Hc].
Qed.

(** If the lengths are full, every value of [max] bits lies in the range
    of some symbol's code. *)
Lemma covered (max : nat) (lens : list nat) (v : nat) :
  full max lens -> v < 2 ^ max ->
  exists n, nth n lens 0 <> 0 /\
    code_value lens n * 2 ^ (max - nth n lens 0) <= v /\
    v < (code_value lens n + 1) * 2 ^ (max - nth n lens 0).
Proof.
  intros [Hall Hspace] Hv.
  rewrite <- Hspace, <- (below_all max lens Hall) in Hv.
  destruct (length_of_value max lens v (S max) Hv) as [L [HL [Hlo Hhi]]].
  rewrite below_S in Hhi.
  assert (HL0 : L <> 0).
  { intro E. subst L. cbn [bl_count] in Hhi. lia. }
  rewrite bl_count_positive in Hhi by exact HL0.
  set (P := 2 ^ (max - L)) in *.
  assert (HP : P <> 0) by (apply Nat.pow_nonzero; discriminate).
  set (k := (v - below max lens L) / P).
  assert (Hk : k < count_occ Nat.eq_dec lens L).
  { apply Nat.Div0.div_lt_upper_bound. lia. }
  destruct (symbol_by_count lens L k Hk) as [n [Hn [Hnth Hc]]].
  exists n. rewrite Hnth. fold P. split; [exact HL0|].
  pose proof (range_start max lens n) as Hs. rewrite Hnth, Hc in Hs.
  specialize (Hs ltac:(lia)). fold P in Hs.
  rewrite Nat.mul_add_distr_r, Hs. fold P.
  pose proof (Nat.div_mod_eq (v - below max lens L) P) as Hdm. fold k in Hdm.
  pose proof (Nat.mod_upper_bound (v - below max lens L) P HP) as Hm.
  lia.
Qed.

(** ** Codes as bits, once more *)

(** The code of one more bit: the bits of [u] and then the new bit. *)
Lemma code_bits_snoc (d u : nat) (b : bool) :
  code_bits (S d) (2 * u + Nat.b2n b) = code_bits d u ++ [b].
Proof.
  unfold code_bits, number_bits.
  rewrite <- cons_seq, <- seq_shift, map_cons, map_map. cbn [rev].
  rewrite Nat.testbit_0_r. f_equal. f_equal.
  apply map_ext. intro i. apply Nat.testbit_succ_r.
Qed.

(** Two codes with the same bits have the same length and value. *)
Lemma code_bits_same (la va lb vb : nat) :
  va < 2 ^ la -> vb < 2 ^ lb ->
  code_bits lb vb = code_bits la va -> lb = la /\ vb = va.
Proof.
  intros Ha Hb H. rewrite <- (app_nil_r (code_bits la va)) in H.
  apply code_bits_begin in H; [|exact Ha | exact Hb].
  cbn in H. lia.
Qed.

Lemma code_of_symbol (lens : list nat) (n d : nat) :
  nth n lens 0 = d -> d <> 0 ->
  code lens n = Some (code_bits d (code_value lens n)).
Proof.
  intros H Hd. unfold code. rewrite H.
  destruct d; [contradiction | reflexivity].
Qed.

Lemma has_a_code (lens : list nat) (n : nat) :
  nth n lens 0 <> 0 <-> exists c, code lens n = Some c.
Proof.
  split.
  - intro H. eexists. now apply (code_of_symbol lens n (nth n lens 0)).
  - intros [c H]. now apply code_some in H.
Qed.

(** ** The tree *)

(** Does symbol [n] have the code of [d] bits and value [u]? *)
Definition has_code (lens : list nat) (d u n : nat) : bool :=
  negb (d =? 0) && (nth n lens 0 =? d) && (code_value lens n =? u).

(** The first symbol with that code, if there is one. *)
Definition symbol_with (lens : list nat) (d u : nat) : option nat :=
  find (has_code lens d u) (seq 0 (length lens)).

Lemma symbol_with_some (lens : list nat) (d u n : nat) :
  symbol_with lens d u = Some n ->
  nth n lens 0 = d /\ d <> 0 /\ code_value lens n = u.
Proof.
  intro H. apply find_some in H. destruct H as [_ H]. unfold has_code in H.
  apply andb_true_iff in H. destruct H as [H Hu].
  apply andb_true_iff in H. destruct H as [Hd Hn].
  apply Nat.eqb_eq in Hu, Hn. apply negb_true_iff, Nat.eqb_neq in Hd.
  repeat split; assumption.
Qed.

Lemma symbol_with_none (lens : list nat) (d u n : nat) :
  symbol_with lens d u = None ->
  nth n lens 0 = d -> d <> 0 -> code_value lens n <> u.
Proof.
  intros H Hn Hd Hu.
  assert (Hin : In n (seq 0 (length lens))).
  { apply in_seq. split; [lia|]. cbn. apply symbol_in_list. congruence. }
  apply (find_none _ _ H) in Hin. unfold has_code in Hin.
  apply Nat.eqb_neq in Hd. apply Nat.eqb_eq in Hn, Hu.
  rewrite Hd, Hn, Hu in Hin. discriminate.
Qed.

(** The value of a node below the node of value [u]. *)
Definition child (u : nat) (b : bool) : nat := 2 * u + Nat.b2n b.

Lemma child_bound (d u : nat) (b : bool) :
  u < 2 ^ d -> child u b < 2 ^ S d.
Proof.
  intro H. unfold child. rewrite Nat.pow_succ_r'.
  destruct b; cbn [Nat.b2n]; lia.
Qed.

Lemma child_half (u : nat) (b : bool) : child u b / 2 = u.
Proof.
  symmetry. apply (Nat.div_unique _ _ _ (Nat.b2n b)); [|reflexivity].
  destruct b; cbn [Nat.b2n]; lia.
Qed.

(** The tree below the node of [d] bits and value [u].  [fuel] is how
    many more bits a code may have.  The leaf for symbol 0 when the fuel
    has run out is never made if the lengths are full. *)
Fixpoint tree_from (lens : list nat) (fuel d u : nat) : tree :=
  match symbol_with lens d u with
  | Some n => Leaf n
  | None =>
      match fuel with
      | 0 => Leaf 0
      | S fuel =>
          Node (tree_from lens fuel (S d) (child u false))
               (tree_from lens fuel (S d) (child u true))
      end
  end.

(** No symbol's code is a proper beginning of the bits that lead to the
    node. *)
Definition not_begun (lens : list nat) (d u : nat) : Prop :=
  forall n, nth n lens 0 <> 0 -> nth n lens 0 < d ->
            u / 2 ^ (d - nth n lens 0) <> code_value lens n.

Lemma not_begun_child (lens : list nat) (d u : nat) (b : bool) :
  not_begun lens d u -> symbol_with lens d u = None ->
  not_begun lens (S d) (child u b).
Proof.
  intros HI Hnone n Hn Hlt.
  destruct (Nat.eq_dec (nth n lens 0) d) as [E|N].
  - rewrite E. replace (S d - d) with 1 by lia.
    rewrite Nat.pow_1_r, child_half. intro Hu. symmetry in Hu. revert Hu.
    apply (symbol_with_none lens d u n Hnone E). congruence.
  - replace (S d - nth n lens 0) with (S (d - nth n lens 0)) by lia.
    rewrite Nat.pow_succ_r', <- Nat.Div0.div_div, child_half.
    apply HI; [exact Hn | lia].
Qed.

(** A leaf, where a symbol has the code of the node. *)
Lemma leaf_codes (max : nat) (lens : list nat) (d u m : nat) :
  fits max lens -> symbol_with lens d u = Some m ->
  forall n c,
    tree_code (Leaf m) n c <-> code lens n = Some (code_bits d u ++ c).
Proof.
  intros Hfits Hm n c. apply symbol_with_some in Hm.
  destruct Hm as [Hlen [Hd Hval]].
  pose proof (code_of_symbol lens m d Hlen Hd) as Hcm. rewrite Hval in Hcm.
  split.
  - intro H. inversion H; subst. rewrite app_nil_r. exact Hcm.
  - intro H.
    assert (E : m = n)
      by (apply (prefix_free max lens m n (code_bits d u)
                   (code_bits d u ++ c) c); auto).
    subst n. rewrite Hcm in H. injection H as H.
    rewrite <- (app_nil_r (code_bits d u)) in H at 1.
    apply app_inv_head in H. subst c. constructor.
Qed.

(** The codes of the tree below a node are the codes of the symbols whose
    code begins with the bits that lead to the node, without those bits. *)
Lemma tree_from_codes (max : nat) (lens : list nat) :
  full max lens ->
  forall fuel d u,
    d + fuel = max -> u < 2 ^ d -> not_begun lens d u ->
    forall n c,
      tree_code (tree_from lens fuel d u) n c
      <-> code lens n = Some (code_bits d u ++ c).
Proof.
  intro Hfull. pose proof (full_fits max lens Hfull) as Hfits.
  induction fuel as [|fuel IH]; intros d u Hd Hu HI n c; cbn [tree_from];
    destruct (symbol_with lens d u) as [m|] eqn:Hm;
    try (apply (leaf_codes max lens d u m Hfits Hm)).
  - (* no symbol has this code of [max] bits *)
    assert (d = max) by lia. subst d. split; intro H; exfalso.
    + destruct (covered max lens u Hfull Hu) as [n' [Hn' [Hlo Hhi]]].
      pose proof (length_at_most max lens n' (proj1 Hfits)) as Hle.
      set (P := 2 ^ (max - nth n' lens 0)) in *.
      assert (Hq : u / P = code_value lens n').
      { symmetry.
        apply (Nat.div_unique _ _ _ (u - code_value lens n' * P)); lia. }
      destruct (Nat.eq_dec (nth n' lens 0) max) as [E|N].
      * unfold P in Hq. rewrite E, Nat.sub_diag, Nat.pow_0_r, Nat.div_1_r in Hq.
        symmetry in Hq. revert Hq.
        apply (symbol_with_none lens max u n' Hm E). congruence.
      * apply (HI n' Hn'); [lia | exact Hq].
    + apply code_some in H. destruct H as [Hn H].
      pose proof (length_at_most max lens n (proj1 Hfits)) as Hle.
      pose proof (f_equal (@length bool) H) as Hlen.
      rewrite length_app, !code_bits_length in Hlen.
      destruct c as [|b c]; [|cbn [length] in Hlen; lia].
      rewrite app_nil_r in H. symmetry in H.
      apply code_bits_same in H;
        [|exact Hu | now apply (code_value_bound max)].
      destruct H as [Hl Hv]. revert Hv.
      apply (symbol_with_none lens max u n Hm Hl). congruence.
  - (* no symbol has this code, and there are bits to go *)
    assert (Hchild : forall b c',
      tree_code (tree_from lens fuel (S d) (child u b)) n c'
      <-> code lens n = Some (code_bits (S d) (child u b) ++ c')).
    { intros b c'. apply IH; [lia | now apply child_bound |
                              now apply not_begun_child]. }
    split; intro H.
    + inversion H as [|zero one s bits Hsub|zero one s bits Hsub]; subst.
      * apply (Hchild false) in Hsub. rewrite Hsub.
        unfold child. rewrite code_bits_snoc, <- app_assoc. reflexivity.
      * apply (Hchild true) in Hsub. rewrite Hsub.
        unfold child. rewrite code_bits_snoc, <- app_assoc. reflexivity.
    + destruct c as [|b c].
      * exfalso. rewrite app_nil_r in H. apply code_some in H.
        destruct H as [Hn H]. symmetry in H.
        apply code_bits_same in H;
          [|exact Hu | now apply (code_value_bound max)].
        destruct H as [Hl Hv]. revert Hv.
        apply (symbol_with_none lens d u n Hm Hl). congruence.
      * assert (H' : code lens n
                     = Some (code_bits (S d) (child u b) ++ c)).
        { unfold child. rewrite code_bits_snoc, <- app_assoc. exact H. }
        apply (Hchild b) in H'.
        destruct b; [apply code_one | apply code_zero]; exact H'.
Qed.

(** ** Leaves and their labels *)

Lemma label_has_code (t : tree) (s : nat) :
  In s (labels t) <-> exists c, tree_code t s c.
Proof.
  induction t as [m|zero IH0 one IH1]; cbn [labels].
  - split.
    + intros [E|[]]. subst m. exists []. constructor.
    + intros [c H]. inversion H. now left.
  - rewrite in_app_iff, IH0, IH1. split.
    + intros [[c H]|[c H]]; eexists; [apply code_zero | apply code_one];
        exact H.
    + intros [c H]. inversion H; subst; [left | right]; eexists; eassumption.
Qed.

(** If no symbol has two codes in a tree, no two leaves have the same
    label. *)
Lemma one_leaf_each (t : tree) :
  (forall s c c', tree_code t s c -> tree_code t s c' -> c = c') ->
  NoDup (labels t).
Proof.
  induction t as [m|zero IH0 one IH1]; intro H; cbn [labels].
  - repeat constructor. intros [].
  - apply NoDup_app.
    + apply IH0. intros s c c' Hc Hc'.
      pose proof (H s _ _ (code_zero zero one s c Hc)
                    (code_zero zero one s c' Hc')) as E.
      now injection E.
    + apply IH1. intros s c c' Hc Hc'.
      pose proof (H s _ _ (code_one zero one s c Hc)
                    (code_one zero one s c' Hc')) as E.
      now injection E.
    + intros s H0 H1.
      apply label_has_code in H0, H1. destruct H0 as [c Hc], H1 as [c' Hc'].
      pose proof (H s _ _ (code_zero zero one s c Hc)
                    (code_one zero one s c' Hc')) as E.
      discriminate.
Qed.

(** ** The theorem *)

(** If a list of code lengths is full, there is a tree as the RFC
    describes, with one leaf for each symbol that has a code, and in it
    the code of every symbol is the code that the algorithm of section
    3.2.2 gives the symbol. *)
Theorem full_code_is_a_tree (max : nat) (lens : list nat) :
  full max lens ->
  exists t,
    tree_for (fun n => nth n lens 0 <> 0) t /\
    forall n c, tree_code t n c <-> code lens n = Some c.
Proof.
  intro Hfull. exists (tree_from lens max 0 0).
  assert (Hcodes : forall n c,
    tree_code (tree_from lens max 0 0) n c <-> code lens n = Some c).
  { intros n c.
    apply (tree_from_codes max lens Hfull max 0 0); [lia | cbn; lia |].
    intros m _ Hlt. lia. }
  split; [split|exact Hcodes].
  - apply one_leaf_each. intros s c c' Hc Hc'.
    apply Hcodes in Hc, Hc'. congruence.
  - intro s. rewrite label_has_code, has_a_code.
    split; intros [c H]; exists c; now apply Hcodes.
Qed.

(** ** The codes of a tree, computed *)

(** Every leaf's label with the bits that lead to it. *)
Fixpoint tree_codes (t : tree) : list (nat * list bool) :=
  match t with
  | Leaf s => [(s, [])]
  | Node zero one =>
      map (fun p => (fst p, false :: snd p)) (tree_codes zero)
      ++ map (fun p => (fst p, true :: snd p)) (tree_codes one)
  end.

Lemma tree_codes_ok (t : tree) :
  forall s c, In (s, c) (tree_codes t) <-> tree_code t s c.
Proof.
  induction t as [m|zero IH0 one IH1]; intros s c; cbn [tree_codes].
  - split.
    + intros [E|[]]. injection E as -> <-. constructor.
    + intro H. inversion H. now left.
  - rewrite in_app_iff, !in_map_iff. split.
    + intros [[[s' c'] [E H]]|[[s' c'] [E H]]]; cbn [fst snd] in E;
        injection E as -> <-; [apply code_zero, IH0 | apply code_one, IH1];
        exact H.
    + intro H. inversion H; subst; [left | right];
        exists (s, bits); (split; [reflexivity|]);
        [apply IH0 | apply IH1]; assumption.
Qed.
