(** * Deflate: the codes are prefix codes (Layer 1)

    RFC 1951, section 3.2.1, says of the codes of the format that they are
    prefix codes: "the bit sequences ... are such that different symbols
    may be represented by bit sequences of different lengths, but a parser
    can always parse an encoded string unambiguously symbol-by-symbol".

    [Deflate.v] does not say this.  It gives each symbol the code that the
    algorithm of section 3.2.2 computes from the list of code lengths, and
    nothing in a definition says that those codes can be told apart.  This
    file proves that they can.  The theorem is [prefix_free]: if the
    lengths ask for no more codes than there are, then no symbol's code is
    the beginning of another symbol's code.

    The condition is [fits].  A [full] list of lengths meets it, and so
    does each of the other kinds of code that the two readings allow.

    The proof follows the usual one.  Take [max] to be the longest length
    allowed.  A code of length [L] and value [v] stands for the [max]-bit
    codes from [v * 2 ^ (max - L)] up to, and not with,
    [(v + 1) * 2 ^ (max - L)]: those that begin with it.  The algorithm of
    the RFC hands out these ranges one after another, shortest codes
    first, so no two overlap.  And if one code began another, the range of
    the second would lie inside the range of the first.

    This is the first part of the proof that the decoder of
    [DeflateDecode.v] decodes every stream.  Nothing here is about the
    decoder yet.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib.
Import ListNotations.

(** ** Lengths that ask for no more codes than there are *)

(** [fits max lens]: no length exceeds [max], and the lengths take up no
    more than the whole space of codes.  [full] is the case in which they
    take up exactly all of it. *)
Definition fits (max : nat) (lens : list nat) : Prop :=
  Forall (fun l => l <= max) lens /\ space_used max lens <= 2 ^ max.

(** ** The space taken by the shorter codes *)

(** The space a code of length [l] takes, in units of one code of [max]
    bits.  This is the summand of [space_used]. *)
Definition weight (max l : nat) : nat :=
  match l with
  | 0 => 0
  | _ => 2 ^ (max - l)
  end.

Lemma list_sum_cons (x : nat) (l : list nat) :
  list_sum (x :: l) = x + list_sum l.
Proof. reflexivity. Qed.

Lemma space_used_weight (max : nat) (lens : list nat) :
  space_used max lens = list_sum (map (weight max) lens).
Proof. reflexivity. Qed.

(** The space taken by the codes shorter than [L]. *)
Definition below (max : nat) (lens : list nat) (L : nat) : nat :=
  list_sum (map (fun l => if l <? L then weight max l else 0) lens).

Lemma below_0 (max : nat) (lens : list nat) : below max lens 0 = 0.
Proof.
  unfold below. induction lens as [|l lens IH]; [reflexivity|].
  cbn [map]. rewrite !list_sum_cons. rewrite IH. reflexivity.
Qed.

Lemma weight_positive (max l : nat) : l <> 0 -> weight max l = 2 ^ (max - l).
Proof. destruct l; [contradiction | reflexivity]. Qed.

Lemma bl_count_cons (l : nat) (lens : list nat) (L : nat) :
  bl_count (l :: lens) L
  = (if (l =? L) && negb (L =? 0) then 1 else 0) + bl_count lens L.
Proof.
  destruct L as [|L]; cbn [bl_count].
  - rewrite andb_false_r. reflexivity.
  - cbn [count_occ]. destruct (Nat.eq_dec l (S L)) as [->|N].
    + rewrite Nat.eqb_refl. reflexivity.
    + apply Nat.eqb_neq in N. rewrite N. reflexivity.
Qed.

(** The codes shorter than [S L] are those shorter than [L] and those of
    length [L]. *)
Lemma below_S (max : nat) (lens : list nat) (L : nat) :
  below max lens (S L)
  = below max lens L + bl_count lens L * 2 ^ (max - L).
Proof.
  unfold below. induction lens as [|l lens IH].
  - destruct L; reflexivity.
  - cbn [map]. rewrite !list_sum_cons. rewrite IH, bl_count_cons.
    destruct (Nat.ltb_spec l (S L)) as [H1|H1];
      destruct (Nat.ltb_spec l L) as [H2|H2]; try lia.
    + (* shorter than [L] *)
      assert (E : (l =? L) = false) by (apply Nat.eqb_neq; lia).
      rewrite E. cbn [andb]. lia.
    + (* of length [L] *)
      assert (l = L) by lia. subst l. rewrite Nat.eqb_refl. cbn [andb].
      destruct L as [|L]; [cbn; lia|].
      rewrite weight_positive by discriminate. cbn [Nat.eqb negb]. lia.
    + (* longer *)
      assert (E : (l =? L) = false) by (apply Nat.eqb_neq; lia).
      rewrite E. cbn [andb]. lia.
Qed.

Lemma below_le_space (max : nat) (lens : list nat) (L : nat) :
  below max lens L <= space_used max lens.
Proof.
  rewrite space_used_weight. unfold below.
  induction lens as [|l lens IH]; [apply Nat.le_refl|].
  cbn [map]. rewrite !list_sum_cons. destruct (l <? L); lia.
Qed.

Lemma below_mono (max : nat) (lens : list nat) (L L' : nat) :
  L <= L' -> below max lens L <= below max lens L'.
Proof.
  intro H. unfold below. induction lens as [|l lens IH]; [apply Nat.le_refl|].
  cbn [map]. rewrite !list_sum_cons.
  destruct (Nat.ltb_spec l L); destruct (Nat.ltb_spec l L'); lia.
Qed.

(** The smallest code of each length, as step 2 of the RFC's algorithm
    computes it, begins where the shorter codes end. *)
Lemma next_code_below (max : nat) (lens : list nat) (L : nat) :
  L <= max -> next_code lens L * 2 ^ (max - L) = below max lens L.
Proof.
  induction L as [|L IH]; intro H.
  - rewrite below_0. reflexivity.
  - cbn [next_code]. rewrite below_S, <- IH by lia.
    replace (max - L) with (S (max - S L)) by lia.
    rewrite Nat.pow_succ_r'. lia.
Qed.

(** ** Symbols of the same length *)

(** A symbol is not counted among the symbols before it. *)
Lemma count_before (lens : list nat) :
  forall n L,
    n < length lens -> nth n lens 0 = L ->
    count_occ Nat.eq_dec (firstn n lens) L < count_occ Nat.eq_dec lens L.
Proof.
  induction lens as [|l lens IH]; intros n L Hn HL; [cbn in Hn; lia|].
  destruct n as [|n]; cbn [firstn nth count_occ length] in *.
  - subst l. destruct (Nat.eq_dec L L); [lia | contradiction].
  - assert (count_occ Nat.eq_dec (firstn n lens) L
            < count_occ Nat.eq_dec lens L) by (apply IH; [lia | exact HL]).
    destruct (Nat.eq_dec l L); lia.
Qed.

(** Of two symbols of the same length, the later one has more symbols of
    that length before it. *)
Lemma count_before_two (lens : list nat) :
  forall a b L,
    a < b -> a < length lens -> nth a lens 0 = L ->
    count_occ Nat.eq_dec (firstn a lens) L
    < count_occ Nat.eq_dec (firstn b lens) L.
Proof.
  induction lens as [|l lens IH]; intros a b L Hab Ha HL; [cbn in Ha; lia|].
  destruct b as [|b]; [lia|].
  destruct a as [|a]; cbn [firstn nth count_occ length] in *.
  - subst l. destruct (Nat.eq_dec L L); [lia | contradiction].
  - assert (count_occ Nat.eq_dec (firstn a lens) L
            < count_occ Nat.eq_dec (firstn b lens) L)
      by (apply IH; [lia | lia | exact HL]).
    destruct (Nat.eq_dec l L); lia.
Qed.

(** ** The range of a code

    For the symbol [n], of length [L] and code value [v], the range is
    from [v * 2 ^ (max - L)] to [(v + 1) * 2 ^ (max - L)]. *)

Lemma symbol_in_list (lens : list nat) (n : nat) :
  nth n lens 0 <> 0 -> n < length lens.
Proof.
  intro H. destruct (Nat.lt_ge_cases n (length lens)) as [Hlt|Hge];
    [exact Hlt|]. now rewrite nth_overflow in H.
Qed.

Lemma length_at_most (max : nat) (lens : list nat) (n : nat) :
  Forall (fun l => l <= max) lens -> nth n lens 0 <= max.
Proof.
  intro H. destruct (Nat.lt_ge_cases n (length lens)) as [Hlt|Hge].
  - rewrite Forall_forall in H. now apply H, nth_In.
  - rewrite nth_overflow by exact Hge. lia.
Qed.

(** Where the range begins. *)
Lemma range_start (max : nat) (lens : list nat) (n : nat) :
  nth n lens 0 <= max ->
  code_value lens n * 2 ^ (max - nth n lens 0)
  = below max lens (nth n lens 0)
    + count_occ Nat.eq_dec (firstn n lens) (nth n lens 0)
      * 2 ^ (max - nth n lens 0).
Proof.
  intro H. unfold code_value. cbv zeta.
  rewrite Nat.mul_add_distr_r, next_code_below by exact H. reflexivity.
Qed.

(** The range ends no later than the codes of its length do. *)
Lemma bl_count_positive (lens : list nat) (L : nat) :
  L <> 0 -> bl_count lens L = count_occ Nat.eq_dec lens L.
Proof. destruct L; [contradiction | reflexivity]. Qed.

Lemma range_end (max : nat) (lens : list nat) (n : nat) :
  nth n lens 0 <> 0 -> nth n lens 0 <= max ->
  (code_value lens n + 1) * 2 ^ (max - nth n lens 0)
  <= below max lens (S (nth n lens 0)).
Proof.
  intros Hcode Hmax.
  rewrite Nat.mul_add_distr_r, range_start by exact Hmax.
  rewrite below_S, bl_count_positive by exact Hcode.
  pose proof (count_before lens n (nth n lens 0)
                (symbol_in_list lens n Hcode) eq_refl) as Hcount.
  assert (H : count_occ Nat.eq_dec (firstn n lens) (nth n lens 0) + 1
              <= count_occ Nat.eq_dec lens (nth n lens 0)) by lia.
  apply (Nat.mul_le_mono_r _ _ (2 ^ (max - nth n lens 0))) in H. lia.
Qed.

(** ** The code values fit in their lengths *)

Lemma code_value_bound (max : nat) (lens : list nat) (n : nat) :
  fits max lens -> nth n lens 0 <> 0 ->
  code_value lens n < 2 ^ nth n lens 0.
Proof.
  intros [Hall Hspace] Hcode.
  pose proof (length_at_most max lens n Hall) as Hmax.
  pose proof (range_end max lens n Hcode Hmax) as Hend.
  pose proof (below_le_space max lens (S (nth n lens 0))) as Hbelow.
  set (L := nth n lens 0) in *.
  assert (Hpow : 2 ^ max = 2 ^ L * 2 ^ (max - L)).
  { rewrite <- Nat.pow_add_r. f_equal. lia. }
  assert (Hpos : 0 < 2 ^ (max - L)).
  { apply Nat.neq_0_lt_0, Nat.pow_nonzero. discriminate. }
  assert (H : (code_value lens n + 1) * 2 ^ (max - L)
              <= 2 ^ L * 2 ^ (max - L)) by lia.
  apply Nat.mul_le_mono_pos_r in H; [lia | exact Hpos].
Qed.

(** ** The ranges come one after another *)

(** Symbol [a] comes before symbol [b] when its code is shorter, or of the
    same length and [a] is the smaller number.  Then the range of [a] ends
    before that of [b] begins. *)
Lemma range_before (max : nat) (lens : list nat) (a b : nat) :
  Forall (fun l => l <= max) lens ->
  nth a lens 0 <> 0 ->
  nth a lens 0 < nth b lens 0 \/ (nth a lens 0 = nth b lens 0 /\ a < b) ->
  (code_value lens a + 1) * 2 ^ (max - nth a lens 0)
  <= code_value lens b * 2 ^ (max - nth b lens 0).
Proof.
  intros Hall Ha Horder.
  pose proof (length_at_most max lens a Hall) as Hamax.
  pose proof (length_at_most max lens b Hall) as Hbmax.
  rewrite (range_start max lens b Hbmax).
  destruct Horder as [Hshorter|[Hsame Hab]].
  - pose proof (range_end max lens a Ha Hamax) as Hend.
    pose proof (below_mono max lens (S (nth a lens 0)) (nth b lens 0)
                  ltac:(lia)) as Hmono.
    lia.
  - rewrite Nat.mul_add_distr_r, (range_start max lens a Hamax), <- Hsame.
    pose proof (count_before_two lens a b (nth a lens 0) Hab
                  (symbol_in_list lens a Ha) eq_refl) as Hcount.
    assert (H : count_occ Nat.eq_dec (firstn a lens) (nth a lens 0) + 1
                <= count_occ Nat.eq_dec (firstn b lens) (nth a lens 0))
      by lia.
    apply (Nat.mul_le_mono_r _ _ (2 ^ (max - nth a lens 0))) in H. lia.
Qed.

(** So the ranges of two different symbols do not overlap. *)
Lemma ranges_apart (max : nat) (lens : list nat) (a b : nat) :
  Forall (fun l => l <= max) lens ->
  nth a lens 0 <> 0 -> nth b lens 0 <> 0 -> a <> b ->
  (code_value lens a + 1) * 2 ^ (max - nth a lens 0)
  <= code_value lens b * 2 ^ (max - nth b lens 0)
  \/ (code_value lens b + 1) * 2 ^ (max - nth b lens 0)
     <= code_value lens a * 2 ^ (max - nth a lens 0).
Proof.
  intros Hall Ha Hb Hab.
  destruct (Nat.lt_trichotomy (nth a lens 0) (nth b lens 0)) as [H|[H|H]].
  - left. apply range_before; [exact Hall | exact Ha | now left].
  - destruct (Nat.lt_trichotomy a b) as [H'|[H'|H']]; [|contradiction|].
    + left. apply range_before; [exact Hall | exact Ha | now right].
    + right. apply range_before; [exact Hall | exact Hb | right; now split].
  - right. apply range_before; [exact Hall | exact Hb | now left].
Qed.

(** ** Codes as bits *)

Lemma value_of_app (l1 l2 : list bool) :
  value_of (l1 ++ l2) = value_of l1 + 2 ^ length l1 * value_of l2.
Proof.
  induction l1 as [|b l1 IH]; cbn [app value_of length].
  - cbn. lia.
  - rewrite IH, Nat.pow_succ_r'. lia.
Qed.

(** The number that the bits of a number stand for is that number. *)
Lemma value_of_number_bits (width : nat) :
  forall n, n < 2 ^ width -> value_of (number_bits width n) = n.
Proof.
  induction width as [|w IH]; intros n H.
  - cbn in H. assert (n = 0) by lia. subst n. reflexivity.
  - unfold number_bits.
    rewrite <- cons_seq, <- seq_shift, map_cons, map_map. cbn [value_of].
    change (map (fun i => Nat.testbit n (S i)) (seq 0 w))
      with (number_bits w (Nat.div2 n)).
    change (Nat.testbit n 0) with (Nat.odd n).
    pose proof (Nat.div2_odd n) as Hn. rewrite Nat.pow_succ_r' in H.
    rewrite IH by lia. lia.
Qed.

Lemma code_bits_length (len value : nat) : length (code_bits len value) = len.
Proof. unfold code_bits. now rewrite length_rev, number_bits_length. Qed.

(** If one code is the beginning of another, the value of the second is
    the value of the first, followed by more bits. *)
Lemma code_bits_begin (la va lb vb : nat) (more : list bool) :
  va < 2 ^ la -> vb < 2 ^ lb ->
  code_bits lb vb = code_bits la va ++ more ->
  lb = la + length more /\
  vb = value_of (rev more) + 2 ^ length more * va.
Proof.
  intros Ha Hb H. split.
  - apply (f_equal (@length bool)) in H.
    now rewrite length_app, !code_bits_length in H.
  - apply (f_equal (@rev bool)) in H. unfold code_bits in H.
    rewrite rev_app_distr, !rev_involutive in H.
    apply (f_equal value_of) in H.
    rewrite value_of_app, !value_of_number_bits, length_rev in H by assumption.
    exact H.
Qed.

(** What it is for a symbol to have a code. *)
Lemma code_some (lens : list nat) (n : nat) (c : list bool) :
  code lens n = Some c ->
  nth n lens 0 <> 0 /\ c = code_bits (nth n lens 0) (code_value lens n).
Proof.
  unfold code. destruct (nth n lens 0) as [|l] eqn:E; [discriminate|].
  intro H. inversion H. split; [discriminate | reflexivity].
Qed.

Lemma code_length (lens : list nat) (n : nat) (c : list bool) :
  code lens n = Some c -> length c = nth n lens 0 /\ c <> [].
Proof.
  intro H. apply code_some in H. destruct H as [Hcode ->].
  rewrite code_bits_length. split; [reflexivity|].
  intro E. apply (f_equal (@length bool)) in E.
  rewrite code_bits_length in E. cbn in E. contradiction.
Qed.

(** ** The theorem *)

(** If the lengths ask for no more codes than there are, no symbol's code
    is the beginning of another symbol's code.  In particular no two
    symbols have the same code. *)
Theorem prefix_free (max : nat) (lens : list nat) (a b : nat)
    (ca cb more : list bool) :
  fits max lens ->
  code lens a = Some ca -> code lens b = Some cb ->
  cb = ca ++ more ->
  a = b.
Proof.
  intros Hfits Hca Hcb Hbegin.
  destruct (Nat.eq_dec a b) as [E|Hab]; [exact E | exfalso].
  apply code_some in Hca. destruct Hca as [Ha ->].
  apply code_some in Hcb. destruct Hcb as [Hb ->].
  pose proof (code_value_bound max lens a Hfits Ha) as Hva.
  pose proof (code_value_bound max lens b Hfits Hb) as Hvb.
  destruct Hfits as [Hall _].
  pose proof (length_at_most max lens b Hall) as Hbmax.
  pose proof (ranges_apart max lens a b Hall Ha Hb Hab) as Hapart.
  apply code_bits_begin in Hbegin; [|exact Hva | exact Hvb].
  destruct Hbegin as [Hlen Hvalue].
  pose proof (value_of_bound (rev more)) as Hmore. rewrite length_rev in Hmore.
  set (la := nth a lens 0) in *. set (lb := nth b lens 0) in *.
  set (va := code_value lens a) in *. set (vb := code_value lens b) in *.
  set (r := value_of (rev more)) in *. set (D := 2 ^ length more) in *.
  set (P := 2 ^ (max - lb)) in *.
  assert (Hpow : 2 ^ (max - la) = D * P).
  { unfold D, P. rewrite <- Nat.pow_add_r. f_equal. lia. }
  assert (HP : 0 < P).
  { apply Nat.neq_0_lt_0, Nat.pow_nonzero. discriminate. }
  assert (HrP : r * P < D * P)
    by (apply Nat.mul_lt_mono_pos_r; [exact HP | exact Hmore]).
  rewrite Hpow, Hvalue in Hapart.
  destruct Hapart as [H|H]; lia.
Qed.

(** No two symbols have the same code. *)
Corollary code_injective (max : nat) (lens : list nat) (a b : nat)
    (c : list bool) :
  fits max lens -> code lens a = Some c -> code lens b = Some c -> a = b.
Proof.
  intros Hfits Ha Hb.
  apply (prefix_free max lens a b c c []); try assumption.
  now rewrite app_nil_r.
Qed.

(** The next symbol is read in only one way: if some bits begin with the
    code of [a] and also with the code of [b], then [a] is [b], and what
    follows the code is the same.  This is the sense in which "a parser
    can always parse an encoded string unambiguously symbol-by-symbol". *)
Theorem next_symbol_unique (max : nat) (lens : list nat) (a b : nat)
    (ca cb rest_a rest_b : list bool) :
  fits max lens ->
  code lens a = Some ca -> code lens b = Some cb ->
  ca ++ rest_a = cb ++ rest_b ->
  a = b /\ rest_a = rest_b.
Proof.
  intros Hfits Ha Hb H.
  assert (E : a = b).
  { apply app_eq_app in H. destruct H as [more [[H _]|[H _]]].
    - symmetry. now apply (prefix_free max lens b a cb ca more).
    - now apply (prefix_free max lens a b ca cb more). }
  subst b. split; [reflexivity|].
  assert (ca = cb) by congruence. subst cb.
  now apply app_inv_head in H.
Qed.

(** ** The codes that the two readings allow fit *)

Lemma full_fits (max : nat) (lens : list nat) : full max lens -> fits max lens.
Proof. intros [Hall Hspace]. split; [exact Hall | lia]. Qed.

Lemma no_space (max : nat) (lens : list nat) :
  (forall m, nth m lens 0 = 0) -> space_used max lens = 0.
Proof.
  rewrite space_used_weight. induction lens as [|l lens IH]; intro H;
    [reflexivity|].
  cbn [map]. rewrite !list_sum_cons. rewrite IH by (intro m; apply (H (S m))).
  pose proof (H 0) as H0. cbn in H0. subst l. reflexivity.
Qed.

(** A single code of one bit takes up half the space. *)
Lemma single_code_space (max : nat) (lens : list nat) :
  single_code lens -> space_used max lens = 2 ^ (max - 1).
Proof.
  intros [n [Hn Hothers]]. revert n Hn Hothers.
  induction lens as [|l lens IH]; intros n Hn Hothers.
  - destruct n; discriminate.
  - rewrite space_used_weight. cbn [map]. rewrite !list_sum_cons.
    rewrite <- space_used_weight. destruct n as [|n].
    + cbn in Hn. subst l.
      rewrite no_space by (intro m; apply (Hothers (S m)); discriminate).
      cbn [weight]. lia.
    + pose proof (Hothers 0 ltac:(discriminate)) as H0. cbn in H0. subst l.
      rewrite (IH n); [reflexivity | exact Hn |].
      intros m Hm. apply (Hothers (S m)). lia.
Qed.

Lemma single_code_fits (lens : list nat) : single_code lens -> fits 15 lens.
Proof.
  intro H. split.
  - destruct H as [n [Hn Hothers]]. apply Forall_forall. intros l Hl.
    apply (In_nth _ _ 0) in Hl. destruct Hl as [m [_ <-]].
    destruct (Nat.eq_dec m n) as [->|N]; [lia|].
    rewrite (Hothers m N). lia.
  - rewrite (single_code_space 15 lens H).
    apply Nat.pow_le_mono_r; [discriminate | lia].
Qed.

(** Lengths that are all zero take up nothing, and give no symbol a
    code. *)
Lemma all_zero_fits (max : nat) (lens : list nat) :
  Forall (fun l => l = 0) lens -> fits max lens.
Proof.
  intro H. split.
  - apply Forall_forall. intros l Hl. rewrite Forall_forall in H.
    rewrite (H l Hl). lia.
  - rewrite no_space; [lia|]. intro m.
    destruct (Nat.lt_ge_cases m (length lens)) as [Hlt|Hge].
    + rewrite Forall_forall in H. apply H, nth_In, Hlt.
    + now apply nth_overflow.
Qed.

(** Every distance code of the RFC's reading fits. *)
Lemma distance_code_fits (lens : list nat) : distance_code lens -> fits 15 lens.
Proof.
  intros [H|[H|H]].
  - now apply full_fits.
  - now apply single_code_fits.
  - unfold no_code in H. subst lens. apply all_zero_fits. repeat constructor.
Qed.

(** A code for the end of the block only is a single code of one bit. *)
Lemma end_only_single (lens : list nat) : end_only lens -> single_code lens.
Proof. intros [H256 Hothers]. now exists 256. Qed.

(** Under either reading, a literal and length code fits, and so does a
    distance code.  The code length code is [full 7] under both. *)
Theorem rfc_codes_fit (lens : list nat) :
  (is_literal_code rfc_1951 lens -> fits 15 lens) /\
  (is_distance_code rfc_1951 lens -> fits 15 lens).
Proof.
  split.
  - apply full_fits.
  - apply distance_code_fits.
Qed.

Theorem zlib_codes_fit (lens : list nat) :
  (is_literal_code zlib_1_4 lens -> fits 15 lens) /\
  (is_distance_code zlib_1_4 lens -> fits 15 lens).
Proof.
  split.
  - intros [H|H]; [now apply full_fits|].
    now apply single_code_fits, end_only_single.
  - intros [H|[H|H]].
    + now apply full_fits.
    + now apply single_code_fits.
    + now apply all_zero_fits.
Qed.
