(** * Deflate: what the decoder's answer means (Layer 1)

    The theorem of this file is [inflate_decoded]: if the decoder of
    [DeflateDecode.v] answers [Decoded data used], then the first [used]
    bytes of the input are a Deflate stream in the sense of [Deflate.v],
    and the stream stands for [data].

    So an answer of [Decoded] can be trusted without reading the decoder.

    It is proven for every reading at once, as [inflate_as_decoded]: if
    the checks the decoder is given accept nothing that a reading does
    not, then what it decodes is a stream under that reading.

    What is not proven here:

    - that the decoder answers [Decoded] for every stream.  That is the
      theorem of [DeflateDecodeComplete.v];
    - that a stream stands for one sequence of data only, and what the
      answers [Invalid] and [Incomplete] say about the bytes.  Both
      follow from the two directions together, and are in
      [DeflateStreamFacts.v].

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith NArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode.
Import ListNotations.

(** ** Reading the result of a step *)

Lemma bind_ok {A B : Type} (r : result A) (f : A -> result B) (y : B) :
  bind r f = Ok y -> exists x, r = Ok x /\ f x = Ok y.
Proof.
  destruct r as [x| |]; cbn [bind]; intro H; try discriminate.
  exists x. split; [reflexivity | exact H].
Qed.

(** Split a hypothesis [H : bind r f = Ok y] into what [r] gave and what
    [f] made of it. *)
Ltac bind_in H x Hx :=
  apply bind_ok in H; destruct H as [x [Hx H]].

(** ** Lists *)

Lemma firstn_add {A : Type} (a b : nat) (l : list A) :
  firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  revert l. induction a as [|a IH]; intro l; [reflexivity|].
  destruct l as [|x l]; cbn [Nat.add firstn skipn app].
  - now rewrite firstn_nil.
  - now rewrite IH.
Qed.

Lemma divide_8_mod (a : nat) : Nat.divide 8 a <-> a mod 8 = 0.
Proof.
  split.
  - intros [z ->]. apply Nat.Div0.mod_mul.
  - intro H. exists (a / 8). pose proof (Nat.div_mod_eq a 8). lia.
Qed.

(** ** Numbers *)

Lemma number_bits_length (width n : nat) : length (number_bits width n) = width.
Proof. unfold number_bits. now rewrite length_map, length_seq. Qed.

Lemma value_of_bound (bits : list bool) : value_of bits < 2 ^ length bits.
Proof.
  induction bits as [|b rest IH]; cbn [value_of length].
  - cbn. lia.
  - rewrite Nat.pow_succ_r'. destruct b; cbn [Nat.b2n]; lia.
Qed.

Lemma number_bits_value_of (bits : list bool) :
  number_bits (length bits) (value_of bits) = bits.
Proof.
  unfold number_bits. induction bits as [|b rest IH]; [reflexivity|].
  cbn [length value_of].
  rewrite <- cons_seq, <- seq_shift, map_cons, map_map, Nat.testbit_0_r.
  f_equal. rewrite <- IH at 2. apply map_ext. intro i.
  apply Nat.testbit_succ_r.
Qed.

Lemma read_number_ok (width : nat) (bits : list bool) (n : nat)
    (rest : list bool) :
  read_number width bits = Ok (n, rest) ->
  n < 2 ^ width /\ bits = number_bits width n ++ rest.
Proof.
  unfold read_number. destruct (length bits <? width) eqn:E; [discriminate|].
  apply Nat.ltb_ge in E. intro H. inversion H; subst; clear H.
  assert (L : length (firstn width bits) = width)
    by (rewrite length_firstn; lia).
  split.
  - rewrite <- L at 2. apply value_of_bound.
  - rewrite <- L at 1. rewrite number_bits_value_of. symmetry.
    apply firstn_skipn.
Qed.

Lemma read_numbers_ok (width count : nat) (bits : list bool) (ns : list nat)
    (rest : list bool) :
  read_numbers width count bits = Ok (ns, rest) ->
  length ns = count /\ Forall (fun n => n < 2 ^ width) ns /\
  bits = flat_map (number_bits width) ns ++ rest.
Proof.
  revert bits ns. induction count as [|c IH]; intros bits ns H;
    cbn [read_numbers] in H.
  - inversion H; subst. repeat split. constructor.
  - bind_in H x Hx. destruct x as [n bits1]. cbv beta iota in H.
    bind_in H y Hy. destruct y as [ms bits2]. cbv beta iota in H.
    inversion H; subst; clear H.
    apply read_number_ok in Hx. destruct Hx as [Hn ->].
    apply IH in Hy. destruct Hy as [Hlen [Hall ->]].
    repeat split.
    + cbn [length]. now rewrite Hlen.
    + now constructor.
    + cbn [flat_map]. now rewrite app_assoc.
Qed.

(** ** Symbols *)

Lemma starts_with_ok (prefix bits : list bool) :
  starts_with prefix bits = true ->
  bits = prefix ++ skipn (length prefix) bits.
Proof.
  revert bits. induction prefix as [|p prefix IH]; intros bits H;
    [reflexivity|].
  destruct bits as [|b bits]; cbn [starts_with] in H; [discriminate|].
  apply andb_prop in H. destruct H as [Hp Hrest].
  apply Bool.eqb_prop in Hp. subst b.
  cbn [length skipn app]. f_equal. now apply IH.
Qed.

(** ** The table of codes

    The decoder computes the table with binary numbers.  It is the table
    that [Deflate.code] gives, which computes with natural numbers. *)

(** A bit of a natural number is the same bit of it as a binary number. *)
Lemma testbit_of_nat (i : nat) :
  forall a, N.testbit (N.of_nat a) (N.of_nat i) = Nat.testbit a i.
Proof.
  induction i as [|i IH]; intro a.
  - change (N.of_nat 0) with 0%N. cbn [Nat.testbit].
    pose proof (Nat.div2_odd a) as H.
    assert (E : N.of_nat a
                = (2 * N.of_nat (Nat.div2 a) + N.b2n (Nat.odd a))%N).
    { destruct (Nat.odd a); cbn [Nat.b2n N.b2n] in *; lia. }
    rewrite E. apply N.testbit_0_r.
  - rewrite Nat2N.inj_succ, <- N.testbit_div2, <- Nat2N.inj_div2.
    cbn [Nat.testbit]. apply IH.
Qed.

Lemma next_code_N_is (lens : list nat) (bits : nat) :
  next_code_N lens bits = N.of_nat (next_code lens bits).
Proof.
  induction bits as [|b IH]; cbn [next_code_N next_code]; [reflexivity|].
  rewrite IH. lia.
Qed.

Lemma code_bits_N_is (len value : nat) :
  code_bits_N len (N.of_nat value) = code_bits len value.
Proof.
  unfold code_bits_N, code_bits, number_bits. f_equal.
  apply map_ext. intro i. apply testbit_of_nat.
Qed.

(** The table the decoder computes is the code of each symbol, as
    [Deflate.code] has it. *)
Lemma code_table_is (lens : list nat) :
  code_table lens = map (fun s => (s, code lens s)) (seq 0 (length lens)).
Proof.
  unfold code_table. apply map_ext_in. intros s Hs.
  apply in_seq in Hs. f_equal. unfold code, code_value.
  destruct (nth s lens 0) as [|l] eqn:E; [reflexivity|].
  assert (Hmax : S l <= list_max lens).
  { assert (H : Forall (fun k => k <= list_max lens) lens)
      by (apply list_max_le, Nat.le_refl).
    rewrite Forall_forall in H. rewrite <- E. apply H, nth_In. lia. }
  rewrite (nth_indep _ 0%N (next_code_N lens 0))
    by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. cbn [Nat.add].
  rewrite next_code_N_is, <- Nat2N.inj_add, code_bits_N_is. reflexivity.
Qed.

Lemma code_table_ok (lens : list nat) (s : nat) (c : option (list bool)) :
  In (s, c) (code_table lens) -> c = code lens s.
Proof.
  rewrite code_table_is, in_map_iff. intros [x [E _]].
  now inversion E.
Qed.

Lemma read_symbol_ok (lens : list nat) (bits : list bool) (s : nat)
    (rest : list bool) :
  read_symbol (code_table lens) bits = Ok (s, rest) ->
  exists c, code lens s = Some c /\ bits = c ++ rest.
Proof.
  unfold read_symbol.
  destruct (find (code_starts bits) (code_table lens)) as [[s' [c|]]|] eqn:F.
  - intro H. inversion H; subst; clear H.
    apply find_some in F. destruct F as [Hin Hstarts].
    apply code_table_ok in Hin. unfold code_starts in Hstarts.
    cbn [snd] in Hstarts. exists c. split; [now symmetry|].
    now apply starts_with_ok.
  - discriminate.
  - destruct (existsb (begins_a_code bits) (code_table lens)); discriminate.
Qed.

(** ** Lengths and distances *)

Lemma read_table_ok (table : list (nat * nat * Z * Z)) (symbol : nat)
    (bits : list bool) (value : Z) (rest : list bool) :
  read_table table symbol bits = Ok (value, rest) ->
  exists extra_bits,
    table_value table symbol extra_bits value /\ bits = extra_bits ++ rest.
Proof.
  unfold read_table.
  destruct (find (fun row => row_code row =? symbol) table)
    as [[[[code width] first] last]|] eqn:F; [|discriminate].
  apply find_some in F. destruct F as [Hin Hcode].
  unfold row_code in Hcode. cbn [fst] in Hcode.
  apply Nat.eqb_eq in Hcode. subst code.
  intro H. bind_in H x Hx. destruct x as [extra bits1]. cbv beta iota zeta in H.
  destruct (first + Z.of_nat extra <=? last)%Z eqn:E; [|discriminate].
  inversion H; subst; clear H. apply Z.leb_le in E.
  apply read_number_ok in Hx. destruct Hx as [Hextra ->].
  exists (number_bits width extra). split; [|reflexivity].
  exists width, first, last, extra. repeat split; assumption.
Qed.

(** ** Checks that follow a reading

    The checks [how] accept nothing that the reading [r] does not. *)
Definition follows (how : checks) (r : reading) : Prop :=
  (forall lens, check_literal_code how lens = true -> is_literal_code r lens) /\
  (forall lens,
     check_distance_code how lens = true -> is_distance_code r lens) /\
  distance_code_limit how <= most_distance_codes r /\
  length_rows how = length_values r.

(** ** Compressed data *)

Lemma decode_compressed_ok (how : checks) (r : reading)
    (litlen dist : list nat) (fuel : nat) :
  length_rows how = length_values r ->
  forall bits out out' rest,
    decode_compressed how fuel (code_table litlen) (code_table dist) bits out
      = Ok (out', rest) ->
    compressed r litlen dist bits out out' rest.
Proof.
  intro Hrows.
  induction fuel as [|f IH]; intros bits out out' rest H;
    cbn [decode_compressed] in H; [discriminate|].
  bind_in H x Hx. destruct x as [s bits1]. cbv beta iota in H.
  apply read_symbol_ok in Hx. destruct Hx as [c [Hc ->]].
  destruct (s <? 256) eqn:E1.
  { apply Nat.ltb_lt in E1. apply IH in H.
    now apply literal_byte with (s := s). }
  destruct (s =? 256) eqn:E2.
  { apply Nat.eqb_eq in E2. subst s. inversion H; subst; clear H.
    now apply end_of_block. }
  bind_in H x Hlen. destruct x as [len bits2]. cbv beta iota in H.
  bind_in H x Hd. destruct x as [d bits3]. cbv beta iota in H.
  bind_in H x Hdistance. destruct x as [distance bits4]. cbv beta iota in H.
  destruct (distance <=? Z.of_nat (length out))%Z eqn:E3; [|discriminate].
  apply Z.leb_le in E3. apply IH in H.
  apply read_table_ok in Hlen. destruct Hlen as [lbits [Hlen ->]].
  rewrite Hrows in Hlen.
  apply read_symbol_ok in Hd. destruct Hd as [cd [Hcd ->]].
  apply read_table_ok in Hdistance. destruct Hdistance as [dbits [Hdistance ->]].
  now apply length_and_distance with (s := s) (len := len) (d := d)
    (distance := distance).
Qed.

(** ** Stored blocks *)

Lemma bytes_of_bits_length (count : nat) (bits : list bool) :
  length (bytes_of_bits count bits) = count.
Proof.
  revert bits. induction count as [|c IH]; intro bits; cbn [bytes_of_bits length];
    [reflexivity | now rewrite IH].
Qed.

Lemma bytes_of_bits_bytes (count : nat) (bits : list bool) :
  all_bytes (bytes_of_bits count bits).
Proof.
  revert bits. induction count as [|c IH]; intro bits; cbn [bytes_of_bits];
    constructor; [|apply IH].
  pose proof (value_of_bound (firstn 8 bits)) as B.
  assert (L : length (firstn 8 bits) <= 8) by apply firstn_le_length.
  assert (P : 2 ^ length (firstn 8 bits) <= 2 ^ 8)
    by (apply Nat.pow_le_mono_r; lia).
  change (2 ^ 8) with 256 in P. unfold is_byte. lia.
Qed.

Lemma bytes_of_bits_ok (count : nat) (bits : list bool) :
  8 * count <= length bits ->
  bits_of_bytes (bytes_of_bits count bits) = firstn (8 * count) bits.
Proof.
  revert bits. induction count as [|c IH]; intros bits H.
  - reflexivity.
  - cbn [bytes_of_bits]. unfold bits_of_bytes in *. cbn [flat_map].
    replace (8 * S c) with (8 + 8 * c) by lia. rewrite firstn_add.
    assert (L : length (firstn 8 bits) = 8) by (rewrite length_firstn; lia).
    f_equal.
    + unfold bits_of_byte. rewrite Nat2Z.id. rewrite <- L at 1.
      apply number_bits_value_of.
    + apply IH. rewrite length_skipn. lia.
Qed.

Lemma decode_stored_ok (bits : list bool) (data : list Z) (rest : list bool) :
  decode_stored bits = Ok (data, rest) -> stored bits data rest.
Proof.
  unfold decode_stored. cbv zeta. intro H.
  bind_in H x Hlen. destruct x as [len bits1]. cbv beta iota in H.
  bind_in H x Hnlen. destruct x as [nlen bits2]. cbv beta iota in H.
  destruct (nlen =? 2 ^ 16 - 1 - len) eqn:E; [|discriminate].
  destruct (length bits2 <? 8 * len) eqn:E2; [discriminate|].
  inversion H; subst; clear H.
  apply Nat.eqb_eq in E. apply Nat.ltb_ge in E2.
  apply read_number_ok in Hlen. destruct Hlen as [Hlen Haligned].
  apply read_number_ok in Hnlen. destruct Hnlen as [_ ->]. subst nlen.
  set (pad := firstn (length bits mod 8) bits).
  assert (Hbits : bits = pad ++ skipn (length bits mod 8) bits)
    by (symmetry; apply firstn_skipn).
  assert (Hpad : length pad < 8).
  { pose proof (firstn_le_length (length bits mod 8) bits).
    pose proof (Nat.mod_upper_bound (length bits) 8). fold pad in H. lia. }
  assert (Hdiv : Nat.divide 8 (length (skipn (8 * len) bits2))).
  { pose proof (f_equal (@length bool) Haligned) as L.
    rewrite length_skipn, !length_app, !number_bits_length in L.
    pose proof (Nat.div_mod_eq (length bits) 8).
    rewrite length_skipn. exists (length bits / 8 - 4 - len). lia. }
  pose proof (stored_block pad (bytes_of_bits len bits2)
                (skipn (8 * len) bits2) Hpad Hdiv
                (bytes_of_bits_bytes len bits2)) as S.
  rewrite bytes_of_bits_length in S. specialize (S Hlen).
  rewrite (bytes_of_bits_ok _ _ E2), firstn_skipn, <- Haligned, <- Hbits in S.
  exact S.
Qed.

(** ** Which lists of lengths are a code *)

Lemma fullb_ok (max : nat) (lens : list nat) :
  fullb max lens = true -> full max lens.
Proof.
  unfold fullb, full. intro H. apply andb_prop in H. destruct H as [H1 H2].
  split.
  - apply Forall_forall. intros l Hl.
    rewrite forallb_forall in H1. now apply Nat.leb_le, H1.
  - now apply Nat.eqb_eq.
Qed.

Lemma no_ones (lens : list nat) :
  Forall (fun l => l <= 1) lens -> count_occ Nat.eq_dec lens 1 = 0 ->
  forall m, nth m lens 0 = 0.
Proof.
  induction 1 as [|a l Ha _ IH]; intros C m.
  - now destruct m.
  - cbn [count_occ] in C. destruct (Nat.eq_dec a 1); [discriminate|].
    destruct m; cbn [nth]; [lia | now apply IH].
Qed.

Lemma one_one (lens : list nat) :
  Forall (fun l => l <= 1) lens -> count_occ Nat.eq_dec lens 1 = 1 ->
  single_code lens.
Proof.
  induction 1 as [|a l Ha Hl IH]; intro C.
  - discriminate.
  - cbn [count_occ] in C. destruct (Nat.eq_dec a 1) as [->|N].
    + exists 0. split; [reflexivity|]. intros m Hm.
      destruct m; [contradiction|]. cbn [nth]. apply no_ones; [exact Hl | lia].
    + destruct (IH C) as [n [Hn Hothers]]. exists (S n).
      split; [exact Hn|]. intros m Hm. destruct m; cbn [nth]; [lia|].
      apply Hothers. lia.
Qed.

Lemma single_codeb_ok (lens : list nat) :
  single_codeb lens = true -> single_code lens.
Proof.
  unfold single_codeb. intro H. apply andb_prop in H. destruct H as [H1 H2].
  apply Nat.eqb_eq in H1. apply one_one; [|exact H1].
  apply Forall_forall. intros l Hl.
  rewrite forallb_forall in H2. now apply Nat.leb_le, H2.
Qed.

Lemma no_codeb_ok (lens : list nat) : no_codeb lens = true -> no_code lens.
Proof.
  unfold no_code. destruct lens as [|[|l] [|l' lens]]; cbn [no_codeb];
    intro H; try discriminate. reflexivity.
Qed.

Lemma distance_codeb_ok (lens : list nat) :
  distance_codeb lens = true -> distance_code lens.
Proof.
  unfold distance_codeb, distance_code. intro H.
  apply orb_prop in H. destruct H as [H|H].
  - apply orb_prop in H. destruct H as [H|H].
    + left. now apply fullb_ok.
    + right. left. now apply single_codeb_ok.
  - right. right. now apply no_codeb_ok.
Qed.

(** The checks of the RFC's reading follow it. *)
Lemma rfc_checks_follow : follows rfc_checks rfc_1951.
Proof.
  split; [|split; [|split]].
  - intros lens H. now apply fullb_ok.
  - intros lens H. now apply distance_codeb_ok.
  - cbn. lia.
  - reflexivity.
Qed.

(** ** The head of a dynamic block *)

Lemma last_one_ok (l : list nat) (x : nat) :
  last_one l = Some x -> exists before, l = before ++ [x].
Proof.
  unfold last_one. destruct (rev l) as [|y tail] eqn:R; intro H;
    inversion H; subst.
  exists (rev tail). rewrite <- (rev_involutive l), R. reflexivity.
Qed.

Lemma read_code_lengths_ok (cl : list nat) (total fuel : nat) :
  forall done bits lens rest,
    read_code_lengths fuel (code_table cl) total done bits = Ok (lens, rest) ->
    code_lengths cl total done bits lens rest.
Proof.
  induction fuel as [|f IH]; intros done bits lens rest H;
    cbn [read_code_lengths] in H;
    destruct (length done =? total) eqn:E0;
    try (apply Nat.eqb_eq in E0; inversion H; subst; now apply lengths_done);
    [discriminate|].
  bind_in H x Hx. destruct x as [s bits1]. cbv beta iota in H.
  apply read_symbol_ok in Hx. destruct Hx as [c [Hc ->]].
  destruct (s <=? 15) eqn:E1.
  { apply Nat.leb_le in E1.
    destruct (length done <? total) eqn:E; [|discriminate].
    apply Nat.ltb_lt in E. apply IH in H.
    now apply one_length with (s := s). }
  destruct (s =? 16) eqn:E2.
  { apply Nat.eqb_eq in E2. subst s.
    destruct (last_one done) as [previous|] eqn:L; [|discriminate].
    apply last_one_ok in L. destruct L as [before ->].
    bind_in H x Hx. destruct x as [extra bits2]. cbv beta iota in H.
    destruct (length (before ++ [previous]) + (3 + extra) <=? total) eqn:E;
      [|discriminate].
    apply Nat.leb_le in E. apply IH in H.
    apply read_number_ok in Hx. destruct Hx as [Hextra ->].
    apply copy_previous with (extra := extra); try assumption.
    now split. }
  destruct (s =? 17) eqn:E3.
  { apply Nat.eqb_eq in E3. subst s.
    bind_in H x Hx. destruct x as [extra bits2]. cbv beta iota in H.
    destruct (length done + (3 + extra) <=? total) eqn:E; [|discriminate].
    apply Nat.leb_le in E. apply IH in H.
    apply read_number_ok in Hx. destruct Hx as [Hextra ->].
    apply zeros_short with (extra := extra); try assumption.
    now split. }
  destruct (s =? 18) eqn:E4; [|discriminate].
  apply Nat.eqb_eq in E4. subst s.
  bind_in H x Hx. destruct x as [extra bits2]. cbv beta iota in H.
  destruct (length done + (11 + extra) <=? total) eqn:E; [|discriminate].
  apply Nat.leb_le in E. apply IH in H.
  apply read_number_ok in Hx. destruct Hx as [Hextra ->].
  apply zeros_long with (extra := extra); try assumption.
  now split.
Qed.

Lemma read_dynamic_codes_ok (how : checks) (r : reading) (bits : list bool)
    (litlen dist : list nat) (rest : list bool) :
  follows how r ->
  read_dynamic_codes how bits = Ok (litlen, dist, rest) ->
  dynamic_codes r bits litlen dist rest.
Proof.
  intros [Hliteral [Hdistance [Hmost _]]].
  unfold read_dynamic_codes. intro H.
  bind_in H x Hlit. destruct x as [hlit bits1]. cbv beta iota in H.
  bind_in H x Hdist. destruct x as [hdist bits2]. cbv beta iota in H.
  bind_in H x Hclen. destruct x as [hclen bits3]. cbv beta iota in H.
  destruct ((286 <? hlit + 257) || (distance_code_limit how <? hdist + 1))
    eqn:E; [discriminate|].
  apply orb_false_elim in E. destruct E as [E Elimit].
  apply Nat.ltb_ge in E. apply Nat.ltb_ge in Elimit.
  bind_in H x Hgiven. destruct x as [given bits4]. cbv beta iota zeta in H.
  destruct (fullb 7 (code_length_code given)) eqn:Fcl; [|discriminate].
  bind_in H x Hlens. destruct x as [lens bits5]. cbv beta iota zeta in H.
  destruct (check_literal_code how (firstn (hlit + 257) lens)
            && check_distance_code how (skipn (hlit + 257) lens)) eqn:F;
    [|discriminate].
  inversion H; subst; clear H.
  apply andb_prop in F. destruct F as [Flit Fdist].
  apply read_number_ok in Hlit. destruct Hlit as [_ ->].
  apply read_number_ok in Hdist. destruct Hdist as [Hdist ->].
  apply read_number_ok in Hclen. destruct Hclen as [Hclen ->].
  apply read_numbers_ok in Hgiven. destruct Hgiven as [Hcount [Hgiven ->]].
  apply read_code_lengths_ok in Hlens.
  apply dynamic_header with (hclen := hclen); try assumption.
  - lia.
  - now apply fullb_ok.
  - now apply Hliteral.
  - now apply Hdistance.
Qed.

(** ** Blocks *)

Lemma decode_block_body_ok (how : checks) (r : reading) (btype : nat)
    (bits : list bool) (out out' : list Z) (rest : list bool) :
  follows how r ->
  decode_block_body how btype bits out = Ok (out', rest) ->
  block_body r btype bits out out' rest.
Proof.
  intro Hfollows. pose proof Hfollows as [_ [_ [_ Hrows]]].
  destruct btype as [|[|[|btype]]]; cbn [decode_block_body]; intro H.
  - bind_in H x Hx. destruct x as [data rest']. cbv beta iota in H.
    inversion H; subst; clear H. now apply stored_body, decode_stored_ok.
  - apply fixed_body.
    now apply decode_compressed_ok with (how := how) (fuel := S (length bits)).
  - bind_in H x Hx. destruct x as [[litlen dist] middle].
    cbv beta iota in H. cbn [fst snd] in H.
    apply dynamic_body with (litlen := litlen) (dist := dist)
      (middle := middle).
    + now apply read_dynamic_codes_ok with (how := how).
    + now apply decode_compressed_ok with (how := how)
        (fuel := S (length middle)).
  - discriminate.
Qed.

Lemma decode_blocks_ok (how : checks) (r : reading) (fuel : nat) :
  follows how r ->
  forall bits out out' rest,
    decode_blocks how fuel bits out = Ok (out', rest) ->
    blocks r bits out out' rest.
Proof.
  intro Hfollows.
  induction fuel as [|f IH]; intros bits out out' rest H;
    cbn [decode_blocks] in H; [discriminate|].
  destruct bits as [|final bits1]; [discriminate|].
  bind_in H x Hx. destruct x as [btype bits2]. cbv beta iota in H.
  bind_in H y Hy. destruct y as [middle remaining]. cbv beta iota in H.
  apply read_number_ok in Hx. destruct Hx as [_ ->].
  apply decode_block_body_ok with (r := r) in Hy; [|exact Hfollows].
  destruct final.
  - inversion H; subst; clear H. now apply last_block.
  - apply IH in H. now apply block_then_more with (middle := middle)
      (remaining := remaining).
Qed.

(** ** What follows a part of a stream does not matter

    Each relation of [Deflate.v] says that some bits begin with a part of a
    stream and that [rest] follows it.  These lemmas say that the part is
    the same whatever follows.  The one condition comes from stored blocks,
    which skip to a byte boundary: what follows has to leave the boundaries
    where they were. *)

Lemma compressed_frame (r : reading) (litlen dist : list nat)
    bits out out' rest :
  compressed r litlen dist bits out out' rest ->
  exists used, bits = used ++ rest /\
    forall rest', compressed r litlen dist (used ++ rest') out out' rest'.
Proof.
  induction 1 as [c out rest Hc
                 | s c out bits out' rest Hs Hc _ [used [-> IH]]
                 | s c lbits len d cd dbits distance out bits out' rest
                     Hc Hlen Hcd Hdistance Hback _ [used [-> IH]]].
  - exists c. split; [reflexivity|]. intro rest'. now apply end_of_block.
  - exists (c ++ used). split; [now rewrite app_assoc|]. intro rest'.
    rewrite <- app_assoc. now apply literal_byte with (s := s).
  - exists (c ++ lbits ++ cd ++ dbits ++ used).
    split; [now rewrite <- !app_assoc|]. intro rest'. rewrite <- !app_assoc.
    now apply length_and_distance with (s := s) (len := len) (d := d)
      (distance := distance).
Qed.

Lemma stored_frame bits data rest :
  stored bits data rest ->
  exists used, bits = used ++ rest /\
    forall rest', Nat.divide 8 (length rest') -> stored (used ++ rest') data rest'.
Proof.
  intros [pad data' rest' Hpad Hdiv Hbytes Hlen].
  exists (pad ++ number_bits 16 (length data')
            ++ number_bits 16 (2 ^ 16 - 1 - length data')
            ++ bits_of_bytes data').
  split; [now rewrite <- !app_assoc|]. intros rest'' Hdiv'.
  rewrite <- !app_assoc. now apply stored_block.
Qed.

Lemma code_lengths_frame (cl : list nat) (total : nat) done bits lens rest :
  code_lengths cl total done bits lens rest ->
  exists used, bits = used ++ rest /\
    forall rest', code_lengths cl total done (used ++ rest') lens rest'.
Proof.
  induction 1 as [done rest Hdone
                 | s c done bits lens rest Hs Hc Hroom _ [used [-> IH]]
                 | c extra ebits before previous bits lens rest
                     Hc Hextra Hroom _ [used [-> IH]]
                 | c extra ebits done bits lens rest
                     Hc Hextra Hroom _ [used [-> IH]]
                 | c extra ebits done bits lens rest
                     Hc Hextra Hroom _ [used [-> IH]]].
  - exists []. split; [reflexivity|]. intro rest'. now apply lengths_done.
  - exists (c ++ used). split; [now rewrite app_assoc|]. intro rest'.
    rewrite <- app_assoc. now apply one_length with (s := s).
  - exists (c ++ ebits ++ used). split; [now rewrite <- !app_assoc|].
    intro rest'. rewrite <- !app_assoc.
    now apply copy_previous with (extra := extra).
  - exists (c ++ ebits ++ used). split; [now rewrite <- !app_assoc|].
    intro rest'. rewrite <- !app_assoc.
    now apply zeros_short with (extra := extra).
  - exists (c ++ ebits ++ used). split; [now rewrite <- !app_assoc|].
    intro rest'. rewrite <- !app_assoc.
    now apply zeros_long with (extra := extra).
Qed.

Lemma dynamic_codes_frame (r : reading) bits litlen dist rest :
  dynamic_codes r bits litlen dist rest ->
  exists used, bits = used ++ rest /\
    forall rest', dynamic_codes r (used ++ rest') litlen dist rest'.
Proof.
  intros [hlit hdist hclen given bits' lens rest' Hlit Hdist Hmost Hclen
            Hcount Hgiven Hcl Hlens Hfull Hdistance].
  apply code_lengths_frame in Hlens. destruct Hlens as [used [-> Hlens]].
  exists (number_bits 5 hlit ++ number_bits 5 hdist ++ number_bits 4 hclen
            ++ flat_map (number_bits 3) given ++ used).
  split; [now rewrite <- !app_assoc|]. intro rest''. rewrite <- !app_assoc.
  now apply dynamic_header.
Qed.

Lemma block_body_frame (r : reading) btype bits out out' rest :
  block_body r btype bits out out' rest ->
  exists used, bits = used ++ rest /\
    forall rest', length rest' mod 8 = length rest mod 8 ->
      block_body r btype (used ++ rest') out out' rest'.
Proof.
  intros [bits' data out0 rest' Hstored
         | bits' out0 out0' rest' Hcompressed
         | bits' litlen dist middle out0 out0' rest' Hcodes Hcompressed].
  - assert (Hdiv : Nat.divide 8 (length rest'))
      by (inversion Hstored; assumption).
    apply stored_frame in Hstored. destruct Hstored as [used [-> Hframe]].
    exists used. split; [reflexivity|]. intros rest'' Hmod.
    apply stored_body, Hframe, divide_8_mod.
    apply divide_8_mod in Hdiv. lia.
  - apply compressed_frame in Hcompressed.
    destruct Hcompressed as [used [-> Hframe]].
    exists used. split; [reflexivity|]. intros rest'' _.
    apply fixed_body, Hframe.
  - apply compressed_frame in Hcompressed.
    destruct Hcompressed as [used2 [-> Hframe2]].
    apply dynamic_codes_frame in Hcodes. destruct Hcodes as [used1 [-> Hframe1]].
    exists (used1 ++ used2). split; [now rewrite app_assoc|]. intros rest'' _.
    rewrite <- app_assoc.
    now apply dynamic_body with (litlen := litlen) (dist := dist)
      (middle := used2 ++ rest'').
Qed.

Lemma blocks_frame (r : reading) bits out out' rest :
  blocks r bits out out' rest ->
  exists used, bits = used ++ rest /\
    forall rest', length rest' mod 8 = length rest mod 8 ->
      blocks r (used ++ rest') out out' rest'.
Proof.
  induction 1 as [btype bits out out' rest Hbody
                 | btype bits out middle remaining out' rest Hbody _
                     [used2 [-> IH]]].
  - apply block_body_frame in Hbody. destruct Hbody as [used [-> Hframe]].
    exists (true :: number_bits 2 btype ++ used).
    split; [now rewrite <- app_comm_cons, <- app_assoc|]. intros rest' Hmod.
    rewrite <- app_comm_cons, <- app_assoc. now apply last_block, Hframe.
  - apply block_body_frame in Hbody. destruct Hbody as [used1 [-> Hframe]].
    exists (false :: number_bits 2 btype ++ used1 ++ used2).
    split; [now rewrite <- app_comm_cons, <- !app_assoc|]. intros rest' Hmod.
    rewrite <- app_comm_cons, <- !app_assoc.
    apply block_then_more with (middle := middle) (remaining := used2 ++ rest').
    + apply Hframe. rewrite !length_app.
      rewrite (Nat.Div0.add_mod (length used2) (length rest')),
        (Nat.Div0.add_mod (length used2) (length rest)).
      now rewrite Hmod.
    + now apply IH.
Qed.

(** ** Bytes and their bits *)

Lemma bits_of_byte_length (byte : Z) : length (bits_of_byte byte) = 8.
Proof. apply number_bits_length. Qed.

Lemma bits_of_bytes_length (bytes : list Z) :
  length (bits_of_bytes bytes) = 8 * length bytes.
Proof.
  unfold bits_of_bytes. induction bytes as [|b bytes IH]; [reflexivity|].
  cbn [flat_map length]. rewrite length_app, bits_of_byte_length, IH. lia.
Qed.

Lemma bits_of_bytes_firstn (count : nat) (bytes : list Z) :
  bits_of_bytes (firstn count bytes) = firstn (8 * count) (bits_of_bytes bytes).
Proof.
  unfold bits_of_bytes. revert bytes.
  induction count as [|c IH]; intro bytes; [reflexivity|].
  destruct bytes as [|b bytes]; [now rewrite firstn_nil|].
  cbn [firstn flat_map].
  replace (8 * S c) with (length (bits_of_byte b) + 8 * c)
    by (rewrite bits_of_byte_length; lia).
  now rewrite firstn_app_2, IH.
Qed.

Lemma is_byteb_ok (z : Z) : is_byteb z = true -> is_byte z.
Proof.
  unfold is_byteb, is_byte. intro H. apply andb_prop in H.
  destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

(** ** The theorem *)

(** If the checks [how] follow the reading [r], and the decoder with those
    checks answers [Decoded data used], then under [r] the first [used]
    bytes of the input are a Deflate stream that stands for [data]. *)
Theorem inflate_as_decoded (how : checks) (r : reading)
    (bytes data : list Z) (used : nat) :
  follows how r ->
  inflate_as how bytes = Decoded data used ->
  deflate_as r (firstn used bytes) data.
Proof.
  intro Hfollows.
  unfold inflate_as. destruct (forallb is_byteb bytes) eqn:B; [|discriminate].
  destruct (decode_blocks how (S (length bytes * 8)) (bits_of_bytes bytes) [])
    as [[data' rest]| |] eqn:D; try discriminate.
  intro H.
  assert (Hdata : data' = data) by congruence.
  assert (Hused : used = length bytes - length rest / 8) by congruence.
  clear H. subst data'.
  apply decode_blocks_ok with (r := r) in D; [|exact Hfollows].
  apply blocks_frame in D.
  destruct D as [used_bits [Hbits Hframe]].
  set (left := length rest mod 8).
  assert (Hall : all_bytes bytes).
  { apply Forall_forall. intros z Hz. rewrite forallb_forall in B.
    now apply is_byteb_ok, B. }
  pose proof (Nat.div_mod_eq (length rest) 8) as Hrest. fold left in Hrest.
  pose proof (Nat.mod_upper_bound (length rest) 8) as Hleft. fold left in Hleft.
  assert (Hlen : length used_bits + length rest = 8 * length bytes)
    by (rewrite <- length_app, <- Hbits; apply bits_of_bytes_length).
  assert (Hfirst : bits_of_bytes (firstn used bytes)
                   = used_bits ++ firstn left rest).
  { rewrite bits_of_bytes_firstn, Hbits.
    replace (8 * used) with (length used_bits + left) by lia.
    apply firstn_app_2. }
  assert (Hshort : length (firstn left rest) = left)
    by (rewrite length_firstn; lia).
  split.
  - unfold all_bytes in *. rewrite <- (firstn_skipn used bytes) in Hall.
    now apply Forall_app in Hall.
  - exists (firstn left rest). split.
    + rewrite Hfirst. apply Hframe. rewrite Hshort. unfold left.
      apply Nat.Div0.mod_mod.
    + rewrite Hshort. lia.
Qed.

(** The number of bytes used is never more than there are. *)
Lemma inflate_as_used (how : checks) (bytes data : list Z) (used : nat) :
  inflate_as how bytes = Decoded data used -> used <= length bytes.
Proof.
  unfold inflate_as. destruct (forallb is_byteb bytes); [|discriminate].
  destruct (decode_blocks how (S (length bytes * 8)) (bits_of_bytes bytes) [])
    as [[data' rest]| |]; try discriminate.
  intro H. inversion H. lia.
Qed.

(** The case in which all of the input is used. *)
Corollary inflate_as_decoded_all (how : checks) (r : reading)
    (bytes data : list Z) :
  follows how r ->
  inflate_as how bytes = Decoded data (length bytes) -> deflate_as r bytes data.
Proof.
  intros Hfollows H. apply inflate_as_decoded with (r := r) in H;
    [|exact Hfollows].
  now rewrite firstn_all in H.
Qed.

(** ** The theorem for RFC 1951

    The same for [inflate] and [deflate], which are the decoder and the
    relation under the RFC's reading. *)
Theorem inflate_decoded (bytes data : list Z) (used : nat) :
  inflate bytes = Decoded data used ->
  deflate (firstn used bytes) data.
Proof. apply inflate_as_decoded, rfc_checks_follow. Qed.

Lemma inflate_used (bytes data : list Z) (used : nat) :
  inflate bytes = Decoded data used -> used <= length bytes.
Proof. apply inflate_as_used. Qed.

Corollary inflate_decoded_all (bytes data : list Z) :
  inflate bytes = Decoded data (length bytes) -> deflate bytes data.
Proof. apply inflate_as_decoded_all, rfc_checks_follow. Qed.
