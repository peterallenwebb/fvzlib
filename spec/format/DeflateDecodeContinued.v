(** * Deflate: the decoder when more bytes follow (Layer 1)

    The decoder answers [Decoded], [Invalid] or [Incomplete].  This file
    proves that the first two are final: if the decoder gives one of them
    for some bytes, it gives the same answer for those bytes with any
    bytes after them.  Only [Incomplete] can change when more bytes come.

    The theorems are [invalid_kept], [decoded_kept] and, for both,
    [answer_kept].

    That [Decoded] is final follows already from the two directions of
    the theorem about the decoder.  That [Invalid] is final does not.  The
    relation of [Deflate.v] says nothing of bytes that are not a stream,
    so this is proven of the decoder itself, part by part.

    For each reader of a part there is a lemma of one shape, stated with
    [kept].  If the reader answers [Ok] for some bits, it answers [Ok]
    with the same part for those bits with more bits after them, and the
    bits it leaves are the ones it left before with the added ones after
    them.  If it answers [Bad], it answers [Bad].  If it answers [Short],
    nothing is said.

    Three things in the proofs are not routine.

    - A symbol.  The reader takes the first symbol of the table whose
      code the bits begin with.  With more bits, a longer code earlier in
      the table could match.  It does not, because the codes are prefix
      codes: [DeflateCodeFacts.v].  And the reader answers [Bad] only
      when the bits begin with no code and are not the beginning of one,
      which more bits cannot change.
    - A stored block.  The reader skips to a byte boundary, which it
      finds from the number of bits left.  So the lemma holds only when
      the added bits are a whole number of bytes.
    - The readers that count their steps answer [Bad] if the count runs
      out.  The lemmas are for any two counts greater than the number of
      bits, so that a [Bad] is never from the count.

    Two things are asked of the checks.  [follows]: they accept nothing
    that the reading does not.  [unambiguous]: the reading's codes are
    prefix codes.  Both hold of the RFC's reading and of zlib's.

    What follows for streams is in [DeflateStreamFacts.v].

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateCodeFacts DeflateZlib DeflateZlibFacts
  DeflateDecodeComplete.
Import ListNotations.

(** ** What is kept

    [kept more r r']: [r] is what a reader answered for some bits, and
    [r'] what it answered for those bits with [more] after them. *)
Definition kept {A : Type} (more : list bool)
    (r r' : result (A * list bool)) : Prop :=
  match r with
  | Ok (x, rest) => r' = Ok (x, rest ++ more)
  | Short => True
  | Bad => r' = Bad
  end.

(** One step after another.  The second step may be told what the first
    answered. *)
Lemma kept_bind {A B : Type} (more : list bool)
    (r r' : result (A * list bool))
    (f f' : A * list bool -> result (B * list bool)) :
  kept more r r' ->
  (forall x rest, r = Ok (x, rest) ->
     kept more (f (x, rest)) (f' (x, rest ++ more))) ->
  kept more (bind r f) (bind r' f').
Proof.
  intros H Hf. destruct r as [[x rest]| |]; cbn [kept] in H.
  - subst r'. cbn [bind]. now apply Hf.
  - exact I.
  - subst r'. reflexivity.
Qed.

(** ** Numbers *)

Lemma read_number_kept (width : nat) (bits more : list bool) :
  kept more (read_number width bits) (read_number width (bits ++ more)).
Proof.
  unfold read_number. destruct (length bits <? width) eqn:E; [exact I|].
  apply Nat.ltb_ge in E. cbn [kept].
  assert (E' : (length (bits ++ more) <? width) = false)
    by (apply Nat.ltb_ge; rewrite length_app; lia).
  rewrite E', firstn_app, skipn_app.
  replace (width - length bits) with 0 by lia.
  now rewrite firstn_O, skipn_O, app_nil_r.
Qed.

Lemma read_number_shorter (width : nat) (bits : list bool) (n : nat)
    (rest : list bool) :
  read_number width bits = Ok (n, rest) -> length rest <= length bits.
Proof.
  intro H. apply read_number_ok in H. destruct H as [_ ->].
  rewrite length_app. lia.
Qed.

Lemma read_numbers_kept (width count : nat) (bits more : list bool) :
  kept more (read_numbers width count bits)
    (read_numbers width count (bits ++ more)).
Proof.
  revert bits. induction count as [|c IH]; intro bits; cbn [read_numbers];
    [reflexivity|].
  apply kept_bind; [apply read_number_kept|]. intros n bits1 _.
  cbv beta iota.
  apply kept_bind; [apply IH|]. intros ns bits2 _. reflexivity.
Qed.

(** ** Symbols *)

(** If more bits make the bits begin with a code, then the bits began
    with it already, or were the beginning of it. *)
Lemma starts_with_either (c bits more : list bool) :
  starts_with c (bits ++ more) = true ->
  starts_with c bits = true \/ starts_with bits c = true.
Proof.
  revert bits. induction c as [|p c IH]; intros bits H; [now left|].
  destruct bits as [|b bits]; [now right|].
  cbn [app starts_with] in *. apply andb_prop in H. destruct H as [Hp H].
  rewrite Hp. cbn [andb].
  assert (Hb : Bool.eqb b p = true).
  { apply Bool.eqb_prop in Hp. subst b. apply Bool.eqb_reflx. }
  rewrite Hb. cbn [andb]. now apply IH.
Qed.

Lemma starts_with_shorter (bits more c : list bool) :
  starts_with (bits ++ more) c = true -> starts_with bits c = true.
Proof.
  revert c. induction bits as [|b bits IH]; intros c H; [reflexivity|].
  destruct c as [|p c]; cbn [app starts_with] in *; [discriminate|].
  apply andb_prop in H. destruct H as [Hb H]. rewrite Hb. cbn [andb].
  now apply IH.
Qed.

Lemma read_symbol_kept (max : nat) (lens : list nat) (bits more : list bool) :
  fits max lens ->
  kept more (read_symbol (code_table lens) bits)
    (read_symbol (code_table lens) (bits ++ more)).
Proof.
  intro Hfits.
  destruct (read_symbol (code_table lens) bits) as [[s rest]| |] eqn:E;
    cbn [kept]; [| exact I |].
  - apply read_symbol_ok in E. destruct E as [c [Hc ->]].
    rewrite <- app_assoc. now apply read_symbol_complete with (max := max).
  - unfold read_symbol in E |- *.
    destruct (find (code_starts bits) (code_table lens)) as [[s [c|]]|] eqn:F;
      [discriminate | |].
    { apply find_some in F. destruct F as [_ F].
      unfold code_starts in F. cbn [snd] in F. discriminate. }
    destruct (existsb (begins_a_code bits) (code_table lens)) eqn:X;
      [discriminate|].
    assert (N : forall s c, In (s, Some c) (code_table lens) ->
                  starts_with c bits = false /\ starts_with bits c = false).
    { intros s c Hin. split.
      - apply (find_none _ _ F (s, Some c) Hin).
      - destruct (starts_with bits c) eqn:B; [|reflexivity].
        assert (Y : existsb (begins_a_code bits) (code_table lens) = true)
          by (apply existsb_exists; exists (s, Some c); now split).
        congruence. }
    assert (F' : find (code_starts (bits ++ more)) (code_table lens) = None).
    { destruct (find (code_starts (bits ++ more)) (code_table lens))
        as [[s [c|]]|] eqn:F'; [exfalso | exfalso | reflexivity];
        apply find_some in F'; destruct F' as [Hin Hs];
        unfold code_starts in Hs; cbn [snd] in Hs; [|discriminate].
      destruct (N s c Hin) as [N1 N2].
      apply starts_with_either in Hs. destruct Hs; congruence. }
    assert (X' : existsb (begins_a_code (bits ++ more)) (code_table lens)
                 = false).
    { destruct (existsb (begins_a_code (bits ++ more)) (code_table lens))
        eqn:X'; [exfalso | reflexivity].
      apply existsb_exists in X'. destruct X' as [[s [c|]] [Hin Hb]];
        unfold begins_a_code in Hb; cbn [snd] in Hb; [|discriminate].
      destruct (N s c Hin) as [_ N2].
      apply starts_with_shorter in Hb. congruence. }
    now rewrite F', X'.
Qed.

(** A symbol takes at least one bit. *)
Lemma read_symbol_shorter (lens : list nat) (bits : list bool) (s : nat)
    (rest : list bool) :
  read_symbol (code_table lens) bits = Ok (s, rest) ->
  length rest < length bits.
Proof.
  intro H. apply read_symbol_ok in H. destruct H as [c [Hc ->]].
  apply code_not_empty in Hc. rewrite length_app. lia.
Qed.

(** ** Lengths and distances *)

Lemma read_table_kept (table : list (nat * nat * Z * Z)) (symbol : nat)
    (bits more : list bool) :
  kept more (read_table table symbol bits)
    (read_table table symbol (bits ++ more)).
Proof.
  unfold read_table.
  destruct (find (fun row => row_code row =? symbol) table)
    as [[[[code width] first] last]|]; [|reflexivity].
  apply kept_bind; [apply read_number_kept|]. intros extra bits1 _.
  cbv beta iota zeta.
  destruct (first + Z.of_nat extra <=? last)%Z; reflexivity.
Qed.

Lemma read_table_shorter (table : list (nat * nat * Z * Z)) (symbol : nat)
    (bits : list bool) (value : Z) (rest : list bool) :
  read_table table symbol bits = Ok (value, rest) ->
  length rest <= length bits.
Proof.
  intro H. apply read_table_ok in H. destruct H as [extra_bits [_ ->]].
  rewrite length_app. lia.
Qed.

(** ** Compressed data *)

Lemma decode_compressed_kept (how : checks) (litlen dist : list nat)
    (more : list bool) (fuel : nat) :
  fits 15 litlen -> fits 15 dist ->
  forall (fuel' : nat) (bits : list bool) (out : list Z),
    length bits < fuel -> length bits + length more < fuel' ->
    kept more
      (decode_compressed how fuel (code_table litlen) (code_table dist)
         bits out)
      (decode_compressed how fuel' (code_table litlen) (code_table dist)
         (bits ++ more) out).
Proof.
  intros Hlitlen Hdist.
  induction fuel as [|f IH]; intros fuel' bits out Hf Hf'; [lia|].
  destruct fuel' as [|f']; [lia|]. cbn [decode_compressed].
  apply kept_bind; [now apply read_symbol_kept with (max := 15)|].
  intros s bits1 E1. cbv beta iota. apply read_symbol_shorter in E1.
  destruct (s <? 256); [apply IH; lia|].
  destruct (s =? 256); [reflexivity|].
  apply kept_bind; [apply read_table_kept|].
  intros len bits2 E2. cbv beta iota. apply read_table_shorter in E2.
  apply kept_bind; [now apply read_symbol_kept with (max := 15)|].
  intros d bits3 E3. cbv beta iota. apply read_symbol_shorter in E3.
  apply kept_bind; [apply read_table_kept|].
  intros distance bits4 E4. cbv beta iota. apply read_table_shorter in E4.
  destruct (distance <=? Z.of_nat (length out))%Z; [|reflexivity].
  apply IH; lia.
Qed.

(** ** Stored blocks *)

Lemma bytes_of_bits_app (count : nat) (bits more : list bool) :
  8 * count <= length bits ->
  bytes_of_bits count (bits ++ more) = bytes_of_bits count bits.
Proof.
  revert bits. induction count as [|c IH]; intros bits H; [reflexivity|].
  cbn [bytes_of_bits]. rewrite firstn_app, skipn_app.
  replace (8 - length bits) with 0 by lia.
  rewrite firstn_O, skipn_O, app_nil_r. f_equal.
  apply IH. rewrite length_skipn. lia.
Qed.

(** The added bits must be a whole number of bytes: the reader skips to a
    byte boundary, which it finds from the number of bits left. *)
Lemma decode_stored_kept (bits more : list bool) :
  length more mod 8 = 0 ->
  kept more (decode_stored bits) (decode_stored (bits ++ more)).
Proof.
  intro Hmore. unfold decode_stored. cbv zeta.
  assert (E : skipn (length (bits ++ more) mod 8) (bits ++ more)
              = skipn (length bits mod 8) bits ++ more).
  { rewrite length_app, Nat.Div0.add_mod, Hmore, Nat.add_0_r,
      Nat.Div0.mod_mod, skipn_app.
    pose proof (Nat.Div0.mod_le (length bits) 8) as Hle.
    replace (length bits mod 8 - length bits) with 0 by lia.
    now rewrite skipn_O. }
  rewrite E.
  apply kept_bind; [apply read_number_kept|]. intros len bits1 _.
  cbv beta iota.
  apply kept_bind; [apply read_number_kept|]. intros nlen bits2 _.
  cbv beta iota.
  destruct (nlen =? 2 ^ 16 - 1 - len); [|reflexivity].
  destruct (length bits2 <? 8 * len) eqn:L; [exact I|].
  apply Nat.ltb_ge in L. cbn [kept].
  assert (L' : (length (bits2 ++ more) <? 8 * len) = false)
    by (apply Nat.ltb_ge; rewrite length_app; lia).
  rewrite L', bytes_of_bits_app by exact L. rewrite skipn_app.
  replace (8 * len - length bits2) with 0 by lia.
  now rewrite skipn_O.
Qed.

(** ** The head of a dynamic block *)

Lemma read_code_lengths_kept (cl : list nat) (total : nat)
    (more : list bool) (fuel : nat) :
  fits 7 cl ->
  forall (fuel' : nat) (done : list nat) (bits : list bool),
    length bits < fuel -> length bits + length more < fuel' ->
    kept more
      (read_code_lengths fuel (code_table cl) total done bits)
      (read_code_lengths fuel' (code_table cl) total done (bits ++ more)).
Proof.
  intro Hfits.
  induction fuel as [|f IH]; intros fuel' done bits Hf Hf'; [lia|].
  destruct fuel' as [|f']; [lia|]. cbn [read_code_lengths].
  destruct (length done =? total); [reflexivity|].
  apply kept_bind; [now apply read_symbol_kept with (max := 7)|].
  intros s bits1 E1. cbv beta iota. apply read_symbol_shorter in E1.
  destruct (s <=? 15).
  { destruct (length done <? total); [apply IH; lia | reflexivity]. }
  destruct (s =? 16).
  { destruct (last_one done) as [previous|]; [|reflexivity].
    apply kept_bind; [apply read_number_kept|].
    intros extra bits2 E2. cbv beta iota. apply read_number_shorter in E2.
    destruct (length done + (3 + extra) <=? total);
      [apply IH; lia | reflexivity]. }
  destruct (s =? 17).
  { apply kept_bind; [apply read_number_kept|].
    intros extra bits2 E2. cbv beta iota. apply read_number_shorter in E2.
    destruct (length done + (3 + extra) <=? total);
      [apply IH; lia | reflexivity]. }
  destruct (s =? 18); [|reflexivity].
  apply kept_bind; [apply read_number_kept|].
  intros extra bits2 E2. cbv beta iota. apply read_number_shorter in E2.
  destruct (length done + (11 + extra) <=? total);
    [apply IH; lia | reflexivity].
Qed.

Lemma read_dynamic_codes_kept (how : checks) (bits more : list bool) :
  kept more (read_dynamic_codes how bits)
    (read_dynamic_codes how (bits ++ more)).
Proof.
  unfold read_dynamic_codes.
  apply kept_bind; [apply read_number_kept|]. intros hlit bits1 _.
  cbv beta iota.
  apply kept_bind; [apply read_number_kept|]. intros hdist bits2 _.
  cbv beta iota.
  apply kept_bind; [apply read_number_kept|]. intros hclen bits3 _.
  cbv beta iota.
  destruct ((286 <? hlit + 257) || (distance_code_limit how <? hdist + 1));
    [reflexivity|].
  apply kept_bind; [apply read_numbers_kept|]. intros given bits4 _.
  cbv beta iota zeta.
  destruct (fullb 7 (code_length_code given)) eqn:F; [|reflexivity].
  apply kept_bind.
  - apply read_code_lengths_kept;
      [now apply full_fits, fullb_ok | lia | rewrite length_app; lia].
  - intros lens bits5 _. cbv beta iota zeta.
    destruct (check_literal_code how (firstn (hlit + 257) lens)
              && check_distance_code how (skipn (hlit + 257) lens));
      reflexivity.
Qed.

(** ** Blocks *)

Lemma decode_block_body_kept (how : checks) (r : reading) (btype : nat)
    (bits more : list bool) (out : list Z) :
  follows how r -> unambiguous r ->
  length more mod 8 = 0 ->
  kept more (decode_block_body how btype bits out)
    (decode_block_body how btype (bits ++ more) out).
Proof.
  intros Hfollows [Hliteral [Hdistance _]] Hmore.
  destruct btype as [|[|[|btype]]]; cbn [decode_block_body].
  - apply kept_bind; [now apply decode_stored_kept|].
    intros data rest _. reflexivity.
  - apply decode_compressed_kept;
      [apply fixed_litlen_fits | apply fixed_dist_fits | lia
      | rewrite length_app; lia].
  - apply kept_bind; [apply read_dynamic_codes_kept|].
    intros [litlen dist] middle E. cbv beta iota. cbn [fst snd].
    apply (read_dynamic_codes_ok how r) in E; [|exact Hfollows].
    apply dynamic_codes_are_codes in E. destruct E as [Hl Hd].
    apply decode_compressed_kept;
      [now apply Hliteral | now apply Hdistance | lia
      | rewrite length_app; lia].
  - reflexivity.
Qed.

(** A block leaves no more bits than it was given. *)
Lemma decode_block_body_shorter (how : checks) (r : reading) (btype : nat)
    (bits : list bool) (out out' : list Z) (rest : list bool) :
  follows how r ->
  decode_block_body how btype bits out = Ok (out', rest) ->
  length rest <= length bits.
Proof.
  intros Hfollows H.
  apply (decode_block_body_ok how r) in H; [|exact Hfollows].
  apply block_body_frame in H. destruct H as [used [-> _]].
  rewrite length_app. lia.
Qed.

Lemma decode_blocks_kept (how : checks) (r : reading) (more : list bool)
    (fuel : nat) :
  follows how r -> unambiguous r ->
  length more mod 8 = 0 ->
  forall (fuel' : nat) (bits : list bool) (out : list Z),
    length bits < fuel -> length bits + length more < fuel' ->
    kept more (decode_blocks how fuel bits out)
      (decode_blocks how fuel' (bits ++ more) out).
Proof.
  intros Hfollows Hun Hmore.
  induction fuel as [|f IH]; intros fuel' bits out Hf Hf'; [lia|].
  destruct fuel' as [|f']; [lia|]. cbn [decode_blocks].
  destruct bits as [|final bits1]; [exact I|].
  cbn [app length] in *.
  apply kept_bind; [apply read_number_kept|].
  intros btype bits2 E1. cbv beta iota. apply read_number_shorter in E1.
  apply kept_bind; [now apply decode_block_body_kept with (r := r)|].
  intros out' rest E2. cbv beta iota.
  apply (decode_block_body_shorter how r) in E2; [|exact Hfollows].
  destruct final; [reflexivity|].
  apply IH; lia.
Qed.

(** ** The theorems *)

Lemma forallb_is_byteb_app (a b : list Z) :
  forallb is_byteb (a ++ b) = forallb is_byteb a && forallb is_byteb b.
Proof. apply forallb_app. Qed.

(** What the decoder's readers do for the bytes with [more] after them. *)
Lemma decode_bytes_kept (how : checks) (r : reading) (bytes more : list Z) :
  follows how r -> unambiguous r ->
  kept (bits_of_bytes more)
    (decode_blocks how (S (length bytes * 8)) (bits_of_bytes bytes) [])
    (decode_blocks how (S (length (bytes ++ more) * 8))
       (bits_of_bytes (bytes ++ more)) []).
Proof.
  intros Hfollows Hun. rewrite bits_of_bytes_app.
  apply decode_blocks_kept with (r := r); try assumption.
  - rewrite bits_of_bytes_length, Nat.mul_comm. apply Nat.Div0.mod_mul.
  - rewrite bits_of_bytes_length. lia.
  - rewrite !bits_of_bytes_length, length_app. lia.
Qed.

(** If the decoder answers [Invalid], it answers [Invalid] whatever
    follows the bytes.  What follows need not be bytes: the decoder
    answers [Invalid] for anything that is not. *)
Theorem invalid_kept (how : checks) (r : reading) (bytes more : list Z) :
  follows how r -> unambiguous r ->
  inflate_as how bytes = Invalid ->
  inflate_as how (bytes ++ more) = Invalid.
Proof.
  intros Hfollows Hun. unfold inflate_as.
  rewrite forallb_is_byteb_app.
  destruct (forallb is_byteb bytes); [|reflexivity].
  destruct (forallb is_byteb more); [|reflexivity]. cbn [andb].
  pose proof (decode_bytes_kept how r bytes more Hfollows Hun) as K.
  destruct (decode_blocks how (S (length bytes * 8)) (bits_of_bytes bytes) [])
    as [[data rest]| |]; cbn [kept] in K; try discriminate.
  intros _. now rewrite K.
Qed.

(** If the decoder answers [Decoded], it gives the same answer when bytes
    follow. *)
Theorem decoded_kept (how : checks) (r : reading) (bytes more data : list Z)
    (used : nat) :
  follows how r -> unambiguous r ->
  all_bytes more ->
  inflate_as how bytes = Decoded data used ->
  inflate_as how (bytes ++ more) = Decoded data used.
Proof.
  intros Hfollows Hun Hmore. unfold inflate_as.
  rewrite forallb_is_byteb_app.
  destruct (forallb is_byteb bytes); [|discriminate].
  assert (B : forallb is_byteb more = true).
  { apply forallb_forall. intros z Hz. apply is_byteb_complete.
    unfold all_bytes in Hmore. rewrite Forall_forall in Hmore. now apply Hmore. }
  rewrite B. cbn [andb].
  pose proof (decode_bytes_kept how r bytes more Hfollows Hun) as K.
  destruct (decode_blocks how (S (length bytes * 8)) (bits_of_bytes bytes) [])
    as [[data' rest]| |]; cbn [kept] in K; try discriminate.
  intro H.
  assert (Hdata : data' = data) by congruence.
  assert (Hused : length bytes - length rest / 8 = used) by congruence.
  subst data' used. rewrite K. f_equal.
  rewrite !length_app, bits_of_bytes_length, (Nat.mul_comm 8).
  rewrite Nat.div_add by discriminate. lia.
Qed.

(** Both: an answer other than [Incomplete] is final. *)
Theorem answer_kept (how : checks) (r : reading) (bytes more : list Z) :
  follows how r -> unambiguous r ->
  all_bytes more ->
  inflate_as how bytes <> Incomplete ->
  inflate_as how (bytes ++ more) = inflate_as how bytes.
Proof.
  intros Hfollows Hun Hmore Hnot.
  destruct (inflate_as how bytes) as [data used| |] eqn:E.
  - now apply decoded_kept with (r := r).
  - now apply invalid_kept with (r := r).
  - contradiction.
Qed.

(** ** For RFC 1951 and for zlib's reading *)

Theorem inflate_answer_kept (bytes more : list Z) :
  all_bytes more -> inflate bytes <> Incomplete ->
  inflate (bytes ++ more) = inflate bytes.
Proof.
  apply (answer_kept rfc_checks rfc_1951);
    [apply rfc_checks_follow | apply rfc_unambiguous].
Qed.

Theorem zlib_inflate_answer_kept (bytes more : list Z) :
  all_bytes more -> zlib_inflate bytes <> Incomplete ->
  zlib_inflate (bytes ++ more) = zlib_inflate bytes.
Proof.
  apply (answer_kept zlib_checks zlib_1_4);
    [apply zlib_checks_follow | apply zlib_unambiguous].
Qed.
