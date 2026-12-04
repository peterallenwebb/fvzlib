(** * Deflate: the decoder decodes every stream (Layer 1)

    [DeflateDecodeFacts.v] proves that what the decoder decodes is a
    stream.  This file proves the other direction: the decoder decodes
    every stream.

    The theorem is [inflate_as_complete].  If the bytes are a stream under
    a reading, then the decoder, with checks that accept everything the
    reading does, answers [Decoded] with the data the stream stands for
    and the count of its bytes, whatever bytes follow.

    With the first direction this gives [inflate_as_exactly]: the decoder
    answers [Decoded data used] exactly when the first [used] bytes of the
    input are a stream that stands for [data].  It is stated for the two
    readings as [inflate_exactly] and [zlib_inflate_exactly].

    The proof goes part by part.  For each kind of part of a stream there
    is a theorem of one shape: if the relation of [Deflate.v] says that
    some bits begin with the part, the decoder's reader of that part
    returns it, with the bits that follow.

    - a number: [read_number_complete], [read_numbers_complete];
    - a symbol: [read_symbol_complete].  This is where it matters that the
      codes are prefix codes, which [DeflateCodeFacts.v] proves;
    - a length or a distance with its extra bits: [read_table_complete];
    - a stored block: [decode_stored_complete];
    - the list of code lengths: [read_code_lengths_complete];
    - the head of a dynamic block: [read_dynamic_codes_complete];
    - the compressed data of a block: [decode_compressed_complete];
    - a block, and a series of blocks: [decode_block_body_complete],
      [decode_blocks_complete].

    The last four count their steps, and answer [Bad] if the count runs
    out.  Each theorem shows that the count the decoder gives itself, one
    more than the number of bits, is enough.

    The theorem asks two things beside the stream.  [covers]: the checks
    accept everything the reading does, which is the other half of
    [follows].  [unambiguous]: the reading's codes are prefix codes and
    its table of lengths gives each code one meaning.  Both are proven of
    the RFC's reading and of zlib's.

    What follows from the theorem and is not stated here yet: that a
    stream stands for one sequence of data only, what the answers
    [Invalid] and [Incomplete] say about the bytes, and that each
    difference between the two readings is real.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateCodeFacts DeflateZlib DeflateZlibFacts.
Import ListNotations.

(** ** Lists *)

Lemma firstn_exact {A : Type} (l r : list A) (k : nat) :
  k = length l -> firstn k (l ++ r) = l.
Proof.
  intros ->. induction l as [|x l IH]; [reflexivity|].
  cbn [length app firstn]. now rewrite IH.
Qed.

Lemma skipn_exact {A : Type} (l r : list A) (k : nat) :
  k = length l -> skipn k (l ++ r) = r.
Proof.
  intros ->. induction l as [|x l IH]; [reflexivity|].
  cbn [length app skipn]. exact IH.
Qed.

(** ** Numbers *)

Theorem read_number_complete (width n : nat) (rest : list bool) :
  n < 2 ^ width ->
  read_number width (number_bits width n ++ rest) = Ok (n, rest).
Proof.
  intro H. unfold read_number.
  pose proof (number_bits_length width n) as L.
  destruct (length (number_bits width n ++ rest) <? width) eqn:E.
  - apply Nat.ltb_lt in E. rewrite length_app, L in E. lia.
  - rewrite firstn_exact, skipn_exact by (symmetry; exact L).
    now rewrite value_of_number_bits.
Qed.

Theorem read_numbers_complete (width : nat) (ns : list nat)
    (rest : list bool) :
  Forall (fun n => n < 2 ^ width) ns ->
  read_numbers width (length ns) (flat_map (number_bits width) ns ++ rest)
  = Ok (ns, rest).
Proof.
  induction 1 as [|n ns Hn _ IH]; [reflexivity|].
  cbn [length read_numbers flat_map]. rewrite <- app_assoc.
  rewrite read_number_complete by exact Hn. cbn [bind]. cbv beta iota.
  rewrite IH. reflexivity.
Qed.

(** ** Symbols *)

Lemma starts_with_app (c rest : list bool) : starts_with c (c ++ rest) = true.
Proof.
  induction c as [|b c IH]; [reflexivity|].
  cbn [app starts_with]. now rewrite Bool.eqb_reflx, IH.
Qed.

Lemma code_in_table (lens : list nat) (s : nat) (c : list bool) :
  code lens s = Some c -> In (s, Some c) (code_table lens).
Proof.
  intro H. unfold code_table. apply in_map_iff. exists s.
  split; [now rewrite H|]. apply in_seq.
  apply code_some in H. destruct H as [H _].
  apply symbol_in_list in H. lia.
Qed.

(** If the bits begin with the code of the symbol [s], the decoder reads
    [s].  It takes the first symbol whose code the bits begin with, and by
    [next_symbol_unique] there is no other. *)
Theorem read_symbol_complete (max : nat) (lens : list nat) (s : nat)
    (c rest : list bool) :
  fits max lens ->
  code lens s = Some c ->
  read_symbol (code_table lens) (c ++ rest) = Ok (s, rest).
Proof.
  intros Hfits Hc. unfold read_symbol.
  destruct (find (code_starts (c ++ rest)) (code_table lens))
    as [[s' found]|] eqn:F.
  - apply find_some in F. destruct F as [Hin Hstarts].
    apply code_table_ok in Hin. unfold code_starts in Hstarts.
    cbn [snd] in Hstarts. destruct found as [c'|]; [|discriminate].
    apply starts_with_ok in Hstarts.
    destruct (next_symbol_unique max lens s s' c c' rest
                (skipn (length c') (c ++ rest)) Hfits Hc (eq_sym Hin)
                Hstarts) as [E1 E2].
    subst s'. rewrite <- E2. reflexivity.
  - pose proof (find_none _ _ F (s, Some c) (code_in_table lens s c Hc)) as N.
    unfold code_starts in N. cbn [snd] in N.
    rewrite starts_with_app in N. discriminate.
Qed.

(** ** Lengths and distances *)

(** [rows_found table]: each row of the table is the first with its code.
    So no two rows have the same code. *)
Definition rows_found (table : list (nat * nat * Z * Z)) : Prop :=
  forall row,
    In row table ->
    find (fun r => row_code r =? row_code row) table = Some row.

Definition rows_foundb (table : list (nat * nat * Z * Z)) : bool :=
  forallb (fun row =>
             match find (fun r => row_code r =? row_code row) table with
             | Some r => same_row r row
             | None => false
             end)
          table.

Lemma rows_foundb_ok (table : list (nat * nat * Z * Z)) :
  rows_foundb table = true -> rows_found table.
Proof.
  unfold rows_foundb, rows_found. intros H row Hin.
  rewrite forallb_forall in H. specialize (H row Hin).
  destruct (find (fun r => row_code r =? row_code row) table) as [r|];
    [|discriminate].
  apply same_row_ok in H. now subst r.
Qed.

Lemma length_table_rows : rows_found length_table.
Proof. apply rows_foundb_ok. vm_compute. reflexivity. Qed.

Lemma distance_table_rows : rows_found distance_table.
Proof. apply rows_foundb_ok. vm_compute. reflexivity. Qed.

Lemma zlib_length_table_rows : rows_found zlib_length_table.
Proof. apply rows_foundb_ok. vm_compute. reflexivity. Qed.

(** If the symbol with these extra bits stands for [value] in the table,
    the decoder reads [value]. *)
Theorem read_table_complete (table : list (nat * nat * Z * Z))
    (symbol : nat) (extra_bits : list bool) (value : Z) (rest : list bool) :
  rows_found table ->
  table_value table symbol extra_bits value ->
  read_table table symbol (extra_bits ++ rest) = Ok (value, rest).
Proof.
  intros Hrows [width [first [last [extra [Hin [[Hextra ->] [-> Hlast]]]]]]].
  pose proof (Hrows _ Hin) as F.
  change (row_code (symbol, width, first, last)) with symbol in F.
  unfold read_table. rewrite F.
  rewrite read_number_complete by exact Hextra. cbn [bind]. cbv beta iota zeta.
  apply Z.leb_le in Hlast. rewrite Hlast. reflexivity.
Qed.

(** ** Stored blocks *)

Lemma bytes_of_bits_of_bytes (data : list Z) (rest : list bool) :
  all_bytes data ->
  bytes_of_bits (length data) (bits_of_bytes data ++ rest) = data.
Proof.
  induction data as [|b data IH]; intro H; [reflexivity|].
  inversion H as [|b' data' Hb Hdata]; subst.
  cbn [length bytes_of_bits]. unfold bits_of_bytes. cbn [flat_map].
  rewrite <- app_assoc.
  rewrite firstn_exact, skipn_exact by (now rewrite bits_of_byte_length).
  fold (bits_of_bytes data). rewrite IH by exact Hdata. f_equal.
  unfold bits_of_byte, is_byte in *. rewrite value_of_number_bits.
  - apply Z2Nat.id. lia.
  - change (2 ^ 8) with 256. lia.
Qed.

(** If the bits begin with a stored block, the decoder reads it.  The
    relation lets the bits that are skipped be any number under 8, and
    asks that what follows the block be whole bytes.  The decoder works
    out how many to skip from the number of bits there are.  The two
    agree. *)
Theorem decode_stored_complete (bits : list bool) (data : list Z)
    (rest : list bool) :
  stored bits data rest -> decode_stored bits = Ok (data, rest).
Proof.
  intros [pad data' rest' Hpad Hdiv Hbytes Hlen].
  unfold decode_stored. cbv zeta.
  assert (Hpositive : 0 < 2 ^ 16)
    by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate).
  assert (Hskip :
    length (pad ++ number_bits 16 (length data')
              ++ number_bits 16 (2 ^ 16 - 1 - length data')
              ++ bits_of_bytes data' ++ rest') mod 8 = length pad).
  { rewrite !length_app, !number_bits_length, bits_of_bytes_length.
    destruct Hdiv as [k Hk]. rewrite Hk.
    replace (length pad + (16 + (16 + (8 * length data' + k * 8))))
      with (length pad + (4 + length data' + k) * 8) by lia.
    rewrite Nat.Div0.mod_add. now apply Nat.mod_small. }
  rewrite Hskip, skipn_exact by reflexivity.
  rewrite read_number_complete by exact Hlen. cbn [bind]. cbv beta iota.
  rewrite read_number_complete by lia. cbn [bind]. cbv beta iota.
  rewrite Nat.eqb_refl.
  assert (E : (length (bits_of_bytes data' ++ rest') <? 8 * length data')
              = false).
  { apply Nat.ltb_ge. rewrite length_app, bits_of_bytes_length. lia. }
  rewrite E, bytes_of_bits_of_bytes by exact Hbytes.
  rewrite skipn_exact by (now rewrite bits_of_bytes_length).
  reflexivity.
Qed.

(** ** Checks that accept everything a reading does

    [follows], in [DeflateDecodeFacts.v], says that the checks accept
    nothing that the reading does not.  [covers] is the other half.  With
    both, the checks decide the reading. *)
Definition covers (how : checks) (r : reading) : Prop :=
  (forall lens, is_literal_code r lens -> check_literal_code how lens = true) /\
  (forall lens,
     is_distance_code r lens -> check_distance_code how lens = true) /\
  most_distance_codes r <= distance_code_limit how /\
  length_rows how = length_values r.

Lemma fullb_complete (max : nat) (lens : list nat) :
  full max lens -> fullb max lens = true.
Proof.
  intros [Hall Hspace]. unfold fullb. apply andb_true_intro. split.
  - apply forallb_forall. intros l Hl. rewrite Forall_forall in Hall.
    now apply Nat.leb_le, Hall.
  - now apply Nat.eqb_eq.
Qed.

Lemma no_ones_count (lens : list nat) :
  (forall m, nth m lens 0 = 0) -> count_occ Nat.eq_dec lens 1 = 0.
Proof.
  induction lens as [|l lens IH]; intro H; [reflexivity|].
  cbn [count_occ]. pose proof (H 0) as H0. cbn in H0. subst l.
  destruct (Nat.eq_dec 0 1); [discriminate|].
  apply IH. intro m. apply (H (S m)).
Qed.

Lemma single_code_count (lens : list nat) :
  single_code lens -> count_occ Nat.eq_dec lens 1 = 1.
Proof.
  intros [n [Hn Hothers]]. revert n Hn Hothers.
  induction lens as [|l lens IH]; intros n Hn Hothers.
  - destruct n; discriminate.
  - cbn [count_occ]. destruct n as [|n].
    + cbn in Hn. subst l. destruct (Nat.eq_dec 1 1); [|contradiction].
      f_equal. apply no_ones_count. intro m. apply (Hothers (S m)).
      discriminate.
    + pose proof (Hothers 0 ltac:(discriminate)) as H0. cbn in H0. subst l.
      destruct (Nat.eq_dec 0 1); [discriminate|].
      apply (IH n); [exact Hn|]. intros m Hm. apply (Hothers (S m)). lia.
Qed.

Lemma single_codeb_complete (lens : list nat) :
  single_code lens -> single_codeb lens = true.
Proof.
  intro H. unfold single_codeb. apply andb_true_intro. split.
  - apply Nat.eqb_eq. now apply single_code_count.
  - destruct H as [n [Hn Hothers]]. apply forallb_forall. intros l Hl.
    apply (In_nth _ _ 0) in Hl. destruct Hl as [m [_ <-]].
    apply Nat.leb_le. destruct (Nat.eq_dec m n) as [->|N]; [lia|].
    rewrite (Hothers m N). lia.
Qed.

Lemma no_codeb_complete (lens : list nat) :
  no_code lens -> no_codeb lens = true.
Proof. unfold no_code. intros ->. reflexivity. Qed.

Lemma distance_codeb_complete (lens : list nat) :
  distance_code lens -> distance_codeb lens = true.
Proof.
  unfold distance_codeb. intros [H|[H|H]].
  - now rewrite fullb_complete.
  - rewrite single_codeb_complete by exact H. now rewrite orb_true_r.
  - rewrite no_codeb_complete by exact H. apply orb_true_r.
Qed.

Lemma rfc_checks_cover : covers rfc_checks rfc_1951.
Proof.
  split; [|split; [|split]].
  - intros lens H. now apply fullb_complete.
  - intros lens H. now apply distance_codeb_complete.
  - apply Nat.le_refl.
  - reflexivity.
Qed.

Lemma end_onlyb_complete (lens : list nat) :
  end_only lens -> end_onlyb lens = true.
Proof.
  intro H. unfold end_onlyb. apply andb_true_intro. split.
  - now apply single_codeb_complete, end_only_single.
  - destruct H as [H _]. now apply Nat.eqb_eq.
Qed.

Lemma no_codesb_complete (lens : list nat) :
  no_codes lens -> no_codesb lens = true.
Proof.
  unfold no_codes, no_codesb. intro H. apply forallb_forall. intros l Hl.
  rewrite Forall_forall in H. now apply Nat.eqb_eq, H.
Qed.

Lemma zlib_checks_cover : covers zlib_checks zlib_1_4.
Proof.
  split; [|split; [|split]].
  - intros lens H. change (zlib_literal_code lens) in H.
    change (fullb 15 lens || end_onlyb lens = true).
    destruct H as [H|H].
    + now rewrite fullb_complete.
    + rewrite end_onlyb_complete by exact H. apply orb_true_r.
  - intros lens H. change (zlib_distance_code lens) in H.
    change (fullb 15 lens || single_codeb lens || no_codesb lens = true).
    destruct H as [H|[H|H]].
    + now rewrite fullb_complete.
    + rewrite single_codeb_complete by exact H. now rewrite orb_true_r.
    + rewrite no_codesb_complete by exact H. apply orb_true_r.
  - apply Nat.le_refl.
  - reflexivity.
Qed.

(** ** Readings that are read in only one way

    The theorem needs two things of a reading.  Its codes must fit, so
    that they are prefix codes.  And its table of lengths must give each
    code one row, and no code that is also a literal or the end of a
    block.  Both readings meet this. *)
Definition unambiguous (r : reading) : Prop :=
  (forall lens, is_literal_code r lens -> fits 15 lens) /\
  (forall lens, is_distance_code r lens -> fits 15 lens) /\
  rows_found (length_values r) /\
  Forall (fun row => 256 < row_code row) (length_values r).

Lemma codes_above (table : list (nat * nat * Z * Z)) :
  forallb (fun row => 256 <? row_code row) table = true ->
  Forall (fun row => 256 < row_code row) table.
Proof.
  intro H. apply Forall_forall. intros row Hin.
  rewrite forallb_forall in H. now apply Nat.ltb_lt, H.
Qed.

Lemma rfc_unambiguous : unambiguous rfc_1951.
Proof.
  split; [|split; [|split]].
  - intro lens. apply (proj1 (rfc_codes_fit lens)).
  - intro lens. apply (proj2 (rfc_codes_fit lens)).
  - apply length_table_rows.
  - apply codes_above. vm_compute. reflexivity.
Qed.

Lemma zlib_unambiguous : unambiguous zlib_1_4.
Proof.
  split; [|split; [|split]].
  - intro lens. apply (proj1 (zlib_codes_fit lens)).
  - intro lens. apply (proj2 (zlib_codes_fit lens)).
  - apply zlib_length_table_rows.
  - apply codes_above. vm_compute. reflexivity.
Qed.

Lemma table_symbol_above (table : list (nat * nat * Z * Z)) (s : nat)
    (extra_bits : list bool) (value : Z) :
  Forall (fun row => 256 < row_code row) table ->
  table_value table s extra_bits value -> 256 < s.
Proof.
  intros H [width [first [last [extra [Hin _]]]]].
  rewrite Forall_forall in H. apply (H _ Hin).
Qed.

Lemma code_not_empty (lens : list nat) (s : nat) (c : list bool) :
  code lens s = Some c -> 1 <= length c.
Proof.
  intro H. apply code_length in H. destruct H as [_ Hne].
  destruct c; [contradiction | cbn; lia].
Qed.

(** ** The list of code lengths

    From here on a reader counts its steps.  It is given [fuel], and
    answers [Bad] if that runs out.  Each step but the last reads a code,
    which is at least one bit, so more fuel than there are bits is
    enough. *)

Lemma last_one_app (before : list nat) (previous : nat) :
  last_one (before ++ [previous]) = Some previous.
Proof. unfold last_one. now rewrite rev_app_distr. Qed.

Theorem read_code_lengths_complete (cl : list nat) (total : nat)
    (done : list nat) (bits : list bool) (lens : list nat)
    (rest : list bool) :
  fits 7 cl ->
  code_lengths cl total done bits lens rest ->
  forall fuel,
    length bits < fuel ->
    read_code_lengths fuel (code_table cl) total done bits = Ok (lens, rest).
Proof.
  intro Hfits.
  induction 1 as [done rest Hdone
                 | s c done bits lens rest Hs Hc Hroom _ IH
                 | c extra ebits before previous bits lens rest
                     Hc Hextra Hroom _ IH
                 | c extra ebits done bits lens rest Hc Hextra Hroom _ IH
                 | c extra ebits done bits lens rest Hc Hextra Hroom _ IH];
    intros fuel Hfuel.
  - apply Nat.eqb_eq in Hdone.
    destruct fuel; cbn [read_code_lengths]; now rewrite Hdone.
  - destruct fuel as [|f]; [lia|]. cbn [read_code_lengths].
    assert (E : (length done =? total) = false) by (apply Nat.eqb_neq; lia).
    rewrite E, (read_symbol_complete 7 cl s c bits Hfits Hc).
    cbn [bind]. cbv beta iota.
    apply Nat.leb_le in Hs. rewrite Hs.
    apply Nat.ltb_lt in Hroom. rewrite Hroom.
    apply IH. pose proof (code_not_empty cl s c Hc).
    rewrite length_app in Hfuel. lia.
  - destruct fuel as [|f]; [lia|]. cbn [read_code_lengths].
    assert (E : (length (before ++ [previous]) =? total) = false)
      by (apply Nat.eqb_neq; lia).
    rewrite E, (read_symbol_complete 7 cl 16 c (ebits ++ bits) Hfits Hc).
    cbn [bind]. cbv beta iota.
    change (16 <=? 15) with false. change (16 =? 16) with true.
    cbv beta iota. rewrite last_one_app.
    destruct Hextra as [Hextra ->].
    rewrite read_number_complete by exact Hextra. cbn [bind]. cbv beta iota.
    apply Nat.leb_le in Hroom. rewrite Hroom.
    apply IH. pose proof (code_not_empty cl 16 c Hc).
    rewrite !length_app in Hfuel. lia.
  - destruct fuel as [|f]; [lia|]. cbn [read_code_lengths].
    assert (E : (length done =? total) = false) by (apply Nat.eqb_neq; lia).
    rewrite E, (read_symbol_complete 7 cl 17 c (ebits ++ bits) Hfits Hc).
    cbn [bind]. cbv beta iota.
    change (17 <=? 15) with false. change (17 =? 16) with false.
    change (17 =? 17) with true. cbv beta iota.
    destruct Hextra as [Hextra ->].
    rewrite read_number_complete by exact Hextra. cbn [bind]. cbv beta iota.
    apply Nat.leb_le in Hroom. rewrite Hroom.
    apply IH. pose proof (code_not_empty cl 17 c Hc).
    rewrite !length_app in Hfuel. lia.
  - destruct fuel as [|f]; [lia|]. cbn [read_code_lengths].
    assert (E : (length done =? total) = false) by (apply Nat.eqb_neq; lia).
    rewrite E, (read_symbol_complete 7 cl 18 c (ebits ++ bits) Hfits Hc).
    cbn [bind]. cbv beta iota.
    change (18 <=? 15) with false. change (18 =? 16) with false.
    change (18 =? 17) with false. change (18 =? 18) with true.
    cbv beta iota.
    destruct Hextra as [Hextra ->].
    rewrite read_number_complete by exact Hextra. cbn [bind]. cbv beta iota.
    apply Nat.leb_le in Hroom. rewrite Hroom.
    apply IH. pose proof (code_not_empty cl 18 c Hc).
    rewrite !length_app in Hfuel. lia.
Qed.

(** ** The head of a dynamic block *)

Lemma dynamic_codes_are_codes (r : reading) (bits : list bool)
    (litlen dist : list nat) (rest : list bool) :
  dynamic_codes r bits litlen dist rest ->
  is_literal_code r litlen /\ is_distance_code r dist.
Proof.
  intros [hlit hdist hclen given bits' lens rest' Hlit Hdist Hlimit Hclen
            Hcount Hgiven Hcl Hlens Hlitlen Hdistances].
  now split.
Qed.

Theorem read_dynamic_codes_complete (how : checks) (r : reading)
    (bits : list bool) (litlen dist : list nat) (rest : list bool) :
  covers how r ->
  dynamic_codes r bits litlen dist rest ->
  read_dynamic_codes how bits = Ok (litlen, dist, rest).
Proof.
  intros [Hliteral [Hdistance [Hmost _]]].
  intros [hlit hdist hclen given bits' lens rest' Hlit Hdist Hlimit Hclen
            Hcount Hgiven Hcl Hlens Hlitlen Hdistances].
  unfold read_dynamic_codes.
  rewrite read_number_complete by (change (2 ^ 5) with 32; lia).
  cbn [bind]. cbv beta iota.
  rewrite read_number_complete by exact Hdist. cbn [bind]. cbv beta iota.
  rewrite read_number_complete by exact Hclen. cbn [bind]. cbv beta iota.
  assert (E : (286 <? hlit + 257) || (distance_code_limit how <? hdist + 1)
              = false).
  { apply orb_false_intro; apply Nat.ltb_ge; lia. }
  rewrite E, <- Hcount.
  rewrite read_numbers_complete by exact Hgiven.
  cbn [bind]. cbv beta iota zeta.
  rewrite (fullb_complete 7 _ Hcl).
  rewrite (read_code_lengths_complete _ _ _ _ _ _ (full_fits 7 _ Hcl) Hlens)
    by lia.
  cbn [bind]. cbv beta iota zeta.
  rewrite (Hliteral _ Hlitlen), (Hdistance _ Hdistances). reflexivity.
Qed.

(** ** Compressed data *)

Theorem decode_compressed_complete (how : checks) (r : reading)
    (litlen dist : list nat) (bits : list bool) (out out' : list Z)
    (rest : list bool) :
  fits 15 litlen -> fits 15 dist ->
  length_rows how = length_values r ->
  rows_found (length_values r) ->
  Forall (fun row => 256 < row_code row) (length_values r) ->
  compressed r litlen dist bits out out' rest ->
  forall fuel,
    length bits < fuel ->
    decode_compressed how fuel (code_table litlen) (code_table dist) bits out
    = Ok (out', rest).
Proof.
  intros Hlitlen Hdist Hrows Hfound Habove.
  induction 1 as [c out rest Hc
                 | s c out bits out' rest Hs Hc _ IH
                 | s c lbits len d cd dbits distance out bits out' rest
                     Hc Hlen Hcd Hdistance Hback _ IH];
    intros fuel Hfuel; (destruct fuel as [|f]; [lia|]);
    cbn [decode_compressed].
  - rewrite (read_symbol_complete 15 litlen 256 c rest Hlitlen Hc).
    cbn [bind]. cbv beta iota.
    rewrite Nat.ltb_irrefl, Nat.eqb_refl. reflexivity.
  - rewrite (read_symbol_complete 15 litlen s c bits Hlitlen Hc).
    cbn [bind]. cbv beta iota.
    apply Nat.ltb_lt in Hs. rewrite Hs.
    apply IH. pose proof (code_not_empty litlen s c Hc).
    rewrite length_app in Hfuel. lia.
  - rewrite (read_symbol_complete 15 litlen s c
               (lbits ++ cd ++ dbits ++ bits) Hlitlen Hc).
    cbn [bind]. cbv beta iota.
    pose proof (table_symbol_above _ _ _ _ Habove Hlen) as Hs.
    assert (E1 : (s <? 256) = false) by (apply Nat.ltb_ge; lia).
    assert (E2 : (s =? 256) = false) by (apply Nat.eqb_neq; lia).
    rewrite E1, E2, Hrows.
    rewrite (read_table_complete _ _ _ _ (cd ++ dbits ++ bits) Hfound Hlen).
    cbn [bind]. cbv beta iota.
    rewrite (read_symbol_complete 15 dist d cd (dbits ++ bits) Hdist Hcd).
    cbn [bind]. cbv beta iota.
    rewrite (read_table_complete _ _ _ _ bits distance_table_rows Hdistance).
    cbn [bind]. cbv beta iota.
    apply Z.leb_le in Hback. rewrite Hback.
    apply IH. pose proof (code_not_empty litlen s c Hc).
    rewrite !length_app in Hfuel. lia.
Qed.

(** ** Blocks *)

Lemma fixed_litlen_fits : fits 15 fixed_litlen.
Proof. apply full_fits, fullb_ok. vm_compute. reflexivity. Qed.

Lemma fixed_dist_fits : fits 15 fixed_dist.
Proof. apply full_fits, fullb_ok. vm_compute. reflexivity. Qed.

Theorem decode_block_body_complete (how : checks) (r : reading)
    (btype : nat) (bits : list bool) (out out' : list Z) (rest : list bool) :
  covers how r -> unambiguous r ->
  block_body r btype bits out out' rest ->
  decode_block_body how btype bits out = Ok (out', rest).
Proof.
  intros Hcovers [Hlit [Hdis [Hfound Habove]]].
  pose proof Hcovers as [_ [_ [_ Hrows]]].
  intros [bits' data out0 rest' Hstored
         | bits' out0 out0' rest' Hcompressed
         | bits' litlen dist middle out0 out0' rest' Hcodes Hcompressed];
    cbn [decode_block_body].
  - rewrite (decode_stored_complete _ _ _ Hstored). reflexivity.
  - unfold fixed_litlen_table, fixed_dist_table.
    apply (decode_compressed_complete how r fixed_litlen fixed_dist);
      try assumption; [apply fixed_litlen_fits | apply fixed_dist_fits | lia].
  - rewrite (read_dynamic_codes_complete how r _ _ _ _ Hcovers Hcodes).
    cbn [bind]. cbv beta iota. cbn [fst snd].
    apply dynamic_codes_are_codes in Hcodes. destruct Hcodes as [H1 H2].
    apply (decode_compressed_complete how r litlen dist); try assumption;
      [now apply Hlit | now apply Hdis | lia].
Qed.

Lemma block_type_small (r : reading) (btype : nat) (bits : list bool)
    (out out' : list Z) (rest : list bool) :
  block_body r btype bits out out' rest -> btype < 2 ^ 2.
Proof. intros [| |]; cbn; lia. Qed.

(** Every block has three bits before its body, so more fuel than there
    are bits is enough for a series of blocks too. *)
Theorem decode_blocks_complete (how : checks) (r : reading)
    (bits : list bool) (out out' : list Z) (rest : list bool) :
  covers how r -> unambiguous r ->
  blocks r bits out out' rest ->
  forall fuel,
    length bits < fuel -> decode_blocks how fuel bits out = Ok (out', rest).
Proof.
  intros Hcovers Hun.
  induction 1 as [btype bits out out' rest Hbody
                 | btype bits out middle remaining out' rest Hbody _ IH];
    intros fuel Hfuel; (destruct fuel as [|f]; [cbn in Hfuel; lia|]);
    cbn [decode_blocks].
  - rewrite read_number_complete by (eapply block_type_small; exact Hbody).
    cbn [bind]. cbv beta iota.
    rewrite (decode_block_body_complete how r _ _ _ _ _ Hcovers Hun Hbody).
    reflexivity.
  - rewrite read_number_complete by (eapply block_type_small; exact Hbody).
    cbn [bind]. cbv beta iota.
    rewrite (decode_block_body_complete how r _ _ _ _ _ Hcovers Hun Hbody).
    cbn [bind]. cbv beta iota.
    apply IH. apply block_body_frame in Hbody.
    destruct Hbody as [used [-> _]].
    cbn [length] in Hfuel. rewrite !length_app in Hfuel. lia.
Qed.

(** ** The theorem *)

Lemma is_byteb_complete (z : Z) : is_byte z -> is_byteb z = true.
Proof.
  unfold is_byte, is_byteb. intro H. apply andb_true_intro.
  split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma bits_of_bytes_app (a b : list Z) :
  bits_of_bytes (a ++ b) = bits_of_bytes a ++ bits_of_bytes b.
Proof. unfold bits_of_bytes. apply flat_map_app. Qed.

(** If the bytes are a stream under the reading [r], the decoder with
    checks that accept everything [r] does answers [Decoded], with the
    data the stream stands for, and with the count of the stream's bytes.
    It does so whatever bytes follow the stream. *)
Theorem inflate_as_complete (how : checks) (r : reading)
    (bytes data more : list Z) :
  covers how r -> unambiguous r ->
  deflate_as r bytes data -> all_bytes more ->
  inflate_as how (bytes ++ more) = Decoded data (length bytes).
Proof.
  intros Hcovers Hun [Hbytes [rest [Hblocks Hrest]]] Hmore.
  unfold inflate_as.
  assert (B : forallb is_byteb (bytes ++ more) = true).
  { apply forallb_forall. intros z Hz. apply is_byteb_complete.
    apply in_app_or in Hz. unfold all_bytes in *.
    rewrite Forall_forall in Hbytes, Hmore. destruct Hz; auto. }
  rewrite B.
  apply blocks_frame in Hblocks. destruct Hblocks as [used [Hused Hframe]].
  assert (Hb : blocks r (bits_of_bytes (bytes ++ more)) [] data
                 (rest ++ bits_of_bytes more)).
  { rewrite bits_of_bytes_app, Hused, <- app_assoc. apply Hframe.
    rewrite length_app, bits_of_bytes_length, (Nat.mul_comm 8).
    apply Nat.Div0.mod_add. }
  rewrite (decode_blocks_complete how r _ _ _ _ Hcovers Hun Hb)
    by (rewrite bits_of_bytes_length; lia).
  cbv beta iota. f_equal.
  rewrite !length_app, bits_of_bytes_length, (Nat.mul_comm 8).
  rewrite Nat.div_add by discriminate.
  rewrite (Nat.div_small _ _ Hrest). lia.
Qed.

(** Put with [inflate_as_decoded]: when the checks decide the reading, the
    decoder answers [Decoded data used] exactly when the first [used]
    bytes are a stream that stands for [data]. *)
Theorem inflate_as_exactly (how : checks) (r : reading)
    (bytes data : list Z) (used : nat) :
  follows how r -> covers how r -> unambiguous r ->
  all_bytes bytes ->
  (inflate_as how bytes = Decoded data used <->
   used <= length bytes /\ deflate_as r (firstn used bytes) data).
Proof.
  intros Hfollows Hcovers Hun Hall. split.
  - intro H. split.
    + now apply inflate_as_used in H.
    + now apply inflate_as_decoded with (how := how).
  - intros [Hused H].
    rewrite <- (firstn_skipn used bytes) at 1.
    rewrite (inflate_as_complete how r _ data (skipn used bytes) Hcovers Hun H).
    + f_equal. rewrite length_firstn. lia.
    + unfold all_bytes in *. rewrite <- (firstn_skipn used bytes) in Hall.
      now apply Forall_app in Hall.
Qed.

(** ** The theorem for RFC 1951 *)

(** The decoder decodes every Deflate stream, whatever follows it. *)
Theorem inflate_complete (bytes data more : list Z) :
  deflate bytes data -> all_bytes more ->
  inflate (bytes ++ more) = Decoded data (length bytes).
Proof.
  apply inflate_as_complete; [apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** The decoder answers [Decoded] exactly for the streams of the
    relation: both directions together. *)
Theorem inflate_exactly (bytes data : list Z) (used : nat) :
  all_bytes bytes ->
  (inflate bytes = Decoded data used <->
   used <= length bytes /\ deflate (firstn used bytes) data).
Proof.
  apply inflate_as_exactly;
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** The case in which all of the input is the stream. *)
Corollary inflate_exactly_all (bytes data : list Z) :
  inflate bytes = Decoded data (length bytes) <-> deflate bytes data.
Proof.
  split; [apply inflate_decoded_all|]. intro H.
  rewrite <- (app_nil_r bytes) at 1.
  apply inflate_complete; [exact H | constructor].
Qed.

(** ** The theorem for zlib's reading *)

Theorem zlib_inflate_complete (bytes data more : list Z) :
  zlib_deflate bytes data -> all_bytes more ->
  zlib_inflate (bytes ++ more) = Decoded data (length bytes).
Proof.
  apply inflate_as_complete;
    [apply zlib_checks_cover | apply zlib_unambiguous].
Qed.

Theorem zlib_inflate_exactly (bytes data : list Z) (used : nat) :
  all_bytes bytes ->
  (zlib_inflate bytes = Decoded data used <->
   used <= length bytes /\ zlib_deflate (firstn used bytes) data).
Proof.
  apply inflate_as_exactly;
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
Qed.

Corollary zlib_inflate_exactly_all (bytes data : list Z) :
  zlib_inflate bytes = Decoded data (length bytes) <-> zlib_deflate bytes data.
Proof.
  split; [apply zlib_inflate_decoded_all|]. intro H.
  rewrite <- (app_nil_r bytes) at 1.
  apply zlib_inflate_complete; [exact H | constructor].
Qed.
