(** * Deflate: the decoder reads every part of a stream (Layer 1)

    [DeflateDecodeFacts.v] proves that what the decoder decodes is a
    stream.  This file is toward the other direction: that the decoder
    decodes every stream.  It is not there yet.

    What is here is about the parts a stream is made of.  For each kind of
    part there is a theorem of one shape: if the relation of [Deflate.v]
    says that some bits begin with the part, then the decoder's reader of
    that part returns it, with the bits that follow.

    - a number: [read_number_complete], [read_numbers_complete];
    - a symbol: [read_symbol_complete].  This is where it matters that the
      codes are prefix codes, which [DeflateCodeFacts.v] proves;
    - a length or a distance with its extra bits: [read_table_complete];
    - a stored block: [decode_stored_complete].

    So each of these parts is read in only one way.

    What is not proven here, and is still to come:

    - the same for the list of code lengths, the head of a dynamic block,
      the compressed data of a block, and a series of blocks;
    - that the decoder's counts of steps are enough;
    - the theorem itself.

    [covers] is the property of the checks that the theorem will need
    beside [follows]: that they accept everything a reading does.  It is
    proven of the checks of both readings.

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
