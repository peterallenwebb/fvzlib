(** * Deflate: tests for the format specification (Layer 1)

    Each line is checked when this file is compiled.

    Most of these are the RFC's own examples, computed from the definitions
    of [Deflate.v].  They test the parts of the specification that compute:
    how bits are packed, how code lengths give codes, the two fixed codes,
    the tables, and copying.

    The specification as a whole is a relation and does not compute.  Three
    examples at the end show that it holds of particular streams, by giving
    the derivation.  Checking it against many streams waits for the
    decoder. *)

From Stdlib Require Import ZArith List String Ascii PeanoNat Lia.
From fvzlib.format Require Import Bytes Deflate.
Import ListNotations.

(** Bits written as a string of 0s and 1s, in the order they are read. *)
Fixpoint bits (s : string) : list bool :=
  match s with
  | EmptyString => []
  | String c rest => Ascii.eqb c "1" :: bits rest
  end.

(** ** Bits and bytes (section 3.1) *)

(** Bit 0 is read first.  The byte 8 is written 00001000 with its most
    significant bit on the left, so its bits are read in the opposite
    order. *)
Example bits_of_8 : bits_of_byte 8 = bits "00010000".
Proof. reflexivity. Qed.

(** "the decimal number 520 is stored as" the bytes 8 and 2. *)
Example number_520 : bits_of_bytes [8; 2]%Z = number_bits 16 520.
Proof. reflexivity. Qed.

(** ** Codes from code lengths (section 3.2.2) *)

(** "A 10, B 0, C 110, D 111", for "the sequence of bit lengths
    (2, 1, 3, 3)". *)
Example code_abcd :
  map (code [2; 1; 3; 3]) (seq 0 4)
  = map Some [bits "10"; bits "0"; bits "110"; bits "111"].
Proof. reflexivity. Qed.

(** "Consider the alphabet ABCDEFGH, with bit lengths (3, 3, 3, 3, 3, 2, 4,
    4)." *)
Definition example_lengths : list nat := [3; 3; 3; 3; 3; 2; 4; 4].

(** "After step 1, we have:" 1 code of length 2, 5 of length 3, 2 of
    length 4. *)
Example example_step_1 : map (bl_count example_lengths) [2; 3; 4] = [1; 5; 2].
Proof. reflexivity. Qed.

(** "Step 2 computes the following next_code values:" 0, 0, 2, 14. *)
Example example_step_2 :
  map (next_code example_lengths) [1; 2; 3; 4] = [0; 0; 2; 14].
Proof. reflexivity. Qed.

(** "Step 3 produces the following code values:" *)
Example example_step_3 :
  map (code example_lengths) (seq 0 8)
  = map Some [bits "010"; bits "011"; bits "100"; bits "101"; bits "110";
              bits "00"; bits "1110"; bits "1111"].
Proof. reflexivity. Qed.

(** A symbol of length zero has no code, and neither has a symbol past the
    end of the list. *)
Example no_code_for_length_zero :
  map (code [1; 0; 1]) (seq 0 4) = [Some (bits "0"); None; Some (bits "1"); None].
Proof. reflexivity. Qed.

(** ** Full codes (reading note R1) *)

Example example_is_full : space_used 4 example_lengths = 2 ^ 4.
Proof. reflexivity. Qed.

(** One code of one bit leaves half the space unused. *)
Example one_bit_is_not_full : space_used 15 [1] = 2 ^ 14.
Proof. reflexivity. Qed.

(** Three codes of one bit ask for more than there is. *)
Example three_one_bit_codes_overfull : space_used 15 [1; 1; 1] = 3 * 2 ^ 14.
Proof. reflexivity. Qed.

(** ** The fixed codes (section 3.2.6) *)

(** The first and last code of each row of the RFC's table. *)
Example fixed_codes :
  map (code fixed_litlen) [0; 143; 144; 255; 256; 279; 280; 287]
  = map Some [bits "00110000"; bits "10111111"; bits "110010000";
              bits "111111111"; bits "0000000"; bits "0010111";
              bits "11000000"; bits "11000111"].
Proof. reflexivity. Qed.

Example fixed_litlen_has_288 : List.length fixed_litlen = 288.
Proof. reflexivity. Qed.

Lemma all_at_most max lens :
  forallb (fun l => l <=? max) lens = true -> Forall (fun l => l <= max) lens.
Proof.
  intros H. apply Forall_forall. intros l Hin.
  rewrite forallb_forall in H. apply Nat.leb_le. auto.
Qed.

Example fixed_litlen_full : full 15 fixed_litlen.
Proof. split; [apply all_at_most |]; reflexivity. Qed.

(** Thirty-two codes of five bits. *)
Example fixed_dist_full : full 15 fixed_dist.
Proof. split; [apply all_at_most |]; reflexivity. Qed.

Example fixed_dist_codes :
  map (code fixed_dist) [0; 1; 31]
  = map Some [bits "00000"; bits "00001"; bits "11111"].
Proof. reflexivity. Qed.

(** ** The tables (section 3.2.5) *)

(** Does a row stand for as many values as its extra bits can say? *)
Definition row_uses_all_extra_bits (row : nat * nat * Z * Z) : bool :=
  let '(_, width, first, last) := row in
  (last - first + 1 =? 2 ^ Z.of_nat width)%Z.

(** Every row of the table of lengths does, apart from the row for code
    284, which stands for 31 values with 5 extra bits.  That is reading
    note R4. *)
Example length_rows :
  map row_uses_all_extra_bits length_table = repeat true 27 ++ [false; true].
Proof. reflexivity. Qed.

Example distance_rows :
  forallb row_uses_all_extra_bits distance_table = true.
Proof. reflexivity. Qed.

(** The rows follow one another with no gap. *)
Fixpoint rows_follow (start : Z) (rows : list (nat * nat * Z * Z)) : option Z :=
  match rows with
  | [] => Some start
  | (_, _, first, last) :: rest =>
      if (first =? start)%Z then rows_follow (last + 1) rest else None
  end.

(** The codes of the table of lengths are 257 to 285 in order, and the
    lengths are 3 to 258 with no gap. *)
Example length_table_codes :
  map (fun row => fst (fst (fst row))) length_table = seq 257 29.
Proof. reflexivity. Qed.

Example length_table_covers : rows_follow 3 length_table = Some 259%Z.
Proof. reflexivity. Qed.

(** The codes of the table of distances are 0 to 29 in order, and the
    distances are 1 to 32768 with no gap. *)
Example distance_table_codes :
  map (fun row => fst (fst (fst row))) distance_table = seq 0 30.
Proof. reflexivity. Qed.

Example distance_table_covers : rows_follow 1 distance_table = Some 32769%Z.
Proof. reflexivity. Qed.

(** ** Copying (section 3.2.3) *)

(** "if the last 2 bytes decoded have values X and Y, a string reference
    with <length = 5, distance = 2> adds X,Y,X,Y,X to the output stream."
    Here X is 88 and Y is 89. *)
Example copy_overlap :
  copy [88; 89]%Z 2 5 = [88; 89; 88; 89; 88; 89; 88]%Z.
Proof. reflexivity. Qed.

(** ** The code-length code (section 3.2.7) *)

(** The order names each of the 19 symbols once. *)
Example order_names_every_symbol :
  List.length code_length_order = 19 /\
  forallb (fun s => existsb (Nat.eqb s) code_length_order) (seq 0 19) = true.
Proof. split; reflexivity. Qed.

(** Four lengths are for the symbols 16, 17, 18 and 0, in that order. *)
Example four_lengths_given :
  code_length_code [1; 2; 3; 4] = [4] ++ repeat 0 15 ++ [1; 2; 3].
Proof. reflexivity. Qed.

(** ** Derivations

    The specification is a relation.  To show that it holds of a stream is
    to give the derivation, rule by rule.  These are small enough to do by
    hand.  The three streams were produced by a zlib, and the same zlib
    decodes each to the data shown. *)

(** "Codes 8, 16 (+2 bits 11), 16 (+2 bits 10) will expand to 12 code
    lengths of 8 (1 + 6 + 5)".  The code-length code here gives the symbols
    8 and 16 one bit each, so 8 is the code 0 and 16 is the code 1. *)
Definition eight_and_sixteen : list nat := code_length_code [1; 0; 0; 0; 1].

Example eight_and_sixteen_codes :
  code eight_and_sixteen 8 = Some (bits "0") /\
  code eight_and_sixteen 16 = Some (bits "1").
Proof. split; reflexivity. Qed.

Example repeat_example :
  code_lengths eight_and_sixteen 12 []
    (bits "0" ++ bits "1" ++ number_bits 2 3 ++ bits "1" ++ number_bits 2 2 ++ [])
    (repeat 8 12) [].
Proof.
  apply (one_length _ _ 8 (bits "0") [] _ _ _); [lia | reflexivity | simpl; lia |].
  apply (copy_previous _ _ (bits "1") 3 (number_bits 2 3) [] 8 _ _ _);
    [reflexivity | split; [simpl; lia | reflexivity] | simpl; lia |].
  apply (copy_previous _ _ (bits "1") 2 (number_bits 2 2) (repeat 8 6) 8 _ _ _);
    [reflexivity | split; [simpl; lia | reflexivity] | simpl; lia |].
  apply (lengths_done _ _ (repeat 8 12) []). reflexivity.
Qed.

Lemma bytes_ok l :
  forallb (fun z => (0 <=? z)%Z && (z <? 256)%Z)%bool l = true -> all_bytes l.
Proof.
  intros H. apply Forall_forall. intros z Hin.
  rewrite forallb_forall in H. specialize (H z Hin).
  apply andb_prop in H. destruct H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. split; assumption.
Qed.

(** The shortest stream there is: one stored block that holds no data.
    The first byte is the bit BFINAL, the two bits of BTYPE, and five bits
    that are ignored.  LEN is 0 and NLEN is all ones. *)
Example stream_of_nothing : deflate [1; 0; 0; 255; 255]%Z [].
Proof.
  split; [apply bytes_ok; reflexivity |].
  exists []. split; [| simpl; lia].
  change (bits_of_bytes [1; 0; 0; 255; 255]%Z) with
    (true :: number_bits 2 0 ++
       (repeat false 5 ++ number_bits 16 (List.length (@nil Z))
          ++ number_bits 16 (2 ^ 16 - 1 - List.length (@nil Z))
          ++ bits_of_bytes [] ++ [])).
  apply last_block. apply (stored_body _ _ [] [] []). apply stored_block.
  - simpl. lia.
  - exists 0. reflexivity.
  - constructor.
  - apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. discriminate.
Qed.

(** One fixed block holding the one byte 97, the letter a.  After the
    three header bits come the code of the literal 97 and the code of the
    end of the block.  Six bits of the last byte are left over. *)
Example stream_of_one_byte : deflate [75; 4; 0]%Z [97]%Z.
Proof.
  split; [apply bytes_ok; reflexivity |].
  exists (repeat false 6). split; [| simpl; lia].
  change (bits_of_bytes [75; 4; 0]%Z) with
    (true :: number_bits 2 1 ++
       (bits "10010001" ++ (bits "0000000" ++ repeat false 6))).
  apply last_block. apply fixed_body.
  apply (literal_byte _ _ _ 97 (bits "10010001") [] _ [97%Z] _);
    [lia | reflexivity |].
  apply (end_of_block _ _ _ (bits "0000000") [97%Z] _). reflexivity.
Qed.

(** One fixed block holding ten bytes 97.  Two literals, then a length of
    8 at a distance of 1, which copies the byte before it eight times. *)
Example stream_of_ten_bytes :
  deflate [75; 76; 132; 1; 0]%Z (repeat 97%Z 10).
Proof.
  split; [apply bytes_ok; reflexivity |].
  exists [false; false]. split; [| simpl; lia].
  change (bits_of_bytes [75; 76; 132; 1; 0]%Z) with
    (true :: number_bits 2 1 ++
       (bits "10010001" ++ (bits "10010001" ++
          (bits "0000110" ++ [] ++ bits "00000" ++ [] ++
             (bits "0000000" ++ [false; false]))))).
  apply last_block. apply fixed_body.
  apply (literal_byte _ _ _ 97 (bits "10010001") [] _ (repeat 97%Z 10) _);
    [lia | reflexivity |].
  apply (literal_byte _ _ _ 97 (bits "10010001") [97%Z] _ (repeat 97%Z 10) _);
    [lia | reflexivity |].
  apply (length_and_distance _ _ _ 262 (bits "0000110") [] 8%Z 0 (bits "00000")
           [] 1%Z [97; 97]%Z _ (repeat 97%Z 10) _).
  - reflexivity.
  - exists 0, 8%Z, 8%Z, 0. repeat split; try (simpl; lia). simpl. tauto.
  - reflexivity.
  - exists 0, 1%Z, 1%Z, 0. repeat split; try (simpl; lia). simpl. tauto.
  - simpl. lia.
  - apply (end_of_block _ _ _ (bits "0000000") (repeat 97%Z 10) _). reflexivity.
Qed.
