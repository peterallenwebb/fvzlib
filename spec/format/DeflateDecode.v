(** * Deflate: an executable decoder (Layer 1)

    [Deflate.v] says which bytes are a Deflate stream and what data they
    stand for.  It is a relation and does not compute.  This file is a
    function that takes bytes and computes the data.

    This file is not trusted reading.  What is claimed of a stream is
    stated with the relation.  [DeflateDecodeFacts.v] proves that whatever
    this decoder returns as decoded, the relation holds of it.

    The decoder follows the relation rule for rule, and was written to be
    proven against it, not to be fast.  In one place it does not compute
    as the relation's definitions do: the table of codes, [code_table].

    The relation takes a [reading], which fixes four choices.  The decoder
    takes the same four in a form it can compute with, which is [checks].
    [inflate] is the decoder with the checks of the RFC's reading.

    It answers in one of three ways.

    - [Decoded data used]: the first [used] bytes of the input are a
      stream that stands for [data].
    - [Invalid]: something in the bytes read is not as the format
      requires.
    - [Incomplete]: the input ended before the stream did, and nothing
      wrong was found in the bytes that were there.

    What is proven of the answers:

    - For bytes, it answers [Decoded data used] exactly when the first
      [used] bytes are a stream that stands for [data].  One direction
      is in [DeflateDecodeFacts.v] and the other in
      [DeflateDecodeComplete.v].  So the other two answers both say that
      no beginning of the input is a stream.
    - [Decoded] and [Invalid] are final: the decoder gives the same
      answer when bytes are added.  This is in
      [DeflateDecodeContinued.v].
    - So if the answer is [Invalid], no stream begins with the input.
      And every beginning of a stream, short of the whole, is answered
      [Incomplete].  Both are in [DeflateStreamFacts.v].

    [Incomplete] is not meant to say that the input could be continued
    into a stream, and it does not: [DeflateDecodeTests.v] has three
    inputs that are answered [Incomplete] and are proven to begin no
    stream.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool.
From fvzlib.format Require Import Bytes Deflate.
Import ListNotations.

(** ** Results of reading a part of a stream

    [Ok x]: the part was read, and stands for [x].  [Short]: the bits ran
    out.  [Bad]: the bits are not as the format requires. *)
Inductive result (A : Type) : Type :=
| Ok (x : A)
| Short
| Bad.
Arguments Ok {A} x.
Arguments Short {A}.
Arguments Bad {A}.

Definition bind {A B : Type} (r : result A) (f : A -> result B) : result B :=
  match r with
  | Ok x => f x
  | Short => Short
  | Bad => Bad
  end.

Notation "'let*' x ':=' r 'in' k" := (bind r (fun x => k))
  (at level 200, x pattern, r at level 100, k at level 200, right associativity).

(** ** Numbers *)

(** The number that bits stand for, least significant bit first. *)
Fixpoint value_of (bits : list bool) : nat :=
  match bits with
  | [] => 0
  | b :: rest => 2 * value_of rest + Nat.b2n b
  end.

(** Read a number of [width] bits. *)
Definition read_number (width : nat) (bits : list bool)
  : result (nat * list bool) :=
  if length bits <? width then Short
  else Ok (value_of (firstn width bits), skipn width bits).

(** Read [count] numbers of [width] bits each. *)
Fixpoint read_numbers (width count : nat) (bits : list bool)
  : result (list nat * list bool) :=
  match count with
  | 0 => Ok ([], bits)
  | S c =>
      let* (n, bits1) := read_number width bits in
      let* (ns, bits2) := read_numbers width c bits1 in
      Ok (n :: ns, bits2)
  end.

(** ** Symbols *)

(** Is [prefix] the beginning of [bits]? *)
Fixpoint starts_with (prefix bits : list bool) : bool :=
  match prefix, bits with
  | [], _ => true
  | _ :: _, [] => false
  | p :: prefix', b :: bits' => Bool.eqb p b && starts_with prefix' bits'
  end.

(** Every symbol of a code with its code, computed once for a block.

    The table is what [Deflate.code] gives each symbol:
    [code_table_is] in [DeflateDecodeFacts.v] proves that.  It is not
    computed by calling [Deflate.code].  That function works with natural
    numbers, which are held as a count, and the value of a code of 15
    bits can be 32,767.  Here the values are binary numbers, and the
    smallest code of each length is worked out once for the table and not
    again for every symbol. *)

(** [next_code] of [Deflate.v], as a binary number. *)
Fixpoint next_code_N (lens : list nat) (bits : nat) : N :=
  match bits with
  | 0 => 0%N
  | S b => (2 * (next_code_N lens b + N.of_nat (bl_count lens b)))%N
  end.

(** [code_bits] of [Deflate.v], for a value that is a binary number. *)
Definition code_bits_N (len : nat) (value : N) : list bool :=
  rev (map (fun i => N.testbit value (N.of_nat i)) (seq 0 len)).

Definition code_table (lens : list nat) : list (nat * option (list bool)) :=
  let starts := map (next_code_N lens) (seq 0 (S (list_max lens))) in
  map (fun s =>
         (s, match nth s lens 0 with
             | 0 => None
             | len =>
                 Some (code_bits_N len
                         (nth len starts 0%N
                          + N.of_nat (count_occ Nat.eq_dec (firstn s lens)
                                        len)))
             end))
      (seq 0 (length lens)).

Definition code_starts (bits : list bool) (entry : nat * option (list bool))
  : bool :=
  match snd entry with
  | Some c => starts_with c bits
  | None => false
  end.

(** Could [bits], which hold no whole code, be the beginning of one? *)
Definition begins_a_code (bits : list bool) (entry : nat * option (list bool))
  : bool :=
  match snd entry with
  | Some c => starts_with bits c
  | None => false
  end.

(** Read one symbol: the first symbol whose code the bits begin with. *)
Definition read_symbol (table : list (nat * option (list bool)))
    (bits : list bool) : result (nat * list bool) :=
  match find (code_starts bits) table with
  | Some (s, Some c) => Ok (s, skipn (length c) bits)
  | Some (_, None) => Bad
  | None => if existsb (begins_a_code bits) table then Short else Bad
  end.

(** ** Lengths and distances *)

Definition row_code (row : nat * nat * Z * Z) : nat := fst (fst (fst row)).

(** Read the extra bits of [symbol] and give the value it stands for. *)
Definition read_table (table : list (nat * nat * Z * Z)) (symbol : nat)
    (bits : list bool) : result (Z * list bool) :=
  match find (fun row => row_code row =? symbol) table with
  | None => Bad
  | Some (_, width, first, last) =>
      let* (extra, bits1) := read_number width bits in
      let value := (first + Z.of_nat extra)%Z in
      if (value <=? last)%Z then Ok (value, bits1) else Bad
  end.

(** ** The four choices of a reading

    The fields are those of [reading] in [Deflate.v], in the same order:
    which lists of lengths are a literal and length code, which are a
    distance code, the most distance codes a dynamic block may declare,
    and the table of lengths.  The first two are functions here, where
    the reading has properties. *)
Record checks : Type := {
  check_literal_code : list nat -> bool;
  check_distance_code : list nat -> bool;
  distance_code_limit : nat;
  length_rows : list (nat * nat * Z * Z)
}.

(** ** Compressed data

    [fuel] bounds the number of symbols read.  Every symbol uses at least
    one bit, so one more than the number of bits is always enough.  That
    is proven in [DeflateDecodeComplete.v]. *)
Fixpoint decode_compressed (how : checks) (fuel : nat)
    (litlen dist : list (nat * option (list bool)))
    (bits : list bool) (out : list Z) : result (list Z * list bool) :=
  match fuel with
  | 0 => Bad
  | S f =>
      let* (s, bits1) := read_symbol litlen bits in
      if s <? 256 then
        decode_compressed how f litlen dist bits1 (out ++ [Z.of_nat s])
      else if s =? 256 then Ok (out, bits1)
      else
        let* (len, bits2) := read_table (length_rows how) s bits1 in
        let* (d, bits3) := read_symbol dist bits2 in
        let* (distance, bits4) := read_table distance_table d bits3 in
        if (distance <=? Z.of_nat (length out))%Z then
          decode_compressed how f litlen dist bits4
            (copy out (Z.to_nat distance) (Z.to_nat len))
        else Bad
  end.

(** ** Stored blocks *)

(** The bytes that [count] groups of 8 bits stand for. *)
Fixpoint bytes_of_bits (count : nat) (bits : list bool) : list Z :=
  match count with
  | 0 => []
  | S c => Z.of_nat (value_of (firstn 8 bits)) :: bytes_of_bits c (skipn 8 bits)
  end.

Definition decode_stored (bits : list bool) : result (list Z * list bool) :=
  let aligned := skipn (length bits mod 8) bits in
  let* (len, bits1) := read_number 16 aligned in
  let* (nlen, bits2) := read_number 16 bits1 in
  if nlen =? 2 ^ 16 - 1 - len then
    if length bits2 <? 8 * len then Short
    else Ok (bytes_of_bits len bits2, skipn (8 * len) bits2)
  else Bad.

(** ** Which lists of lengths are a code *)

Definition fullb (max : nat) (lens : list nat) : bool :=
  forallb (fun l => l <=? max) lens && (space_used max lens =? 2 ^ max).

Definition single_codeb (lens : list nat) : bool :=
  (count_occ Nat.eq_dec lens 1 =? 1) && forallb (fun l => l <=? 1) lens.

Definition no_codeb (lens : list nat) : bool :=
  match lens with
  | [0] => true
  | _ => false
  end.

Definition distance_codeb (lens : list nat) : bool :=
  fullb 15 lens || single_codeb lens || no_codeb lens.

(** The checks of the reading [rfc_1951]. *)
Definition rfc_checks : checks :=
  {| check_literal_code := fullb 15;
     check_distance_code := distance_codeb;
     distance_code_limit := 32;
     length_rows := length_table |}.

(** ** The head of a dynamic block *)

(** The last element of a list, if it has one. *)
Definition last_one (l : list nat) : option nat :=
  match rev l with
  | [] => None
  | x :: _ => Some x
  end.

(** Read code lengths until there are [total] of them.  [fuel] bounds the
    number of symbols read. *)
Fixpoint read_code_lengths (fuel : nat) (cl : list (nat * option (list bool)))
    (total : nat) (done : list nat) (bits : list bool)
  : result (list nat * list bool) :=
  if length done =? total then Ok (done, bits)
  else
    match fuel with
    | 0 => Bad
    | S f =>
        let* (s, bits1) := read_symbol cl bits in
        if s <=? 15 then
          if length done <? total
          then read_code_lengths f cl total (done ++ [s]) bits1
          else Bad
        else if s =? 16 then
          match last_one done with
          | None => Bad
          | Some previous =>
              let* (extra, bits2) := read_number 2 bits1 in
              if length done + (3 + extra) <=? total
              then read_code_lengths f cl total
                     (done ++ repeat previous (3 + extra)) bits2
              else Bad
          end
        else if s =? 17 then
          let* (extra, bits2) := read_number 3 bits1 in
          if length done + (3 + extra) <=? total
          then read_code_lengths f cl total (done ++ repeat 0 (3 + extra)) bits2
          else Bad
        else if s =? 18 then
          let* (extra, bits2) := read_number 7 bits1 in
          if length done + (11 + extra) <=? total
          then read_code_lengths f cl total (done ++ repeat 0 (11 + extra)) bits2
          else Bad
        else Bad
    end.

(** Read the two codes at the head of a dynamic block: the lengths of the
    literal and length code, and those of the distance code. *)
Definition read_dynamic_codes (how : checks) (bits : list bool)
  : result (list nat * list nat * list bool) :=
  let* (hlit, bits1) := read_number 5 bits in
  let* (hdist, bits2) := read_number 5 bits1 in
  let* (hclen, bits3) := read_number 4 bits2 in
  if (286 <? hlit + 257) || (distance_code_limit how <? hdist + 1) then Bad
  else
    let* (given, bits4) := read_numbers 3 (hclen + 4) bits3 in
    let cl := code_length_code given in
    if fullb 7 cl then
      let* (lens, bits5) :=
        read_code_lengths (S (length bits4)) (code_table cl)
          (hlit + hdist + 258) [] bits4 in
      let litlen := firstn (hlit + 257) lens in
      let dist := skipn (hlit + 257) lens in
      if check_literal_code how litlen && check_distance_code how dist
      then Ok (litlen, dist, bits5)
      else Bad
    else Bad.

(** ** Blocks *)

(** The tables of the fixed codes.  They are given names so that Rocq
    works each out once, and not again for every block that uses them. *)
Definition fixed_litlen_table : list (nat * option (list bool)) :=
  code_table fixed_litlen.

Definition fixed_dist_table : list (nat * option (list bool)) :=
  code_table fixed_dist.

Definition decode_block_body (how : checks) (btype : nat) (bits : list bool)
    (out : list Z) : result (list Z * list bool) :=
  match btype with
  | 0 =>
      let* (data, rest) := decode_stored bits in
      Ok (out ++ data, rest)
  | 1 =>
      decode_compressed how (S (length bits))
        fixed_litlen_table fixed_dist_table bits out
  | 2 =>
      let* (codes, middle) := read_dynamic_codes how bits in
      decode_compressed how (S (length middle))
        (code_table (fst codes)) (code_table (snd codes)) middle out
  | _ => Bad
  end.

(** [fuel] bounds the number of blocks.  Every block uses at least three
    bits, so the number of bits is enough.  This too is proven in
    [DeflateDecodeComplete.v]. *)
Fixpoint decode_blocks (how : checks) (fuel : nat) (bits : list bool)
    (out : list Z) : result (list Z * list bool) :=
  match fuel with
  | 0 => Bad
  | S f =>
      match bits with
      | [] => Short
      | final :: bits1 =>
          let* (btype, bits2) := read_number 2 bits1 in
          let* (out', rest) := decode_block_body how btype bits2 out in
          if final then Ok (out', rest) else decode_blocks how f rest out'
      end
  end.

(** ** The decoder *)

Inductive outcome : Type :=
| Decoded (data : list Z) (used : nat)
| Invalid
| Incomplete.

Definition is_byteb (z : Z) : bool := ((0 <=? z) && (z <? 256))%Z.

(** Decode a Deflate stream at the beginning of [bytes], with the checks
    [how].  [used] is the number of bytes the stream takes up, counting
    the byte in which it ends as a whole byte. *)
Definition inflate_as (how : checks) (bytes : list Z) : outcome :=
  if forallb is_byteb bytes then
    match decode_blocks how (S (length bytes * 8)) (bits_of_bytes bytes) [] with
    | Ok (data, rest) => Decoded data (length bytes - length rest / 8)
    | Short => Incomplete
    | Bad => Invalid
    end
  else Invalid.

(** The decoder for Deflate as RFC 1951 has it. *)
Definition inflate (bytes : list Z) : outcome := inflate_as rfc_checks bytes.
