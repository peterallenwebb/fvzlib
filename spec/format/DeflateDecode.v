(** * Deflate: an executable decoder (Layer 1)

    [Deflate.v] says which bytes are a Deflate stream and what data they
    stand for.  It is a relation and does not compute.  This file is a
    function that takes bytes and computes the data.

    This file is not trusted reading.  What is claimed of a stream is
    stated with the relation.  [DeflateDecodeFacts.v] proves that whatever
    this decoder returns as decoded, the relation holds of it.

    The decoder follows the relation rule for rule, and was written to be
    proven against it, not to be fast.

    It answers in one of three ways.

    - [Decoded data used]: the first [used] bytes of the input are a
      stream that stands for [data].
    - [Invalid]: something in the bytes read is not as the format
      requires.
    - [Incomplete]: the input ended before the stream did, and nothing
      wrong was found in the bytes that were there.

    What is proven so far is about the first answer only.  In particular
    nothing yet says that an input answered [Invalid] is not a stream.

    [Incomplete] is not meant to say that the input could be continued
    into a stream, and it does not: [DeflateDecodeTests.v] has three
    inputs that begin no stream and are answered [Incomplete].  What is
    meant, and not proven yet, is that every beginning of a stream, short
    of the whole, is answered [Incomplete].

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

(** Every symbol of a code with its code, computed once for a block. *)
Definition code_table (lens : list nat) : list (nat * option (list bool)) :=
  map (fun s => (s, code lens s)) (seq 0 (length lens)).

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

(** ** Compressed data

    [fuel] bounds the number of symbols read.  Every symbol uses at least
    one bit, so one more than the number of bits should always be enough.
    That it is enough is not proven yet.  If it were not, the decoder
    would answer [Invalid] for a stream, which the theorem about decoded
    answers does not rule out. *)
Fixpoint decode_compressed (fuel : nat)
    (litlen dist : list (nat * option (list bool)))
    (bits : list bool) (out : list Z) : result (list Z * list bool) :=
  match fuel with
  | 0 => Bad
  | S f =>
      let* (s, bits1) := read_symbol litlen bits in
      if s <? 256 then
        decode_compressed f litlen dist bits1 (out ++ [Z.of_nat s])
      else if s =? 256 then Ok (out, bits1)
      else
        let* (len, bits2) := read_table length_table s bits1 in
        let* (d, bits3) := read_symbol dist bits2 in
        let* (distance, bits4) := read_table distance_table d bits3 in
        if (distance <=? Z.of_nat (length out))%Z then
          decode_compressed f litlen dist bits4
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
Definition read_dynamic_codes (bits : list bool)
  : result (list nat * list nat * list bool) :=
  let* (hlit, bits1) := read_number 5 bits in
  let* (hdist, bits2) := read_number 5 bits1 in
  let* (hclen, bits3) := read_number 4 bits2 in
  if 286 <? hlit + 257 then Bad
  else
    let* (given, bits4) := read_numbers 3 (hclen + 4) bits3 in
    let cl := code_length_code given in
    if fullb 7 cl then
      let* (lens, bits5) :=
        read_code_lengths (S (length bits4)) (code_table cl)
          (hlit + hdist + 258) [] bits4 in
      let litlen := firstn (hlit + 257) lens in
      let dist := skipn (hlit + 257) lens in
      if fullb 15 litlen && distance_codeb dist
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

Definition decode_block_body (btype : nat) (bits : list bool) (out : list Z)
  : result (list Z * list bool) :=
  match btype with
  | 0 =>
      let* (data, rest) := decode_stored bits in
      Ok (out ++ data, rest)
  | 1 =>
      decode_compressed (S (length bits))
        fixed_litlen_table fixed_dist_table bits out
  | 2 =>
      let* (codes, middle) := read_dynamic_codes bits in
      decode_compressed (S (length middle))
        (code_table (fst codes)) (code_table (snd codes)) middle out
  | _ => Bad
  end.

(** [fuel] bounds the number of blocks.  Every block uses at least three
    bits, so the number of bits should be enough.  This too is not proven
    yet. *)
Fixpoint decode_blocks (fuel : nat) (bits : list bool) (out : list Z)
  : result (list Z * list bool) :=
  match fuel with
  | 0 => Bad
  | S f =>
      match bits with
      | [] => Short
      | final :: bits1 =>
          let* (btype, bits2) := read_number 2 bits1 in
          let* (out', rest) := decode_block_body btype bits2 out in
          if final then Ok (out', rest) else decode_blocks f rest out'
      end
  end.

(** ** The decoder *)

Inductive outcome : Type :=
| Decoded (data : list Z) (used : nat)
| Invalid
| Incomplete.

Definition is_byteb (z : Z) : bool := ((0 <=? z) && (z <? 256))%Z.

(** Decode a Deflate stream at the beginning of [bytes].  [used] is the
    number of bytes the stream takes up, counting the byte in which it
    ends as a whole byte. *)
Definition inflate (bytes : list Z) : outcome :=
  if forallb is_byteb bytes then
    match decode_blocks (S (length bytes * 8)) (bits_of_bytes bytes) [] with
    | Ok (data, rest) => Decoded data (length bytes - length rest / 8)
    | Short => Incomplete
    | Bad => Invalid
    end
  else Invalid.
