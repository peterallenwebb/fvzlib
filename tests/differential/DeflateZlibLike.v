(** * Deflate: a decoder that is lenient where zlib is known to be

    This file is test code.  It is not part of any layer, it is not a
    specification, and nothing is proven from it or about it.

    The reference decoder of [spec/format/DeflateDecode.v] follows RFC
    1951 as the reading notes decided.  zlib 1.4 is known to differ from
    it in four places, the named differences of
    [tests/differential/deflate_cases.txt].  The decoder here is the
    reference decoder with a switch for each of them, and one more for a
    check that zlib makes early.

    It is for exploring.  [tools/explore_deflate.py] gives many inputs to
    zlib and to this decoder.  With every switch on, this decoder is a
    guess at what zlib accepts.  An input on which the guess and zlib
    disagree is a difference that is not yet known, or a mistake here.
    Agreement is evidence that the list of differences is complete.  It
    is not the acceptance set of zlib that the specification of
    Milestone 2 promises, which is to be in Layer 1 with a theorem.

    Only the definitions that a switch reaches are written again.  The
    rest are those of [DeflateDecode.v]. *)

From Stdlib Require Import ZArith List PeanoNat Bool Uint63 PrimString.
From fvzlib.format Require Import Bytes Deflate DeflateDecode.
From fvzlib.tests.differential Require Import Adler32Harness DeflateHarness.
Import ListNotations.

(** ** The switches *)

Record leniency : Type := {
  (** R1a: a literal and length code may be one code of one bit, if it is
      the code for the end of the block. *)
  end_only : bool;
  (** R1b: the lengths of the distance codes may all be zero, however
      many there are. *)
  no_distances : bool;
  (** R2: a dynamic block may declare at most 30 distance codes.  This
      one makes the decoder accept less. *)
  thirty_distances : bool;
  (** R4: length code 284 with all its extra bits set stands for 258. *)
  length_258_twice : bool;
  (** Not a difference in what is decoded: a literal and length code must
      have a code for the end of the block.  Without one the block cannot
      end, and the reference decoder reads on to the end of the input. *)
  end_needed : bool
}.

Definition as_the_rfc : leniency :=
  {| end_only := false; no_distances := false; thirty_distances := false;
     length_258_twice := false; end_needed := false |}.

Definition as_zlib : leniency :=
  {| end_only := true; no_distances := true; thirty_distances := true;
     length_258_twice := true; end_needed := true |}.

(** ** The definitions a switch reaches *)

Definition lengths_for (how : leniency) : list (nat * nat * Z * Z) :=
  if length_258_twice how then
    map (fun row : nat * nat * Z * Z =>
           let '(symbol, width, first, last) := row in
           if symbol =? 284 then (symbol, width, first, 258%Z) else row)
        length_table
  else length_table.

Fixpoint decode_compressed_with (lengths : list (nat * nat * Z * Z))
    (fuel : nat) (litlen dist : list (nat * option (list bool)))
    (bits : list bool) (out : list Z) : result (list Z * list bool) :=
  match fuel with
  | 0 => Bad
  | S f =>
      let* (s, bits1) := read_symbol litlen bits in
      if s <? 256 then
        decode_compressed_with lengths f litlen dist bits1
          (out ++ [Z.of_nat s])
      else if s =? 256 then Ok (out, bits1)
      else
        let* (len, bits2) := read_table lengths s bits1 in
        let* (d, bits3) := read_symbol dist bits2 in
        let* (distance, bits4) := read_table distance_table d bits3 in
        if (distance <=? Z.of_nat (List.length out))%Z then
          decode_compressed_with lengths f litlen dist bits4
            (copy out (Z.to_nat distance) (Z.to_nat len))
        else Bad
  end.

Definition has_end (lens : list nat) : bool := negb (nth 256 lens 0 =? 0).

Definition litlen_code_with (how : leniency) (lens : list nat) : bool :=
  (fullb 15 lens || (end_only how && single_codeb lens && has_end lens))
  && (negb (end_needed how) || has_end lens).

Definition distance_code_with (how : leniency) (lens : list nat) : bool :=
  distance_codeb lens
  || (no_distances how && forallb (fun l => l =? 0) lens).

Definition read_dynamic_codes_with (how : leniency) (bits : list bool)
  : result (list nat * list nat * list bool) :=
  let* (hlit, bits1) := read_number 5 bits in
  let* (hdist, bits2) := read_number 5 bits1 in
  let* (hclen, bits3) := read_number 4 bits2 in
  if (286 <? hlit + 257) || (thirty_distances how && (30 <? hdist + 1))
  then Bad
  else
    let* (given, bits4) := read_numbers 3 (hclen + 4) bits3 in
    let cl := code_length_code given in
    if fullb 7 cl then
      let* (lens, bits5) :=
        read_code_lengths (S (List.length bits4)) (code_table cl)
          (hlit + hdist + 258) [] bits4 in
      let litlen := firstn (hlit + 257) lens in
      let dist := skipn (hlit + 257) lens in
      if litlen_code_with how litlen && distance_code_with how dist
      then Ok (litlen, dist, bits5)
      else Bad
    else Bad.

Definition decode_block_body_with (how : leniency) (btype : nat)
    (bits : list bool) (out : list Z) : result (list Z * list bool) :=
  match btype with
  | 0 =>
      let* (data, rest) := decode_stored bits in
      Ok (out ++ data, rest)
  | 1 =>
      decode_compressed_with (lengths_for how) (S (List.length bits))
        fixed_litlen_table fixed_dist_table bits out
  | 2 =>
      let* (codes, middle) := read_dynamic_codes_with how bits in
      decode_compressed_with (lengths_for how) (S (List.length middle))
        (code_table (fst codes)) (code_table (snd codes)) middle out
  | _ => Bad
  end.

Fixpoint decode_blocks_with (how : leniency) (fuel : nat) (bits : list bool)
    (out : list Z) : result (list Z * list bool) :=
  match fuel with
  | 0 => Bad
  | S f =>
      match bits with
      | [] => Short
      | final :: bits1 =>
          let* (btype, bits2) := read_number 2 bits1 in
          let* (out', rest) := decode_block_body_with how btype bits2 out in
          if final then Ok (out', rest) else decode_blocks_with how f rest out'
      end
  end.

Definition inflate_with (how : leniency) (bytes : list Z) : outcome :=
  if forallb is_byteb bytes then
    match decode_blocks_with how (S (List.length bytes * 8))
            (bits_of_bytes bytes) [] with
    | Ok (data, rest) => Decoded data (List.length bytes - List.length rest / 8)
    | Short => Incomplete
    | Bad => Invalid
    end
  else Invalid.

(** ** Comparing a decoder with what zlib answered

    A case is an input and zlib's answer, as [Decodes] or [Fails].  The
    verdict on a decoder is a number of two digits.  The last digit is
    the decoder's own answer: 0 decoded, 1 invalid, 2 incomplete.  The
    first is 0 if the decoder and zlib agree on whether the input is
    decoded, and to what data from how many bytes, and 1 if they do
    not. *)

Local Open Scope Z_scope.

Definition verdict (decoder : list Z -> outcome) (c : case) : Z :=
  match decoder (bytes_of_hex (fst c)), snd c with
  | Decoded data used, Decodes data' used' =>
      if same data (bytes_of_hex data') && (Z.of_nat used =? used')
      then 0 else 10
  | Decoded _ _, _ => 10
  | Invalid, Decodes _ _ => 11
  | Invalid, _ => 1
  | Incomplete, Decodes _ _ => 12
  | Incomplete, _ => 2
  end.

Definition verdicts (decoder : list Z -> outcome) (cases : list case)
  : list Z := map (verdict decoder) cases.

(** ** The decoder here on a few inputs *)

Local Open Scope pstring_scope.

(** With no switch on it is the reference decoder, on these at least. *)
Example as_the_rfc_example :
  map (fun s => verdict (inflate_with as_the_rfc) (s, Fails))
      ["4b0400"; "07"; "4b"; "4b1cf90000"]
  = map (fun s => verdict inflate (s, Fails))
      ["4b0400"; "07"; "4b"; "4b1cf90000"].
Proof. vm_compute. reflexivity. Qed.

(** The five cases of [deflate_cases.txt] that name a difference, and the
    block with no end.  The first of each pair is the reference decoder's
    answer and the second is this decoder's with every switch on. *)
Definition both (input : string) : Z * Z :=
  (verdict inflate (input, Fails),
   verdict (inflate_with as_zlib) (input, Fails)).

Example length_284_all_bits : both "4b1cf90000" = (1, 10).
Proof. vm_compute. reflexivity. Qed.

Example dynamic_end_only : both "05c0810800000000207feb03" = (1, 10).
Proof. vm_compute. reflexivity. Qed.

Example dynamic_two_distance_lengths_zero :
  both "05c181080000000020d6fd252e04" = (1, 10).
Proof. vm_compute. reflexivity. Qed.

Example dynamic_31_distance_codes :
  both "0dde81000000008020d6fc253e130b" = (10, 1).
Proof. vm_compute. reflexivity. Qed.

Example dynamic_32_distance_codes :
  both "0ddf81000000008020d6fc253e932c" = (10, 1).
Proof. vm_compute. reflexivity. Qed.

Example dynamic_no_end_of_block :
  both "05c081080000000020d6f7974801" = (2, 1).
Proof. vm_compute. reflexivity. Qed.
