(** * Deflate: format specification (Layer 1)

    Source: RFC 1951, "DEFLATE Compressed Data Format Specification version
    1.3", sections 3.1 to 3.2.7.

    This file is trusted reading.  It contains definitions only.  It says
    which sequences of bytes are a Deflate stream, and what data each one
    stands for.  It does not say how to decode one.  [deflate], at the end,
    is the definition the rest lead up to.

    The definitions come in the order of the RFC, and each quotes the
    sentence it formalizes.  A stream is described as the RFC describes it:
    as a sequence of bits.  Each definition of a part of a stream is a
    relation between the bits that are left, what the part stands for, and
    the bits left after it.

    Where the RFC leaves a question open, this file takes the reading
    closest to its text.  [docs/design/deflate-reading-notes.md] lists the
    questions, as R1 to R12.  The comments here name the ones they rest on.

    zlib does not follow the RFC's text in every one of those places.  So
    that what zlib accepts can be said with the same definitions, five of
    them take a [reading], which fixes the four choices on which the two
    differ: [compressed], [dynamic_codes], [block_body], [blocks] and
    [deflate_as].  [rfc_1951] is this file's.  zlib's is in [DeflateZlib.v].

    Not covered: preset dictionaries.

    This file may depend on the Rocq standard library and on [Bytes] only. *)

From Stdlib Require Import ZArith List PeanoNat.
From fvzlib.format Require Import Bytes.
Import ListNotations.

(** ** Bits and bytes (RFC 1951, sections 3.1 and 3.1.1) *)

(** A bit is a [bool].  [true] is 1. *)

(** The [width] low-order bits of a number, least significant first. *)
Definition number_bits (width n : nat) : list bool :=
  map (Nat.testbit n) (seq 0 width).

(** "we number the bits of a byte so that bit 0 is the least-significant
    bit" *)
Definition bits_of_byte (byte : Z) : list bool := number_bits 8 (Z.to_nat byte).

(** "Data elements are packed into bytes in order of increasing bit number
    within the byte, i.e., starting with the least-significant bit of the
    byte."  So a sequence of bytes stands for this sequence of bits. *)
Definition bits_of_bytes (bytes : list Z) : list bool :=
  flat_map bits_of_byte bytes.

(** "Data elements other than Huffman codes are packed starting with the
    least-significant bit of the data element."  [bits] is the number [n],
    written in [width] bits. *)
Definition is_number (width n : nat) (bits : list bool) : Prop :=
  n < 2 ^ width /\ bits = number_bits width n.

(** "Huffman codes are packed starting with the most-significant bit of
    the code."  The bits of the code with numerical value [value] and
    length [len], in the order they appear in a stream. *)
Definition code_bits (len value : nat) : list bool :=
  rev (number_bits len value).

(** ** The code that a list of code lengths stands for (section 3.2.2)

    "we can define the Huffman code for an alphabet just by giving the bit
    lengths of the codes for each symbol of the alphabet in order".

    [lens] is that list.  The symbols are the positions in it, from 0.  The
    RFC gives an algorithm in three steps, and the next three definitions
    are those steps. *)

(** "1) Count the number of codes for each code length.  Let bl_count[N] be
    the number of codes of length N, N >= 1."  Step 2 begins by setting
    [bl_count[0] = 0]. *)
Definition bl_count (lens : list nat) (n : nat) : nat :=
  match n with
  | 0 => 0
  | _ => count_occ Nat.eq_dec lens n
  end.

(** "2) Find the numerical value of the smallest code for each code
    length:

<<
       code = 0;
       bl_count[0] = 0;
       for (bits = 1; bits <= MAX_BITS; bits++) {
           code = (code + bl_count[bits-1]) << 1;
           next_code[bits] = code;
       }
>>
    " *)
Fixpoint next_code (lens : list nat) (bits : nat) : nat :=
  match bits with
  | 0 => 0
  | S b => 2 * (next_code lens b + bl_count lens b)
  end.

(** "3) Assign numerical values to all codes, using consecutive values for
    all codes of the same length with the base values determined at step
    2."  The loop of the RFC gives symbol [n] the value [next_code[len]] and
    then adds one to it.  So symbol [n] gets that base value plus the number
    of symbols before it that have the same length. *)
Definition code_value (lens : list nat) (n : nat) : nat :=
  let len := nth n lens 0 in
  next_code lens len + count_occ Nat.eq_dec (firstn n lens) len.

(** "Codes that are never used (which have a bit length of zero) must not
    be assigned a value."  The code of symbol [n], if it has one. *)
Definition code (lens : list nat) (n : nat) : option (list bool) :=
  match nth n lens 0 with
  | 0 => None
  | len => Some (code_bits len (code_value lens n))
  end.

(** ** Which lists of lengths are a code (reading notes R1 and R3)

    The RFC calls the codes Huffman codes, and defines a Huffman code as an
    optimal prefix code.  One for two or more symbols leaves no code unused.
    Lengths that ask for more codes than exist are not a prefix code at all.

    [space_used max lens] counts how much of the space of codes the lengths
    take up, in units of one code of [max] bits: a code of length [l] takes
    up [2 ^ (max - l)] of them.  The lengths are [full] when none exceeds
    [max] and they take up the whole space, no less and no more. *)
Definition space_used (max : nat) (lens : list nat) : nat :=
  list_sum (map (fun l => match l with 0 => 0 | _ => 2 ^ (max - l) end) lens).

Definition full (max : nat) (lens : list nat) : Prop :=
  Forall (fun l => l <= max) lens /\ space_used max lens = 2 ^ max.

(** The RFC allows a distance code two exceptions, in section 3.2.7.

    "If only one distance code is used, it is encoded using one bit, not
    zero bits; in this case there is a single code length of one, with one
    unused code." *)
Definition single_code (lens : list nat) : Prop :=
  exists n, nth n lens 0 = 1 /\ forall m, m <> n -> nth m lens 0 = 0.

(** "One distance code of zero bits means that there are no distance codes
    used at all (the data is all literals)." *)
Definition no_code (lens : list nat) : Prop := lens = [0].

Definition distance_code (lens : list nat) : Prop :=
  full 15 lens \/ single_code lens \/ no_code lens.

(** ** Lengths and distances (section 3.2.5)

    Each row of a table is a code, its number of extra bits, and the first
    and the last value it stands for.  The rows are the RFC's.

    Reading note R4: code 284 has 5 extra bits and stands for 227 to 257,
    which is 31 values.  The 32nd, with all extra bits set, is given no
    meaning here. *)
Definition length_table : list (nat * nat * Z * Z) :=
  [(257, 0,   3%Z,   3%Z); (258, 0,   4%Z,   4%Z); (259, 0,   5%Z,   5%Z);
   (260, 0,   6%Z,   6%Z); (261, 0,   7%Z,   7%Z); (262, 0,   8%Z,   8%Z);
   (263, 0,   9%Z,   9%Z); (264, 0,  10%Z,  10%Z); (265, 1,  11%Z,  12%Z);
   (266, 1,  13%Z,  14%Z); (267, 1,  15%Z,  16%Z); (268, 1,  17%Z,  18%Z);
   (269, 2,  19%Z,  22%Z); (270, 2,  23%Z,  26%Z); (271, 2,  27%Z,  30%Z);
   (272, 2,  31%Z,  34%Z); (273, 3,  35%Z,  42%Z); (274, 3,  43%Z,  50%Z);
   (275, 3,  51%Z,  58%Z); (276, 3,  59%Z,  66%Z); (277, 4,  67%Z,  82%Z);
   (278, 4,  83%Z,  98%Z); (279, 4,  99%Z, 114%Z); (280, 4, 115%Z, 130%Z);
   (281, 5, 131%Z, 162%Z); (282, 5, 163%Z, 194%Z); (283, 5, 195%Z, 226%Z);
   (284, 5, 227%Z, 257%Z); (285, 0, 258%Z, 258%Z)].

Definition distance_table : list (nat * nat * Z * Z) :=
  [( 0,  0,     1%Z,     1%Z); ( 1,  0,     2%Z,     2%Z);
   ( 2,  0,     3%Z,     3%Z); ( 3,  0,     4%Z,     4%Z);
   ( 4,  1,     5%Z,     6%Z); ( 5,  1,     7%Z,     8%Z);
   ( 6,  2,     9%Z,    12%Z); ( 7,  2,    13%Z,    16%Z);
   ( 8,  3,    17%Z,    24%Z); ( 9,  3,    25%Z,    32%Z);
   (10,  4,    33%Z,    48%Z); (11,  4,    49%Z,    64%Z);
   (12,  5,    65%Z,    96%Z); (13,  5,    97%Z,   128%Z);
   (14,  6,   129%Z,   192%Z); (15,  6,   193%Z,   256%Z);
   (16,  7,   257%Z,   384%Z); (17,  7,   385%Z,   512%Z);
   (18,  8,   513%Z,   768%Z); (19,  8,   769%Z,  1024%Z);
   (20,  9,  1025%Z,  1536%Z); (21,  9,  1537%Z,  2048%Z);
   (22, 10,  2049%Z,  3072%Z); (23, 10,  3073%Z,  4096%Z);
   (24, 11,  4097%Z,  6144%Z); (25, 11,  6145%Z,  8192%Z);
   (26, 12,  8193%Z, 12288%Z); (27, 12, 12289%Z, 16384%Z);
   (28, 13, 16385%Z, 24576%Z); (29, 13, 24577%Z, 32768%Z)].

(** The symbol [symbol], followed by the extra bits [extra_bits], stands
    for [value] in [table].

    Reading note R5: the extra bits are a data element other than a
    Huffman code, so they are a number in the sense of [is_number].  "The
    extra bits should be interpreted as a machine integer stored with the
    most-significant bit first, e.g., bits 1110 represent the value 14" is
    read as saying how the written digits are to be read, not as a second
    rule for packing. *)
Definition table_value (table : list (nat * nat * Z * Z)) (symbol : nat)
    (extra_bits : list bool) (value : Z) : Prop :=
  exists width first last extra,
    In (symbol, width, first, last) table /\
    is_number width extra extra_bits /\
    value = (first + Z.of_nat extra)%Z /\ (value <= last)%Z.

(** ** What a length and distance pair adds to the output (section 3.2.3)

    "move backwards distance bytes in the output stream, and copy length
    bytes from this position to the output stream."

    The bytes are copied one at a time, each from [distance] bytes before
    the end of the output as it then stands.  "the referenced string may
    overlap the current position; for example, if the last 2 bytes decoded
    have values X and Y, a string reference with <length = 5, distance = 2>
    adds X,Y,X,Y,X to the output stream." *)
Fixpoint copy (out : list Z) (distance count : nat) : list Z :=
  match count with
  | 0 => out
  | S c => copy (out ++ [nth (length out - distance) out 0%Z]) distance c
  end.

(** ** Readings

    There are four places where a decoder has to choose and where zlib 1.4
    does not choose as the text of the RFC reads.  A [reading] says what is
    chosen in each.  The definitions below that rest on a choice take one.

    [rfc_1951] is the reading closest to the RFC's text, as reading notes
    R1, R2 and R4 decided.  To read a definition below as the RFC, put
    [full 15], [distance_code], 32 and [length_table] where it uses a
    field of the reading.  Nothing in this file depends on any other
    reading. *)
Record reading : Type := {
  (** Which lists of lengths are a literal and length code. *)
  is_literal_code : list nat -> Prop;
  (** Which lists of lengths are a distance code. *)
  is_distance_code : list nat -> Prop;
  (** The most distance codes that a dynamic block may declare. *)
  most_distance_codes : nat;
  (** The table of lengths. *)
  length_values : list (nat * nat * Z * Z)
}.

Definition rfc_1951 : reading :=
  {| is_literal_code := full 15;
     is_distance_code := distance_code;
     most_distance_codes := 32;
     length_values := length_table |}.

(** ** Compressed data (sections 3.2.3 and 3.2.5)

    [compressed r litlen dist bits out out' rest]: read with the literal
    and length code [litlen] and the distance code [dist], the bits [bits]
    begin with the data of one block, up to and with its end-of-block
    symbol.  [out] is the output before the block and [out'] the output
    after it.  [rest] is the bits that follow.

    "values 0..255 represent literal bytes, the value 256 indicates
    end-of-block, and values 257..285 represent length codes".

    "a distance cannot refer past the beginning of the output stream." *)
Inductive compressed (r : reading) (litlen dist : list nat)
  : list bool -> list Z -> list Z -> list bool -> Prop :=
| end_of_block c out rest :
    code litlen 256 = Some c ->
    compressed r litlen dist (c ++ rest) out out rest
| literal_byte s c out bits out' rest :
    s < 256 ->
    code litlen s = Some c ->
    compressed r litlen dist bits (out ++ [Z.of_nat s]) out' rest ->
    compressed r litlen dist (c ++ bits) out out' rest
| length_and_distance s c lbits len d cd dbits distance out bits out' rest :
    code litlen s = Some c ->
    table_value (length_values r) s lbits len ->
    code dist d = Some cd ->
    table_value distance_table d dbits distance ->
    (distance <= Z.of_nat (length out))%Z ->
    compressed r litlen dist bits
      (copy out (Z.to_nat distance) (Z.to_nat len)) out' rest ->
    compressed r litlen dist (c ++ lbits ++ cd ++ dbits ++ bits) out out' rest.

(** ** Non-compressed blocks (section 3.2.4)

    "Any bits of input up to the next byte boundary are ignored."  The bits
    of a stream are the bits of whole bytes.  So a byte boundary is a place
    after which a multiple of 8 bits remain, and [pad] is the bits ignored.

    "LEN is the number of data bytes in the block.  NLEN is the one's
    complement of LEN."  Both are numbers of 16 bits, least significant
    byte first, which is the order [number_bits] gives.  The one's
    complement of a 16-bit number [n] is [2 ^ 16 - 1 - n].

    Reading note R8: bytes in which NLEN is anything else are not a
    block. *)
Inductive stored : list bool -> list Z -> list bool -> Prop :=
| stored_block pad data rest :
    length pad < 8 ->
    Nat.divide 8 (length rest) ->
    all_bytes data ->
    length data < 2 ^ 16 ->
    stored (pad ++ number_bits 16 (length data)
                ++ number_bits 16 (2 ^ 16 - 1 - length data)
                ++ bits_of_bytes data ++ rest)
           data rest.

(** ** Fixed codes (section 3.2.6)

    "The Huffman code lengths for the literal/length alphabet are:" 8 bits
    for values 0 to 143, 9 bits for 144 to 255, 7 bits for 256 to 279, and
    8 bits for 280 to 287. *)
Definition fixed_litlen : list nat :=
  repeat 8 144 ++ repeat 9 112 ++ repeat 7 24 ++ repeat 8 8.

(** "Distance codes 0-31 are represented by (fixed-length) 5-bit codes".  R12.

    Reading note R7: "Literal/length values 286-287 will never actually
    occur in the compressed data", and "distance codes 30-31 will never
    actually occur".  They have codes, and the tables above give them no
    meaning, so a stream in which one occurs is not a stream. *)
Definition fixed_dist : list nat := repeat 5 32.

(** ** Dynamic codes (section 3.2.7) *)

(** "code lengths for the code length alphabet given just above, in the
    order: 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1,
    15" *)
Definition code_length_order : list nat :=
  [16; 17; 18; 0; 8; 7; 9; 6; 10; 5; 11; 4; 12; 3; 13; 2; 14; 1; 15].

(** The position of [x] in [l], or the length of [l] if it is not there. *)
Fixpoint position (x : nat) (l : list nat) : nat :=
  match l with
  | [] => 0
  | y :: rest => if Nat.eqb x y then 0 else S (position x rest)
  end.

(** The lengths of the code-length code, symbol by symbol, from the
    lengths [given] in the block, which are in the order above.  A symbol
    whose length is not given has length 0: reading note R11. *)
Definition code_length_code (given : list nat) : list nat :=
  map (fun symbol => nth (position symbol code_length_order) given 0)
      (seq 0 19).

(** The code lengths that a run of code-length symbols stands for.

    [code_lengths cl total done bits lens rest]: read with the code-length
    code [cl], and with the lengths [done] already read, the bits [bits]
    begin with the rest of a list of exactly [total] lengths.  [lens] is
    the whole list and [rest] the bits that follow.

<<
       0 - 15: Represent code lengths of 0 - 15
           16: Copy the previous code length 3 - 6 times.
               The next 2 bits indicate repeat length
           17: Repeat a code length of 0 for 3 - 10 times.
               (3 bits of length)
           18: Repeat a code length of 0 for 11 - 138 times
               (7 bits of length)
>>

    These are the RFC's lines without "(0 = 3, ... , 3 = 6)" and its example.
    Note R6: symbol 16 needs a length before it; no repeat may pass [total]. *)
Inductive code_lengths (cl : list nat) (total : nat)
  : list nat -> list bool -> list nat -> list bool -> Prop :=
| lengths_done done rest :
    length done = total ->
    code_lengths cl total done rest done rest
| one_length s c done bits lens rest :
    s <= 15 ->
    code cl s = Some c ->
    length done < total ->
    code_lengths cl total (done ++ [s]) bits lens rest ->
    code_lengths cl total done (c ++ bits) lens rest
| copy_previous c extra ebits before previous bits lens rest :
    code cl 16 = Some c ->
    is_number 2 extra ebits ->
    length (before ++ [previous]) + (3 + extra) <= total ->
    code_lengths cl total
      ((before ++ [previous]) ++ repeat previous (3 + extra)) bits lens rest ->
    code_lengths cl total (before ++ [previous]) (c ++ ebits ++ bits) lens rest
| zeros_short c extra ebits done bits lens rest :
    code cl 17 = Some c ->
    is_number 3 extra ebits ->
    length done + (3 + extra) <= total ->
    code_lengths cl total (done ++ repeat 0 (3 + extra)) bits lens rest ->
    code_lengths cl total done (c ++ ebits ++ bits) lens rest
| zeros_long c extra ebits done bits lens rest :
    code cl 18 = Some c ->
    is_number 7 extra ebits ->
    length done + (11 + extra) <= total ->
    code_lengths cl total (done ++ repeat 0 (11 + extra)) bits lens rest ->
    code_lengths cl total done (c ++ ebits ++ bits) lens rest.

(** The two codes at the head of a dynamic block.  The RFC's lines, cut short:

<<
       5 Bits: HLIT, # of Literal/Length codes - 257 (257 - 286)
       5 Bits: HDIST, # of Distance codes - 1        (1 - 32)
       4 Bits: HCLEN, # of Code Length codes - 4     (4 - 19)
       (HCLEN + 4) x 3 bits: code lengths for the code length alphabet
       HLIT + 257 code lengths for the literal/length alphabet
       HDIST + 1 code lengths for the distance alphabet
>>

    "all code lengths form a single sequence of HLIT + HDIST + 258 values."

    Reading note R2: the ranges are the RFC's.  A block may declare up to
    286 literal and length codes, though the field could say 288.  How
    many distance codes it may declare is for the reading to say: in
    [rfc_1951] it is 32, which is all the field can say.

    Reading note R1: the code-length code is full.  Which lengths are a
    literal and length code, and which a distance code, is for the reading
    to say: in [rfc_1951] the first is full, and the second is full or one
    of the two exceptions. *)
Inductive dynamic_codes (r : reading)
  : list bool -> list nat -> list nat -> list bool -> Prop :=
| dynamic_header hlit hdist hclen given bits lens rest :
    hlit + 257 <= 286 ->
    hdist < 2 ^ 5 ->
    hdist + 1 <= most_distance_codes r ->
    hclen < 2 ^ 4 ->
    length given = hclen + 4 ->
    Forall (fun l => l < 2 ^ 3) given ->
    full 7 (code_length_code given) ->
    code_lengths (code_length_code given) (hlit + hdist + 258) [] bits lens rest ->
    is_literal_code r (firstn (hlit + 257) lens) ->
    is_distance_code r (skipn (hlit + 257) lens) ->
    dynamic_codes r
      (number_bits 5 hlit ++ number_bits 5 hdist ++ number_bits 4 hclen
         ++ flat_map (number_bits 3) given ++ bits)
      (firstn (hlit + 257) lens) (skipn (hlit + 257) lens) rest.

(** ** Blocks (section 3.2.3)

<<
       00 - no compression
       01 - compressed with fixed Huffman codes
       10 - compressed with dynamic Huffman codes
       11 - reserved (error)
>>

    [block_body r btype bits out out' rest]: a block of type [btype],
    after its three header bits.  There is no rule for type 3, so a stream
    that uses it is not a stream. *)
Inductive block_body (r : reading)
  : nat -> list bool -> list Z -> list Z -> list bool -> Prop :=
| stored_body bits data out rest :
    stored bits data rest ->
    block_body r 0 bits out (out ++ data) rest
| fixed_body bits out out' rest :
    compressed r fixed_litlen fixed_dist bits out out' rest ->
    block_body r 1 bits out out' rest
| dynamic_body bits litlen dist middle out out' rest :
    dynamic_codes r bits litlen dist middle ->
    compressed r litlen dist middle out out' rest ->
    block_body r 2 bits out out' rest.

(** "Each block of compressed data begins with 3 header bits containing the
    following data: first bit BFINAL, next 2 bits BTYPE".  "BFINAL is set
    if and only if this is the last block of the data set."  Note R12.

    [blocks r bits out out' rest]: the bits begin with a series of blocks,
    the last of which is the first to have BFINAL set. *)
Inductive blocks (r : reading)
  : list bool -> list Z -> list Z -> list bool -> Prop :=
| last_block btype bits out out' rest :
    block_body r btype bits out out' rest ->
    blocks r (true :: number_bits 2 btype ++ bits) out out' rest
| block_then_more btype bits out middle remaining out' rest :
    block_body r btype bits out middle remaining ->
    blocks r remaining middle out' rest ->
    blocks r (false :: number_bits 2 btype ++ bits) out out' rest.

(** ** A Deflate stream

    [deflate_as r bytes data]: under the reading [r], the bytes are a
    Deflate stream, and it stands for [data].

    Reading note R9: the stream ends in the byte in which its last block
    ends.  The bits of that byte after the block may be anything. *)
Definition deflate_as (r : reading) (bytes data : list Z) : Prop :=
  all_bytes bytes /\
  exists rest, blocks r (bits_of_bytes bytes) [] data rest /\ length rest < 8.

(** [deflate bytes data]: the bytes are a Deflate stream as RFC 1951 has
    it, and it stands for [data]. *)
Definition deflate (bytes data : list Z) : Prop :=
  deflate_as rfc_1951 bytes data.
