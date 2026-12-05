(** * The zlib stream: the decoders against zlib, case by case

    This file is test code.  It is not part of any layer and nothing is
    proven from it.

    [tools/zlib_differential.py] gives a fixed set of inputs to the real
    zlib, through [inflate] and through [uncompress], and to the OCaml
    program that Rocq extracts from the two decoders.  It requires of the
    program's answers that they are what each case expects, and that
    under zlib's reading they are what zlib answers.  Then it writes
    generated files with each input and the exact answer the program
    printed.  There are two lists and a table.

    - [cases]: what the program printed for the decoder of the RFCs'
      reading, [decode_zlib].
    - [zlib_cases]: what it printed for the decoder of zlib's reading,
      [decode_zlib_1_4].
    - [table]: what zlib answered for each of the 65,536 pairs of header
      bytes, with the same few bytes after each.  Both decoders must
      answer the same as zlib for every pair.

    A generated file then states

      Example all_agree : failures cases = [].
      Example zlib_reading_agrees :
        failures_with decode_zlib_1_4 zlib_cases = [].
      Example headers_agree : header_failures decode_zlib table = [].
      Example zlib_reading_headers_agree :
        header_failures decode_zlib_1_4 table = [].

    and proves each with [vm_cast_no_check (eq_refl (@nil Z))].  So Rocq
    itself runs the decoders on each input, and checks that each gives
    the answer the extracted program gave, and the answer zlib gave for
    each header.  The evaluation is done by Rocq's virtual machine when
    the kernel checks the proof at [Qed].  The extracted program is not
    relied on: an answer of its own that the Rocq decoder does not give
    fails the check.

    The inputs are held in primitive strings, as in [Adler32Harness.v],
    whose reader of hexadecimal is used here. *)

From Stdlib Require Import ZArith List Uint63 PrimString.
From fvzlib.format Require Import Bytes Deflate DeflateDecode ZlibStream
  ZlibDecode ZlibDecodeFacts.
From fvzlib.tests.differential Require Import Adler32Harness.
Import ListNotations.
Local Open Scope Z_scope.

(** ** What a case asks of the decoder *)

Inductive wanted : Type :=
| Decodes (data : string) (used : Z)
    (** [Zlib_decoded], with this data, written in hexadecimal, and this
        many bytes of input used *)
| Asks (id : Z)
    (** [Needs_dictionary], with this identifier *)
| Stops     (** [Zlib_incomplete] *)
| Rejects   (** [Zlib_invalid] *)
| Fails.    (** [Zlib_invalid] or [Zlib_incomplete], either *)

(** An input, written in hexadecimal, and what is wanted. *)
Definition case : Type := string * wanted.

Fixpoint same (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && same a' b'
  | _, _ => false
  end.

Definition meets_with (decoder : list Z -> zlib_outcome) (c : case) : bool :=
  match decoder (bytes_of_hex (fst c)), snd c with
  | Zlib_decoded data used, Decodes data' used' =>
      same data (bytes_of_hex data') && (Z.of_nat used =? used')
  | Needs_dictionary id, Asks id' => id =? id'
  | Zlib_incomplete, Stops => true
  | Zlib_incomplete, Fails => true
  | Zlib_invalid, Rejects => true
  | Zlib_invalid, Fails => true
  | _, _ => false
  end.

Definition meets (c : case) : bool := meets_with decode_zlib c.

(** The positions, counted from 0, of the cases that are not met. *)
Fixpoint failures_from (decoder : list Z -> zlib_outcome) (position : Z)
    (cases : list case) : list Z :=
  match cases with
  | [] => []
  | c :: rest =>
      if meets_with decoder c then failures_from decoder (position + 1) rest
      else position :: failures_from decoder (position + 1) rest
  end.

Definition failures_with (decoder : list Z -> zlib_outcome)
    (cases : list case) : list Z := failures_from decoder 0 cases.

Definition failures (cases : list case) : list Z :=
  failures_with decode_zlib cases.

(** ** What the decoder answers

    For the report, and to tell [Zlib_invalid] from [Zlib_incomplete]
    where a case accepts either: 0 for [Zlib_decoded], 1 for
    [Zlib_invalid], 2 for [Zlib_incomplete], 3 for [Needs_dictionary]. *)
Definition answer (c : case) : Z :=
  match decode_zlib (bytes_of_hex (fst c)) with
  | Zlib_decoded _ _ => 0
  | Zlib_invalid => 1
  | Zlib_incomplete => 2
  | Needs_dictionary _ => 3
  end.

Definition answers (cases : list case) : list Z := map answer cases.

(** ** Every header

    There are 65,536 pairs of bytes.  Each is given to a decoder with the
    same six bytes after it: a Deflate stream of two bytes that stands for
    no data, and the Adler-32 of no data.  So a pair that is a header with
    FDICT clear begins a stream of eight bytes that stands for nothing.
    For a pair that is a header with FDICT set, the first four of the six
    are the identifier of a dictionary. *)

Definition after_header : list Z := [3; 0; 0; 0; 0; 1].

(** The identifier that the first four bytes of [after_header] stand
    for. *)
Definition identifier : Z := 50331648.

(** What a decoder answers for one pair: 0 if it decodes the eight bytes
    to no data, 1 if it answers invalid, 3 if it asks for the dictionary
    [identifier], and 4 for anything else. *)
Definition header_answer (decoder : list Z -> zlib_outcome) (cmf flg : Z)
  : Z :=
  match decoder ([cmf; flg] ++ after_header) with
  | Zlib_decoded [] used => if Nat.eqb used 8 then 0 else 4
  | Zlib_decoded _ _ => 4
  | Zlib_invalid => 1
  | Zlib_incomplete => 4
  | Needs_dictionary id => if id =? identifier then 3 else 4
  end.

Definition byte_values : list Z := map Z.of_nat (seq 0 256).

(** The answers for every pair, in the order of CMF * 256 + FLG. *)
Definition header_answers (decoder : list Z -> zlib_outcome) : list Z :=
  flat_map (fun cmf => map (header_answer decoder cmf) byte_values)
    byte_values.

(** The [count] digits of [s] that end just before position [i], put in
    front of [acc]. *)
Fixpoint digits_before (s : string) (count : nat) (i : int) (acc : list Z)
    : list Z :=
  match count with
  | O => acc
  | S n =>
      let j := (i - 1)%uint63 in
      digits_before s n j ((Uint63.to_Z (get s j) - 48) :: acc)
  end.

(** The digits of a string, each as a number. *)
Definition digits (s : string) : list Z :=
  let count := PrimString.length s in
  digits_before s (Z.to_nat (Uint63.to_Z count)) count [].

(** The positions at which two lists differ, counted from [position].  If
    one is longer, the first position the other does not have. *)
Fixpoint differing (position : Z) (a b : list Z) : list Z :=
  match a, b with
  | [], [] => []
  | x :: a', y :: b' =>
      if x =? y then differing (position + 1) a' b'
      else position :: differing (position + 1) a' b'
  | _, _ => [position]
  end.

(** The pairs, each as CMF * 256 + FLG, for which the decoder does not
    answer what the table has. *)
Definition header_failures (decoder : list Z -> zlib_outcome)
    (table : string) : list Z :=
  differing 0 (header_answers decoder) (digits table).

(** ** The harness on a few cases *)

Local Open Scope pstring_scope.

Example meets_decoded :
  meets ("789c4b040000620062", Decodes "61" 9) = true.
Proof. vm_compute. reflexivity. Qed.

Example meets_bytes_after :
  meets ("789c4b040000620062010203", Decodes "61" 9) = true.
Proof. vm_compute. reflexivity. Qed.

Example other_data_is_not_met :
  meets ("789c4b040000620062", Decodes "62" 9) = false.
Proof. vm_compute. reflexivity. Qed.

Example other_count_is_not_met :
  meets ("789c4b040000620062", Decodes "61" 8) = false.
Proof. vm_compute. reflexivity. Qed.

Example decoded_does_not_fail :
  meets ("789c4b040000620062", Fails) = false.
Proof. vm_compute. reflexivity. Qed.

(** A wrong checksum. *)
Example meets_invalid :
  meets ("789c4b040000620063", Rejects) = true /\
  meets ("789c4b040000620063", Fails) = true /\
  meets ("789c4b040000620063", Stops) = false /\
  meets ("789c4b040000620063", Decodes "61" 9) = false.
Proof. vm_compute. repeat split. Qed.

Example meets_incomplete :
  meets ("789c4b0400006200", Stops) = true /\
  meets ("789c4b0400006200", Fails) = true /\
  meets ("789c4b0400006200", Rejects) = false /\
  meets ("", Stops) = true.
Proof. vm_compute. repeat split. Qed.

Example meets_dictionary :
  meets ("78bb01020304", Asks 16909060) = true /\
  meets ("78bb01020304", Asks 16909061) = false /\
  meets ("78bb01020304", Fails) = false /\
  meets ("789c4b040000620062", Asks 16909060) = false.
Proof. vm_compute. repeat split. Qed.

Example failures_example :
  failures [("789c4b040000620062", Decodes "61" 9); ("789d", Stops);
            ("78", Stops); ("78", Rejects)] = [1; 3].
Proof. vm_compute. reflexivity. Qed.

Example answers_example :
  answers [("789c4b040000620062", Fails); ("789d", Fails); ("78", Fails);
           ("78bb01020304", Fails)] = [0; 1; 2; 3].
Proof. vm_compute. reflexivity. Qed.

(** Length code 284 with all its extra bits set, in a zlib stream: the two
    decoders differ, and each list is about one of them. *)
Example failures_with_example :
  failures [("789c4b1cf90000", Rejects)] = [] /\
  failures_with decode_zlib_1_4 [("789c4b1cf90000", Rejects)] = [0].
Proof. vm_compute. split; reflexivity. Qed.

Example digits_example : digits "0131" = [0; 1; 3; 1]%Z.
Proof. vm_compute. reflexivity. Qed.

Example differing_example :
  differing 0 [0; 1; 3; 1] [0; 3; 3; 0] = [1; 3]%Z /\
  differing 0 [0; 1] [0; 1; 1] = [2]%Z /\
  differing 0 [0; 1] [0; 1] = []%Z.
Proof. vm_compute. repeat split. Qed.

(** The header 120, 156 is the pair 30876, and 120, 187, with FDICT set,
    is 30907.  120, 157 fails the check. *)
Example header_answer_example :
  header_answer decode_zlib 120 156 = 0%Z /\
  header_answer decode_zlib 120 157 = 1%Z /\
  header_answer decode_zlib 120 187 = 3%Z.
Proof. vm_compute. repeat split. Qed.

Example header_answers_count :
  Z.of_nat (List.length (header_answers decode_zlib)) = 65536%Z.
Proof. vm_compute. reflexivity. Qed.
