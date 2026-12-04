(** * Deflate: the codes are prefix codes, on examples (Layer 1)

    [DeflateCodeFacts.v] proves that the codes a list of lengths stands
    for are prefix codes, if the lengths ask for no more codes than there
    are.  This file looks at particular lists of lengths.  Rocq checks
    each example when it compiles the file.

    Some examples compute what the theorem says, on a code of the format,
    without using the theorem.  Others show what happens when its
    condition does not hold.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool.
From fvzlib.format Require Import Bytes Deflate DeflateTests DeflateDecode
  DeflateCodeFacts.
Import ListNotations.

(** Does the code of some symbol begin the code of another?  Computed by
    trying every pair of symbols. *)
Definition some_code_begins_another (lens : list nat) : bool :=
  let table := code_table lens in
  existsb (fun a =>
    existsb (fun b =>
      negb (fst a =? fst b) &&
      match snd a, snd b with
      | Some ca, Some cb => starts_with ca cb
      | _, _ => false
      end) table) table.

(** ** Codes of the format, tried pair by pair *)

(** The fixed literal and length code: 288 symbols, 82,944 pairs. *)
Example fixed_litlen_is_prefix_free :
  some_code_begins_another fixed_litlen = false.
Proof. vm_compute. reflexivity. Qed.

Example fixed_dist_is_prefix_free :
  some_code_begins_another fixed_dist = false.
Proof. vm_compute. reflexivity. Qed.

(** The example of section 3.2.2 of the RFC. *)
Example example_is_prefix_free :
  some_code_begins_another example_lengths = false.
Proof. vm_compute. reflexivity. Qed.

(** ** The same from the theorem *)

Example fixed_litlen_from_theorem (a b : nat) (ca cb more : list bool) :
  code fixed_litlen a = Some ca -> code fixed_litlen b = Some cb ->
  cb = ca ++ more -> a = b.
Proof. apply (prefix_free 15), full_fits, fixed_litlen_full. Qed.

(** ** Lengths that take up less than the whole space

    They fit, so the theorem holds of them.  Three codes of two bits take
    up three quarters of the space, and leave one code of four unused. *)
Example three_of_four_space : space_used 15 [2; 2; 2] = 3 * 2 ^ 13.
Proof. reflexivity. Qed.

Example three_of_four_is_prefix_free :
  some_code_begins_another [2; 2; 2] = false.
Proof. vm_compute. reflexivity. Qed.

(** ** Lengths that ask for more codes than there are

    Reading note R1.  Three codes of one bit, where there are two.  The
    algorithm of the RFC gives the first and the third symbol the same
    code, so the theorem's condition is needed. *)
Example three_of_two_does_not_fit : space_used 15 [1; 1; 1] = 3 * 2 ^ 14.
Proof. reflexivity. Qed.

Example three_of_two_share_a_code :
  code [1; 1; 1] 0 = Some [false] /\ code [1; 1; 1] 1 = Some [true] /\
  code [1; 1; 1] 2 = Some [false].
Proof. vm_compute. repeat split. Qed.

Example three_of_two_is_not_prefix_free :
  some_code_begins_another [1; 1; 1] = true.
Proof. vm_compute. reflexivity. Qed.

(** Lengths (1, 2, 2, 2): the last symbol's value does not fit in its two
    bits, and its code comes out the same as the first of the two-bit
    codes. *)
Example four_overfull :
  map (code [1; 2; 2; 2]) [0; 1; 2; 3]
  = [Some [false]; Some [true; false]; Some [true; true];
     Some [false; false]].
Proof. vm_compute. reflexivity. Qed.

Example four_overfull_is_not_prefix_free :
  some_code_begins_another [1; 2; 2; 2] = true.
Proof. vm_compute. reflexivity. Qed.
