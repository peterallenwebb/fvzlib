(** * The four bytes of the lengths of a stored block

    After its header, a stored block has two numbers of 16 bits, each
    least significant byte first: the length, and its one's complement.
    [inflate] pulls the four bytes into the bit buffer, checks that the
    second number is the complement of the first, and stores the length.

    Here is what the buffer holds after each byte, and the facts that the
    check and the stored length rest on.

    The facts about a byte at a place that is a variable are proven by
    cases on the place: there are four.  The fact about the complement is
    proven by a check of all 65536 pairs of bytes. *)

Require Import VST.floyd.proofauto.
Require Import Bits.

(** ** The four bytes, and what the buffer holds after [j] of them *)
Definition lens (l0 l1 n0 n1 : Z) : list Z := [l0; l1; n0; n1].
Definition pulled (l0 l1 n0 n1 j : Z) : Z :=
  if Z.eqb j 0 then 0
  else if Z.eqb j 1 then l0
  else if Z.eqb j 2 then l0 + 256 * l1
  else if Z.eqb j 3 then l0 + 256 * l1 + 65536 * n0
  else l0 + 256 * l1 + 65536 * n0 + 16777216 * n1.

(* The place of a byte is 0, 1, 2 or 3. *)
Ltac four j :=
  let C := fresh "C" in
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as C by lia;
  destruct C as [C | [C | [C | C]]]; subst j.

Lemma pulled_next l0 l1 n0 n1 j : 0 <= j < 4 ->
  pulled l0 l1 n0 n1 j + Z.shiftl (Znth j (lens l0 l1 n0 n1)) (8 * j)
  = pulled l0 l1 n0 n1 (j + 1).
Proof.
  intros. four j; unfold pulled, lens; simpl Z.eqb; cbv iota;
    rewrite Z.shiftl_mul_pow2 by lia;
    [ change (Znth 0 [l0; l1; n0; n1]) with l0; change (2 ^ (8 * 0)) with 1
    | change (Znth 1 [l0; l1; n0; n1]) with l1; change (2 ^ (8 * 1)) with 256
    | change (Znth 2 [l0; l1; n0; n1]) with n0; change (2 ^ (8 * 2)) with 65536
    | change (Znth 3 [l0; l1; n0; n1]) with n1; change (2 ^ (8 * 3)) with 16777216 ];
    lia.
Qed.
Lemma len_byte l0 l1 n0 n1 j :
  0 <= l0 < 256 -> 0 <= l1 < 256 -> 0 <= n0 < 256 -> 0 <= n1 < 256 ->
  0 <= j < 4 -> 0 <= Znth j (lens l0 l1 n0 n1) < 256.
Proof. intros. four j; assumption. Qed.
(* The byte at a place, in the input as the contract gives it. *)
Lemma content_at b l0 l1 n0 n1 rest j : 0 <= j < 4 ->
  Znth (1 + j)
    (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
       :: Vint (Int.repr n0) :: Vint (Int.repr n1) :: rest)
  = Vint (Int.repr (Znth j (lens l0 l1 n0 n1))).
Proof. intros. four j; reflexivity. Qed.

(** ** The complement, and the two halves of 32 bits *)
Definition bytes : list Z := map Z.of_nat (seq 0 256).
Lemma in_bytes b : 0 <= b < 256 -> In b bytes.
Proof.
  intros. unfold bytes. replace b with (Z.of_nat (Z.to_nat b)) by lia.
  apply in_map. apply in_seq. lia.
Qed.
Lemma all_complements :
  forallb (fun n0 => forallb (fun n1 =>
     Z.eqb (Z.lxor (n0 + 256 * n1) 65535) (65535 - (n0 + 256 * n1))) bytes) bytes
  = true.
Proof. vm_compute. reflexivity. Qed.
Lemma complement n0 n1 : 0 <= n0 < 256 -> 0 <= n1 < 256 ->
  Z.lxor (n0 + 256 * n1) 65535 = 65535 - (n0 + 256 * n1).
Proof.
  intros R0 R1. pose proof all_complements as A.
  rewrite forallb_forall in A. specialize (A n0 (in_bytes n0 R0)).
  rewrite forallb_forall in A. specialize (A n1 (in_bytes n1 R1)).
  apply Z.eqb_eq in A. exact A.
Qed.
Lemma low_16 len nlen : 0 <= len < 65536 -> 0 <= nlen ->
  Z.land (len + 65536 * nlen) 65535 = len.
Proof.
  intros. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  change (2 ^ 16) with 65536. symmetry.
  apply Z.mod_unique with (q := nlen); [ left; lia | lia ].
Qed.
Lemma high_16 len nlen : 0 <= len < 65536 -> 0 <= nlen ->
  Z.shiftr (len + 65536 * nlen) 16 = nlen.
Proof.
  intros. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 16) with 65536.
  symmetry. apply Z.div_unique with (r := len); [ left; lia | lia ].
Qed.

(** ** What the machine computes *)
Lemma and64_repr a b :
  Int64.and (Int64.repr a) (Int64.repr b) = Int64.repr (Z.land a b).
Proof.
  apply Int64.same_bits_eq. intros.
  rewrite Int64.bits_and by auto. rewrite !Int64.testbit_repr by auto.
  rewrite Z.land_spec. reflexivity.
Qed.
Lemma xor64_repr a b :
  Int64.xor (Int64.repr a) (Int64.repr b) = Int64.repr (Z.lxor a b).
Proof.
  apply Int64.same_bits_eq. intros.
  rewrite Int64.bits_xor by auto. rewrite !Int64.testbit_repr by auto.
  rewrite Z.lxor_spec. reflexivity.
Qed.

(** ** The check that the function makes, and the length it stores *)
Lemma lengths_agree l0 l1 n0 n1 :
  0 <= l0 < 256 -> 0 <= l1 < 256 -> 0 <= n0 < 256 -> 0 <= n1 < 256 ->
  l0 + 256 * l1 + (n0 + 256 * n1) = 65535 ->
  Int64.and (Int64.repr (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1))
            (Int64.repr 65535)
  = Int64.xor
      (Int64.shru (Int64.repr (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1))
                  (Int64.repr (Int.unsigned (Int.repr 16))))
      (Int64.repr 65535).
Proof.
  intros.
  replace (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1)
    with ((l0 + 256 * l1) + 65536 * (n0 + 256 * n1)) by lia.
  rewrite and64_repr, low_16 by lia.
  rewrite bits_shifted by rep_lia.
  rewrite high_16 by lia. rewrite xor64_repr. rewrite complement by lia.
  f_equal. lia.
Qed.
Lemma length_low l0 l1 n0 n1 :
  0 <= l0 < 256 -> 0 <= l1 < 256 -> 0 <= n0 < 256 -> 0 <= n1 < 256 ->
  Int.and
    (Int.repr (Int64.unsigned
                 (Int64.repr (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1))))
    (Int.repr 65535)
  = Int.repr (l0 + 256 * l1).
Proof.
  intros. rewrite Int64.unsigned_repr by rep_lia. rewrite and_repr.
  replace (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1)
    with ((l0 + 256 * l1) + 65536 * (n0 + 256 * n1)) by lia.
  rewrite low_16 by lia. reflexivity.
Qed.
