(** * Bits: what the bit buffer holds, in terms of numbers

    The proofs of [spikes/needbits] are for a byte that is a fixed number,
    and after each group of statements on the bit buffer they compute
    what it holds.  With a byte that is a variable there is nothing to
    compute.  Here are the facts that take the place of computing: what
    a pulled byte adds to the buffer, what a shift leaves, and what the
    low bits are. *)

Require Import VST.floyd.proofauto.

(** ** Numbers *)
Lemma shiftr_bounds b n : 0 <= b -> 0 <= n -> 0 <= Z.shiftr b n <= b.
Proof.
  intros. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  split; [ apply Z.div_pos; lia | apply Z.div_le_upper_bound; nia ].
Qed.
Lemma land_1_bounds b : 0 <= b -> 0 <= Z.land b 1 <= 1.
Proof.
  intros. replace (Z.land b 1) with (b mod 2).
  { pose proof (Z.mod_pos_bound b 2). lia. }
  change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity.
Qed.
Lemma byte_gone b : 0 <= b < 256 -> Z.shiftr b 8 = 0.
Proof.
  intros. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
  apply Z.div_small. lia.
Qed.

(** ** What the machine computes

    [byte_pulled] is the macro PULLBYTE, [bits_shifted] is DROPBITS, and
    [low_bits] is BITS. *)
Lemma byte_pulled h b bits : 0 <= b < 256 -> 0 <= bits < 64 ->
  Int64.add (Int64.repr h)
    (Int64.shl (Int64.repr (Int.unsigned (Int.repr b)))
               (Int64.repr (Int.unsigned (Int.repr bits))))
  = Int64.repr (h + Z.shiftl b bits).
Proof.
  intros. rewrite !Int.unsigned_repr by rep_lia.
  rewrite Int64.shl_mul_two_p. rewrite !Int64.unsigned_repr by rep_lia.
  rewrite mul64_repr, add64_repr.
  rewrite two_p_equiv, Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.
Lemma bits_shifted h n : 0 <= h <= Int64.max_unsigned -> 0 <= n < 64 ->
  Int64.shru (Int64.repr h) (Int64.repr (Int.unsigned (Int.repr n)))
  = Int64.repr (Z.shiftr h n).
Proof.
  intros. rewrite Int.unsigned_repr by rep_lia.
  rewrite Int64.shru_div_two_p. rewrite !Int64.unsigned_repr by rep_lia.
  rewrite Z.shiftr_div_pow2 by lia. rewrite two_p_equiv. reflexivity.
Qed.
Lemma low_bits h n : 0 <= h <= Int64.max_unsigned -> 0 <= n < 32 ->
  Int.and (Int.repr (Int64.unsigned (Int64.repr h)))
          (Int.sub (Int.shl (Int.repr 1) (Int.repr n)) (Int.repr 1))
  = Int.repr (Z.land h (Z.ones n)).
Proof.
  intros. rewrite Int64.unsigned_repr by rep_lia.
  rewrite Int.shl_mul_two_p, Int.unsigned_repr by rep_lia.
  rewrite mul_repr, sub_repr, and_repr.
  rewrite two_p_equiv, Z.ones_equiv. f_equal. f_equal. unfold Z.pred. lia.
Qed.
(* VST leaves the cast of the buffer to 32 bits in an unfolded form.
   This folds it again, so that [low_bits] can be used. *)
Ltac fold_unsigned :=
  repeat match goal with
         | |- context [Int64.Z_mod_modulus ?x] =>
             change (Int64.Z_mod_modulus x) with (Int64.unsigned (Int64.repr x))
         end.

(** ** A switch on a computed value that is not a fixed number

    [switch_on] of [spikes/needbits] computes the value.  Here the value
    is given, and [tac] proves that the expression has it. *)
Ltac switch_by n tac :=
  eapply (semax_switch_PQR n);
  [ reflexivity
  | entailer!
  | entailer!; tac
  | unfold select_switch at 1; unfold select_switch_default at 1;
    process_cases Unsigned ].

(** ** The bytes that are headers of a stored block

    A byte is the header of a stored block when its bits 1 and 2, the
    type, are both 0.  Bit 0 is the last-block flag, and the five bits
    above the type are dropped.  There are 64 such bytes. *)
Definition stored_header (b : Z) : Prop := Z.land (Z.shiftr b 1) 3 = 0.

Example sixty_four_headers :
  Zlength (filter (fun b => Z.eqb (Z.land (Z.shiftr b 1) 3) 0)
                  (map Z.of_nat (seq 0 256))) = 64.
Proof. reflexivity. Qed.
