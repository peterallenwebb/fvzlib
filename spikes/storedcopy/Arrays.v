(** * Two arrays of bytes, each split in two

    [memcpy] is given [n] bytes of the input and [n] bytes of the
    output.  The contracts for [inflate] have each as one array.  These
    facts split the input after its five bytes of header and lengths,
    split the output after [n] bytes, and put the output together again
    once the first piece holds the data.  They are VST's facts about
    arrays of bytes, with the place of the second piece said as the
    pointer moved on, which is how [inflate] has it. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts.
Require Import inflate_clight.

(** The place of the second piece. *)
Lemma place_of : forall m n p,
  0 <= n <= m -> field_compatible (tarray tuchar m) [] p ->
  field_address0 (tarray tuchar m) [ArraySubsc n] p = offset_val n p.
Proof.
  intros. rewrite field_address0_offset by auto with field_compatible.
  simpl. f_equal. lia.
Qed.

(** The input: five bytes, and then the rest. *)
Lemma input_split : forall sh n (a b c d e : val) (t : list val) p,
  0 <= n -> Zlength t = n -> field_compatible (tarray tuchar (5 + n)) [] p ->
  data_at sh (tarray tuchar (5 + n)) (a :: b :: c :: d :: e :: t) p
  = (data_at sh (tarray tuchar 5) [a; b; c; d; e] p
     * data_at sh (tarray tuchar n) t (offset_val 5 p))%logic.
Proof.
  intros.
  unfold tarray.
  rewrite (split2_data_at_Tarray_tuchar sh (5 + n) 5) by list_solve.
  fold (tarray tuchar (5 + n)).
  rewrite place_of by (assumption || lia).
  replace (5 + n - 5) with n by lia.
  f_equal; f_equal; list_solve.
Qed.

(** The output, with nothing known of what it holds. *)
Lemma output_split : forall sh m n p,
  0 <= n <= m -> isptr p -> field_compatible (tarray tuchar m) [] p ->
  data_at_ sh (tarray tuchar m) p
  = (data_at_ sh (tarray tuchar n) p
     * data_at_ sh (tarray tuchar (m - n)) (offset_val n p))%logic.
Proof.
  intros.
  unfold tarray.
  rewrite (split2_data_at__Tarray_tuchar sh m n) by assumption.
  fold (tarray tuchar m).
  rewrite place_of by assumption.
  reflexivity.
Qed.

(** The output once its first [n] bytes are known: what is beyond them
    is still not known. *)
Lemma output_joined : forall sh m n (c : list val) p,
  0 <= n <= m -> Zlength c = n -> field_compatible (tarray tuchar m) [] p ->
  (data_at sh (tarray tuchar n) c p
   * data_at_ sh (tarray tuchar (m - n)) (offset_val n p))%logic
  = data_at sh (tarray tuchar m) (c ++ Zrepeat Vundef (m - n)) p.
Proof.
  intros.
  rewrite data_at__tarray.
  unfold tarray.
  rewrite (split2_data_at_Tarray_tuchar sh m n (c ++ Zrepeat Vundef (m - n)))
    by list_solve.
  fold (tarray tuchar m).
  rewrite place_of by assumption.
  f_equal; f_equal; list_solve.
Qed.

(** A pointer to bytes, moved on by a number that is not fixed.
    [byte_next] of [spikes/needbits] moves it by one. *)
Lemma bytes_next {CS : compspecs} p n :
  isptr p -> 0 <= n <= Int.max_unsigned ->
  force_val (sem_binary_operation' Oadd (tptr tuchar) tuint p (Vint (Int.repr n)))
  = offset_val n p.
Proof.
  intros. destruct p; try contradiction.
  simpl. unfold sem_add_ptr_int. simpl.
  f_equal. f_equal.
  rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  unfold Ptrofs.of_intu, Ptrofs.of_int.
  rewrite Int.unsigned_repr by lia. reflexivity.
Qed.
