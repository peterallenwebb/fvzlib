(** * The header of a stored block, in two wordings

    [spikes/headerbits] says what a header of a stored block is by two
    operations on the byte as a number: [stored_header].  The
    specification says it by the bits of the byte: in
    [spec/format/Deflate.v] a block begins with the bit BFINAL and then
    [number_bits 2 btype], and for a stored block the bits up to the next
    byte boundary are a pad.

    Here the two are joined.  A byte under 256 is a [stored_header]
    exactly when its bits, as [bits_of_byte] gives them, are a first bit,
    then [number_bits 2 0], then a pad.  The pad has five bits, and bit 0
    of the byte is the first bit.

    The specification makes bits with [Nat.testbit] on a natural number,
    and [stored_header] is made with [Z.land] and [Z.shiftr].  No general
    bridge between them is built.  One check is run on each of the 256
    bytes, and the facts are read off it. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Deflate.
Require Import Bits.

(** ** Every byte *)
Definition bytes : list Z := map Z.of_nat (seq 0 256).
Lemma in_bytes b : 0 <= b < 256 -> In b bytes.
Proof.
  intros. unfold bytes. replace b with (Z.of_nat (Z.to_nat b)) by lia.
  apply in_map. apply in_seq. lia.
Qed.

(** ** What is checked of one byte

    Its bits begin with three, and then: the type bits are both 0 exactly
    when the byte is a [stored_header]; bit 0 of the byte is the first
    bit; and five bits are left. *)
Definition agrees (b : Z) : bool :=
  match bits_of_byte b with
  | final :: t1 :: t2 :: pad =>
      Bool.eqb (Z.eqb (Z.land (Z.shiftr b 1) 3) 0) (negb t1 && negb t2)
      && Z.eqb (Z.land b 1) (if final then 1 else 0)
      && Nat.eqb (length pad) 5
  | _ => false
  end.
Lemma all_agree : forallb agrees bytes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma byte_agrees b : 0 <= b < 256 -> agrees b = true.
Proof.
  intros. pose proof all_agree as A. rewrite forallb_forall in A.
  apply A. apply in_bytes. assumption.
Qed.

(** ** The two wordings

    From the specification's words to [stored_header]. *)
Lemma header_in_words b final pad : 0 <= b < 256 ->
  bits_of_byte b = final :: number_bits 2 0 ++ pad ->
  stored_header b /\ Z.land b 1 = (if final then 1 else 0) /\ length pad = 5%nat.
Proof.
  intros R E. pose proof (byte_agrees b R) as A. unfold agrees in A.
  rewrite E in A. change (number_bits 2 0) with [false; false] in A.
  simpl in A. rewrite !andb_true_iff in A. destruct A as ((A1 & A2) & A3).
  apply Bool.eqb_prop in A1. apply Z.eqb_eq in A1, A2. apply Nat.eqb_eq in A3.
  unfold stored_header. auto.
Qed.
(** And back: nothing is lost by the specification's words. *)
Lemma header_has_words b : 0 <= b < 256 -> stored_header b ->
  exists final pad, bits_of_byte b = final :: number_bits 2 0 ++ pad.
Proof.
  intros R S. pose proof (byte_agrees b R) as A. unfold agrees in A.
  destruct (bits_of_byte b) as [ | final [ | t1 [ | t2 pad ] ] ];
    try discriminate A.
  rewrite !andb_true_iff in A. destruct A as ((A1 & _) & _).
  unfold stored_header in S. apply Z.eqb_eq in S. rewrite S in A1.
  apply Bool.eqb_prop in A1. symmetry in A1. apply andb_true_iff in A1.
  destruct A1 as (N1 & N2). apply negb_true_iff in N1, N2. subst.
  exists final, pad. reflexivity.
Qed.
(** The rules of [blocks] speak of the bits of the whole stream.  If the
    bits of a stream of bytes begin as a block of type 0 does, then the
    bits of its first byte do. *)
Lemma first_block_stored b bs final body : 0 <= b < 256 ->
  bits_of_bytes (b :: bs) = final :: number_bits 2 0 ++ body ->
  exists pad, bits_of_byte b = final :: number_bits 2 0 ++ pad.
Proof.
  intros R E. pose proof (byte_agrees b R) as A. unfold agrees in A.
  change (bits_of_bytes (b :: bs)) with (bits_of_byte b ++ bits_of_bytes bs) in E.
  destruct (bits_of_byte b) as [ | f [ | t1 [ | t2 pad ] ] ];
    try discriminate A.
  change (number_bits 2 0) with [false; false] in *.
  simpl in E. injection E as E1 E2 E3 E4. subst.
  exists pad. reflexivity.
Qed.
