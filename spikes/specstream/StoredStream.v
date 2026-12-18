(** * A stream that is one stored block, in two wordings

    The contract of [spikes/storedcopy] says its stream by its bytes:
    a header byte, two bytes of a length, two of its complement, and
    the data.  The specification says a stream by its bits:
    [deflate_as r bytes data] holds when the bits of [bytes] are a
    series of blocks that stands for [data], and a stored block is a
    pad, [number_bits 16] of the length, [number_bits 16] of its
    complement, and the bits of the data.

    Here the two are joined, for a stream whose first block is stored
    and is the last.

    - [stored_stream_bytes]: such a stream of the specification is five
      bytes and then the data.  The first byte begins a last block of
      type 0, the next two are the length of the data, and the two
      after are its complement.
    - [bytes_stored_stream]: and back.  Five such bytes and then the
      data are such a stream.

    Both hold under any reading: the rule for a stored block does not
    use the reading.

    This file is pure Rocq.  It uses the specification, and facts of the
    record about bits and their values.  It uses nothing of VST and
    nothing of zlib. *)

From Stdlib Require Import ZArith List PeanoNat Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateCodeFacts
  DeflateDecodeFacts DeflateDecodeComplete.
Import ListNotations.

(** ** Small facts

    Two lists that are equal, and begin with pieces of one length. *)
Lemma app_same_length {A : Type} (a c b d : list A) :
  length a = length c -> a ++ b = c ++ d -> a = c /\ b = d.
Proof.
  revert c. induction a as [|x a IH]; intros [|y c] L E; try discriminate L.
  - auto.
  - cbn in E. injection E as -> E. injection L as L.
    destruct (IH c L E) as [-> ->]. auto.
Qed.

(** The bits of a byte stand for the byte. *)
Lemma byte_value (z : Z) : is_byte z -> value_of (bits_of_byte z) = Z.to_nat z.
Proof.
  intro H. unfold bits_of_byte. apply value_of_number_bits.
  unfold is_byte in H. change (2 ^ 8) with 256. lia.
Qed.

(** Two bytes whose bits are a number of 16 bits: the first is its low
    byte.  No check of every pair is run: the specification's numbers
    are natural numbers in unary, and the record's facts about the value
    of bits serve instead. *)
Lemma two_bytes_number (lo hi : Z) (n : nat) :
  is_byte lo -> is_byte hi -> n < 2 ^ 16 ->
  bits_of_byte lo ++ bits_of_byte hi = number_bits 16 n ->
  Z.of_nat n = (lo + 256 * hi)%Z.
Proof.
  intros Hlo Hhi Hn E.
  apply (f_equal value_of) in E.
  rewrite value_of_app, bits_of_byte_length, !byte_value in E by assumption.
  rewrite value_of_number_bits in E by exact Hn.
  unfold is_byte in *. change (2 ^ 8) with 256 in E. lia.
Qed.

(** ** From the specification's words to the bytes

    A series of blocks that begins with a set BFINAL and type 0 is one
    stored block. *)
Lemma blocks_last_stored (r : reading) (bits : list bool) (out out' : list Z)
    (rest : list bool) :
  blocks r (true :: number_bits 2 0 ++ bits) out out' rest ->
  exists data, stored bits data rest /\ out' = out ++ data.
Proof.
  intro H. remember (true :: number_bits 2 0 ++ bits) as all eqn:E.
  destruct H as [btype bits' out out' rest Hbody
                | btype bits' out middle remaining out' rest Hbody Hmore];
    [ | discriminate E ].
  apply (f_equal (@tl bool)) in E. cbn [tl] in E.
  destruct Hbody as [bits'' data out rest Hstored
                    | bits'' out out' rest Hc
                    | bits'' litlen dist middle out out' rest Hd Hc].
  - apply app_inv_head in E. subst. eauto.
  - change (number_bits 2 1) with [true; false] in E.
    change (number_bits 2 0) with [false; false] in E. discriminate E.
  - change (number_bits 2 2) with [false; true] in E.
    change (number_bits 2 0) with [false; false] in E. discriminate E.
Qed.

(** A stream whose first block is stored and is the last.  The block
    is followed by nothing: what is left after the last block is under
    eight bits, and after a stored block it is whole bytes.  So the pad
    has five bits, and the stream is five bytes and the data. *)
Theorem stored_stream_bytes (r : reading) (bytes data : list Z)
    (body : list bool) :
  deflate_as r bytes data ->
  bits_of_bytes bytes = true :: number_bits 2 0 ++ body ->
  exists b l0 l1 n0 n1 pad,
    bytes = b :: l0 :: l1 :: n0 :: n1 :: data /\
    bits_of_byte b = true :: number_bits 2 0 ++ pad /\
    is_byte b /\ is_byte l0 /\ is_byte l1 /\ is_byte n0 /\ is_byte n1 /\
    all_bytes data /\
    Z.of_nat (length data) = (l0 + 256 * l1)%Z /\
    ((l0 + 256 * l1) + (n0 + 256 * n1) = 65535)%Z.
Proof.
  intros [Hall [rest [Hblocks Hrest]]] Hfirst.
  rewrite Hfirst in Hblocks.
  destruct (blocks_last_stored r body [] data rest Hblocks)
    as [data' [Hstored Hdata]].
  cbn in Hdata. subst data'.
  destruct Hstored as [pad data rest Hpad Hdiv Hbytes Hlen].
  (* nothing follows the block, and the pad has five bits *)
  pose proof (f_equal (@length bool) Hfirst) as L.
  rewrite bits_of_bytes_length in L. cbn [length] in L.
  rewrite !length_app, !number_bits_length, bits_of_bytes_length in L.
  destruct Hdiv as [k Hk].
  assert (length rest = 0) as R0 by lia.
  apply length_zero_iff_nil in R0. subst rest. cbn [length] in L.
  assert (length pad = 5) as P5 by lia.
  assert (length bytes = 5 + length data) as LB by lia.
  destruct bytes as [|b [|l0 [|l1 [|n0 [|n1 tail]]]]];
    cbn [length] in LB; try lia.
  assert (length tail = length data) as LT by lia.
  inversion Hall as [|? ? Bb H1]; subst.
  inversion H1 as [|? ? Bl0 H2]; subst.
  inversion H2 as [|? ? Bl1 H3]; subst.
  inversion H3 as [|? ? Bn0 H4]; subst.
  inversion H4 as [|? ? Bn1 Htail]; subst.
  (* the bits, byte by byte *)
  change (bits_of_bytes (b :: l0 :: l1 :: n0 :: n1 :: tail))
    with (bits_of_byte b ++ bits_of_byte l0 ++ bits_of_byte l1
          ++ bits_of_byte n0 ++ bits_of_byte n1 ++ bits_of_bytes tail)
    in Hfirst.
  match type of Hfirst with
  | _ = true :: number_bits 2 0 ++ pad ++ ?Y =>
      change (true :: number_bits 2 0 ++ pad ++ Y)
        with ((true :: number_bits 2 0 ++ pad) ++ Y) in Hfirst
  end.
  apply app_same_length in Hfirst as [Hb Hfirst];
    [ | rewrite bits_of_byte_length; cbn [length];
        rewrite length_app, number_bits_length; lia ].
  rewrite (app_assoc (bits_of_byte l0)) in Hfirst.
  apply app_same_length in Hfirst as [Hl Hfirst];
    [ | rewrite length_app, !bits_of_byte_length, number_bits_length;
        reflexivity ].
  rewrite (app_assoc (bits_of_byte n0)) in Hfirst.
  apply app_same_length in Hfirst as [Hn Hfirst];
    [ | rewrite length_app, !bits_of_byte_length, number_bits_length;
        reflexivity ].
  rewrite app_nil_r in Hfirst.
  assert (tail = data) as ->.
  { pose proof (bytes_of_bits_of_bytes tail [] Htail) as T.
    pose proof (bytes_of_bits_of_bytes data [] Hbytes) as D.
    rewrite Hfirst, LT in T. congruence. }
  (* the two numbers *)
  assert (Z.of_nat (2 ^ 16) = 65536%Z) as P16
    by (rewrite Nat2Z.inj_pow; reflexivity).
  assert (0 < 2 ^ 16) as Pos
    by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate).
  apply two_bytes_number in Hl; [ | assumption | assumption | exact Hlen ].
  apply two_bytes_number in Hn; [ | assumption | assumption | lia ].
  exists b, l0, l1, n0, n1, pad.
  unfold is_byte in *.
  repeat split; try assumption; lia.
Qed.

(** ** And back *)
Lemma number_two_bytes (lo hi : Z) (n : nat) :
  is_byte lo -> is_byte hi -> Z.of_nat n = (lo + 256 * hi)%Z ->
  bits_of_byte lo ++ bits_of_byte hi = number_bits 16 n.
Proof.
  intros Hlo Hhi E.
  rewrite <- (number_bits_value_of (bits_of_byte lo ++ bits_of_byte hi)).
  rewrite length_app, !bits_of_byte_length.
  rewrite value_of_app, bits_of_byte_length, !byte_value by assumption.
  change (8 + 8) with 16. f_equal.
  unfold is_byte in *. change (2 ^ 8) with 256. lia.
Qed.

Theorem bytes_stored_stream (r : reading) (b l0 l1 n0 n1 : Z) (pad : list bool)
    (data : list Z) :
  bits_of_byte b = true :: number_bits 2 0 ++ pad ->
  is_byte b -> is_byte l0 -> is_byte l1 -> is_byte n0 -> is_byte n1 ->
  all_bytes data ->
  Z.of_nat (length data) = (l0 + 256 * l1)%Z ->
  ((l0 + 256 * l1) + (n0 + 256 * n1) = 65535)%Z ->
  deflate_as r (b :: l0 :: l1 :: n0 :: n1 :: data) data /\
  exists body,
    bits_of_bytes (b :: l0 :: l1 :: n0 :: n1 :: data)
    = true :: number_bits 2 0 ++ body.
Proof.
  intros Hb Bb Bl0 Bl1 Bn0 Bn1 AB LN SUM.
  assert (Z.of_nat (2 ^ 16) = 65536%Z) as P16
    by (rewrite Nat2Z.inj_pow; reflexivity).
  assert (length data < 2 ^ 16) as Hlen by (unfold is_byte in *; lia).
  assert (length pad = 5) as P5.
  { pose proof (f_equal (@length bool) Hb) as L.
    rewrite bits_of_byte_length in L. cbn [length] in L.
    rewrite length_app, number_bits_length in L. lia. }
  assert (bits_of_bytes (b :: l0 :: l1 :: n0 :: n1 :: data)
          = true :: number_bits 2 0
            ++ (pad ++ number_bits 16 (length data)
                ++ number_bits 16 (2 ^ 16 - 1 - length data)
                ++ bits_of_bytes data ++ [])) as E.
  { change (bits_of_bytes (b :: l0 :: l1 :: n0 :: n1 :: data))
      with (bits_of_byte b ++ bits_of_byte l0 ++ bits_of_byte l1
            ++ bits_of_byte n0 ++ bits_of_byte n1 ++ bits_of_bytes data).
    rewrite Hb, app_nil_r.
    rewrite (app_assoc (bits_of_byte l0)), (app_assoc (bits_of_byte n0)).
    rewrite (number_two_bytes l0 l1 (length data)) by assumption.
    rewrite (number_two_bytes n0 n1 (2 ^ 16 - 1 - length data))
      by (assumption || (unfold is_byte in *; lia)).
    change (number_bits 2 0) with [false; false].
    cbn [app]. reflexivity. }
  split.
  - split.
    + unfold all_bytes. repeat (apply Forall_cons; [ assumption | ]). exact AB.
    + exists []. split; [ | cbn; lia ].
      rewrite E. apply last_block.
      apply (stored_body r _ data [] []).
      constructor; try assumption.
      * lia.
      * apply Nat.divide_0_r.
  - eexists. exact E.
Qed.
