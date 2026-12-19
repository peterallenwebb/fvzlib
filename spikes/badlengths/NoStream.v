(** * Bytes with wrong stored lengths are no Deflate stream

    A stored block of the specification is a pad, the length of its
    data as [number_bits 16], the one's complement of the length as
    [number_bits 16], and the bits of the data.

    Here: bytes that begin with the header of a stored block, last or
    not, and then four bytes whose two numbers do not add up to 65535,
    are not a Deflate stream, under any reading, whatever follows them
    and whatever data is proposed.

    The argument is that of [spikes/specstream], run the other way.  If
    the bytes were a stream, their first block would be a stored block
    of the specification.  What follows a stored block is whole bytes,
    so its pad has five bits, and the four bytes are its length and the
    complement of its length.  Then the two numbers add up to 65535.

    This file is pure Rocq.  It uses the specification, facts of the
    record about bits, and two facts of [spikes/specstream].  It uses
    nothing of VST and nothing of zlib. *)

From Stdlib Require Import ZArith List PeanoNat Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateCodeFacts
  DeflateDecodeFacts DeflateDecodeComplete.
Require Import StoredStream.
Import ListNotations.

(** A series of blocks that begins with type 0, with BFINAL set or not,
    begins with a stored block. *)
Lemma blocks_first_stored (r : reading) (final : bool) (bits : list bool)
    (out out' : list Z) (rest : list bool) :
  blocks r (final :: number_bits 2 0 ++ bits) out out' rest ->
  exists data remaining, stored bits data remaining.
Proof.
  intro H. remember (final :: number_bits 2 0 ++ bits) as all eqn:E.
  destruct H as [btype bits' out out' rest Hbody
                | btype bits' out middle remaining out' rest Hbody Hmore];
    apply (f_equal (@tl bool)) in E; cbn [tl] in E;
    destruct Hbody as [? ? ? ? Hstored | ? ? ? ? Hc | ? ? ? ? ? ? ? Hd Hc].
  all: try (change (number_bits 2 1) with [true; false] in E;
            change (number_bits 2 0) with [false; false] in E;
            discriminate E).
  all: try (change (number_bits 2 2) with [false; true] in E;
            change (number_bits 2 0) with [false; false] in E;
            discriminate E).
  all: apply app_inv_head in E; subst; eauto.
Qed.

(** No reading takes such bytes as a stream. *)
Theorem wrong_lengths_no_stream (r : reading) (b l0 l1 n0 n1 : Z)
    (final : bool) (pad : list bool) (rest data : list Z) :
  bits_of_byte b = final :: number_bits 2 0 ++ pad ->
  is_byte l0 -> is_byte l1 -> is_byte n0 -> is_byte n1 ->
  ((l0 + 256 * l1) + (n0 + 256 * n1) <> 65535)%Z ->
  ~ deflate_as r (b :: l0 :: l1 :: n0 :: n1 :: rest) data.
Proof.
  intros HB Bl0 Bl1 Bn0 Bn1 NE [_ [after [Hblocks _]]].
  change (bits_of_bytes (b :: l0 :: l1 :: n0 :: n1 :: rest))
    with (bits_of_byte b ++ bits_of_byte l0 ++ bits_of_byte l1
          ++ bits_of_byte n0 ++ bits_of_byte n1 ++ bits_of_bytes rest)
    in Hblocks.
  rewrite HB in Hblocks.
  change ((final :: number_bits 2 0 ++ pad) ++ ?X)
    with (final :: number_bits 2 0 ++ pad ++ X) in Hblocks.
  apply blocks_first_stored in Hblocks.
  destruct Hblocks as (data' & remaining & Hstored).
  remember (pad ++ bits_of_byte l0 ++ bits_of_byte l1 ++ bits_of_byte n0
            ++ bits_of_byte n1 ++ bits_of_bytes rest) as bits eqn:EB.
  destruct Hstored as [pad' data' remaining Hpad Hdiv Hbytes Hlen].
  (* the pad has five bits *)
  assert (length pad = 5) as P5.
  { pose proof (f_equal (@length bool) HB) as L.
    rewrite bits_of_byte_length in L. cbn [length] in L.
    rewrite length_app, number_bits_length in L. lia. }
  pose proof (f_equal (@length bool) EB) as L.
  rewrite !length_app, !number_bits_length, !bits_of_byte_length,
    !bits_of_bytes_length in L.
  destruct Hdiv as [k Hk].
  assert (length pad' = 5) as P5' by lia.
  (* the bits, piece by piece *)
  apply app_same_length in EB as [_ EB]; [ | lia ].
  rewrite (app_assoc (bits_of_byte l0)) in EB.
  apply app_same_length in EB as [Hl EB];
    [ | rewrite length_app, !bits_of_byte_length, number_bits_length;
        reflexivity ].
  rewrite (app_assoc (bits_of_byte n0)) in EB.
  apply app_same_length in EB as [Hn _];
    [ | rewrite length_app, !bits_of_byte_length, number_bits_length;
        reflexivity ].
  (* the two numbers add up to 65535 after all *)
  assert (Z.of_nat (2 ^ 16) = 65536%Z) as P16
    by (rewrite Nat2Z.inj_pow; reflexivity).
  assert (0 < 2 ^ 16) as Pos
    by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; discriminate).
  symmetry in Hl, Hn.
  apply two_bytes_number in Hl; [ | assumption | assumption | exact Hlen ].
  apply two_bytes_number in Hn; [ | assumption | assumption | lia ].
  apply NE. lia.
Qed.
