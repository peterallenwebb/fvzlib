(** * Whole blocks, and a stored block so far, as items read

    The two rules of [Delivered.v], of [spikes/streamobligations], speak
    of the blocks of the format: [block_body] of the trusted text.  The
    function reads a stream an item at a time: [item] of
    [spikes/shortread].  Here the two are joined.

    - [reads_order]: two readings of the same bits from the same place
      are in a line: one goes on to the other.
    - [through_reads]: the bits of whole blocks are read as items, up to
      a place between blocks, with the blocks' data.
    - [stored_so_far_reads]: the bits of whole blocks and of a stored
      block with some of its bytes are read as items, up to a place
      inside that block, with the data so far. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete DeflateZlib DeflateZlibFacts.
Require Import Resume Items Timing Room RoomEnd.
Require Import InflateStream Delivered.
Import ListNotations.

Local Abbreviation reads := (Resume.reads Items.ended (item zlib_checks)).

(** Two readings of the same bits from the same place: one goes on to
    the other. *)
Lemma reads_order s b s1 b1 s2 b2 :
  reads s b s1 b1 -> reads s b s2 b2 ->
  reads s1 b1 s2 b2 \/ reads s2 b2 s1 b1.
Proof.
  intro R1. revert s2 b2.
  induction R1 as [s b|s b sa ba s1 b1 E I R IH]; intros s2 b2 R2.
  - now left.
  - inversion R2 as [|? ? sb bb ? ? E2 I2 R2']; subst.
    + right. eapply reads_one; eassumption.
    + rewrite I in I2. injection I2 as -> ->. now apply IH.
Qed.

Lemma read_number_bits w n rest :
  n < 2 ^ w -> read_number w (number_bits w n ++ rest) = Ok (n, rest).
Proof.
  intro L. unfold read_number.
  rewrite length_app, number_bits_length.
  destruct (w + length rest <? w) eqn:E; [apply Nat.ltb_lt in E; lia|].
  assert (F : firstn w (number_bits w n ++ rest) = number_bits w n).
  { rewrite firstn_app, number_bits_length, Nat.sub_diag, firstn_O, app_nil_r.
    apply firstn_all2. rewrite number_bits_length. lia. }
  assert (K : skipn w (number_bits w n ++ rest) = rest).
  { rewrite skipn_app, number_bits_length, Nat.sub_diag, skipn_O.
    rewrite skipn_all2 by (rewrite number_bits_length; lia). reflexivity. }
  rewrite F, K, value_of_number_bits by exact L. reflexivity.
Qed.

(** A whole block, as items read. *)
Lemma block_reads final bt bits before after_ rest :
  block_body zlib_1_4 bt bits before after_ rest ->
  reads (Block, before) (final :: number_bits 2 bt ++ bits)
    (after final, after_) rest.
Proof.
  intro B.
  assert (L : bt < 3) by (inversion B; lia).
  pose proof (decode_block_body_complete zlib_checks zlib_1_4 bt bits before
                after_ rest zlib_checks_cover zlib_unambiguous B) as D.
  pose proof (entered_reads zlib_checks zlib_1_4 zlib_checks_follow
                zlib_unambiguous final bt bits before L) as R.
  rewrite D in R.
  eapply reads_one; [reflexivity | | exact R].
  cbn [item]. rewrite read_number_bits by (change (2 ^ 2) with 4; lia).
  cbn [bind]. destruct bt as [|[|[|bt]]]; [reflexivity | reflexivity | reflexivity | lia].
Qed.

Lemma through_reads bits before after_ rest :
  through_block bits before after_ rest ->
  exists p, reads (Block, before) bits (p, after_) rest.
Proof.
  induction 1 as [final bt bits before after_ rest B
                 |bt bits before middle rest after_ tail B _ [p IH]].
  - exists (after final). now apply block_reads.
  - exists p. eapply reads_trans; [exact (block_reads false _ _ _ _ _ B)|].
    exact IH.
Qed.

(** The bytes of a stored block, one item each. *)
Lemma data_bytes_read last : forall data n out,
  all_bytes data -> length data < n ->
  reads (Data last n, out) (bits_of_bytes data)
    (Data last (n - length data), out ++ data) [].
Proof.
  induction data as [|b data IH]; intros n out Bs L.
  - cbn [length bits_of_bytes flat_map]. rewrite Nat.sub_0_r, app_nil_r.
    constructor.
  - cbn [length] in L. destruct n as [|n]; [lia|].
    inversion Bs as [|? ? Hb Bs']; subst.
    cbn [bits_of_bytes flat_map]. fold (bits_of_bytes data).
    eapply reads_one; [reflexivity | |].
    + cbn [item]. unfold bits_of_byte.
      rewrite read_number_bits.
      * cbn [bind]. reflexivity.
      * unfold is_byte in Hb. change (2 ^ 8) with 256. lia.
    + unfold is_byte in Hb. rewrite Z2Nat.id by lia.
      assert (E : data_next last n = Data last n)
        by (destruct n; [cbn [length] in L; lia | reflexivity]).
      rewrite E. cbn [length]. rewrite Nat.sub_succ.
      replace (out ++ b :: data) with ((out ++ [b]) ++ data)
        by (now rewrite <- app_assoc).
      apply IH; [exact Bs' | lia].
Qed.

Lemma stored_so_far_reads bits before after_ :
  stored_so_far bits before after_ ->
  exists last todo, 0 < todo /\
    reads (Block, before) bits (Data last todo, after_) [].
Proof.
  induction 1 as [final pad n data before Lp Ln Ld Bs
                 |bt bits before middle rest after_ B _ [last [todo [T IH]]]].
  - exists final, (n - length data). split; [lia|].
    eapply reads_one; [reflexivity | |].
    { cbn [item]. rewrite read_number_bits by (change (2 ^ 2) with 4; lia).
      cbn [bind]. reflexivity. }
    eapply reads_one; [reflexivity | |].
    { cbn [item].
      assert (E : length (pad ++ number_bits 16 n
                          ++ number_bits 16 (2 ^ 16 - 1 - n)
                          ++ bits_of_bytes data) mod 8 = length pad).
      { rewrite !length_app, !number_bits_length, bits_of_bytes_length.
        replace (length pad + (16 + (16 + 8 * length data)))
          with (length pad + (4 + length data) * 8) by lia.
        rewrite Nat.Div0.mod_add. now apply Nat.mod_small. }
      rewrite E, skipn_app, Nat.sub_diag, skipn_O.
      rewrite skipn_all2 by lia. cbn [app].
      rewrite read_number_bits by exact Ln. cbn [bind].
      rewrite read_number_bits by lia. cbn [bind].
      rewrite Nat.eqb_refl. reflexivity. }
    assert (E : data_next final n = Data final n)
      by (destruct n; [lia | reflexivity]).
    rewrite E. now apply data_bytes_read.
  - exists last, todo. split; [exact T|].
    eapply reads_trans; [exact (block_reads false _ _ _ _ _ B) | exact IH].
Qed.
