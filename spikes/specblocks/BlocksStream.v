(** * A stream of stored blocks is a Deflate stream

    [spikes/storedblocks] says a stream by a list of blocks, each a
    header byte and its data: [stream_of] is its bytes and [data_of] the
    data it stands for.  The specification says a stream by rules over
    a series of blocks: [blocks r bits out out' rest] reads blocks from
    the bits, with [out] the output before them and [out'] the output
    after.

    Here the two are joined, in one direction.  If the list is
    [stored_blocks], and its bytes are bytes, then
    [deflate_as r (stream_of bs) (data_of bs)]: the bytes are a Deflate
    stream under any reading, and it stands for the data of the blocks.

    The argument goes along the list.  The bits of one block are said
    by [block_bits], with the facts of [spikes/speclink] and
    [spikes/specstream] about a header byte and about two bytes as a
    number of 16 bits.  A block that is not the last is followed by
    whole bytes, which is what the specification's rule for a stored
    block asks of what follows it.

    The other direction is not here: that a Deflate stream whose blocks
    are all stored is the bytes of such a list.  It does not hold as it
    stands, since [stored_blocks] leaves out a block with no data. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateCodeFacts
  DeflateDecodeFacts DeflateDecodeComplete.
Require Import Bits LengthBytes HeaderLink StoredStream Blocks.

(** ** Small facts *)
Lemma all_bytes_app (a b : list Z) :
  all_bytes (a ++ b) <-> all_bytes a /\ all_bytes b.
Proof. unfold all_bytes. apply Forall_app. Qed.

(* What [stored_blocks] says of the first block and of the rest. *)
Lemma stored_blocks_cons (blk : block) (rest : list block) :
  stored_blocks (blk :: rest) ->
  block_ok blk
  /\ (rest = [] /\ Z.land (fst blk) 1 = 1
      \/ rest <> [] /\ Z.land (fst blk) 1 = 0 /\ stored_blocks rest).
Proof.
  intros [OK R]. split; [ exact OK | ].
  destruct rest as [| x rest'].
  - left. split; [ reflexivity | exact R ].
  - right. destruct R as [L SB]. split; [ discriminate | ]. split; assumption.
Qed.

(* If the bytes of the stream are bytes, so are the data. *)
Lemma all_bytes_data (bs : list block) :
  all_bytes (stream_of bs) -> all_bytes (data_of bs).
Proof.
  induction bs as [| [b d] rest IH]; intro H.
  - constructor.
  - rewrite stream_cons in H. rewrite data_cons. cbn [snd].
    apply all_bytes_app in H as [H1 H2].
    unfold block_bytes in H1. cbn [fst snd] in H1.
    change (b :: lens_of (Zlength d) ++ d)
      with ((b :: lens_of (Zlength d)) ++ d) in H1.
    apply all_bytes_app in H1 as [_ Hd].
    apply all_bytes_app. split; [ exact Hd | apply IH; exact H2 ].
Qed.

(** ** The bits of one block

    The last-block flag, [number_bits 2 0], a pad of five bits, the
    length and its complement as [number_bits 16], and the bits of the
    data: what the rules [blocks] and [stored] ask for. *)
Lemma block_bits (b : Z) (d : list Z) :
  block_ok (b, d) -> all_bytes d ->
  exists pad,
    Datatypes.length pad = 5%nat
    /\ bits_of_bytes (block_bytes (b, d))
       = (Z.land b 1 =? 1) :: number_bits 2 0 ++ pad
         ++ number_bits 16 (Datatypes.length d)
         ++ number_bits 16 (2 ^ 16 - 1 - Datatypes.length d)
         ++ bits_of_bytes d.
Proof.
  intros (Bb & SH & Dn) AB. cbn [fst snd] in *.
  destruct (header_has_words b Bb SH) as (final & pad & HB).
  destruct (header_in_words b final pad Bb HB) as (_ & LF & P5).
  exists pad. split; [ exact P5 | ].
  replace (Z.land b 1 =? 1) with final
    by (rewrite LF; destruct final; reflexivity).
  destruct (lens_of_facts (Zlength d) Dn) as (L0 & L1 & N0 & N1 & SUM & N).
  assert (Z.of_nat (2 ^ 16) = 65536) as P16
    by (rewrite Nat2Z.inj_pow; reflexivity).
  pose proof (Zlength_correct d) as ZL.
  assert (Datatypes.length d < 2 ^ 16)%nat as Hlen by lia.
  unfold block_bytes, lens_of, lens. cbn [fst snd app].
  set (n := Zlength d) in *.
  change (bits_of_bytes
            (b :: n mod 256 :: n / 256 :: 255 - n mod 256 :: 255 - n / 256 :: d))
    with (bits_of_byte b ++ bits_of_byte (n mod 256) ++ bits_of_byte (n / 256)
          ++ bits_of_byte (255 - n mod 256) ++ bits_of_byte (255 - n / 256)
          ++ bits_of_bytes d).
  rewrite HB.
  rewrite (app_assoc (bits_of_byte (n mod 256))).
  rewrite (app_assoc (bits_of_byte (255 - n mod 256))).
  rewrite (number_two_bytes (n mod 256) (n / 256) (Datatypes.length d))
    by (unfold is_byte; lia).
  rewrite (number_two_bytes (255 - n mod 256) (255 - n / 256)
             (2 ^ 16 - 1 - Datatypes.length d))
    by (unfold is_byte; lia).
  change (number_bits 2 0) with [false; false].
  cbn [app]. reflexivity.
Qed.

(** ** Along the list

    The blocks of the list are a series of blocks of the specification,
    whatever the output before them is. *)
Lemma blocks_of_stored (r : reading) (bs : list block) : forall out,
  stored_blocks bs -> all_bytes (data_of bs) ->
  blocks r (bits_of_bytes (stream_of bs)) out (out ++ data_of bs) [].
Proof.
  induction bs as [| [b d] rest IH]; intros out SB AB; [ destruct SB | ].
  destruct (stored_blocks_cons _ _ SB) as (OK & C).
  rewrite data_cons in AB |- *. cbn [fst snd] in *.
  apply all_bytes_app in AB as [ABd ABrest].
  destruct (block_bits b d OK ABd) as (pad & P5 & E).
  rewrite stream_cons, bits_of_bytes_app, E.
  destruct OK as (_ & _ & Dn). cbn [snd] in Dn.
  assert (Z.of_nat (2 ^ 16) = 65536) as P16
    by (rewrite Nat2Z.inj_pow; reflexivity).
  pose proof (Zlength_correct d) as ZL.
  assert (Datatypes.length d < 2 ^ 16)%nat as Hlen by lia.
  change (number_bits 2 0) with [false; false].
  cbn [app]. rewrite <- !app_assoc.
  destruct C as [(-> & L) | (NE & L & SBrest)].
  - (* the last block *)
    rewrite L. change (1 =? 1) with true.
    change (stream_of []) with (@nil Z).
    change (bits_of_bytes []) with (@nil bool).
    change (data_of []) with (@nil Z). rewrite (app_nil_r d).
    apply (last_block r 0). apply stored_body.
    constructor; try assumption.
    + lia.
    + apply Nat.divide_0_r.
  - (* a block that is not the last *)
    rewrite L. change (0 =? 1) with false.
    rewrite (app_assoc out).
    apply (block_then_more r 0 _ out (out ++ d)
             (bits_of_bytes (stream_of rest))).
    + apply stored_body. constructor; try assumption.
      * lia.
      * rewrite bits_of_bytes_length.
        exists (Datatypes.length (stream_of rest)). lia.
    + apply IH; assumption.
Qed.

(** ** The stream *)
Theorem stored_blocks_stream (r : reading) (bs : list block) :
  stored_blocks bs -> all_bytes (stream_of bs) ->
  deflate_as r (stream_of bs) (data_of bs).
Proof.
  intros SB AB. split; [ exact AB | ].
  exists []. split; [ | cbn; lia ].
  exact (blocks_of_stored r bs [] SB (all_bytes_data bs AB)).
Qed.

(** The same, asked of the data alone: if the data are bytes, so are the
    bytes of the stream. *)
Lemma all_bytes_stream (bs : list block) :
  stored_blocks bs -> all_bytes (data_of bs) -> all_bytes (stream_of bs).
Proof.
  induction bs as [| [b d] rest IH]; intros SB AB; [ destruct SB | ].
  destruct (stored_blocks_cons _ _ SB) as ((Bb & _ & Dn) & C).
  cbn [fst snd] in *.
  rewrite data_cons in AB. cbn [snd] in AB.
  apply all_bytes_app in AB as [ABd ABrest].
  destruct (lens_of_facts (Zlength d) Dn) as (L0 & L1 & N0 & N1 & _ & _).
  rewrite stream_cons. apply all_bytes_app. split.
  - unfold block_bytes, lens_of, lens. cbn [fst snd app].
    unfold all_bytes in *.
    repeat (apply Forall_cons; [ unfold is_byte; lia | ]). exact ABd.
  - destruct C as [(-> & _) | (_ & _ & SBrest)].
    + constructor.
    + apply IH; assumption.
Qed.

Theorem stored_blocks_are_streams (r : reading) (bs : list block) :
  stored_blocks bs -> all_bytes (data_of bs) ->
  deflate_as r (stream_of bs) (data_of bs).
Proof.
  intros SB AB. apply stored_blocks_stream; [ exact SB | ].
  apply all_bytes_stream; assumption.
Qed.

(** ** Two streams

    The two streams of [Blocks.v] in [spikes/storedblocks] are Deflate
    streams as RFC 1951 has it, and stand for their data. *)
Example one_block_is_a_stream :
  deflate [1; 2; 0; 253; 255; 72; 105] [72; 105].
Proof.
  apply (stored_blocks_are_streams rfc_1951 [(1, [72; 105])]).
  - apply one_block.
  - repeat constructor; unfold is_byte; lia.
Qed.
Example two_blocks_are_a_stream :
  deflate [0; 3; 0; 252; 255; 1; 2; 3; 1; 1; 0; 254; 255; 4] [1; 2; 3; 4].
Proof.
  apply (stored_blocks_are_streams rfc_1951 [(0, [1; 2; 3]); (1, [4])]).
  - apply two_blocks.
  - repeat constructor; unfold is_byte; lia.
Qed.
