(** * Data after a dictionary: bytes, and how much of the dictionary counts

    A DRAFT.  Proofs, not trusted text.  The review of 2026-12-27 asked
    for two things before a relation for a stream with a dictionary is
    trusted text, and the owner took its decisions.  Both are proven
    here, of the trusted relation for a series of blocks, and then of
    the two drafts of this spike.

    - **Bytes.**  The drafts take any numbers as a dictionary, and
      then give data that is not bytes: the review proved examples.
      [blocks_bytes]: if the data before the blocks is bytes, all the
      data after them is.  So with a dictionary of bytes the drafts
      give bytes: [deflate_after_bytes], [stream_after_bytes].  The
      drafts are not changed: a trusted text would ask that the
      dictionary is bytes.
    - **The cut.**  The drafts take all of a dictionary as the data
      before the stream, and zlib keeps its last 32,768 bytes.  No
      distance is greater than that.  [history_last]: the blocks stand
      for the same data after the last 32,768 bytes of a history as
      after all of it.  So the drafts give the same for a dictionary
      and for its last 32,768 bytes as history: [deflate_after_last],
      [body_after_last].  The identifier stays the Adler-32 of all the
      dictionary, and two dictionaries with the same end may have
      different identifiers. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateZlib ZlibStream.
Require Import DHistory DStream.
Import ListNotations.

(** ** Bytes *)

Lemma copy_bytes : forall count out distance,
  all_bytes out -> all_bytes (copy out distance count).
Proof.
  induction count as [|c IH]; intros out distance H; [exact H|].
  cbn [copy]. apply IH. apply Forall_app. split; [exact H|].
  constructor; [|constructor].
  destruct (Nat.lt_ge_cases (length out - distance) (length out)) as [L | L].
  - unfold all_bytes in H. rewrite Forall_forall in H.
    apply H. apply nth_In. exact L.
  - rewrite nth_overflow by exact L. unfold is_byte. lia.
Qed.

Lemma compressed_bytes r litlen dist bits out out' rest :
  compressed r litlen dist bits out out' rest ->
  all_bytes out -> all_bytes out'.
Proof.
  induction 1 as [| s c out bits out' rest Hs Hc _ IH
                  | s c lbits len d cd dbits distance out bits out' rest
                      _ _ _ _ _ _ IH]; intro B.
  - exact B.
  - apply IH. apply Forall_app. split; [exact B|].
    constructor; [|constructor]. unfold is_byte. lia.
  - apply IH. apply copy_bytes. exact B.
Qed.

Lemma block_body_bytes r btype bits out out' rest :
  block_body r btype bits out out' rest ->
  all_bytes out -> all_bytes out'.
Proof.
  intros [bits0 data out0 rest0 S | bits0 out0 out0' rest0 C
          | bits0 litlen dist middle out0 out0' rest0 _ C] B.
  - inversion S; subst. apply Forall_app. split; assumption.
  - exact (compressed_bytes _ _ _ _ _ _ _ C B).
  - exact (compressed_bytes _ _ _ _ _ _ _ C B).
Qed.

Theorem blocks_bytes r bits out out' rest :
  blocks r bits out out' rest -> all_bytes out -> all_bytes out'.
Proof.
  induction 1 as [btype bits out out' rest Hb
                 | btype bits out middle remaining out' rest Hb _ IH]; intro B.
  - exact (block_body_bytes _ _ _ _ _ _ Hb B).
  - exact (IH (block_body_bytes _ _ _ _ _ _ Hb B)).
Qed.

(** ** Anything may be put before the data that is before the blocks *)

Lemma copy_app : forall count pre x distance,
  distance <= length x ->
  copy (pre ++ x) distance count = pre ++ copy x distance count.
Proof.
  induction count as [|c IH]; intros pre x distance L; [reflexivity|].
  cbn [copy].
  assert (E : nth (length (pre ++ x) - distance) (pre ++ x) 0%Z
              = nth (length x - distance) x 0%Z).
  { rewrite length_app. rewrite app_nth2 by lia. f_equal. lia. }
  rewrite E, <- app_assoc. apply IH. rewrite length_app. simpl. lia.
Qed.

Lemma copy_length : forall count out distance,
  length (copy out distance count) = length out + count.
Proof.
  induction count as [|c IH]; intros out distance; cbn [copy]; [lia|].
  rewrite IH, length_app. simpl. lia.
Qed.

Lemma compressed_lift r litlen dist pre bits x x' rest :
  compressed r litlen dist bits x x' rest ->
  compressed r litlen dist bits (pre ++ x) (pre ++ x') rest.
Proof.
  induction 1 as [c out rest Hc
                 | s c out bits out' rest Hs Hc _ IH
                 | s c lbits len d cd dbits distance out bits out' rest
                     Hc Hl Hd Ht Hle _ IH].
  - now apply end_of_block.
  - apply (literal_byte r litlen dist s c); [exact Hs | exact Hc|].
    rewrite <- app_assoc. exact IH.
  - apply (length_and_distance r litlen dist s c lbits len d cd dbits distance);
      try assumption.
    + rewrite length_app. lia.
    + rewrite copy_app by lia. exact IH.
Qed.

Lemma block_body_lift r pre btype bits x x' rest :
  block_body r btype bits x x' rest ->
  block_body r btype bits (pre ++ x) (pre ++ x') rest.
Proof.
  intros [bits0 data out0 rest0 S | bits0 out0 out0' rest0 C
          | bits0 litlen dist middle out0 out0' rest0 D C].
  - rewrite app_assoc. now apply stored_body.
  - apply fixed_body. now apply compressed_lift.
  - apply (dynamic_body r bits0 litlen dist middle); [exact D|].
    now apply compressed_lift.
Qed.

Theorem blocks_lift r pre bits x x' rest :
  blocks r bits x x' rest -> blocks r bits (pre ++ x) (pre ++ x') rest.
Proof.
  induction 1 as [btype bits out out' rest Hb
                 | btype bits out middle remaining out' rest Hb _ IH].
  - apply last_block. now apply block_body_lift.
  - apply (block_then_more r btype bits (pre ++ out) (pre ++ middle) remaining);
      [now apply block_body_lift | exact IH].
Qed.

(** ** No distance is greater than 32,768 *)

Lemma distance_at_most (d : nat) (dbits : list bool) (distance : Z) :
  table_value distance_table d dbits distance -> (distance <= 32768)%Z.
Proof.
  intros (width & first & last & extra & Hin & _ & _ & Hle).
  assert (A : Forall (fun row : nat * nat * Z * Z => (snd row <= 32768)%Z)
                distance_table).
  { unfold distance_table. repeat constructor; cbn; lia. }
  rewrite Forall_forall in A. specialize (A _ Hin). cbn in A. lia.
Qed.

(** 32,768, as a number of bytes.  Written so that it is not unfolded
    into that many successors. *)
Definition far : nat := Z.to_nat 32768.
Lemma far_Z : Z.of_nat far = 32768%Z.
Proof. unfold far. apply Z2Nat.id. lia. Qed.
Global Opaque far.

(** ** The data before the blocks may be cut to its last 32,768 bytes *)

Lemma compressed_cut r litlen dist bits out out' rest :
  compressed r litlen dist bits out out' rest ->
  forall pre x, out = pre ++ x -> far <= length x ->
  exists x', out' = pre ++ x' /\ length x <= length x' /\
             compressed r litlen dist bits x x' rest.
Proof.
  induction 1 as [c out rest Hc
                 | s c out bits out' rest Hs Hc _ IH
                 | s c lbits len d cd dbits distance out bits out' rest
                     Hc Hl Hd Ht Hle _ IH]; intros pre x E L.
  - exists x. split; [exact E|]. split; [lia|]. now apply end_of_block.
  - destruct (IH pre (x ++ [Z.of_nat s])) as (x' & E' & L' & C).
    + rewrite E, <- app_assoc. reflexivity.
    + rewrite length_app. cbn [length]. lia.
    + exists x'. split; [exact E'|]. split.
      * rewrite length_app in L'. cbn [length] in L'. lia.
      * now apply (literal_byte r litlen dist s c).
  - assert (Hd32 := distance_at_most _ _ _ Ht).
    pose proof far_Z as FZ.
    assert (Hn : Z.to_nat distance <= length x) by lia.
    destruct (IH pre (copy x (Z.to_nat distance) (Z.to_nat len)))
      as (x' & E' & L' & C).
    + rewrite E. apply copy_app. exact Hn.
    + rewrite copy_length. lia.
    + exists x'. split; [exact E'|]. split.
      * rewrite copy_length in L'. lia.
      * apply (length_and_distance r litlen dist s c lbits len d cd dbits
                 distance); try assumption. lia.
Qed.

Lemma block_body_cut r btype bits out out' rest :
  block_body r btype bits out out' rest ->
  forall pre x, out = pre ++ x -> far <= length x ->
  exists x', out' = pre ++ x' /\ length x <= length x' /\
             block_body r btype bits x x' rest.
Proof.
  intros [bits0 data out0 rest0 S | bits0 out0 out0' rest0 C
          | bits0 litlen dist middle out0 out0' rest0 D C] pre x E L.
  - exists (x ++ data). split; [rewrite E, <- app_assoc; reflexivity|].
    split; [rewrite length_app; lia|]. now apply stored_body.
  - destruct (compressed_cut _ _ _ _ _ _ _ C pre x E L) as (x' & E' & L' & C').
    exists x'. split; [exact E'|]. split; [exact L'|]. now apply fixed_body.
  - destruct (compressed_cut _ _ _ _ _ _ _ C pre x E L) as (x' & E' & L' & C').
    exists x'. split; [exact E'|]. split; [exact L'|].
    now apply (dynamic_body r bits0 litlen dist middle).
Qed.

Theorem blocks_cut r bits out out' rest :
  blocks r bits out out' rest ->
  forall pre x, out = pre ++ x -> far <= length x ->
  exists x', out' = pre ++ x' /\ length x <= length x' /\
             blocks r bits x x' rest.
Proof.
  induction 1 as [btype bits out out' rest Hb
                 | btype bits out middle remaining out' rest Hb _ IH];
    intros pre x E L.
  - destruct (block_body_cut _ _ _ _ _ _ Hb pre x E L) as (x' & E' & L' & B).
    exists x'. split; [exact E'|]. split; [exact L'|]. now apply last_block.
  - destruct (block_body_cut _ _ _ _ _ _ Hb pre x E L) as (m & Em & Lm & B).
    destruct (IH pre m Em ltac:(lia)) as (x' & E' & L' & Bs).
    exists x'. split; [exact E'|]. split; [lia|].
    now apply (block_then_more r btype bits x m remaining).
Qed.

(** ** The same, of the data alone

    [history ++ data] is what stands after the blocks.  The last
    32,768 bytes of the history do as well as all of it, and any
    history with that end. *)
Definition last_n (n : nat) (l : list Z) : list Z := skipn (length l - n) l.

Theorem history_cut r bits pre h data rest :
  far <= length h ->
  (blocks r bits (pre ++ h) ((pre ++ h) ++ data) rest
   <-> blocks r bits h (h ++ data) rest).
Proof.
  intro L. split; intro B.
  - destruct (blocks_cut _ _ _ _ _ B pre h eq_refl L) as (x' & E & _ & B').
    rewrite <- app_assoc in E. apply app_inv_head in E. now subst x'.
  - rewrite <- app_assoc. now apply blocks_lift.
Qed.

Theorem history_last r bits before data rest :
  blocks r bits before (before ++ data) rest
  <-> blocks r bits (last_n far before) (last_n far before ++ data) rest.
Proof.
  unfold last_n.
  destruct (Nat.le_gt_cases (length before) far) as [S | G].
  - replace (length before - far) with 0 by lia. reflexivity.
  - rewrite <- (firstn_skipn (length before - far) before) at 1 2.
    apply history_cut. rewrite length_skipn. lia.
Qed.

(** Two histories with the same last 32,768 bytes give the same. *)
Corollary same_end_same_data r bits a b data rest :
  last_n far a = last_n far b ->
  blocks r bits a (a ++ data) rest -> blocks r bits b (b ++ data) rest.
Proof.
  intros E B. apply history_last. rewrite <- E.
  exact (proj1 (history_last r bits a data rest) B).
Qed.

(** ** The same, of the two drafts *)

Theorem deflate_after_bytes rd before bytes data :
  deflate_after rd before bytes data -> all_bytes before -> all_bytes data.
Proof.
  intros (_ & rest & B & _) Hb.
  apply blocks_bytes in B; [|exact Hb].
  apply Forall_app in B. exact (proj2 B).
Qed.

Theorem deflate_after_last rd before bytes data :
  deflate_after rd before bytes data
  <-> deflate_after rd (last_n far before) bytes data.
Proof.
  split; intros (A & rest & B & L); (split; [exact A|]); exists rest;
    (split; [|exact L]).
  - exact (proj1 (history_last rd _ before data rest) B).
  - exact (proj2 (history_last rd _ before data rest) B).
Qed.

(** What follows the header of a zlib stream that names a dictionary:
    the same with the dictionary's last 32,768 bytes as history. *)
Theorem body_after_last dict bytes data :
  body_after dict bytes data <->
  exists compressed trailer : list Z,
    bytes = compressed ++ trailer /\
    deflate_after zlib_1_4 (last_n far dict) compressed data /\
    all_bytes trailer /\ length trailer = 4%nat /\
    msb_first trailer = adler32 data.
Proof.
  split; intros (c & t & E & D & R); exists c, t; (split; [exact E|]);
    (split; [|exact R]).
  - exact (proj1 (deflate_after_last _ _ _ _) D).
  - exact (proj2 (deflate_after_last _ _ _ _) D).
Qed.

(** A whole stream with a dictionary of bytes stands for bytes. *)
Theorem stream_after_bytes dict bytes data :
  zlib_stream_after dict bytes data -> all_bytes dict -> all_bytes data.
Proof.
  intros (cmf & flg & dictid & rest & _ & _ & _ & _ & _ & B) Hd.
  destruct B as (c & t & _ & D & _).
  exact (deflate_after_bytes _ _ _ _ D Hd).
Qed.
