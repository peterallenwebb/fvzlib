(** * Runs that the text still lets by

    Results about the text, kept so that what it does not say is not
    lost.  zlib makes none of these runs.

    Before 2026-12-26 this file held the stream of [aa] with its check
    cut short and room for exactly the data.  Obligation 22 refuses it:
    it is [stops_at_cut_check] of [WrongDecoders.v].  Then it held a
    header and a byte of a block with no room, where the run stopped at
    the header.  Obligation 24 refuses that: it is
    [stalls_at_block_byte] of [WrongDecoders.v].  And it held a header
    alone, by the second relation with no stream beside it.  The second
    relation now refuses that too: [header_alone_not_uncompress2].

    Two things are here now.

    - **A byte of a block, and the second relation by itself.**  The
      source is a header and one byte of a block, and the destination
      has no room.  zlib uses all three bytes and [uncompress2] answers
      "bad data".  The second relation, with no stream beside it, still
      takes "buffer error" with two bytes used.  The calls of a stream
      that lives do not: [block_byte_calls] below, by obligation 24.  A
      clause in the second relation of the shape of
      [calls_buffer_error_needs_more] of [Unread.v] would refuse it.
      Nobody has decided that.

    - **A window asked for at a wrong check.**  The collaborator's, from
      the review of 2026-12-26.  Given the stream of [aa] with a wrong
      check and room for the data, zlib answers "bad data" and asks for
      no window.  The run here asks, is refused, and answers "no
      memory".  Obligation 21 is of a call that was not refused memory.
      The owner decided that when a window is asked for stays with the
      function, so this is a limit that is meant. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode.
From fvzlib.format Require Import DeflateZlib DeflateZlibFacts ZlibStream.
From fvzlib.format Require Import ZlibDecode ZlibDecodeFacts ZlibTests.
From fvzlib.api Require Uncompress.
Require Import InflateStream InflateLoop CaseFacts Cases Uncompress2
  Uncompress2Calls UncompressPattern Unread.
Import ListNotations.

(** ** A byte of a block, and the second relation by itself *)

Definition header_and_byte : list Z := [120; 156; 3]%Z.

Theorem block_byte_by_itself :
  uncompress2_strong header_and_byte 0 Granted Uncompress.Z_BUF_ERROR [] 0 2.
Proof.
  intros _.
  assert (Hno : forall used data,
            ~ Uncompress.begins_with header_and_byte used data).
  { intros used data (Hn & c & f & comp & tr & Etr & _ & _ & _ & L & _).
    apply (f_equal (@length Z)) in Etr. rewrite length_firstn in Etr.
    rewrite !length_app, L in Etr. unfold header_and_byte in Etr.
    simpl in Etr. lia. }
  split; [|split].
  - (* set_up *)
    split; [simpl; lia|]. split; [lia|]. split; [simpl; lia|]. split.
    + intros used data Hb. exfalso. exact (Hno _ _ Hb).
    + intros cmf flg compressed after data Hsrc Hh Hd.
      split; [exists data; reflexivity|]. split; [lia | lia].
  - (* with_memory *)
    split; [right; right; reflexivity|].
    split; [intro H; vm_compute in H; discriminate H|].
    split; [intros _; simpl; lia|].
    split; [intro H; vm_compute in H; discriminate H|].
    split; [intros used data Hb; exfalso; exact (Hno _ _ Hb)|].
    split.
    + intros cmf flg compressed after rest data Hsrc _ _ H4 _ _. exfalso.
      apply (f_equal (@length Z)) in Hsrc. rewrite !length_app, H4 in Hsrc.
      simpl in Hsrc. lia.
    + intros cmf flg compressed after data Hsrc _ Hd _ _. exfalso.
      apply (whole_is_decoded Raw) in Hd.
      injection Hsrc as _ _ Hrest.
      destruct compressed as [|x [|y t]].
      * vm_compute in Hd. discriminate Hd.
      * injection Hrest as <- _. vm_compute in Hd. discriminate Hd.
      * discriminate Hrest.
  - (* own_results *)
    split; [|split].
    + intros id Hd. exfalso. apply dictionary_needs_six in Hd.
      vm_compute in Hd. lia.
    + intros cmf flg rest Hsrc Hno'. exfalso. injection Hsrc as <- <- _.
      exact (Hno' _ header_default).
    + intros [Hlen | (_ & cmf & flg & rest & Hsrc & Hh)]; exfalso.
      * simpl in Hlen. lia.
      * injection Hsrc as <- <- _.
        apply (header_ok_iff 120 156 true) in Hh;
          [|unfold is_byte; lia..].
        destruct Hh as [_ Hf]. vm_compute in Hf. discriminate Hf.
Qed.

(** The calls of a stream that lives do not give it. *)
Theorem block_byte_calls (l : life) (dest : list Z) :
  lives Zlib_wrapped l ->
  ~ uncompress2_calls header_and_byte 0 l Uncompress.Z_BUF_ERROR dest 0 2.
Proof.
  intros Hl Hc.
  assert (Hb : all_bytes header_and_byte) by bytes.
  pose proof (calls_buffer_error_needs_more _ _ _ _ _ _ _ Hb Hl Hc eq_refl
                [3; 0; 0; 0; 0; 1]%Z []
                (header_can_end_empty _ _ header_default)) as F.
  inversion F.
Qed.

Definition grant (bs : list Z) (n : nat) : call :=
  {| given := bs; room := n; how := No_flush; granted := true |}.

(** ** A window asked for at a wrong check *)

Definition wrong_aa : list Z := [120; 156; 75; 76; 4; 0; 1; 37; 0; 196]%Z.
Definition asks_on_bad : event :=
  ({| given := wrong_aa; room := 2; how := No_flush; granted := false |},
   {| ret := Z_MEM_ERROR; used := 10; written := [97; 97]%Z; asked := true;
      total_in := 0; total_out := 0; adler := adler32 [] |}).
Definition asks_life : life :=
  {| state_granted := true; init_ret := Z_OK; calls := [asks_on_bad];
     ended := Some (Z_OK, [The_state]) |}.

Lemma asks_on_bad_meets : meets Zlib_wrapped [asks_on_bad].
Proof.
  apply meets_by_each. cbn [each_from]. split; [split | exact I].
  - never.
    + wrote_of_part [1; 37; 0; 196]%Z.
    + within.
    + intros _. left. split; reflexivity.
    + data_and_check [1; 37; 0; 196]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. discriminate (Hg eq_refl).
Qed.

Theorem asks_on_bad_accepted :
  lives Zlib_wrapped asks_life /\ expands_within [asks_on_bad] /\
  memory_of asks_life = No_window /\
  uncompress2_calls wrong_aa 2 asks_life Z_MEM_ERROR [97; 97]%Z 2 10 /\
  uncompress2_strong wrong_aa 2 No_window Z_MEM_ERROR [97; 97]%Z 2 10.
Proof.
  assert (L : lives Zlib_wrapped asks_life) by (alive asks_on_bad_meets).
  assert (C : uncompress2_calls wrong_aa 2 asks_life
                Z_MEM_ERROR [97; 97]%Z 2 10).
  { exists [], asks_on_bad. split; [reflexivity|]. split.
    - intros [|a [|b r]] e t E; try discriminate.
      inversion E; subst. repeat split; try reflexivity. intros x [].
    - repeat split; try reflexivity. discriminate. }
  split; [exact L|]. split.
  - intros [|x [|y r]] ev rest H; try discriminate.
    inversion H; subst. apply Nat.leb_le. vm_compute. reflexivity.
  - split; [reflexivity|]. split; [exact C|].
    exact (calls_strong _ _ _ _ _ _ _ L C).
Qed.
