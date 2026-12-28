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

    Then it held a header and a byte of a block with no room, by the
    second relation with no stream beside it: "buffer error" with two
    bytes used.  The second relation has a clause since 2026-12-27 that
    refuses it: [block_byte_not_uncompress2] of [WrongDecoders.v].

    Two things are here now.

    - **All of a body taken with no room.**  The collaborator's, from
      the review of 2026-12-27.  The source is the stream of [aa]
      without its check, and the destination has no room.  zlib stops
      at the first byte that waits to be written: [uncompress2] answers
      "buffer error" with four bytes used.  The run here takes all six
      bytes and writes nothing, and the next call, given nothing,
      answers "buffer error", which the loop of [uncompr.c] makes "bad
      data" with six used.  Obligation 24 is of a call that leaves
      input unread, and this one leaves none.  The clause for a check
      cut short is of a destination with room for the data.  The review
      found no such difference between the step 4 function and zlib.
      If a caller needs the exact result of a source cut short with too
      little room, the text has to say how far a call may read ahead.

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
  Uncompress2Calls UncompressPattern.
Import ListNotations.

Definition grant (bs : list Z) (n : nat) : call :=
  {| given := bs; room := n; how := No_flush; granted := true |}.

(** ** All of a body taken with no room *)

Definition body_of_aa : list Z := [120; 156; 75; 76; 4; 0]%Z.
Definition takes_body : event :=
  (grant body_of_aa 0,
   {| ret := Z_OK; used := 6; written := []; asked := false;
      total_in := 6; total_out := 0; adler := adler32 [] |}).
Definition given_nothing : event :=
  (grant (@nil Z) 0,
   {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
      total_in := 6; total_out := 0; adler := adler32 [] |}).
Definition reads_ahead_life : life :=
  {| state_granted := true; init_ret := Z_OK;
     calls := [takes_body; given_nothing];
     ended := Some (Z_OK, [The_state]) |}.

Lemma reads_ahead_meets : meets Zlib_wrapped [takes_body; given_nothing].
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_nothing.
    + within.
    + data_and_check (@nil Z).
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _.
    split; [end_not_in_hand (@nil Z) body_of_aa
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + data_and_check (@nil Z).
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _. split; [|split; [check21|]].
    + end_not_in_hand body_of_aa (@nil Z).
    + intros d H N Hr. inversion Hr.
Qed.

Theorem reads_ahead_accepted :
  lives Zlib_wrapped reads_ahead_life /\
  expands_within [takes_body; given_nothing] /\
  uncompress2_calls body_of_aa 0 reads_ahead_life Z_DATA_ERROR [] 0 6 /\
  uncompress2_strong body_of_aa 0 (memory_of reads_ahead_life)
    Z_DATA_ERROR [] 0 6.
Proof.
  assert (L : lives Zlib_wrapped reads_ahead_life)
    by (alive reads_ahead_meets).
  assert (C : uncompress2_calls body_of_aa 0 reads_ahead_life
                Z_DATA_ERROR [] 0 6).
  { exists [takes_body], given_nothing. split; [reflexivity|]. split.
    - intros [|a [|b [|c h]]] e rest Heq; inversion Heq; subst;
        repeat split; try reflexivity.
      + intros ? H. inversion H.
      + intros ? [<-|[]]. reflexivity.
    - repeat split; try reflexivity. discriminate. }
  split; [exact L|]. split.
  - intros [|a [|b [|c h]]] e rest Heq; inversion Heq; subst;
      apply Nat.leb_le; vm_compute; reflexivity.
  - split; [exact C|]. exact (calls_strong _ _ _ _ _ _ _ L C).
Qed.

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
