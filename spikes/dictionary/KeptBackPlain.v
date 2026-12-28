(** * Data kept back in the middle of a stream, with no dictionary: the text lets it by

    A result about the obligations of [spikes/streamobligations], which
    the owner has decided, kept so that what they do not say is not
    lost.  zlib does not make this run.  It is here, and not in that
    spike, because it was found by reading the drafts for a dictionary,
    on 2026-12-28; nothing of that spike is changed.

    The stream is zlib's, of [aaaaaa] and then a sync flush: after the
    header, a block that is not the last, and the empty stored block.
    zlib, given the twelve bytes with room, writes [aaaaaa].

    The run here is given the twelve bytes with room for 64 and
    [Z_SYNC_FLUSH]: it uses them all, writes nothing, and returns
    [Z_OK].  Given nothing more, it returns [Z_BUF_ERROR].  **The
    obligations are met:** [kept_back_meets].

    So the gap of [DKeptBack.v] is not of the drafts for a dictionary
    alone.  Obligation 13 is of a stream all of whose data has been
    used; 17 is met by a call that uses all it was given; 24 is of a
    call that leaves input unread.  Nothing says that the data of the
    blocks a call has used is written when there is room. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode.
From fvzlib.format Require Import DeflateZlib DeflateZlibFacts ZlibStream.
From fvzlib.format Require Import ZlibDecode ZlibDecodeFacts ZlibTests.
Require Import InflateStream InflateLoop CaseFacts Cases.
Import ListNotations.

Definition sync (bs : list Z) (n : nat) : call :=
  {| given := bs; room := n; how := Sync_flush; granted := true |}.

Definition flushed : list Z := [120; 156; 74; 76; 4; 1; 0; 0; 0; 0; 255; 255]%Z.
Definition holds_back : event :=
  (sync flushed 64,
   {| ret := Z_OK; used := 12; written := []; asked := false;
      total_in := 12; total_out := 0; adler := adler32 [] |}).
Definition stalls : event :=
  (sync (@nil Z) 64,
   {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
      total_in := 12; total_out := 0; adler := adler32 [] |}).

Theorem kept_back_meets : meets Zlib_wrapped [holds_back; stalls].
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _.
    split; [end_not_in_hand (@nil Z) flushed
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _. split; [|split; [check21|]].
    + end_not_in_hand flushed (@nil Z).
    + intros data [after H] _ _. exfalso.
      change (all_used ([] ++ [holds_back])) with flushed in H.
      destruct (data_in_hand flushed data after ltac:(bytes) H) as [m [Hm _]].
      vm_compute in Hm. discriminate Hm.
Qed.
