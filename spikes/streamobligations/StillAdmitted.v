(** * A run that the text still lets by

    After the collaborator's, from the review of the branch of
    2026-12-26.  Their two runs had a whole wrong check and room for
    exactly the data.  Obligation 21 now refuses both: they are
    [stalled] and [stops_at_check] of [WrongDecoders.v].

    This is the same run with the check cut short: the stream of [aa]
    less its last byte, and room for exactly the two letters.  zlib uses
    all nine bytes, and [uncompress2] answers "bad data" with nine bytes
    used.  The run here writes both letters, stops before the three
    bytes of the check, and answers that it could do nothing; and
    [uncompress2] then answers "buffer error" with six bytes used.  It
    meets every obligation, lives, stays within the bound on what is
    written, and is taken by both relations for [uncompress2].

    Why the text lets it by.  Obligation 21 is of four bytes after the
    data, and here there are three.  Obligation 16 is of a stream that
    is whole.  Obligation 17 lets a call stop when its room is full, and
    room for nothing is full.

    The review said to treat a check that is cut short apart from a
    whole wrong one.  What to promise of it is not decided.  The data
    written is protected either way, by obligation 15.  With more room
    than the data the answer is settled: "buffer error" needs a full
    destination, so it is "bad data".  With less room than the data it
    is settled too: [ShortRoom.v]. *)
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

(** The stream of [aa] less the last byte of its check. *)
Definition cut_aa : list Z := [120;156;75;76;4;0;1;37;0]%Z.
Definition full : event :=
  (grant cut_aa 2,
   {| ret := Z_OK; used := 6; written := [97;97]%Z; asked := true;
      total_in := 6; total_out := 2; adler := adler32 [97;97]%Z |}).
Definition waits : event :=
  (grant [1;37;0]%Z 0,
   {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
      total_in := 6; total_out := 2; adler := adler32 [97;97]%Z |}).
Definition stopped : life :=
  {| state_granted := true; init_ret := Z_OK; calls := [full;waits];
     ended := Some (Z_OK, [The_window;The_state]) |}.

Lemma cut_check_meets : meets Zlib_wrapped [full;waits].
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of_part (@nil Z).
    + within.
    + data_and_check (@nil Z).
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _.
    split; [end_not_in_hand (@nil Z) cut_aa | split; [check21 | no_data_yet]].
  - never.
    + wrote_of_part (@nil Z).
    + within.
    + data_and_check (@nil Z).
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _. split; [|split; [check21|]].
    + end_not_in_hand [120;156;75;76;4;0]%Z [1;37;0]%Z.
    + intros d H N Hr. inversion Hr.
Qed.

Theorem cut_check_accepted :
  lives Zlib_wrapped stopped /\ expands_within [full;waits] /\
  uncompress2_calls cut_aa 2 stopped Z_BUF_ERROR [97;97]%Z 2 6 /\
  uncompress2_strong cut_aa 2 (memory_of stopped) Z_BUF_ERROR [97;97]%Z 2 6.
Proof.
  assert (L : lives Zlib_wrapped stopped) by (alive cut_check_meets).
  assert (C : uncompress2_calls cut_aa 2 stopped Z_BUF_ERROR [97;97]%Z 2 6).
  { exists [full], waits. split; [reflexivity|]. split.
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
