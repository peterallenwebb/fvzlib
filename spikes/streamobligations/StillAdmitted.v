(** * Runs that the text still lets by

    Results about the text, kept so that what it does not say is not
    lost.  zlib makes none of these runs.

    Before 2026-12-26 this file held one run: the stream of [aa] with
    its check cut short and room for exactly the data.  Obligation 22
    now refuses it: it is [stops_at_cut_check] of [WrongDecoders.v].

    Three things are here now.

    - **A byte of a block, and no room.**  The source is a header and
      one byte of a block, and the destination has no room.  zlib uses
      all three bytes, since nothing has to be written, and
      [uncompress2] answers "bad data" with three bytes used.  The run
      here takes the header, as obligation 23 has it, stops there, and
      answers that it could do nothing; and [uncompress2] then answers
      "buffer error" with two bytes used.  Nothing in the text says that
      a call with no room reads on while nothing has to be written.
      Obligation 23 is of the header only.  The assistant found this on
      2026-12-26.  What to promise is not decided.

    - **A header alone, and the second relation by itself.**  The
      second relation for [uncompress2], with no stream beside it, still
      takes "buffer error" with nothing used of a header alone and no
      room.  The calls of a stream that lives do not:
      [plain_header_result] of [HeaderAlone.v].  A claim about the C is
      to show both.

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

(** ** A byte of a block, and no room *)

Definition header_and_byte : list Z := [120; 156; 3]%Z.
Definition takes_header : event :=
  (grant header_and_byte 0,
   {| ret := Z_OK; used := 2; written := []; asked := false;
      total_in := 2; total_out := 0; adler := adler32 [] |}).
Definition stalls : event :=
  (grant [3]%Z 0,
   {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
      total_in := 2; total_out := 0; adler := adler32 [] |}).
Definition stalled_life : life :=
  {| state_granted := true; init_ret := Z_OK; calls := [takes_header; stalls];
     ended := Some (Z_OK, [The_state]) |}.

Lemma stalls_meets : meets Zlib_wrapped [takes_header; stalls].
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
    split; [end_not_in_hand (@nil Z) header_and_byte
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _. split; [|split; [check21|]].
    + end_not_in_hand [120; 156]%Z [3]%Z.
    + intros d H N Hr. inversion Hr.
Qed.

Theorem a_byte_of_a_block_accepted :
  lives Zlib_wrapped stalled_life /\ expands_within [takes_header; stalls] /\
  uncompress2_calls header_and_byte 0 stalled_life Z_BUF_ERROR [] 0 2 /\
  uncompress2_strong header_and_byte 0 (memory_of stalled_life)
    Z_BUF_ERROR [] 0 2.
Proof.
  assert (L : lives Zlib_wrapped stalled_life) by (alive stalls_meets).
  assert (C : uncompress2_calls header_and_byte 0 stalled_life
                Z_BUF_ERROR [] 0 2).
  { exists [takes_header], stalls. split; [reflexivity|]. split.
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

(** ** A header alone, and the second relation by itself *)

Theorem header_alone_by_itself :
  uncompress2_strong [120; 156]%Z 0 Granted Uncompress.Z_BUF_ERROR [] 0 0.
Proof.
  intros _.
  assert (Hno : forall used data,
            ~ Uncompress.begins_with [120; 156]%Z used data).
  { intros used data (Hn & c & f & comp & tr & Etr & _ & _ & _ & L & _).
    apply (f_equal (@length Z)) in Etr. rewrite length_firstn in Etr.
    rewrite !length_app, L in Etr. simpl in Etr. lia. }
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
      injection Hsrc as _ _ Hnil. symmetry in Hnil.
      apply app_eq_nil in Hnil as [-> _].
      apply (whole_is_decoded Raw) in Hd. vm_compute in Hd. discriminate Hd.
  - (* own_results *)
    split.
    + intros id Hd. exfalso. apply dictionary_needs_six in Hd.
      vm_compute in Hd. lia.
    + intros cmf flg rest Hsrc Hno'. exfalso. injection Hsrc as <- <- _.
      exact (Hno' _ header_default).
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
