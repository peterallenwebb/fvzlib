(** * Runs that are wrong on purpose

    A DRAFT.  Proofs, not trusted text.

    Each run here is what a wrong decoder would do.  None was done by
    zlib.  Each must fail the obligations, and each theorem says which
    obligation it is that fails.

    The first part holds the runs of the first text.  The second holds
    the runs the collaborator's review found that the first text let
    through: each was proven to meet that text, and each fails this
    one.  The third holds the runs of the review of the owner's
    decisions: each stops with input left where zlib reads on, and each
    fails obligation 24. *)

From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode.
From fvzlib.format Require Import DeflateZlib DeflateZlibFacts ZlibStream.
From fvzlib.format Require Import ZlibDecode ZlibDecodeFacts ZlibTests.
Require Import InflateStream InflateLoop CaseFacts CaseRuns Cases.
From fvzlib.api Require Uncompress.
Require Import Uncompress2 Uncompress2Calls UncompressPattern.
Import ListNotations.

Definition call_of (g : list Z) (r : nat) : call :=
  {| given := g; room := r; how := No_flush; granted := true |}.

Ltac given_bytes :=
  let e := fresh in let H := fresh in
  intros e H; simpl in H;
  repeat (destruct H as [<- | H]; [bytes|]); contradiction H.

(** What the obligations say of the first call of a run. *)
Ltac first_call H :=
  destruct (H [] _ _ eq_refl ltac:(given_bytes)) as (Hn & Ha).

(** What they say of the second. *)
Ltac second_call H :=
  destruct (H [_] _ _ eq_refl ltac:(given_bytes)) as (Hn & Ha).

Ltac open_always Ha :=
  unfold always_done in Ha; cbn [fst snd how granted asked call_of] in Ha.

(** * The runs of the first text *)

(** ** It holds output back

    The raw stream [73 c4 06 00], 21 bytes of [A], with room for one.  The
    first call is zlib's own.  The second, given room for one byte more
    and no input, writes nothing and returns [Z_BUF_ERROR], where zlib
    writes a byte. *)
Definition holds_back : list event :=
  [(call_of [115; 196; 6; 0]%Z 1,
    {| ret := Z_OK; used := 4; written := [65%Z]; asked := true;
       total_in := 4; total_out := 1; adler := 0%Z |});
   (call_of [] 1,
    {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
       total_in := 4; total_out := 1; adler := 0%Z |})].

(** It does nothing a caller must be safe from. *)
Theorem holds_back_is_safe :
  each_from (never_done Raw) [] holds_back.
Proof.
  cbn [each_from]. split; [|split; [|exact I]].
  - never.
    + wrote_of raw_stream.
    + within.
  - never.
    + wrote_of raw_stream.
    + within.
Qed.

(** It fails obligation 13, draining.  The room is one byte, so the end is
    not within reach and obligation 16 asks nothing of the call. *)
Theorem holds_back_fails : ~ meets Raw holds_back.
Proof.
  intro H. second_call H. open_always Ha.
  destruct Ha as (_ & _ & _ & Hrest); [intros e' [<- | []]; not_final|].
  destruct (Hrest ltac:(intro; reflexivity)) as (_ & _ & H13).
  apply (H13 As raw_stream); [not_this | simpl; lia | reflexivity].
Qed.

(** The second call again and again is a run of any length that is safe:
    a caller that goes on calling while it knows data is owed gets the
    same answer for ever.  The loop of [follows] stops at the first
    [Z_BUF_ERROR], and so stops early, with data missing.  Neither a
    bound on calls nor a right end is a consequence of safety. *)

(** ** It reads past the end

    The zlib stream of [aa] and one byte more.  It uses all eleven. *)
Definition reads_past : list event :=
  [(call_of [120; 156; 75; 76; 4; 0; 1; 37; 0; 195; 0]%Z 64,
    {| ret := Z_STREAM_END; used := 11; written := [97; 97]%Z;
       asked := false; total_in := 11; total_out := 2;
       adler := 19202243%Z |})].

(** It fails obligation 4.  It fails obligation 3 as well: the eleven
    bytes are not a stream. *)
Theorem reads_past_fails : ~ meets Zlib_wrapped reads_past.
Proof.
  intro H. first_call H. obl Hn.
  specialize (O4 10 [97; 97]%Z ltac:(simpl; lia) aa_stream).
  simpl in O4. discriminate O4.
Qed.

(** ** It reports the end early

    The raw stream, room for one byte: one byte written, and
    [Z_STREAM_END]. *)
Definition ends_early : list event :=
  [(call_of [115; 196; 6; 0]%Z 1,
    {| ret := Z_STREAM_END; used := 4; written := [65%Z]; asked := false;
       total_in := 4; total_out := 1; adler := 0%Z |})].

(** It fails obligation 3. *)
Theorem ends_early_fails : ~ meets Raw ends_early.
Proof.
  intro H. first_call H. obl Hn.
  specialize (O3 eq_refl). apply whole_is_decoded in O3.
  vm_compute in O3. discriminate O3.
Qed.

(** ** It writes a wrong byte *)
Definition writes_wrong : list event :=
  [(call_of [115; 196; 6; 0]%Z 1,
    {| ret := Z_OK; used := 4; written := [66%Z]; asked := false;
       total_in := 4; total_out := 1; adler := 0%Z |})].

(** It fails obligation 2. *)
Theorem writes_wrong_fails : ~ meets Raw writes_wrong.
Proof.
  intro H. first_call H. obl Hn.
  destruct (O2 [] As raw_stream) as (rest & Hrest).
  vm_compute in Hrest. discriminate Hrest.
Qed.

(** ** It says there is no memory, having asked for none

    This is the decoder that the relation of [uncompress] cannot tell from
    a right one: [mem_error_meets_spec] of [UncompressFacts.v]. *)
Definition refuses : list event :=
  [(call_of [115; 196; 6; 0]%Z 64,
    {| ret := Z_MEM_ERROR; used := 0; written := []; asked := false;
       total_in := 0; total_out := 0; adler := 0%Z |})].

(** It fails obligation 7. *)
Theorem refuses_fails : ~ meets Raw refuses.
Proof.
  intro H. first_call H. obl Hn.
  destruct (O7 eq_refl) as [(Hasked & _) | (e' & [] & _)].
  discriminate Hasked.
Qed.

(** ** It answers [Z_BUF_ERROR] though it has input and room

    Room for one byte, so the end is not within reach and obligation 16
    asks nothing. *)
Definition will_not_start : list event :=
  [(call_of [115; 196; 6; 0]%Z 1,
    {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
       total_in := 0; total_out := 0; adler := 0%Z |})].

(** It fails obligation 17, where a call stops.  In the first text it was
    obligation 12. *)
Theorem will_not_start_fails : ~ meets Raw will_not_start.
Proof.
  intro H. first_call H. obl Hn.
  destruct (O17 ltac:(right; reflexivity)) as [Hu | Hw];
    [vm_compute in Hu; discriminate Hu | vm_compute in Hw; discriminate Hw].
Qed.

(** ** It leaves the counters behind without a memory error *)
Definition miscounts : list event :=
  [(call_of [115; 196; 6; 0]%Z 1,
    {| ret := Z_OK; used := 4; written := [65%Z]; asked := true;
       total_in := 0; total_out := 0; adler := 0%Z |})].

(** It fails obligation 10. *)
Theorem miscounts_fails : ~ meets Raw miscounts.
Proof.
  intro H. first_call H. obl Hn.
  vm_compute in O10i. discriminate O10i.
Qed.

(** ** It uses the check of a zlib stream while output waits for room

    The zlib stream of [aa], room for one byte.  It uses all ten bytes.
    zlib uses five and leaves the rest.  A loop like that of [uncompress]
    would then take the stream for incomplete. *)
Definition reads_check_early : list event :=
  [(call_of [120; 156; 75; 76; 4; 0; 1; 37; 0; 195]%Z 1,
    {| ret := Z_OK; used := 10; written := [97%Z]; asked := true;
       total_in := 10; total_out := 1; adler := 6422626%Z |})].

(** It fails obligation 15. *)
Theorem reads_check_early_fails : ~ meets Zlib_wrapped reads_check_early.
Proof.
  intro H. first_call H. obl Hn.
  destruct (O15 eq_refl) as (_ & H15).
  destruct (H15 [97; 97]%Z [1; 37; 0; 195]%Z) as (Hall & _).
  - exists 120%Z, 156%Z, [75; 76; 4; 0]%Z.
    split; [reflexivity | split; [exact header_default | exact aa_deflate]].
  - specialize (Hall ltac:(discriminate)). vm_compute in Hall.
    discriminate Hall.
Qed.

(** ** It has the whole stream and room for it, and does not say the end *)
Definition stops_short : list event :=
  [(call_of [115; 196; 6; 0]%Z 64,
    {| ret := Z_OK; used := 4; written := As; asked := true;
       total_in := 4; total_out := 21; adler := 0%Z |})].

(** It fails obligation 16. *)
Theorem stops_short_fails : ~ meets Raw stops_short.
Proof.
  intro H. first_call H. open_always Ha.
  destruct Ha as (_ & _ & _ & Hrest); [intros e' []|].
  destruct (Hrest ltac:(intro; reflexivity)) as (H16 & _).
  specialize (H16 4 As raw_stream ltac:(simpl; lia)). discriminate H16.
Qed.

(** ** It is refused memory and goes on as if it had it *)
Definition swallows_refusal : list event :=
  [({| given := [115; 196; 6; 0]%Z; room := 1; how := No_flush;
       granted := false |},
    {| ret := Z_OK; used := 4; written := [65%Z]; asked := true;
       total_in := 4; total_out := 1; adler := 0%Z |})].

(** It fails obligation 7. *)
Theorem swallows_refusal_fails : ~ meets Raw swallows_refusal.
Proof.
  intro H. first_call H. obl Hn.
  specialize (O7r eq_refl eq_refl). discriminate O7r.
Qed.

(** ** Why obligation 15 is there

    The run of [reads_check_early], and one call more with nothing left to
    give.  The loop of [uncompr.c] would answer "bad data", of a source
    that is a whole stream. *)
Theorem check_early_misleads :
  let source := [120; 156; 75; 76; 4; 0; 1; 37; 0; 195]%Z in
  let run := reads_check_early ++
             [(call_of [] 0,
               {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
                  total_in := 10; total_out := 1; adler := 6422626%Z |})] in
  result_of source run Z_BUF_ERROR = Uncompress.Z_DATA_ERROR /\
  Uncompress.begins_with source 10 [97; 97]%Z.
Proof.
  split; [reflexivity|]. split; [simpl; lia | exact aa_stream].
Qed.

(** * The runs the review found

    Source: the collaborator's review of the first text, 2026-12-25.  Each
    of these met the first text.  The review proved it. *)

(** ** It hides a request for a dictionary

    A header that names a dictionary, answered with "bad data".  No stream
    begins with such a header, so obligation 5 does not object. *)
Definition masks_dictionary : list event :=
  [(call_of [120; 187; 1; 2; 3; 4; 0]%Z 64,
    {| ret := Z_DATA_ERROR; used := 6; written := []; asked := false;
       total_in := 6; total_out := 0; adler := 1%Z |})].

(** It fails obligation 18. *)
Theorem masks_dictionary_fails : ~ meets Zlib_wrapped masks_dictionary.
Proof.
  intro H. first_call H. open_always Ha.
  destruct Ha as (H18 & _); [intros e' []|].
  destruct (H18 eq_refl 16909060%Z names_dictionary_16909060) as (Hret & _).
  discriminate Hret.
Qed.

(** ** It writes other bytes where the check is wrong

    The zlib stream of [aa] with the last byte of its check changed.  It
    writes [bb] and answers "bad data".  No stream begins with these
    bytes, so obligation 2 asks nothing of what is written. *)
Definition wrong_bytes : list event :=
  [(call_of [120; 156; 75; 76; 4; 0; 1; 37; 0; 196]%Z 64,
    {| ret := Z_DATA_ERROR; used := 10; written := [98; 98]%Z; asked := false;
       total_in := 10; total_out := 2; adler := adler32 [98; 98]%Z |})].

(** It fails obligation 15. *)
Theorem wrong_bytes_fails : ~ meets Zlib_wrapped wrong_bytes.
Proof.
  intro H. first_call H. obl Hn.
  destruct (O15 eq_refl) as (H15 & _).
  destruct (H15 [] [97; 97]%Z [1; 37; 0; 196]%Z) as (rest & Hrest).
  - exists 120%Z, 156%Z, [75; 76; 4; 0]%Z.
    split; [reflexivity | split; [exact header_default | exact aa_deflate]].
  - vm_compute in Hrest. discriminate Hrest.
Qed.

(** And [uncompress2] may not give back [bb] of that source. *)
Theorem wrong_bytes_not_uncompress2 :
  ~ uncompress2_strong [120; 156; 75; 76; 4; 0; 1; 37; 0; 196]%Z 64 Granted
      Uncompress.Z_DATA_ERROR [98; 98]%Z 2 10.
Proof.
  intro H. destruct (H ltac:(bytes)) as ((_ & _ & _ & _ & Hdata) & _).
  destruct (Hdata 120%Z 156%Z [75; 76; 4; 0]%Z [1; 37; 0; 196]%Z [97; 97]%Z
              eq_refl header_default aa_deflate) as ((rest & Hrest) & _).
  vm_compute in Hrest. discriminate Hrest.
Qed.

(** ** It stops with input and room to spare *)

(** With [Z_FINISH]: four bytes given, room for one, nothing done. *)
Definition idle_finish : list event :=
  [({| given := [115; 196; 6; 0]%Z; room := 1; how := Finish;
       granted := true |},
    {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
       total_in := 0; total_out := 0; adler := 0%Z |})].

(** It fails obligation 17. *)
Theorem idle_finish_fails : ~ meets Raw idle_finish.
Proof.
  intro H. first_call H. obl Hn.
  destruct (O17 ltac:(right; reflexivity)) as [Hu | Hw];
    [vm_compute in Hu; discriminate Hu | vm_compute in Hw; discriminate Hw].
Qed.

(** Nine bytes of the stream of [aa] given, room for 64: one byte used,
    and [Z_OK]. *)
Definition spare_both : list event :=
  [(call_of [120; 156; 75; 76; 4; 0; 1; 37; 0]%Z 64,
    {| ret := Z_OK; used := 1; written := []; asked := false;
       total_in := 1; total_out := 0; adler := 1%Z |})].

(** It fails obligation 17. *)
Theorem spare_both_fails : ~ meets Zlib_wrapped spare_both.
Proof.
  intro H. first_call H. obl Hn.
  destruct (O17 ltac:(left; reflexivity)) as [Hu | Hw];
    [vm_compute in Hu; discriminate Hu | vm_compute in Hw; discriminate Hw].
Qed.

(** ** It makes up a request for the window

    Two bytes that are no header.  It asks for the window, is refused, and
    answers "no memory", where zlib answers "bad data" and asks for
    nothing. *)
Definition invented_window : list event :=
  [({| given := [0; 0]%Z; room := 0; how := No_flush; granted := false |},
    {| ret := Z_MEM_ERROR; used := 0; written := []; asked := true;
       total_in := 0; total_out := 0; adler := 1%Z |})].

(** It fails obligation 7: memory is asked for only by a call that has
    written something. *)
Theorem invented_window_fails : ~ meets Zlib_wrapped invented_window.
Proof.
  intro H. first_call H. obl Hn. now apply (O7w eq_refl).
Qed.

(** It fails obligation 19 as well, which is asked of a call whether or
    not it was refused memory. *)
Theorem invented_window_fails_19 : ~ meets Zlib_wrapped invented_window.
Proof.
  intro H. first_call H. open_always Ha.
  destruct Ha as (_ & H19 & _); [intros e' []|].
  destruct (H19 eq_refl 0%Z 0%Z [] eq_refl) as (Hret & _);
    [not_a_header | discriminate Hret].
Qed.

(** And [uncompress2] may not answer "no memory" having written nothing. *)
Theorem invented_window_not_uncompress2 :
  ~ uncompress2_strong [0; 0]%Z 0 No_window Uncompress.Z_MEM_ERROR [] 0 0.
Proof.
  intro H. destruct (H ltac:(bytes)) as (_ & Hlt & _). lia.
Qed.

(** ** It reports lengths that are not those of the calls

    The review's example: one byte written, and no byte of the source
    reported used.  The relation tied to the calls, [uncompress2_calls],
    reports the bytes the calls used.  With the bound on how much can be
    written, a call of [uncompress2] that reports no byte used wrote
    none.

    This rests on [expands_within], which is not yet established. *)
Theorem no_output_from_nothing (source : list Z) (room : nat) (l : life)
    (result : Z) (dest : list Z) (dest_len : nat) :
  state_granted l = true -> expands_within (calls l) ->
  uncompress2_calls source room l result dest dest_len 0 -> dest_len = 0.
Proof.
  intros Hs He Hc. unfold uncompress2_calls in Hc. rewrite Hs in Hc.
  destruct Hc as (h & e & Ht & _ & _ & _ & Hsl & Hdl & _).
  specialize (He h e [] Ht). rewrite Ht in Hsl, Hdl. lia.
Qed.

(** ** It refuses part of a header

    The collaborator's run, from the review of the branch of 2026-12-26.
    The two bytes of a header that names a dictionary, and then the four
    of its identifier.  The decoder refuses at the two bytes, and goes on
    refusing, where zlib goes on and names the dictionary at the sixth:
    [dictionary_split] of [Cases.v] is zlib's run.

    The text before obligation 20 let this run by.  No stream that this
    text takes begins with those two bytes, so obligation 5 allows the
    refusal; obligation 18 asks nothing until six bytes are in hand; and
    after a refusal nothing more is asked. *)
Definition refuses_part_of_header : list event :=
  [(call_of [120; 187]%Z 1,
    {| ret := Z_DATA_ERROR; used := 2; written := []; asked := false;
       total_in := 2; total_out := 0; adler := 1%Z |});
   (call_of [1; 2; 3; 4]%Z 1,
    {| ret := Z_DATA_ERROR; used := 0; written := []; asked := false;
       total_in := 2; total_out := 0; adler := 1%Z |})].

Lemma no_stream_begins_120_187 : ~ begins Zlib_wrapped [120; 187]%Z.
Proof.
  intros (more & data & c & f & comp & trailer & Heq & Hh & _).
  simpl in Heq. inversion Heq; subst.
  exact (header_one_flag _ _ header_dictionary Hh).
Qed.

(** It does nothing a caller must be safe from. *)
Theorem refuses_part_of_header_is_safe :
  each_from (never_done Zlib_wrapped) [] refuses_part_of_header.
Proof.
  cbn [each_from]. split; [|split; [|exact I]].
  - never.
    + wrote_nothing.
    + within.
    + intros _. exact no_stream_begins_120_187.
    + no_data_in.
  - never.
    + wrote_nothing.
    + within.
    + intros _. exact no_stream_begins_120_187.
    + no_data_in.
Qed.

(** It fails obligation 20 at its first call. *)
Theorem refuses_part_of_header_fails :
  ~ meets Zlib_wrapped refuses_part_of_header.
Proof.
  intro H. first_call H. open_always Ha.
  destruct Ha as (_ & _ & H20 & _); [intros e' []|].
  destruct (proj1 (H20 eq_refl)) as (_ & _ & _ & [Hr | Hr]);
    [|discriminate Hr|discriminate Hr].
  right. split; [simpl; lia|]. exists 120%Z, 187%Z, (@nil Z).
  split; [reflexivity | exact header_dictionary].
Qed.

(** ** It stops before a wrong check

    The collaborator's two runs, from the review of the branch of
    2026-12-26.  A zlib stream whose check is wrong, with room for
    exactly its data.  zlib reads the check and answers "bad data",
    having written all the data.  Each run here stops short of the check
    and answers that it could do nothing, and [uncompress2] would then
    answer "buffer error" with lengths that are not zlib's.

    Before obligation 21 each met every obligation, lived, stayed within
    the bound on what is written, and was taken by both relations for
    [uncompress2].  Obligation 16 is of a stream that is whole, and
    obligation 17 lets a call stop when its room is full. *)

(** The stream of no data, with the last byte of its check 00 where 01
    is right, and room for nothing. *)
Definition corrupt : list Z := [120; 156; 3; 0; 0; 0; 0; 0]%Z.
Definition stalled : list event :=
  [(call_of corrupt 0,
    {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
       total_in := 0; total_out := 0; adler := 1 |})].

(** It fails obligation 21. *)
Theorem stalled_fails : ~ meets Zlib_wrapped stalled.
Proof.
  intro H. first_call H. open_always Ha.
  destruct Ha as (_ & _ & _ & Hrest); [intros e' []|].
  destruct (Hrest ltac:(intro; reflexivity)) as (_ & H21 & _).
  destruct (proj1 (H21 eq_refl) 8 [] [0; 0; 0; 0]%Z) as (Hret & _).
  - exists 120%Z, 156%Z, [3; 0]%Z.
    split; [reflexivity | split; [exact header_default | exact empty_deflate]].
  - reflexivity.
  - intro E. vm_compute in E. discriminate E.
  - vm_compute. lia.
  - vm_compute in Hret. discriminate Hret.
Qed.

(** And [uncompress2] may not answer "buffer error" of that source. *)
Theorem stalled_not_uncompress2 :
  ~ uncompress2_strong corrupt 0 Granted Uncompress.Z_BUF_ERROR [] 0 0.
Proof.
  intro H.
  destruct (H ltac:(unfold corrupt; bytes))
    as (_ & (_ & _ & _ & _ & _ & Hw & _) & _).
  destruct (Hw 120%Z 156%Z [3; 0]%Z [0; 0; 0; 0]%Z [] []) as (Hr & _).
  - reflexivity.
  - exact header_default.
  - exact empty_deflate.
  - reflexivity.
  - intro E. vm_compute in E. discriminate E.
  - simpl. lia.
  - vm_compute in Hr. discriminate Hr.
Qed.

(** The stream of [aa] with a wrong check, and room for two bytes.  The
    first call writes both letters and stops before the check.  The
    second, with no room left, does nothing. *)
Definition bad_aa : list Z := [120; 156; 75; 76; 4; 0; 1; 37; 0; 196]%Z.
Definition stops_at_check : list event :=
  [(call_of bad_aa 2,
    {| ret := Z_OK; used := 6; written := [97; 97]%Z; asked := true;
       total_in := 6; total_out := 2; adler := adler32 [97; 97]%Z |});
   (call_of [1; 37; 0; 196]%Z 0,
    {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
       total_in := 6; total_out := 2; adler := adler32 [97; 97]%Z |})].

(** It fails obligation 21, at its first call. *)
Theorem stops_at_check_fails : ~ meets Zlib_wrapped stops_at_check.
Proof.
  intro H. first_call H. open_always Ha.
  destruct Ha as (_ & _ & _ & Hrest); [intros e' []|].
  destruct (Hrest ltac:(intro; reflexivity)) as (_ & H21 & _).
  destruct (proj1 (H21 eq_refl) 10 [97; 97]%Z [1; 37; 0; 196]%Z) as (Hret & _).
  - exists 120%Z, 156%Z, [75; 76; 4; 0]%Z.
    split; [reflexivity | split; [exact header_default | exact aa_deflate]].
  - reflexivity.
  - intro E. vm_compute in E. discriminate E.
  - vm_compute. lia.
  - vm_compute in Hret. discriminate Hret.
Qed.

(** And [uncompress2] may not answer "buffer error" of that source, with
    the lengths of that run. *)
Theorem stops_at_check_not_uncompress2 :
  ~ uncompress2_strong bad_aa 2 Granted Uncompress.Z_BUF_ERROR
      [97; 97]%Z 2 6.
Proof.
  intro H.
  destruct (H ltac:(unfold bad_aa; bytes))
    as (_ & (_ & _ & _ & _ & _ & Hw & _) & _).
  destruct (Hw 120%Z 156%Z [75; 76; 4; 0]%Z [1; 37; 0; 196]%Z []
              [97; 97]%Z) as (Hr & _).
  - reflexivity.
  - exact header_default.
  - exact aa_deflate.
  - reflexivity.
  - intro E. vm_compute in E. discriminate E.
  - simpl. lia.
  - vm_compute in Hr. discriminate Hr.
Qed.

(** * The runs of the review of the open questions

    From the collaborator's review of 2026-12-26 of the questions left
    open, which the owner adopted.  Before obligations 22 and 23 each
    of these met every obligation, lived, stayed within the bound on
    what is written, and was taken by both relations for [uncompress2]. *)

(** The stream of [aa] less the last byte of its check, and room for
    exactly the two letters.  The first call writes both letters and
    stops before the three bytes of the check.  The second, with no room
    left, does nothing.  zlib uses all nine bytes at its first call.
    The assistant kept this run after the review of the branch. *)
Definition cut_aa : list Z := [120; 156; 75; 76; 4; 0; 1; 37; 0]%Z.
Definition stops_at_cut_check : list event :=
  [(call_of cut_aa 2,
    {| ret := Z_OK; used := 6; written := [97; 97]%Z; asked := true;
       total_in := 6; total_out := 2; adler := adler32 [97; 97]%Z |});
   (call_of [1; 37; 0]%Z 0,
    {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
       total_in := 6; total_out := 2; adler := adler32 [97; 97]%Z |})].

(** It fails obligation 22, at its first call. *)
Theorem stops_at_cut_check_fails : ~ meets Zlib_wrapped stops_at_cut_check.
Proof.
  intro H. first_call H. open_always Ha.
  destruct Ha as (_ & _ & _ & Hrest); [intros e' []|].
  destruct (Hrest ltac:(intro; reflexivity)) as (_ & H21 & _).
  destruct (proj2 (H21 eq_refl) [97; 97]%Z [1; 37; 0]%Z) as (HI & _).
  - exists 120%Z, 156%Z, [75; 76; 4; 0]%Z.
    split; [reflexivity | split; [exact header_default | exact aa_deflate]].
  - vm_compute. lia.
  - vm_compute. lia.
  - vm_compute in HI. discriminate HI.
Qed.

(** And [uncompress2] may not answer "buffer error" of that source, with
    the lengths of that run. *)
Theorem stops_at_cut_check_not_uncompress2 :
  ~ uncompress2_strong cut_aa 2 Granted Uncompress.Z_BUF_ERROR
      [97; 97]%Z 2 6.
Proof.
  intro H.
  destruct (H ltac:(unfold cut_aa; bytes))
    as (_ & (_ & _ & _ & _ & _ & _ & Hs & _) & _).
  destruct (Hs 120%Z 156%Z [75; 76; 4; 0]%Z [1; 37; 0]%Z [97; 97]%Z)
    as (Hr & _).
  - reflexivity.
  - exact header_default.
  - exact aa_deflate.
  - simpl. lia.
  - simpl. lia.
  - vm_compute in Hr. discriminate Hr.
Qed.

(** A header that names no dictionary, alone, and no room.  The call
    uses nothing and answers that it could do nothing.  zlib uses both
    bytes and returns [Z_OK]. *)
Definition idles_on_header : list event :=
  [(call_of [120; 156]%Z 0,
    {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
       total_in := 0; total_out := 0; adler := 1 |})].

(** It fails obligation 23. *)
Theorem idles_on_header_fails : ~ meets Zlib_wrapped idles_on_header.
Proof.
  intro H. first_call H. open_always Ha.
  destruct Ha as (_ & _ & H20 & _); [intros e' []|].
  assert (P := proj2 (H20 eq_refl) ltac:(vm_compute; lia)).
  vm_compute in P. lia.
Qed.

(** * The runs of the review of the owner's decisions

    The collaborator's, from the review of 2026-12-26, and one that the
    assistant found the same day.  Each stops with input left and
    nothing that has to be written, where zlib reads on.  Each met the
    text as it stood, and each fails obligation 24. *)

Definition takes (g : list Z) (n : nat) : event :=
  (call_of g 0,
   {| ret := Z_OK; used := n; written := []; asked := false;
      total_in := n; total_out := 0; adler := adler32 [] |}).
Definition idles (g : list Z) (n : nat) : event :=
  (call_of g 0,
   {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
      total_in := n; total_out := 0; adler := adler32 [] |}).

(** ** It stops at the header, with a byte of a block in hand

    The source is [78 9c 03] and there is no room.  zlib uses all three
    bytes.  The run takes the header and stops.  The header alone
    begins a stream with no data, so no byte is settled. *)
Definition stalls_at_block_byte : list event :=
  [takes [120; 156; 3]%Z 2; idles [3]%Z 2].

Theorem stalls_at_block_byte_fails : ~ meets Zlib_wrapped stalls_at_block_byte.
Proof.
  intro H. first_call H. obl Hn.
  assert (W := header_can_end_empty _ _ header_default).
  destruct (O24 ltac:(left; reflexivity) ltac:(vm_compute; lia))
    as [[b S] | S].
  - pose proof (S _ _ W) as F. vm_compute in F. discriminate F.
  - destruct (S _ _ W) as [b [_ F]]. vm_compute in F. discriminate F.
Qed.

(** ** It stops at the header of a whole stream

    The stream of [aa], whole, and no room.  zlib uses four bytes: it
    reads on to the first letter, which it cannot write.  The run takes
    the header and stops.  A rule that judged the call by all it was
    offered would let this by, since the offer is a stream with data.
    Obligation 24 judges it by what was used. *)
Definition stalls_at_header_of_aa : list event :=
  [takes [120; 156; 75; 76; 4; 0; 1; 37; 0; 195]%Z 2;
   idles [75; 76; 4; 0; 1; 37; 0; 195]%Z 2].

Theorem stalls_at_header_of_aa_fails :
  ~ meets Zlib_wrapped stalls_at_header_of_aa.
Proof.
  intro H. first_call H. obl Hn.
  assert (W := header_can_end_empty _ _ header_default).
  destruct (O24 ltac:(left; reflexivity) ltac:(vm_compute; lia))
    as [[b S] | S].
  - pose proof (S _ _ W) as F. vm_compute in F. discriminate F.
  - destruct (S _ _ W) as [b [_ F]]. vm_compute in F. discriminate F.
Qed.

(** ** It stops inside the length of a stored block

    The source is [78 9c 01 04 00 fb ff]: a stored block of four bytes,
    without the four bytes.  There is no room.  zlib reads both lengths
    and uses all seven bytes, and [uncompress2] answers "bad data".
    The run stops after four bytes, and [uncompress2] would answer
    "buffer error".  After those four bytes every stream has data, but
    its first byte is not settled: two streams go on with the same byte
    and begin their data with different bytes. *)
Definition stalls_in_stored_length : list event :=
  [takes [120; 156; 1; 4; 0; 251; 255]%Z 4; idles [0; 251; 255]%Z 4].

Theorem stalls_in_stored_length_fails :
  ~ meets Zlib_wrapped stalls_in_stored_length.
Proof.
  intro H. first_call H. obl Hn.
  assert (V0 : whole Zlib_wrapped
    ([120; 156; 1; 4]%Z ++ [0; 251; 255; 0; 0; 0; 0; 0; 4; 0; 1]%Z)
    [0; 0; 0; 0]%Z)
    by (apply decoded_is_whole; [bytes | vm_compute; reflexivity]).
  assert (V1 : whole Zlib_wrapped
    ([120; 156; 1; 4]%Z ++ [0; 251; 255; 1; 0; 0; 0; 0; 8; 0; 2]%Z)
    [1; 0; 0; 0]%Z)
    by (apply decoded_is_whole; [bytes | vm_compute; reflexivity]).
  destruct (O24 ltac:(left; reflexivity) ltac:(vm_compute; lia))
    as [[b S] | S].
  - pose proof (S _ _ V0) as F. pose proof (S _ _ V1) as G.
    vm_compute in F, G. congruence.
  - destruct (S _ _ V1) as [b [F G]]. vm_compute in F, G. congruence.
Qed.

(** ** A header alone, by the second relation

    A header that names no dictionary, alone, and no room.  "Buffer
    error" with nothing used was taken by the second relation by itself
    until 2026-12-26.  The clause for a short source refuses it. *)
Theorem header_alone_not_uncompress2 :
  ~ uncompress2_strong [120; 156]%Z 0 Granted Uncompress.Z_BUF_ERROR [] 0 0.
Proof.
  intro H. destruct (H ltac:(bytes)) as (_ & _ & _ & _ & Hs).
  destruct (Hs ltac:(left; simpl; lia)) as (Hr & _).
  vm_compute in Hr. discriminate Hr.
Qed.

(** ** A byte of a block, by the second relation

    A header and one byte of a block, and no room.  zlib uses all three
    bytes and [uncompress2] answers "bad data".  "Buffer error" with two
    bytes used was taken by the second relation by itself until
    2026-12-27.  The clause that "buffer error" is said only where more
    room is needed refuses it: the two bytes used begin a stream with
    no data, and no room is not less than none.  The calls of a stream
    that lives never gave it: [block_byte_calls]. *)
Definition header_and_byte : list Z := [120; 156; 3]%Z.

Theorem block_byte_not_uncompress2 :
  ~ uncompress2_strong header_and_byte 0 Granted Uncompress.Z_BUF_ERROR [] 0 2.
Proof.
  intro H.
  destruct (H ltac:(bytes)) as (_ & (_ & _ & _ & _ & _ & _ & _ & Hb) & _).
  pose proof (Hb eq_refl [3; 0; 0; 0; 0; 1]%Z []
                (header_can_end_empty _ _ header_default)) as F.
  inversion F.
Qed.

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
