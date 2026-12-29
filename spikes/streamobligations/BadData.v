(** * Bad Deflate data: two runs that the text lets by

    Results about the text, kept so that what it does not say is not
    lost.  zlib makes neither run.

    The bytes are a plain header and a byte that begins a block of the
    type the format keeps back: [78 9c 07].  No stream begins with
    them.  Given them, zlib 1.4 uses all three, writes nothing and
    returns [Z_DATA_ERROR]: the run [bad_block_type] of [cases.c].

    - **A decoder that never says so.**  It uses the three bytes and
      returns [Z_OK].  It uses whatever it is given after them and
      returns [Z_OK].  Given nothing it returns [Z_BUF_ERROR].  It
      meets every obligation, the two draft rules, the bound of 1,032
      and the life of a stream: [never_reports_accepted].
    - **A decoder that writes bytes of its own after the bad block.**
      It uses the three bytes, writes [hi] and returns [Z_OK].  It
      meets them too: [invents_accepted].

    Why they get by.  Obligation 5 says when [Z_DATA_ERROR] may be
    returned, and 19 and 21 say when it must be: for two bytes that are
    no header, and for a wrong check after good data.  Nothing says it
    must be returned for Deflate data that is bad.  And 2 and 15 say
    what may be written only while some stream begins with what was
    used.

    Both follow from two decisions of the owner, of 2026-12-25.  Of
    the plan: "The obligations say an error is never reported of the
    beginning of a stream. The function says exactly when."  Of the
    first text: "For Deflate data that is itself bad, the earlier
    promises and the bounds. The function says the rest".  The runs
    were not before the owner then.  They are written out here so that
    what the text lets by on purpose is listed with a run, and so that
    the owner can say whether these two are meant.

    Neither is the function's: the function of step 4 is compared with
    zlib call by call, and is proven to write only what the items read
    stand for.

    **A rule that is false of zlib.**  "A call that goes on has used
    bytes that some stream begins with" would refuse the first run.
    zlib does not keep it: the last part of this file is a run of zlib
    that returns [Z_OK] having used four bytes that no stream begins
    with, and goes on for five bytes more:
    [zlib_goes_on_where_no_stream_begins]. *)
From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode.
From fvzlib.format Require Import DeflateDecodeComplete DeflateDecodeContinued.
From fvzlib.format Require Import DeflateStreamFacts.
From fvzlib.format Require Import DeflateZlib DeflateZlibFacts ZlibStream.
From fvzlib.format Require Import ZlibDecode ZlibDecodeFacts ZlibTests.
Require Import InflateStream InflateLoop CaseRuns CaseFacts Cases.
Require Delivered.
Import ListNotations.

Definition given_with (bs : list Z) (n : nat) : call :=
  {| given := bs; room := n; how := No_flush; granted := true |}.

Definition bad_block : list Z := [120; 156; 7]%Z.
Definition more : list Z := [1; 2; 3; 4; 5]%Z.

(** ** No stream begins with them *)
Lemma bad_block_refused : decode_zlib_1_4 bad_block = Zlib_invalid.
Proof. vm_compute. reflexivity. Qed.

Lemma no_stream_begins rest : ~ begins Zlib_wrapped (bad_block ++ rest).
Proof.
  intros (more0 & data & H). rewrite <- app_assoc in H.
  exact (invalid_begins_nothing bad_block bad_block_refused
           (ex_intro _ (rest ++ more0) (ex_intro _ data H))).
Qed.

(** Nor does a header with the Deflate data of a stream. *)
Lemma no_data_begins rest data after :
  ~ data_in (bad_block ++ rest) data after.
Proof.
  intros (cmf & flg & comp & Heq & _ & Hd).
  unfold bad_block in Heq. cbn [app] in Heq. injection Heq as _ _ Heq.
  pose proof (zlib_inflate_complete comp data [] Hd (Forall_nil _)) as Hc.
  rewrite app_nil_r in Hc.
  assert (Hi : zlib_inflate [7%Z] = Invalid) by (vm_compute; reflexivity).
  assert (Hn : zlib_inflate [7%Z] <> Incomplete) by (rewrite Hi; discriminate).
  change (7%Z :: rest) with ([7%Z] ++ rest) in Heq.
  destruct (app_eq_app _ _ _ _ Heq) as [l [[E1 E2] | [E1 E2]]].
  - (* the Deflate data is a part of the bad byte *)
    assert (Bl : all_bytes l).
    { assert (B7 : all_bytes [7%Z])
        by (repeat constructor; unfold is_byte; lia).
      rewrite E1 in B7. exact (proj2 (proj1 (Forall_app _ _ _) B7)). }
    pose proof (zlib_inflate_complete comp data l Hd Bl) as Hc2.
    rewrite <- E1, Hi in Hc2. discriminate Hc2.
  - (* the bad byte and more are the Deflate data *)
    rewrite E1 in Hc.
    assert (Bl : all_bytes l).
    { destruct Hd as [Bc _]. rewrite E1 in Bc.
      exact (proj2 (proj1 (Forall_app _ _ _) Bc)). }
    rewrite (zlib_inflate_answer_kept [7%Z] l Bl Hn), Hi in Hc.
    discriminate Hc.
Qed.

(** ** A decoder that never says so *)
Definition swallows : event :=
  (given_with bad_block 64,
   {| ret := Z_OK; used := 3; written := []; asked := false;
      total_in := 3; total_out := 0; adler := adler32 [] |}).
Definition swallows_more : event :=
  (given_with more 64,
   {| ret := Z_OK; used := 5; written := []; asked := false;
      total_in := 8; total_out := 0; adler := adler32 [] |}).
Definition given_nothing : event :=
  (given_with (@nil Z) 64,
   {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
      total_in := 8; total_out := 0; adler := adler32 [] |}).
Definition never_reports : list event :=
  [swallows; swallows_more; given_nothing].
Definition never_reports_life : life :=
  {| state_granted := true; init_ret := Z_OK; calls := never_reports;
     ended := Some (Z_OK, [The_state]) |}.

(** Obligation 13, where what was used holds no Deflate data that is
    whole, since the reference decoder refuses it. *)
Ltac no_data13 :=
  let data := fresh "data" in let H := fresh "H" in
  let after := fresh "after" in let m := fresh "m" in let Hm := fresh "Hm" in
  intros data H _ _; exfalso; destruct H as (after & H);
  match type of H with
  | data_in ?A _ _ =>
      let A' := eval vm_compute in A in change (data_in A' data after) in H
  end;
  destruct (fun Hb => data_in_hand _ data after Hb H) as (m & Hm & _);
  [ bytes | vm_compute in Hm; discriminate Hm ].

Lemma never_reports_meets : meets Zlib_wrapped never_reports.
Proof.
  apply meets_by_each. cbn [each_from never_reports].
  split; [split | split; [split | split; [split | exact I]]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _.
    split; [end_not_in_hand (@nil Z) bad_block
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _.
    split; [end_not_in_hand bad_block more
           | split; [check21 | no_data13]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _.
    split; [end_not_in_hand (bad_block ++ more) (@nil Z)
           | split; [check21 | no_data13]].
Qed.

(** No whole block begins the Deflate bytes used, and no stored block:
    the first block is of no type. *)
Lemma three_bits rest :
  firstn 3 (bits_of_bytes (7%Z :: rest)) = [true; true; true].
Proof. reflexivity. Qed.

Lemma no_whole_block rest before after tail :
  ~ Delivered.through_block (bits_of_bytes (7%Z :: rest)) before after tail.
Proof.
  intro T. pose proof (three_bits rest) as H3.
  remember (bits_of_bytes (7%Z :: rest)) as bs eqn:E. clear E.
  destruct T as [final bt bits b a r Bb | bt bits b m r a t Bb T2].
  - inversion Bb; subst; cbn in H3; discriminate H3.
  - cbn in H3. discriminate H3.
Qed.

Lemma no_stored_block rest before after :
  ~ Delivered.stored_so_far (bits_of_bytes (7%Z :: rest)) before after.
Proof.
  intro T. pose proof (three_bits rest) as H3.
  remember (bits_of_bytes (7%Z :: rest)) as bs eqn:E. clear E.
  destruct T as [final pad n data before0 | bt bits b m r a Bb T2];
    cbn in H3; discriminate H3.
Qed.

Lemma bad_delivers (U O : list Z) rest c a :
  U = bad_block ++ rest ->
  forall B, Delivered.deflate_part Zlib_wrapped U B ->
  Delivered.delivered [] B O c a /\
  Delivered.stored_delivered [] B O c a.
Proof.
  intros -> B (cmf & flg & _ & EU).
  unfold bad_block in EU. cbn [app] in EU. injection EU as _ _ <-.
  split.
  - intros D rest0 T. exfalso. exact (no_whole_block _ _ _ _ T).
  - intros D T. exfalso. exact (no_stored_block _ _ _ T).
Qed.

Theorem never_reports_accepted :
  lives Zlib_wrapped never_reports_life /\ expands_within never_reports /\
  Delivered.delivers Zlib_wrapped never_reports.
Proof.
  split; [alive never_reports_meets|]. split.
  - intros [|a [|b [|c [|d h]]]] e rest Heq; inversion Heq; subst;
      apply Nat.leb_le; vm_compute; reflexivity.
  - intros h c a rest B E _ _ P.
    destruct h as [|e1 [|e2 [|e3 h]]]; cbn in E; inversion E; subst.
    + exact (bad_delivers _ _ [] _ _ eq_refl B P).
    + exact (bad_delivers _ _ more _ _ eq_refl B P).
    + exact (bad_delivers _ _ more _ _ eq_refl B P).
    + destruct h; discriminate.
Qed.

(** ** A decoder that writes bytes of its own after the bad block *)
Definition hi : list Z := [104; 105]%Z.
Definition invents : event :=
  (given_with bad_block 64,
   {| ret := Z_OK; used := 3; written := hi; asked := false;
      total_in := 3; total_out := 2; adler := adler32 hi |}).
Definition invents_life : life :=
  {| state_granted := true; init_ret := Z_OK; calls := [invents];
     ended := Some (Z_OK, [The_state]) |}.

Lemma invents_meets : meets Zlib_wrapped [invents].
Proof.
  apply meets_by_each. cbn [each_from]. split; [split | exact I].
  - never.
    + intros more0 data H. exfalso. apply (no_stream_begins []).
      rewrite app_nil_r. exists more0, data. exact H.
    + within.
    + intros _. split.
      * intros more0 data after H. exfalso.
        exact (no_data_begins more0 data after H).
      * intros data after H. exfalso.
        apply (no_data_begins [] data after). rewrite app_nil_r. exact H.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _.
    split; [end_not_in_hand (@nil Z) bad_block
           | split; [check21 | no_data_yet]].
Qed.

Theorem invents_accepted :
  lives Zlib_wrapped invents_life /\ expands_within [invents] /\
  Delivered.delivers Zlib_wrapped [invents] /\
  ~ begins Zlib_wrapped (all_used [invents]).
Proof.
  split; [alive invents_meets|]. split; [|split].
  - intros [|a [|b h]] e rest Heq; inversion Heq; subst;
      apply Nat.leb_le; vm_compute; reflexivity.
  - intros h c a rest B E _ _ P.
    destruct h as [|e1 h]; cbn in E; inversion E; subst.
    + exact (bad_delivers _ _ [] _ _ eq_refl B P).
    + destruct h; discriminate.
  - exact (no_stream_begins []).
Qed.

(** ** What zlib does with the same bytes

    The run [bad_block_type] of [cases.c], by pristine zlib 1.4: the
    three bytes are used, nothing is written, and the call returns
    [Z_DATA_ERROR]; the call after it, given five bytes more, returns
    it again and uses nothing.  The run meets the obligations. *)
Example what_zlib_answers :
  map (fun e => (ret (snd e), used (snd e), written (snd e))) bad_block_type
  = [(Z_DATA_ERROR, 3, []); (Z_DATA_ERROR, 0, [])].
Proof. reflexivity. Qed.

Theorem zlib's_run_meets : meets Zlib_wrapped bad_block_type.
Proof.
  apply meets_by_each. cbn [each_from bad_block_type].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_nothing.
    + within.
    + intros _. apply invalid_begins_nothing. vm_compute. reflexivity.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _.
    split; [end_not_in_hand (@nil Z) bad_block
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + intros _. apply invalid_begins_nothing. vm_compute. reflexivity.
    + no_data_in.
  - always. ended Hnf.
Qed.

Theorem zlib's_run_lives : lives Zlib_wrapped bad_block_type_life.
Proof. alive zlib's_run_meets. Qed.

(** ** zlib goes on where no stream can begin

    The run [codes_refused_late] of [cases.c], by pristine zlib 1.4.
    The bytes are a raw block with codes of its own.  Of the code for
    lengths, the first three lengths are 1, 1 and 1, which is one code
    of one bit too many, whatever the other lengths are.  All three are
    in the first four bytes.  zlib uses those four and answers [Z_OK],
    uses five more and answers [Z_OK], and refuses at the tenth byte,
    where the lengths of that code end.  The reference decoder does the
    same: nine bytes are not enough for it, and ten it refuses.

    That no stream begins with the first four bytes is proven from the
    trusted text of the format: a code for lengths must be full, and
    three lengths of 1 take up more than the whole space of codes. *)
(** The first four bytes of the run. *)
Definition four : list Z := [5; 224; 147; 0]%Z.

(** A number below 8 whose three bits are 1, 0 and 0 is 1. *)
Lemma is_one g :
  g < 2 ^ 3 -> true = Nat.testbit g 0 -> false = Nat.testbit g 1 ->
  false = Nat.testbit g 2 -> g = 1.
Proof.
  intros L A B C.
  do 8 (destruct g as [|g]; [first [reflexivity | discriminate A | discriminate B | discriminate C]|]).
  cbn in L. lia.
Qed.

(** Three lengths of 1 among the lengths of the code for lengths, the
    first three as they are given: the code is not full. *)
Lemma three_ones_not_full g3 gs :
  ~ full 7 (code_length_code (1 :: 1 :: 1 :: g3 :: gs)).
Proof.
  intros [_ S]. unfold space_used, code_length_code in S.
  cbn [seq map position code_length_order Nat.eqb nth list_sum] in S.
  repeat match type of S with
  | context [match ?x with 0 => 0 | Datatypes.S _ => ?e end] =>
      let v := fresh "v" in
      set (v := match x with 0 => 0 | Datatypes.S _ => e end) in S;
      clearbody v
  end.
  unfold list_sum in S. cbn [fold_right] in S.
  change (2 ^ (7 - 1)) with 64 in S. change (2 ^ 7) with 128 in S.
  lia.
Qed.

(** What a relation of the trusted text says, read backwards. *)
Lemma last_block_inv bits out out' rest :
  blocks zlib_1_4 (true :: bits) out out' rest ->
  exists bt bits', bits = number_bits 2 bt ++ bits' /\
                   block_body zlib_1_4 bt bits' out out' rest.
Proof.
  intro B. remember (true :: bits) as all eqn:E.
  destruct B as [bt b o o' r Bb | bt b o m rem o' r Bb Bm];
    [|discriminate E].
  injection E as <-. exists bt, b. split; [reflexivity | exact Bb].
Qed.

Lemma type_two_inv bt bits out out' rest :
  block_body zlib_1_4 bt bits out out' rest ->
  number_bits 2 bt = [false; true] ->
  exists litlen dist middle, dynamic_codes zlib_1_4 bits litlen dist middle.
Proof.
  intros Bb E. destruct Bb as [? ? ? ? St | ? ? ? ? Cm | b litlen dist middle ? ? ? Dc Cm];
    try discriminate E.
  exists litlen, dist, middle. exact Dc.
Qed.

Lemma dynamic_codes_inv bits litlen dist rest :
  dynamic_codes zlib_1_4 bits litlen dist rest ->
  exists hlit hdist hclen given bits',
    bits = number_bits 5 hlit ++ number_bits 5 hdist ++ number_bits 4 hclen
             ++ flat_map (number_bits 3) given ++ bits' /\
    length given = hclen + 4 /\ Forall (fun l => l < 2 ^ 3) given /\
    full 7 (code_length_code given).
Proof.
  intro D. destruct D as [hlit hdist hclen given bits lens rest ? ? ? ? Lg Fg Full ? ? ?].
  exists hlit, hdist, hclen, given, bits. auto.
Qed.

(** No Deflate stream, as zlib reads one, begins with the four bytes. *)
Theorem no_stream_begins_with_four more data :
  ~ zlib_deflate (four ++ more) data.
Proof.
  intros [_ [rest [B _]]]. rewrite bits_of_bytes_app in B.
  change (bits_of_bytes four) with
    [true; false; true; false; false; false; false; false;
     false; false; false; false; false; true; true; true;
     true; true; false; false; true; false; false; true;
     false; false; false; false; false; false; false; false] in B.
  cbn [app] in B.
  apply last_block_inv in B. destruct B as (bt & bits & E & Bb).
  cbn [number_bits map seq app] in E. injection E as E0 E1 E.
  assert (T : number_bits 2 bt = [false; true]).
  { cbn in E0, E1 |- *. congruence. }
  destruct (type_two_inv _ _ _ _ _ Bb T) as (litlen & dist & middle & Dc).
  destruct (dynamic_codes_inv _ _ _ _ Dc)
    as (hlit & hdist & hclen & given & bits' & Eb & Lg & Fg & Full).
  rewrite Eb in E. clear Eb Dc Bb T E0 E1.
  destruct given as [|g0 [|g1 [|g2 [|g3 gs]]]]; cbn in Lg; try lia.
  cbn [number_bits map seq app flat_map] in E.
  injection E as _ _ _ _ _  _ _ _ _ _  _ _ _ _  A0 B0 C0 A1 B1 C1 A2 B2 C2 _.
  inversion Fg as [|? ? F0 Fg1]. inversion Fg1 as [|? ? F1 Fg2].
  inversion Fg2 as [|? ? F2 Fg3].
  rewrite (is_one g0 F0 A0 B0 C0), (is_one g1 F1 A1 B1 C1),
    (is_one g2 F2 A2 B2 C2) in Full.
  exact (three_ones_not_full g3 gs Full).
Qed.

Theorem four_begin_nothing : ~ begins Raw four.
Proof.
  intros (more0 & data & H). exact (no_stream_begins_with_four more0 data H).
Qed.

(** zlib's first call of the run returns [Z_OK] and has used the four
    bytes, which no stream begins with. *)
Theorem zlib_goes_on_where_no_stream_begins :
  exists e rest, codes_refused_late = e :: rest /\
    ret (snd e) = Z_OK /\ all_used [e] = four /\
    ~ begins Raw (all_used [e]).
Proof.
  eexists. eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. exact four_begin_nothing.
Qed.

(** The reference decoder on the run. *)
Lemma late_not_yet :
  zlib_inflate [5; 224; 147; 0; 0; 0; 0; 0; 0]%Z = Incomplete.
Proof. vm_compute. reflexivity. Qed.

Lemma late_refused :
  zlib_inflate [5; 224; 147; 0; 0; 0; 0; 0; 0; 0]%Z = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example what_zlib_answers_late :
  map (fun e => (ret (snd e), used (snd e), written (snd e)))
    codes_refused_late
  = [(Z_OK, 4, []); (Z_OK, 5, []); (Z_DATA_ERROR, 1, [])].
Proof. reflexivity. Qed.

Theorem late_run_meets : meets Raw codes_refused_late.
Proof.
  apply meets_by_each. cbn [each_from codes_refused_late].
  split; [split | split; [split | split; [split | exact I]]].
  - never.
    + wrote_nothing.
    + within.
  - always. raw_headers. intros Hg.
    split; [end_not_in_hand (@nil Z) [5; 224; 147; 0]%Z
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
  - always. raw_headers. intros Hg.
    split; [end_not_in_hand [5; 224; 147; 0]%Z [0; 0; 0; 0; 0]%Z
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + intros _ (more0 & data & H). simpl in H.
      exact (zlib_invalid_begins_no_stream _ late_refused more0 data H).
  - always. raw_headers. intros Hg.
    split; [end_not_in_hand [5; 224; 147; 0; 0; 0; 0; 0; 0]%Z [0]%Z
           | split; [check21 | no_data_yet]].
Qed.

Theorem late_run_lives : lives Raw codes_refused_late_life.
Proof. alive late_run_meets. Qed.
