(** * Runs for rules 25 and 26 of [InflateStream.v]

    The two rules were a draft in a file of their own, [Delivered.v],
    until 2026-12-29, when they were joined to [InflateStream.v].

    - A stream whose one block ends inside its last byte, to show why
      rule 25 has to let a call stop when its room is full.
    - The run the collaborator's review of 2026-12-28 found: a stored
      block that says four bytes, of which two are used.  Two calls
      with room write nothing.  It meets every obligation of
      [InflateStream.v]; rule 25 lets it by; rule 26 refuses it.
    - What that run would let [uncompress2] do, were it let by.

    The run and its proofs are the review's, put here with its
    leave. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode
  DeflateDecodeFacts DeflateDecodeComplete.
From fvzlib.format Require Import DeflateZlib DeflateZlibFacts ZlibStream.
From fvzlib.format Require Import ZlibDecode ZlibDecodeFacts ZlibTests.
From fvzlib.api Require Uncompress.
Require Import InflateStream InflateLoop CaseRuns CaseFacts Cases Uncompress2
  Uncompress2Calls UncompressPattern.
Import ListNotations.

(** ** A block that ends inside the last byte used

    Six literals above 143, nine bits each, and the end of the block:
    64 bits.  The last literal and the end of the block are in the same
    byte.  A call that is given all eight bytes and has room for five
    has used a whole block and cannot have written its data: so rule 25
    lets a call stop with its room full. *)
Definition tight : list Z := [154; 48; 113; 210; 228; 41; 83; 1]%Z.
Definition six_high : list Z := [144; 145; 146; 147; 148; 149]%Z.

Example tight_is_one_whole_block :
  through_block (bits_of_bytes tight) [] six_high [].
Proof.
  change (through_block
            (false :: number_bits 2 1 ++ skipn 3 (bits_of_bytes tight))
            [] ([] ++ six_high) []).
  apply cut_here.
  eapply decode_block_body_ok; [exact zlib_checks_follow|].
  vm_compute. reflexivity.
Qed.

(** ** A stored block of which half is used *)
Definition normal (bs : list Z) (n : nat) : call :=
  {| given := bs; room := n; how := No_flush; granted := true |}.

(** The header, then a stored block marked as the last that says four
    bytes, and two of them. *)
Definition partial : list Z := [120; 156; 1; 4; 0; 251; 255; 119; 120]%Z.

Definition holds_back : event :=
  (normal partial 64,
   {| ret := Z_OK; used := 9; written := []; asked := false;
      total_in := 9; total_out := 0; adler := adler32 [] |}).

Definition stalls : event :=
  (normal (@nil Z) 64,
   {| ret := Z_BUF_ERROR; used := 0; written := []; asked := false;
      total_in := 9; total_out := 0; adler := adler32 [] |}).

(** It meets every obligation of [InflateStream.v]. *)
Theorem partial_stored_meets : meets Zlib_wrapped [holds_back; stalls].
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
    split; [end_not_in_hand (@nil Z) partial
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros _. split; [|split; [check21|]].
    + end_not_in_hand partial (@nil Z).
    + intros data [after H] _ _. exfalso.
      change (all_used ([] ++ [holds_back])) with partial in H.
      destruct (data_in_hand partial data after ltac:(bytes) H) as [m [Hm _]].
      vm_compute in Hm. discriminate Hm.
Qed.

(** No whole block is in the bytes used. *)
Lemma no_whole_block bt bs out rest :
  block_body zlib_1_4 bt bs [] out rest ->
  bits_of_bytes (skipn 2 partial) = false :: number_bits 2 bt ++ bs \/
  bits_of_bytes (skipn 2 partial) = true :: number_bits 2 bt ++ bs -> False.
Proof.
  intros H E.
  pose proof (decode_block_body_complete zlib_checks zlib_1_4 _ _ _ _ _
    zlib_checks_cover zlib_unambiguous H) as X.
  pose proof (block_type_small _ _ _ _ _ _ H) as B.
  destruct bt as [|[|[|[|bt]]]]; try (cbn in B; lia);
    destruct E as [E|E]; vm_compute in E; try discriminate E;
    injection E as <-; vm_compute in X; discriminate X.
Qed.

(** So rule 25 lets both calls by. *)
Theorem whole_blocks_let_it_by :
  delivered [] (skipn 2 partial) [] (fst holds_back) (snd holds_back) /\
  delivered [] (skipn 2 partial) [] (fst stalls) (snd stalls).
Proof.
  split; intros D rest H; exfalso;
    remember (bits_of_bytes (skipn 2 partial)) as x eqn:Ex;
    remember (@nil Z) as h eqn:Eh;
    destruct H as [f b bits h w r P | b bits h w r x t P _].
  all: subst h.
  all: eapply (no_whole_block _ _ _ _ P).
  all: try destruct f;
    first [left; symmetry; exact Ex | right; symmetry; exact Ex].
Qed.

(** Two bytes of the stored block are in the bytes used. *)
Lemma two_stored :
  stored_so_far (bits_of_bytes (skipn 2 partial)) [] ([] ++ [119; 120]%Z).
Proof.
  exact (stored_cut true (repeat false 5) 4 [119; 120]%Z []
    ltac:(cbn; lia) ltac:(apply Nat.ltb_lt; vm_compute; reflexivity)
    ltac:(cbn; lia) ltac:(repeat constructor; lia)).
Qed.

(** And rule 26 refuses the first call, and so the run. *)
Theorem a_stored_block_so_far_refuses_it :
  ~ stored_delivered [] (skipn 2 partial) [] (fst holds_back) (snd holds_back).
Proof. intro E. destruct (E _ two_stored) as [_ [L|L]]; cbn in L; lia. Qed.

(** The header of [partial] asks for no dictionary. *)
Lemma plain_header : zlib_header 120 156 false.
Proof.
  apply header_ok_iff; [unfold is_byte; lia | unfold is_byte; lia|].
  split; vm_compute; reflexivity.
Qed.

Theorem partial_stored_does_not_deliver :
  ~ delivers Zlib_wrapped [holds_back; stalls].
Proof.
  intro Dl.
  destruct (Dl [] (fst holds_back) (snd holds_back) [stalls]
              (skipn 2 partial) eq_refl
              ltac:(intros e' [<-|[]]; cbn; repeat constructor;
                    unfold is_byte; lia)
              (or_introl eq_refl)
              (ex_intro _ 120%Z (ex_intro _ 156%Z (conj plain_header eq_refl))))
    as [_ S].
  exact (a_stored_block_so_far_refuses_it S).
Qed.

(** ** A header that asks for a dictionary, and three bytes of its identifier

    Found on 2026-12-28, at night, by trying to prove that the function
    written out from Rocq meets the two rules.

    The bytes [75; 4; 0] are, as Deflate, a whole block of one byte of
    data.  Here they come after a header that asks for a dictionary:
    they are the first three bytes of its identifier.  zlib 1.4, given
    the five bytes and room for 64, uses them all, writes nothing and
    returns [Z_OK]: the run [identifier_block] of [CaseRuns.v], which a
    program writes from what zlib did.

    The two rules as first written took the bytes after the first two
    for Deflate, whatever the header said.  So they said that this call
    kept back a byte of data, and they were false of zlib.  [delivers]
    now says nothing of bytes after a header that asks for a
    dictionary. *)
Definition delivers_as_first_written (k : kind) (t : list event) : Prop :=
  forall h c a rest, t = h ++ (c, a) :: rest -> goes_on a ->
    let B := match k with
             | Zlib_wrapped => skipn 2 (all_used (h ++ [(c, a)]))
             | Raw => all_used (h ++ [(c, a)])
             end in
    delivered [] B (all_written (h ++ [(c, a)])) c a /\
    stored_delivered [] B (all_written (h ++ [(c, a)])) c a.

(** zlib's run meets the obligations. *)
Theorem identifier_block_meets : meets Zlib_wrapped identifier_block.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | exact I].
  - never.
    + wrote_nothing.
    + within.
    + (* 15: the header asks for a dictionary, so no Deflate data is said
         to be in what was used *)
      intros _.
      split; [intros more data after (c & f & comp & Heq & Hh & _)
             |intros data after (c & f & comp & Heq & Hh & _)];
        exfalso; cbn in Heq; injection Heq as <- <- _;
        exact (header_one_flag _ _ header_dictionary Hh).
  - always.
    split; [short18 | split; [header19 header_dictionary | split; [part20|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 187; 75; 4; 0]%Z
           | split; [|no_data_yet]].
    (* 21 and 22: the same, by the header *)
    intros _. split.
    + intros n data after (c0 & f0 & comp & Heq & Hh & _). exfalso.
      destruct n as [|[|n]]; cbn in Heq; try discriminate Heq.
      injection Heq as <- <- _.
      exact (header_one_flag _ _ header_dictionary Hh).
    + intros data after (c0 & f0 & comp & Heq & Hh & _). exfalso.
      cbn in Heq. injection Heq as <- <- _.
      exact (header_one_flag _ _ header_dictionary Hh).
Qed.

(** The three bytes, read as Deflate, are a whole block of one byte. *)
Example the_identifier_as_a_block :
  through_block (bits_of_bytes [75; 4; 0]%Z) [] ([] ++ [97]%Z)
    (skipn 18 (bits_of_bytes [75; 4; 0]%Z)).
Proof.
  change (through_block
            (true :: number_bits 2 1 ++ skipn 3 (bits_of_bytes [75; 4; 0]%Z))
            [] ([] ++ [97]%Z) (skipn 18 (bits_of_bytes [75; 4; 0]%Z))).
  apply cut_here.
  eapply decode_block_body_ok; [exact zlib_checks_follow|].
  vm_compute. reflexivity.
Qed.

(** **The rules as first written refuse what zlib does.** *)
Theorem an_identifier_is_not_deflate :
  ~ delivers_as_first_written Zlib_wrapped identifier_block.
Proof.
  intro Dl.
  destruct (Dl [] _ _ [] eq_refl (or_introl eq_refl)) as [E _].
  destruct (E _ _ the_identifier_as_a_block) as [_ [L|L]]; cbn in L; lia.
Qed.

(** **As they are now, they say nothing of that call:** its header asks
    for a dictionary. *)
Theorem nothing_is_said_of_an_identifier B :
  ~ deflate_part Zlib_wrapped (all_used identifier_block) B.
Proof.
  intros [cmf [flg [Hh E]]]. vm_compute in E. injection E as <- <- _.
  apply header_ok_iff in Hh; [|unfold is_byte; lia | unfold is_byte; lia].
  destruct Hh as [_ F]. vm_compute in F. discriminate F.
Qed.

Theorem zlib's_run_delivers : delivers Zlib_wrapped identifier_block.
Proof.
  intros h c a rest B E _ _ P. exfalso.
  unfold identifier_block in E.
  destruct h as [|e h]; cbn [app] in E.
  - injection E as <- <- _.
    exact (nothing_is_said_of_an_identifier B P).
  - injection E as _ E. destruct h; discriminate E.
Qed.

(** ** What it would let [uncompress2] do

    With the run let by, [uncompress2] given those nine bytes and room
    for 64 may answer [Z_DATA_ERROR] with nothing written, where zlib
    writes the two bytes it has.  Both relations for [uncompress2]
    allow it. *)
Definition quiet_life : life :=
  {| state_granted := true; init_ret := Z_OK; calls := [holds_back; stalls];
     ended := Some (Z_OK, [The_state]) |}.

Theorem nothing_written_is_allowed :
  lives Zlib_wrapped quiet_life /\ expands_within [holds_back; stalls] /\
  uncompress2_calls partial 64 quiet_life Z_DATA_ERROR (repeat 165%Z 64) 0 9 /\
  uncompress2_strong partial 64 (memory_of quiet_life)
    Z_DATA_ERROR (repeat 165%Z 64) 0 9.
Proof.
  assert (L : lives Zlib_wrapped quiet_life) by (alive partial_stored_meets).
  assert (C : uncompress2_calls partial 64 quiet_life Z_DATA_ERROR
                (repeat 165%Z 64) 0 9).
  { exists [holds_back], stalls. split; [reflexivity|]. split.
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
