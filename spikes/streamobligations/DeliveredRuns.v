(** * Runs for the two rules of [Delivered.v]

    A DRAFT, as [Delivered.v] is.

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
Require Import InflateStream InflateLoop CaseFacts Cases Uncompress2
  Uncompress2Calls UncompressPattern Delivered.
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

Theorem partial_stored_does_not_deliver :
  ~ delivers Zlib_wrapped [holds_back; stalls].
Proof.
  intro Dl.
  destruct (Dl [] (fst holds_back) (snd holds_back) [stalls] eq_refl
              (or_introl eq_refl)) as [_ S].
  exact (a_stored_block_so_far_refuses_it S).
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
