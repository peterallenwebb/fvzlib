(** * Runs of zlib, checked against the obligations

    A DRAFT.  Proofs, not trusted text.

    The runs are in [CaseRuns.v], written out by a program from calls of
    pristine zlib 1.4.  Each theorem here says that such a run is one a
    caller may rely on: [meets].  And that the whole life of its stream,
    from [inflateInit2] to [inflateEnd], is: [lives].

    One run that the program writes out is not proven here: [aa_bytewise],
    a zlib stream given a byte at a time.  It writes part of the data
    before the rest of the input is seen, and to check that against
    obligation 2 needs a decoder that says what part of a stream decodes
    to.  That is the function of step 4.

    One more is proven in [DeliveredRuns.v], and not here:
    [identifier_block], a header that asks for a dictionary and three
    bytes of the identifier. *)

From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode.
From fvzlib.format Require Import DeflateZlib DeflateZlibFacts ZlibStream.
From fvzlib.format Require Import ZlibDecode ZlibDecodeFacts ZlibTests.
Require Import InflateStream InflateLoop CaseFacts CaseRuns.
Import ListNotations.

Ltac bytes :=
  simpl; unfold all_bytes;
  repeat (apply Forall_cons; [unfold is_byte; lia|]); apply Forall_nil.

Ltac code :=
  unfold final; solve [repeat (first [reflexivity | left; reflexivity | right])].

Ltac not_this := let H := fresh in intro H; vm_compute in H; discriminate H.

Ltac each_earlier tac :=
  let e := fresh "e" in let Hin := fresh "Hin" in
  intros e Hin; simpl in Hin;
  repeat (destruct Hin as [<- | Hin]; [tac|]); contradiction Hin.

Ltac not_final :=
  let H := fresh in
  intro H; exfalso; unfold final in H; vm_compute in H;
  destruct H as [H | [H | [H | H]]]; discriminate H.

Ltac easy_ob :=
  match goal with
  | |- (_ \/ _) -> (_ < _) -> _ =>
      (* obligation 24, where the call used all it was given *)
      first
      [ solve [let H := fresh in intros [H | H]; vm_compute in H; discriminate H]
      | solve [let L := fresh in
               intros _ L; exfalso; apply Nat.ltb_lt in L; vm_compute in L;
               discriminate L] ]
  | |- (_ \/ _) -> (_ \/ _) =>
      first
      [ solve [let H := fresh in intros [H | H]; vm_compute in H; discriminate H]
      | solve [intros _; left; vm_compute; reflexivity]
      | solve [intros _; right; vm_compute; reflexivity] ]
  | |- _ \/ _ => solve [code]
  | |- _ <= _ => solve [apply Nat.leb_le; vm_compute; reflexivity]
  | |- all_bytes _ => solve [bytes]
  | |- @eq nat _ _ => solve [vm_compute; reflexivity]
  | |- @eq Z _ _ => solve [vm_compute; reflexivity]
  | |- (@eq Z _ _) -> (_ < _ \/ _) =>
      first
      [ solve [not_this]
      | solve [intros _; left; apply Nat.ltb_lt; vm_compute; reflexivity]
      | solve [let H := fresh in intros _; right; intro H; simpl in H; discriminate H] ]
  | |- (@eq Z _ _) -> (@eq nat _ _ /\ @eq (list Z) _ _) =>
      first
      [ solve [not_this]
      | solve [intros _; split; vm_compute; reflexivity] ]
  | |- (@eq Z _ _) -> _ => solve [not_this]
  | |- @eq Z _ _ -> False => solve [not_this]
  | |- not (@eq Z _ _) => solve [not_this]
  | |- (@eq bool _ _) -> _ =>
      first
      [ solve [not_this]
      | solve [intros _; each_earlier ltac:(vm_compute; reflexivity)]
      | solve [let H := fresh in intros _ H; vm_compute in H; discriminate H]
      | solve [intros _ _; vm_compute; reflexivity] ]
  | |- (@eq kind _ _) -> _ =>
      first
      [ solve [let H := fresh in intro H; discriminate H]
      | solve [intros _ _; vm_compute; reflexivity]
      | solve [let H := fresh in intros _ H; exfalso; apply H; reflexivity]
      | solve [let data := fresh in let Hw := fresh in
               intros _ data Hw; apply whole_is_decoded in Hw;
               vm_compute in Hw;
               first [discriminate Hw | inversion Hw; reflexivity]] ]
  | |- forall e', In e' _ -> final _ -> _ =>
      solve [each_earlier ltac:(first [not_final | intros _; repeat split; vm_compute; reflexivity])]
  end.

Ltac never := unfold never_done; cbn [fst snd how]; repeat apply conj; try easy_ob.

(** Obligation 4, by the decoder. *)
Ltac within :=
  apply no_more_than_a_stream;
  [ bytes
  | first [ left; vm_compute; reflexivity
          | right; eexists; vm_compute; reflexivity ] ].

(** Obligation 2, where what was used is a whole stream. *)
Ltac wrote_of H :=
  apply (written_of_whole _ _ _ _ H); eexists; vm_compute; reflexivity.

(** Obligation 13, where its premise is false: not all the data has been
    used. *)
Ltac no_data_yet :=
  let data := fresh "data" in let H := fresh "H" in
  intros data H _ _; exfalso;
  first
  [ apply (whole_is_decoded Raw) in H; vm_compute in H; discriminate H
  | let Heq := fresh in
    destruct H as (? & ? & ? & ? & Heq & _); vm_compute in Heq;
    discriminate Heq ].

(** Obligation 13, where the call wrote something. *)
Ltac wrote_some :=
  let H := fresh in intros ? ? ? ? H; vm_compute in H; discriminate H.

(** Obligation 13, where there is no room. *)
Ltac no_room13 :=
  let H := fresh in intros ? ? ? H; vm_compute in H; exfalso; inversion H.

(** Obligation 13, where all the data is already written. *)
Ltac all_written_already :=
  let data := fresh "data" in let H := fresh "H" in let N := fresh "N" in
  let after := fresh "after" in let m := fresh "m" in let Hm := fresh "Hm" in
  intros data H N _; exfalso; apply N;
  destruct H as (after & H);
  match type of H with
  | data_in ?A _ _ =>
      let A' := eval vm_compute in A in change (data_in A' data after) in H
  end;
  destruct (fun Hb => data_in_hand _ data after Hb H) as (m & Hm & _);
  [ bytes | vm_compute in Hm; injection Hm as <- _; reflexivity ].

(** Obligation 13 of a call with [Z_FINISH], whichever way it holds.
    Until 2026-12-28 the obligation said nothing of that flush value. *)
Ltac finish13 :=
  first [ solve [wrote_some] | solve [no_data_yet] | solve [no_room13]
        | solve [all_written_already] ].

Ltac always :=
  unfold always_done; cbn [fst snd how granted asked];
  let Hnf := fresh "Hnf" in intros Hnf.

(** Obligations 18 and 19 of a raw stream: they are of zlib streams. *)
Ltac not_wrapped := let H := fresh in intro H; discriminate H.
Ltac raw_headers :=
  split; [not_wrapped | split; [not_wrapped | split; [not_wrapped|]]].

(** Obligation 18, where the header in hand names no dictionary. *)
Ltac plain18 :=
  let id := fresh in let Hd := fresh in
  intros _ id Hd; exfalso;
  exact (plain_header_no_dictionary 120 156 _ id header_default Hd).

(** Obligation 18, where fewer than six bytes are in hand. *)
Ltac short18 :=
  let id := fresh in let Hd := fresh in
  intros _ id Hd; exfalso; apply dictionary_needs_six in Hd;
  vm_compute in Hd; repeat (apply le_S_n in Hd); inversion Hd.

(** Obligation 19, where the two bytes in hand are a header. *)
Ltac header19 Hh :=
  let Heq := fresh in let Hno := fresh in
  intros _ ? ? ? Heq Hno; exfalso; vm_compute in Heq;
  injection Heq as <- <- _; exact (Hno _ Hh).

(** Obligation 19, where fewer than two bytes are in hand. *)
Ltac short19 :=
  let Heq := fresh in
  intros _ ? ? ? Heq _; vm_compute in Heq; discriminate Heq.

(** Obligation 23.  Fewer than two bytes are in hand, or the call
    returned with two bytes or more used. *)
Ltac pair23 :=
  let H := fresh in
  intro H;
  first [ apply Nat.leb_le; vm_compute; reflexivity
        | exfalso; apply Nat.leb_le in H; vm_compute in H; discriminate H ].

(** Obligation 20, where the header in hand is whole and names no
    dictionary.  [Hh] says that its two bytes are such a header. *)
Ltac whole20 Hh :=
  let P := fresh "P" in let Heq := fresh "Heq" in let Hd := fresh "Hd" in
  intros _; split;
  [ intros P; exfalso;
    destruct P as [P | (P & ? & ? & ? & Heq & Hd)];
    [ vm_compute in P; lia
    | vm_compute in Heq; injection Heq as <- <- _;
      exact (header_one_flag _ _ Hd Hh) ]
  | pair23 ].

(** Obligation 20, where six bytes or more are in hand. *)
Ltac six20 :=
  let P := fresh "P" in
  intros _; split;
  [ intros P; exfalso; destruct P as [P | (P & _)]; vm_compute in P; lia
  | pair23 ].

(** Obligation 20, where the two bytes in hand are no header. *)
Ltac no_header20 :=
  let P := fresh "P" in let Heq := fresh "Heq" in let Hd := fresh "Hd" in
  intros _; split;
  [ intros P; exfalso;
    destruct P as [P | (P & ? & ? & ? & Heq & Hd)];
    [ vm_compute in P; lia
    | vm_compute in Heq; injection Heq as <- <- _;
      match type of Hd with
      | zlib_header ?c ?f _ =>
          let N := fresh in
          assert (N : forall fdict, ~ zlib_header c f fdict) by not_a_header;
          exact (N _ Hd)
      end ]
  | pair23 ].

(** Obligation 20, where part of a header is in hand: the call used all
    it was given, wrote nothing, and went on. *)
Ltac part20 :=
  intros _; split;
  [ intros _;
    split; [vm_compute; reflexivity|];
    split; [vm_compute; reflexivity|];
    split; [vm_compute; reflexivity | code]
  | pair23 ].

(** Obligation 16, where the call returned the end. *)
Ltac ends := intros; reflexivity.

(** Obligation 16, where the end was not in hand: what was used and what
    was given hold no whole stream, or there was not room for its data. *)
Ltac end_not_in_hand Ih G :=
  let n := fresh "n" in let data := fresh "data" in
  let Hw := fresh "Hw" in let Hlen := fresh "Hlen" in
  let m := fresh "m" in let Hm := fresh "Hm" in
  intros n data Hw Hlen; exfalso;
  destruct (in_hand_decoded _ Ih G n data ltac:(bytes) Hw) as (m & Hm);
  vm_compute in Hm;
  first [discriminate Hm | inversion Hm; subst; simpl in Hlen; lia].

(** Obligation 22.  Where the bytes in hand hold no Deflate data that
    is whole, or four bytes or more follow it, or the room is too
    little, there is nothing to show.  Where fewer than four follow it
    and there is room, the call used all it was given, all the data is
    written, and it returned [Z_OK] or [Z_BUF_ERROR]. *)
Ltac short22 :=
  let data := fresh "data" in let after := fresh "after" in
  let Hd := fresh "Hd" in let Hlt := fresh "Hlt" in
  let Hroom := fresh "Hroom" in let m := fresh "m" in
  let Hm := fresh "Hm" in let Ha := fresh "Ha" in
  intros data after Hd Hlt Hroom;
  match type of Hd with
  | data_in ?A _ _ =>
      let A' := eval vm_compute in A in
      destruct (data_in_hand A' data after ltac:(bytes) Hd) as (m & Hm & Ha)
  end;
  vm_compute in Hm;
  first
  [ discriminate Hm
  | injection Hm as <- <-; vm_compute in Ha; subst after;
    first
    [ exfalso; vm_compute in Hlt; lia
    | exfalso; vm_compute in Hroom; lia
    | split; [vm_compute; reflexivity|];
      split; [vm_compute; reflexivity | code] ] ].

(** Obligation 21.  Of a raw stream it asks nothing.  Where the bytes
    in hand hold no wrong check with room for the data there is nothing
    to show: the decoder finds no Deflate data in them, or fewer than
    four bytes follow it, or the four are the check, or the room is too
    little.  Where they hold one, the call returned [Z_DATA_ERROR] with
    all the data written and the four bytes used. *)
Ltac wrong21 :=
    let n := fresh "n" in let data := fresh "data" in
    let after := fresh "after" in let Hd := fresh "Hd" in
    let H4 := fresh "H4" in let Hne := fresh "Hne" in
    let Hroom := fresh "Hroom" in let m := fresh "m" in
    let Hm := fresh "Hm" in let Ha := fresh "Ha" in
    let Hall := fresh "Hall" in
    intros n data after Hd H4 Hne Hroom;
    match type of Hd with
    | data_in (?A ++ firstn _ ?B) _ _ =>
        let A' := eval vm_compute in A in
        let B' := eval vm_compute in B in
        destruct (check_in_hand A' B' n data after ltac:(bytes) Hd H4)
          as (m & Hm & Ha & Hall)
    end;
    vm_compute in Hm;
    first
    [ discriminate Hm
    | injection Hm as <- <-; vm_compute in Ha; subst after;
      first
      [ vm_compute in H4; discriminate H4
      | exfalso; apply Hne; vm_compute; reflexivity
      | exfalso; vm_compute in Hroom; lia
      | split; [reflexivity|];
        split; [vm_compute; reflexivity|];
        refine (eq_trans _ (eq_sym Hall)); vm_compute; reflexivity ] ].

Ltac check21 :=
  first [ not_wrapped | intros _; split; [ wrong21 | short22 ] ].

(** The streams of the cases. *)
Definition As : list Z := repeat 65%Z 21.

Lemma raw_stream : whole Raw [115; 196; 6; 0]%Z As.
Proof. apply decoded_is_whole; [bytes | vm_compute; reflexivity]. Qed.

Lemma aa_stream :
  whole Zlib_wrapped [120; 156; 75; 76; 4; 0; 1; 37; 0; 195]%Z [97; 97]%Z.
Proof. apply decoded_is_whole; [bytes | vm_compute; reflexivity]. Qed.

Lemma aa_deflate : zlib_deflate [75; 76; 4; 0]%Z [97; 97]%Z.
Proof.
  apply (decoded_is_whole Raw); [bytes | vm_compute; reflexivity].
Qed.

Lemma empty_deflate : zlib_deflate [3; 0]%Z [].
Proof.
  apply (decoded_is_whole Raw); [bytes | vm_compute; reflexivity].
Qed.

(** The premise of [always_done] is false: an earlier call was final. *)
Ltac ended Hnf :=
  exfalso; eapply Hnf; [simpl; left; reflexivity | code].

(** Obligation 2, where what was used holds the whole Deflate data of a
    zlib stream. *)
Ltac wrote_of_part rest :=
  apply (written_of_deflate_part 120 156 [75; 76; 4; 0]%Z [97; 97]%Z rest _
           aa_deflate);
  eexists; vm_compute; reflexivity.

(** Nothing has been written. *)
Ltac wrote_nothing := intros ? data _; exists data; reflexivity.

(** Obligation 15, where what was used holds the header, the whole
    Deflate data and [t0] after it. *)
Ltac data_and_check t0 :=
  intros _;
  apply (ob15_settled 120 156 [75; 76; 4; 0]%Z [97; 97]%Z t0 _ aa_deflate);
  [ eexists; vm_compute; reflexivity
  | first [ intros _; vm_compute; reflexivity
          | let H := fresh in intro H; exfalso; apply H; reflexivity ]
  | simpl; lia ].

(** Obligation 15, where nothing is written and no Deflate data is whole. *)
Ltac no_data_in :=
  intros _; apply ob15_none;
  [ bytes
  | vm_compute; reflexivity
  | let H := fresh in intros ? ? H; vm_compute in H; discriminate H ].

(** The life of a stream whose calls meet the obligations. *)
Ltac alive H :=
  unfold lives; cbn [state_granted init_ret calls ended];
  split; [reflexivity|]; split; [exact H|];
  eexists; split; [reflexivity|]; split; vm_compute; reflexivity.

Lemma header_dictionary : zlib_header 120 187 true.
Proof. a_header. Qed.

(** ** Raw streams *)

Theorem pending_copy_meets : meets Raw pending_copy.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of raw_stream.
    + within.
  - always. raw_headers. intros Hg.
    split; [end_not_in_hand (@nil Z) [115; 196; 6; 0]%Z | split; [check21 | no_data_yet]].
  - never.
    + wrote_of raw_stream.
    + intros _. exact raw_stream.
    + within.
  - always. raw_headers. intros Hg. split; [ends | split; [check21 | wrote_some]].
Qed.

(** The same with [Z_SYNC_FLUSH]. *)
Theorem raw_sync_meets : meets Raw raw_sync.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of raw_stream.
    + within.
  - always. raw_headers. intros Hg.
    split; [end_not_in_hand (@nil Z) [115; 196; 6; 0]%Z | split; [check21 | no_data_yet]].
  - never.
    + wrote_of raw_stream.
    + intros _. exact raw_stream.
    + within.
  - always. raw_headers. intros Hg. split; [ends | split; [check21 | wrote_some]].
Qed.

Theorem finish_no_room_meets : meets Raw finish_no_room.
Proof.
  apply meets_by_each. cbn [each_from]. split; [split | exact I].
  - never.
    + wrote_of raw_stream.
    + within.
  - always. raw_headers. intros Hg.
    split; [end_not_in_hand (@nil Z) [115; 196; 6; 0]%Z | split; [check21 | finish13]].
Qed.

Theorem raw_all_room_meets : meets Raw raw_all_room.
Proof.
  apply meets_by_each. cbn [each_from]. split; [split | exact I].
  - never.
    + wrote_of raw_stream.
    + intros _. exact raw_stream.
    + within.
  - always. raw_headers. intros Hg. split; [ends | split; [check21 | no_data_yet]].
Qed.

Theorem raw_all_room_finish_meets : meets Raw raw_all_room_finish.
Proof.
  apply meets_by_each. cbn [each_from]. split; [split | exact I].
  - never.
    + wrote_of raw_stream.
    + intros _. exact raw_stream.
    + within.
  - always. raw_headers. intros Hg. split; [ends | split; [check21 | finish13]].
Qed.

(** ** zlib streams *)

Theorem aa_whole_meets : meets Zlib_wrapped aa_whole.
Proof.
  apply meets_by_each. cbn [each_from]. split; [split | exact I].
  - never.
    + wrote_of aa_stream.
    + intros _. exact aa_stream.
    + within.
    + data_and_check [1; 37; 0; 195]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [ends | split; [check21 | no_data_yet]].
Qed.

(** The allocation of the window refused: [Z_MEM_ERROR], two bytes
    written, and the counters as they were before the call. *)
Theorem aa_no_memory_meets : meets Zlib_wrapped aa_no_memory.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of_part [1; 37; 0]%Z.
    + within.
    + intros _. left. split; reflexivity.
    + data_and_check [1; 37; 0]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. discriminate (Hg eq_refl).
  - never.
    + wrote_of_part [1; 37; 0]%Z.
    + within.
    + intros _. right. eexists. split; [left; reflexivity | reflexivity].
    + data_and_check [1; 37; 0]%Z.
  - always. ended Hnf.
Qed.

(** The same nine bytes with [Z_FINISH]: no memory is asked for, and the
    last byte then ends the stream. *)
Theorem aa_finish_nine_meets : meets Zlib_wrapped aa_finish_nine.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of_part [1; 37; 0]%Z.
    + within.
    + data_and_check [1; 37; 0]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 75; 76; 4; 0; 1; 37; 0]%Z
           | split; [check21 | finish13]].
  - never.
    + wrote_of aa_stream.
    + intros _. exact aa_stream.
    + within.
    + data_and_check [1; 37; 0; 195]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [ends | split; [check21 | finish13]].
Qed.

(** A header that names a dictionary: obligation 18, then the same
    again. *)
Theorem dictionary_meets : meets Zlib_wrapped dictionary.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_nothing.
    + within.
    + intros _. split; [reflexivity | split; [reflexivity|]].
      exact names_dictionary_16909060.
    + no_data_in.
  - always. split; [|split; [header19 header_dictionary | split; [six20|]]].
    + intros _ id Hd. rewrite (dictionary_id _ _ Hd).
      repeat split; vm_compute; reflexivity.
    + intros Hg.
      split; [end_not_in_hand (@nil Z) [120; 187; 1; 2; 3; 4; 0]%Z
             | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + intros _. split; [reflexivity | split; [reflexivity|]].
      exact names_dictionary_16909060.
    + no_data_in.
  - always. ended Hnf.
Qed.

(** A wrong check after all the data: [Z_DATA_ERROR], with the data
    written. *)
Theorem bad_check_meets : meets Zlib_wrapped bad_check.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of_part [1; 37; 0; 196]%Z.
    + within.
    + intros _. apply invalid_begins_nothing. vm_compute. reflexivity.
    + data_and_check [1; 37; 0; 196]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 75; 76; 4; 0; 1; 37; 0; 196]%Z
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_of_part [1; 37; 0; 196]%Z.
    + within.
    + intros _. apply invalid_begins_nothing. vm_compute. reflexivity.
    + data_and_check [1; 37; 0; 196]%Z.
  - always. ended Hnf.
Qed.

(** The same wrong check with room for exactly the two letters:
    obligation 21.  zlib reads the check and refuses.  A decoder that
    stopped before the check is [stops_at_check] of [WrongDecoders.v]. *)
Theorem bad_check_exact_meets : meets Zlib_wrapped bad_check_exact.
Proof.
  apply meets_by_each. cbn [each_from]. split; [split | exact I].
  - never.
    + wrote_of_part [1; 37; 0; 196]%Z.
    + within.
    + intros _. apply invalid_begins_nothing. vm_compute. reflexivity.
    + data_and_check [1; 37; 0; 196]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 75; 76; 4; 0; 1; 37; 0; 196]%Z
           | split; [check21 | no_data_yet]].
Qed.

(** The same with [Z_FINISH]. *)
Theorem bad_check_exact_finish_meets :
  meets Zlib_wrapped bad_check_exact_finish.
Proof.
  apply meets_by_each. cbn [each_from]. split; [split | exact I].
  - never.
    + wrote_of_part [1; 37; 0; 196]%Z.
    + within.
    + intros _. apply invalid_begins_nothing. vm_compute. reflexivity.
    + data_and_check [1; 37; 0; 196]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 75; 76; 4; 0; 1; 37; 0; 196]%Z
           | split; [check21 | finish13]].
Qed.

(** The data first, with room for exactly the two letters, and then the
    wrong check with room for nothing: obligation 21 at the second
    call. *)
Theorem bad_check_split_meets : meets Zlib_wrapped bad_check_split.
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
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 75; 76; 4; 0]%Z
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_of_part [1; 37; 0; 196]%Z.
    + within.
    + intros _. apply invalid_begins_nothing. vm_compute. reflexivity.
    + data_and_check [1; 37; 0; 196]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand [120; 156; 75; 76; 4; 0]%Z [1; 37; 0; 196]%Z
           | split; [check21 | ]].
    intros d H N Hr. inversion Hr.
Qed.

(** Two bytes that are no header, given one at a time: obligation 19 at
    the call that has both in hand. *)
Theorem no_header_meets : meets Zlib_wrapped no_header.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always. split; [short18 | split; [short19 | split; [part20|]]].
    intros Hg. split; [end_not_in_hand (@nil Z) [0]%Z | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + intros _. apply invalid_begins_nothing. vm_compute. reflexivity.
    + no_data_in.
  - always. split; [short18 | split; [|split; [no_header20|]]].
    + intros _ cmf flg rest Heq Hno. repeat split; vm_compute; reflexivity.
    + intros Hg. split; [end_not_in_hand [0]%Z [0; 75]%Z | split; [check21 | no_data_yet]].
Qed.

(** Obligation 13, where the header that has been used names a
    dictionary: no data follows such a header in this text. *)
Ltac no_data_dictionary :=
  let H := fresh "H" in let Heq := fresh "Heq" in let Hh := fresh "Hh" in
  intros ? H _ _; exfalso;
  destruct H as (? & ? & ? & ? & Heq & Hh & _);
  vm_compute in Heq; injection Heq as <- <- _;
  exact (header_one_flag _ _ header_dictionary Hh).

(** ** A header in pieces

    Obligation 20 at the calls that have only part of a header in hand,
    and obligation 18 or the decoding at the call that has it all.

    The two bytes of a header that names a dictionary, then the four of
    its identifier, each with room for one byte.  The first call goes
    on, and the second names the dictionary.  A decoder that refused at
    the first call is [refuses_part_of_header] of [WrongDecoders.v]. *)
Theorem dictionary_split_meets : meets Zlib_wrapped dictionary_split.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [short18 | split; [header19 header_dictionary | split; [part20|]]].
    intros Hg. split; [end_not_in_hand (@nil Z) [120; 187]%Z | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + intros _. split; [reflexivity | split; [reflexivity|]].
      exact names_dictionary_16909060.
    + no_data_in.
  - always. split; [|split; [header19 header_dictionary | split; [six20|]]].
    + intros _ id Hd. rewrite (dictionary_id _ _ Hd).
      repeat split; vm_compute; reflexivity.
    + intros Hg.
      split; [end_not_in_hand [120; 187]%Z [1; 2; 3; 4]%Z
             | split; [check21 | no_data_dictionary]].
Qed.

(** The same header with [Z_FINISH] and no room: one byte, then no
    byte, then the other five.  The first two calls return
    [Z_BUF_ERROR], and the third names the dictionary. *)
Theorem dictionary_split_finish_meets :
  meets Zlib_wrapped dictionary_split_finish.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | split; [split | exact I]]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always. split; [short18 | split; [short19 | split; [part20|]]].
    intros Hg. split; [end_not_in_hand (@nil Z) [120]%Z | split; [check21 | finish13]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always. split; [short18 | split; [short19 | split; [part20|]]].
    intros Hg. split; [end_not_in_hand [120]%Z (@nil Z) | split; [check21 | finish13]].
  - never.
    + wrote_nothing.
    + within.
    + intros _. split; [reflexivity | split; [reflexivity|]].
      exact names_dictionary_16909060.
    + no_data_in.
  - always. split; [|split; [header19 header_dictionary | split; [six20|]]].
    + intros _ id Hd. rewrite (dictionary_id _ _ Hd).
      repeat split; vm_compute; reflexivity.
    + intros Hg.
      split; [end_not_in_hand [120]%Z [187; 1; 2; 3; 4]%Z | split; [check21 | finish13]].
Qed.

(** A stream whose first byte comes by itself.  The first call goes on,
    and the second decodes the stream. *)
Theorem aa_header_split_meets : meets Zlib_wrapped aa_header_split.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always. split; [short18 | split; [short19 | split; [part20|]]].
    intros Hg. split; [end_not_in_hand (@nil Z) [120]%Z | split; [check21 | no_data_yet]].
  - never.
    + wrote_of aa_stream.
    + intros _. exact aa_stream.
    + within.
    + data_and_check [1; 37; 0; 195]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [ends | split; [check21 | no_data_yet]].
Qed.

(** ** The whole life of each stream

    What [inflateInit2] returned, the calls, and what [inflateEnd]
    returned and gave back, as the program saw them. *)
(** ** The runs for obligations 22 and 23

    After the collaborator's review of 2026-12-26 of the open questions. *)

(** A header that names no dictionary, alone, and no room.  zlib uses
    both bytes and returns [Z_OK]; given nothing more, it returns
    [Z_BUF_ERROR]. *)
Theorem header_no_room_meets : meets Zlib_wrapped header_no_room.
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
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156]%Z | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [|split; [check21|]].
    + end_not_in_hand [120; 156]%Z (@nil Z).
    + intros d H N Hr. inversion Hr.
Qed.

(** The same header and one byte of a block, and no room.  zlib uses all
    three bytes: it reads on while nothing has to be written. *)
Theorem block_byte_no_room_meets : meets Zlib_wrapped block_byte_no_room.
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
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 3]%Z | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [|split; [check21|]].
    + end_not_in_hand [120; 156; 3]%Z (@nil Z).
    + intros d H N Hr. inversion Hr.
Qed.

(** The stream of [aa] less the last byte of its check, and room for
    exactly the two letters.  zlib uses all nine bytes, writes both
    letters and returns [Z_OK]; given nothing more, it returns
    [Z_BUF_ERROR]. *)
Theorem aa_cut_check_meets : meets Zlib_wrapped aa_cut_check.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of_part [1; 37; 0]%Z.
    + within.
    + data_and_check [1; 37; 0]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 75; 76; 4; 0; 1; 37; 0]%Z
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_of_part [1; 37; 0]%Z.
    + within.
    + data_and_check [1; 37; 0]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [|split; [check21|]].
    + end_not_in_hand [120; 156; 75; 76; 4; 0; 1; 37; 0]%Z (@nil Z).
    + intros d H N Hr. inversion Hr.
Qed.

Theorem pending_copy_lives : lives Raw pending_copy_life.
Proof. alive pending_copy_meets. Qed.

Theorem raw_sync_lives : lives Raw raw_sync_life.
Proof. alive raw_sync_meets. Qed.

Theorem finish_no_room_lives : lives Raw finish_no_room_life.
Proof. alive finish_no_room_meets. Qed.

Theorem raw_all_room_lives : lives Raw raw_all_room_life.
Proof. alive raw_all_room_meets. Qed.

Theorem raw_all_room_finish_lives : lives Raw raw_all_room_finish_life.
Proof. alive raw_all_room_finish_meets. Qed.

Theorem aa_whole_lives : lives Zlib_wrapped aa_whole_life.
Proof. alive aa_whole_meets. Qed.

Theorem aa_no_memory_lives : lives Zlib_wrapped aa_no_memory_life.
Proof. alive aa_no_memory_meets. Qed.

Theorem aa_finish_nine_lives : lives Zlib_wrapped aa_finish_nine_life.
Proof. alive aa_finish_nine_meets. Qed.

Theorem dictionary_lives : lives Zlib_wrapped dictionary_life.
Proof. alive dictionary_meets. Qed.

Theorem bad_check_lives : lives Zlib_wrapped bad_check_life.
Proof. alive bad_check_meets. Qed.

Theorem bad_check_exact_lives : lives Zlib_wrapped bad_check_exact_life.
Proof. alive bad_check_exact_meets. Qed.

Theorem bad_check_exact_finish_lives :
  lives Zlib_wrapped bad_check_exact_finish_life.
Proof. alive bad_check_exact_finish_meets. Qed.

Theorem bad_check_split_lives : lives Zlib_wrapped bad_check_split_life.
Proof. alive bad_check_split_meets. Qed.

Theorem no_header_lives : lives Zlib_wrapped no_header_life.
Proof. alive no_header_meets. Qed.

Theorem dictionary_split_lives : lives Zlib_wrapped dictionary_split_life.
Proof. alive dictionary_split_meets. Qed.

Theorem dictionary_split_finish_lives :
  lives Zlib_wrapped dictionary_split_finish_life.
Proof. alive dictionary_split_finish_meets. Qed.

Theorem aa_header_split_lives : lives Zlib_wrapped aa_header_split_life.
Proof. alive aa_header_split_meets. Qed.

(** The stream that was not set up. *)
Theorem header_no_room_lives : lives Zlib_wrapped header_no_room_life.
Proof. alive header_no_room_meets. Qed.

Theorem block_byte_no_room_lives :
  lives Zlib_wrapped block_byte_no_room_life.
Proof. alive block_byte_no_room_meets. Qed.

Theorem aa_cut_check_lives : lives Zlib_wrapped aa_cut_check_life.
Proof. alive aa_cut_check_meets. Qed.

Theorem no_state_lives : lives Zlib_wrapped no_state_life.
Proof. repeat split. Qed.

(** ** Runs that leave input unread: obligation 24

    Each run here has a call that went on and did not use all it was
    given.  Obligation 24 then asks that the next byte of the data is
    settled by what was used. *)

(** The next byte is one byte, by the fact [F] about streams. *)
Ltac settled_by F :=
  let more := fresh "more" in let data := fresh "data" in
  let W := fresh "W" in
  intros _ _; left; eexists; intros more data W; exact (F more data W).

(** The next byte is the next byte of input, by the fact [F]. *)
Ltac next_input_by F :=
  let more := fresh "more" in let data := fresh "data" in
  let W := fresh "W" in
  intros _ _; right; intros more data W; exact (F more data W).

(** The raw stream of the letter A and a copy, and a byte after it.
    All four bytes of the stream are used and one letter is written:
    the stream is whole, so its second letter is settled. *)
Lemma pending_copy_settled (more data : list Z) :
  whole Raw ([115; 196; 6; 0]%Z ++ more) data -> nth_error data 1 = Some 65%Z.
Proof.
  intro W. destruct (stream_then_all _ _ _ _ _ raw_stream W) as [-> _].
  reflexivity.
Qed.

(** zlib is given the stream and a byte after it, and room for one
    letter.  It uses the stream, writes the letter, and leaves the byte.
    The second call writes the rest and ends the stream. *)
Theorem pending_copy_and_more_meets : meets Raw pending_copy_and_more.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of raw_stream.
    + within.
    + settled_by pending_copy_settled.
  - always. raw_headers. intros Hg.
    split; [end_not_in_hand (@nil Z) [115; 196; 6; 0; 255]%Z | split; [check21 | no_data_yet]].
  - never.
    + wrote_of raw_stream.
    + intros _. exact raw_stream.
    + within.
  - always. raw_headers. intros Hg. split; [ends | split; [check21 | wrote_some]].
Qed.

(** A stored block of four bytes without the four bytes, and no room.
    zlib reads both lengths and uses all seven bytes. *)
Theorem stored_length_no_room_meets : meets Zlib_wrapped stored_length_no_room.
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
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 1; 4; 0; 251; 255]%Z
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [|split; [check21|]].
    + end_not_in_hand [120; 156; 1; 4; 0; 251; 255]%Z (@nil Z).
    + intros d H N Hr. inversion Hr.
Qed.

(** *** Two runs that stand on a fact about every stream

    In the two runs below the bytes used are the start of a stream and
    not all of it.  That the next byte is settled is then a fact about
    every stream that begins with those bytes.  This spike has no means
    to prove such a fact: it has no decoder that reads a stream a piece
    at a time.  So each fact is a premise here, and it is proven in
    [spikes/shortread], whose readers do read in pieces. *)

(** Every stream that begins with the header and [4b 4c] has the letter
    [a] first in its data. *)
Definition aa_start_settled : Prop :=
  forall more data,
    whole Zlib_wrapped ([120; 156; 75; 76]%Z ++ more) data ->
    nth_error data 0 = Some 97%Z.

(** Every stream that begins with the header and the lengths of a stored
    block of one byte has a byte after them, and that byte is first in
    its data. *)
Definition stored_start_settled : Prop :=
  forall more data,
    whole Zlib_wrapped ([120; 156; 1; 1; 0; 254; 255]%Z ++ more) data ->
    exists b, hd_error more = Some b /\ nth_error data 0 = Some b.

(** The stream of [aa], whole, and no room.  zlib uses four bytes: it
    reads on to the first letter, which it cannot write.  The second
    call, given the rest, does nothing. *)
Theorem aa_no_room_meets : aa_start_settled -> meets Zlib_wrapped aa_no_room.
Proof.
  intro F. apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
    + settled_by F.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 75; 76; 4; 0; 1; 37; 0; 195]%Z
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
    + settled_by F.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [|split; [check21|]].
    + end_not_in_hand [120; 156; 75; 76]%Z [4; 0; 1; 37; 0; 195]%Z.
    + intros d H N Hr. inversion Hr.
Qed.

(** A stored block of the letter [a], whole, and no room.  zlib uses the
    header and the lengths, and leaves the letter: a byte of a stored
    block stays in the input until there is room for it. *)
Theorem stored_no_room_meets :
  stored_start_settled -> meets Zlib_wrapped stored_no_room.
Proof.
  intro F. apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
    + next_input_by F.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z)
              [120; 156; 1; 1; 0; 254; 255; 97; 0; 98; 0; 98]%Z
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_nothing.
    + within.
    + no_data_in.
    + next_input_by F.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [|split; [check21|]].
    + end_not_in_hand [120; 156; 1; 1; 0; 254; 255]%Z [97; 0; 98; 0; 98]%Z.
    + intros d H N Hr. inversion Hr.
Qed.

(** ** A pair with the same bytes used and written, and another cleanup

    The collaborator's pair, from the review of 2026-12-26 of the
    owner's decisions.  Nine of the ten bytes of the stream of [aa],
    room for the two letters, and every request granted.  With
    [Z_NO_FLUSH] zlib asks for the window; with [Z_FINISH] it does not.
    Both runs have then used the same nine bytes and written the same
    two, and both end at the same last byte.  [inflateEnd] gives back
    two pieces in the first and one in the second.  So the same bytes
    used and written do not make the same pieces to give back. *)

Theorem aa_nine_window_meets : meets Zlib_wrapped aa_nine_window.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of_part [1; 37; 0]%Z.
    + within.
    + data_and_check [1; 37; 0]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 75; 76; 4; 0; 1; 37; 0]%Z
           | split; [check21 | no_data_yet]].
  - never.
    + wrote_of aa_stream.
    + intros _. exact aa_stream.
    + within.
    + data_and_check [1; 37; 0; 195]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [ends | split; [check21 | all_written_already]].
Qed.

Theorem aa_nine_no_window_meets : meets Zlib_wrapped aa_nine_no_window.
Proof.
  apply meets_by_each. cbn [each_from].
  split; [split | split; [split | exact I]].
  - never.
    + wrote_of_part [1; 37; 0]%Z.
    + within.
    + data_and_check [1; 37; 0]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg.
    split; [end_not_in_hand (@nil Z) [120; 156; 75; 76; 4; 0; 1; 37; 0]%Z
           | split; [check21 | finish13]].
  - never.
    + wrote_of aa_stream.
    + intros _. exact aa_stream.
    + within.
    + data_and_check [1; 37; 0; 195]%Z.
  - always.
    split; [plain18 | split; [header19 header_default
                             | split; [whole20 header_default|]]].
    intros Hg. split; [ends | split; [check21 | all_written_already]].
Qed.

Theorem aa_nine_window_lives : lives Zlib_wrapped aa_nine_window_life.
Proof. alive aa_nine_window_meets. Qed.

Theorem aa_nine_no_window_lives : lives Zlib_wrapped aa_nine_no_window_life.
Proof. alive aa_nine_no_window_meets. Qed.

(** The two runs used the same bytes and wrote the same bytes, and
    [inflateEnd] did not give back the same pieces. *)
Theorem same_bytes_another_cleanup :
  all_used aa_nine_window = all_used aa_nine_no_window /\
  all_written aa_nine_window = all_written aa_nine_no_window /\
  ended aa_nine_window_life <> ended aa_nine_no_window_life.
Proof. repeat split. discriminate. Qed.

(** *** The lives of their streams *)

Theorem pending_copy_and_more_lives : lives Raw pending_copy_and_more_life.
Proof. alive pending_copy_and_more_meets. Qed.

Theorem stored_length_no_room_lives :
  lives Zlib_wrapped stored_length_no_room_life.
Proof. alive stored_length_no_room_meets. Qed.

Theorem aa_no_room_lives :
  aa_start_settled -> lives Zlib_wrapped aa_no_room_life.
Proof. intro F. alive (aa_no_room_meets F). Qed.

Theorem stored_no_room_lives :
  stored_start_settled -> lives Zlib_wrapped stored_no_room_life.
Proof. intro F. alive (stored_no_room_meets F). Qed.
