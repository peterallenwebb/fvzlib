(** * Deflate: what follows for streams (Layer 1)

    [DeflateDecodeFacts.v] and [DeflateDecodeComplete.v] prove that the
    decoder answers [Decoded data used] exactly when the first [used]
    bytes of the input are a stream that stands for [data].  This file
    states what that means for the relation and for the decoder's other
    answers.  Each theorem is proven for any reading that is read in only
    one way, and then stated for RFC 1951 and for zlib's reading.

    - A stream stands for one sequence of data only: [deflate_unique].
    - Bytes begin with at most one stream.  Where it ends and what it
      stands for are fixed by the bytes: [stream_at_start_unique].
    - If the decoder does not answer [Decoded], no beginning of the input
      is a stream: [invalid_no_stream], [incomplete_no_stream].  The
      whole of the input is one of its beginnings.
    - If the decoder answers [Invalid], no stream begins with the input:
      however the bytes are continued, the result is not a stream.  This
      is [invalid_begins_no_stream].
    - Every beginning of a stream, short of the whole, is answered
      [Incomplete]: [beginning_incomplete].
    - The two readings differ, and neither has all the streams of the
      other: [zlib_takes_more], [zlib_takes_less].
    - Bytes that are a stream under both readings are a stream under the
      reading [common], and stand for the same data under both:
      [both_is_common].  With [common_is_both] of [DeflateZlibFacts.v],
      [common] is exactly what both take: [common_exactly_both].

    The third statement asks that the input be bytes.  The decoder
    answers [Invalid] for an input with an integer that is not a byte
    anywhere in it, even after a stream, so without that it is false.
    [DeflateDecodeTests.v] has such an input.  The fourth does not ask
    it: what is not bytes begins no stream.

    The fourth and fifth rest on [DeflateDecodeContinued.v], which proves
    that the answer [Invalid] is kept when more bytes follow.

    What is not proven here:

    - the converse of the fourth.  It is false: [DeflateDecodeTests.v]
      has bytes that begin no stream and are answered [Incomplete].  The
      decoder answers [Invalid] when it has read what is wrong, and not
      before.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts DeflateDecodeComplete
  DeflateDecodeContinued.
Import ListNotations.

(** ** For any reading that is read in only one way *)

Theorem deflate_as_unique (how : checks) (r : reading)
    (bytes data data' : list Z) :
  covers how r -> unambiguous r ->
  deflate_as r bytes data -> deflate_as r bytes data' ->
  data = data'.
Proof.
  intros Hcovers Hun H H'.
  pose proof (inflate_as_complete how r bytes data [] Hcovers Hun H
                (Forall_nil _)) as E.
  pose proof (inflate_as_complete how r bytes data' [] Hcovers Hun H'
                (Forall_nil _)) as E'.
  rewrite E in E'. now inversion E'.
Qed.

Theorem stream_at_start_unique_as (how : checks) (r : reading)
    (bytes data data' : list Z) (used used' : nat) :
  follows how r -> covers how r -> unambiguous r ->
  all_bytes bytes ->
  used <= length bytes -> used' <= length bytes ->
  deflate_as r (firstn used bytes) data ->
  deflate_as r (firstn used' bytes) data' ->
  used = used' /\ data = data'.
Proof.
  intros Hfollows Hcovers Hun Hall L L' H H'.
  pose proof (proj2 (inflate_as_exactly how r bytes data used
                       Hfollows Hcovers Hun Hall) (conj L H)) as E.
  pose proof (proj2 (inflate_as_exactly how r bytes data' used'
                       Hfollows Hcovers Hun Hall) (conj L' H')) as E'.
  rewrite E in E'. inversion E'. now split.
Qed.

Lemma firstn_at_most {A : Type} (count : nat) (l : list A) :
  firstn count l = firstn (Nat.min count (length l)) l.
Proof.
  destruct (Nat.le_ge_cases count (length l)) as [H|H].
  - now rewrite Nat.min_l.
  - rewrite Nat.min_r by exact H. now rewrite firstn_all, firstn_all2.
Qed.

Theorem not_decoded_no_stream (how : checks) (r : reading) (bytes : list Z) :
  follows how r -> covers how r -> unambiguous r ->
  all_bytes bytes ->
  (forall data used, inflate_as how bytes <> Decoded data used) ->
  forall used data, ~ deflate_as r (firstn used bytes) data.
Proof.
  intros Hfollows Hcovers Hun Hall Hnot used data H.
  rewrite firstn_at_most in H.
  apply (Hnot data (Nat.min used (length bytes))).
  apply (proj2 (inflate_as_exactly how r bytes data _
                  Hfollows Hcovers Hun Hall)).
  split; [apply Nat.le_min_r | exact H].
Qed.

(** If the decoder answers [Invalid], no stream begins with the bytes.
    Nothing is asked of [more]: with what is not bytes there is no stream
    either. *)
Theorem invalid_begins_no_stream_as (how : checks) (r : reading)
    (bytes : list Z) :
  follows how r -> covers how r -> unambiguous r ->
  inflate_as how bytes = Invalid ->
  forall more data, ~ deflate_as r (bytes ++ more) data.
Proof.
  intros Hfollows Hcovers Hun H more data Hstream.
  pose proof (invalid_kept how r bytes more Hfollows Hun H) as K.
  pose proof (inflate_as_complete how r (bytes ++ more) data [] Hcovers Hun
                Hstream (Forall_nil _)) as D.
  rewrite app_nil_r, K in D. discriminate.
Qed.

(** Every beginning of a stream, short of the whole, is answered
    [Incomplete].  It is not [Decoded], because bytes begin with at most
    one stream.  It is not [Invalid], because a stream begins with it. *)
Theorem beginning_incomplete_as (how : checks) (r : reading)
    (stream data : list Z) (count : nat) :
  follows how r -> covers how r -> unambiguous r ->
  deflate_as r stream data -> count < length stream ->
  inflate_as how (firstn count stream) = Incomplete.
Proof.
  intros Hfollows Hcovers Hun Hstream Hcount.
  pose proof Hstream as [Hall _].
  destruct (inflate_as how (firstn count stream)) as [data' used| |] eqn:E;
    [exfalso | exfalso | reflexivity].
  - assert (Hall' : all_bytes (firstn count stream)).
    { unfold all_bytes in *. rewrite <- (firstn_skipn count stream) in Hall.
      now apply Forall_app in Hall. }
    apply (inflate_as_exactly how r _ _ _ Hfollows Hcovers Hun Hall') in E.
    destruct E as [Hused Hd]. rewrite length_firstn in Hused.
    rewrite firstn_firstn in Hd.
    replace (Nat.min used count) with used in Hd by lia.
    assert (Hwhole : deflate_as r (firstn (length stream) stream) data)
      by now rewrite firstn_all.
    assert (Hused' : used <= length stream) by lia.
    destruct (stream_at_start_unique_as how r stream data' data used
                (length stream) Hfollows Hcovers Hun Hall Hused'
                (Nat.le_refl _) Hd Hwhole) as [Eused _].
    lia.
  - apply (invalid_begins_no_stream_as how r _ Hfollows Hcovers Hun E
             (skipn count stream) data).
    now rewrite firstn_skipn.
Qed.

(** ** For RFC 1951 *)

(** A Deflate stream stands for one sequence of data only. *)
Theorem deflate_unique (bytes data data' : list Z) :
  deflate bytes data -> deflate bytes data' -> data = data'.
Proof.
  apply (deflate_as_unique rfc_checks);
    [apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** Bytes begin with at most one Deflate stream. *)
Theorem stream_at_start_unique (bytes data data' : list Z)
    (used used' : nat) :
  all_bytes bytes ->
  used <= length bytes -> used' <= length bytes ->
  deflate (firstn used bytes) data -> deflate (firstn used' bytes) data' ->
  used = used' /\ data = data'.
Proof.
  apply (stream_at_start_unique_as rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** If the decoder answers [Invalid] for some bytes, no beginning of them
    is a Deflate stream.  The same for [Incomplete]. *)
Theorem invalid_no_stream (bytes : list Z) :
  all_bytes bytes -> inflate bytes = Invalid ->
  forall used data, ~ deflate (firstn used bytes) data.
Proof.
  intros Hall H.
  apply (not_decoded_no_stream rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous
    | exact Hall |].
  intros data used E. change (inflate bytes = Decoded data used) in E.
  rewrite H in E. discriminate.
Qed.

Theorem incomplete_no_stream (bytes : list Z) :
  all_bytes bytes -> inflate bytes = Incomplete ->
  forall used data, ~ deflate (firstn used bytes) data.
Proof.
  intros Hall H.
  apply (not_decoded_no_stream rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous
    | exact Hall |].
  intros data used E. change (inflate bytes = Decoded data used) in E.
  rewrite H in E. discriminate.
Qed.

(** In particular the bytes themselves are not a stream. *)
Corollary invalid_not_a_stream (bytes data : list Z) :
  all_bytes bytes -> inflate bytes = Invalid -> ~ deflate bytes data.
Proof.
  intros Hall H Hstream.
  apply (invalid_no_stream bytes Hall H (length bytes) data).
  now rewrite firstn_all.
Qed.

(** If the decoder answers [Invalid], no Deflate stream begins with the
    bytes.  This is what the specification of the milestone says
    [Invalid] means. *)
Theorem invalid_begins_no_stream (bytes : list Z) :
  inflate bytes = Invalid ->
  forall more data, ~ deflate (bytes ++ more) data.
Proof.
  apply (invalid_begins_no_stream_as rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** Every beginning of a Deflate stream, short of the whole, is answered
    [Incomplete]. *)
Theorem beginning_incomplete (stream data : list Z) (count : nat) :
  deflate stream data -> count < length stream ->
  inflate (firstn count stream) = Incomplete.
Proof.
  apply (beginning_incomplete_as rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** ** For zlib's reading *)

Theorem zlib_deflate_unique (bytes data data' : list Z) :
  zlib_deflate bytes data -> zlib_deflate bytes data' -> data = data'.
Proof.
  apply (deflate_as_unique zlib_checks);
    [apply zlib_checks_cover | apply zlib_unambiguous].
Qed.

Theorem zlib_stream_at_start_unique (bytes data data' : list Z)
    (used used' : nat) :
  all_bytes bytes ->
  used <= length bytes -> used' <= length bytes ->
  zlib_deflate (firstn used bytes) data ->
  zlib_deflate (firstn used' bytes) data' ->
  used = used' /\ data = data'.
Proof.
  apply (stream_at_start_unique_as zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
Qed.

Theorem zlib_invalid_no_stream (bytes : list Z) :
  all_bytes bytes -> zlib_inflate bytes = Invalid ->
  forall used data, ~ zlib_deflate (firstn used bytes) data.
Proof.
  intros Hall H.
  apply (not_decoded_no_stream zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous | exact Hall |].
  intros data used E. change (zlib_inflate bytes = Decoded data used) in E.
  rewrite H in E. discriminate.
Qed.

Theorem zlib_incomplete_no_stream (bytes : list Z) :
  all_bytes bytes -> zlib_inflate bytes = Incomplete ->
  forall used data, ~ zlib_deflate (firstn used bytes) data.
Proof.
  intros Hall H.
  apply (not_decoded_no_stream zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous | exact Hall |].
  intros data used E. change (zlib_inflate bytes = Decoded data used) in E.
  rewrite H in E. discriminate.
Qed.

Theorem zlib_invalid_begins_no_stream (bytes : list Z) :
  zlib_inflate bytes = Invalid ->
  forall more data, ~ zlib_deflate (bytes ++ more) data.
Proof.
  apply (invalid_begins_no_stream_as zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
Qed.

Theorem zlib_beginning_incomplete (stream data : list Z) (count : nat) :
  zlib_deflate stream data -> count < length stream ->
  zlib_inflate (firstn count stream) = Incomplete.
Proof.
  apply (beginning_incomplete_as zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
Qed.

(** ** The two readings differ

    Neither has all the streams of the other.  The bytes are those of
    [tests/differential/deflate_cases.txt], where zlib itself is run on
    them: the case [length_284_all_bits] for the first theorem and
    [dynamic_31_distance_codes] for the second.
    [DeflateZlibTests.v] has bytes for each of the four differences. *)

Local Open Scope Z_scope.

(** zlib's reading has a stream that is not an RFC stream, for any data. *)
Theorem zlib_takes_more :
  exists bytes data,
    zlib_deflate bytes data /\ forall other, ~ deflate bytes other.
Proof.
  exists [75; 28; 249; 0; 0], (repeat 97 259). split.
  - apply zlib_inflate_decoded_all. vm_compute. reflexivity.
  - intros other H. apply inflate_exactly_all in H.
    vm_compute in H. discriminate.
Qed.

(** And the RFC has a stream that is not a stream under zlib's reading. *)
Theorem zlib_takes_less :
  exists bytes data,
    deflate bytes data /\ forall other, ~ zlib_deflate bytes other.
Proof.
  exists [13; 222; 129; 0; 0; 0; 0; 128; 32; 214; 252; 37; 62; 19; 11],
         [97; 97; 97; 97].
  split.
  - apply inflate_decoded_all. vm_compute. reflexivity.
  - intros other H. apply zlib_inflate_exactly_all in H.
    vm_compute in H. discriminate.
Qed.

Local Close Scope Z_scope.

(** ** What both readings take

    [common_is_both], in [DeflateZlibFacts.v], says that a stream under
    the reading [common] is a stream under both readings.  This is the
    other direction: bytes that are a stream under the RFC's reading and
    under zlib's are a stream under [common].  And they stand for the
    same data under both.

    The two derivations are compared block by block.  For that both are
    taken as derivations under one reading, [either], which allows
    whatever one of the two allows.  It is read in only one way, so its
    decoder gives each block one output and one place to end.  The two
    derivations therefore go through the same blocks.  A dynamic block
    then meets what the RFC asks of its two codes, from the first
    derivation, and declares at most 30 distance codes, from the second.
    That is what [common] asks. *)

(** A reading that allows whatever either reading allows: zlib's, with
    the RFC's 32 distance codes.  It is nobody's reading of the format,
    and nothing is claimed of it but what the lemmas below say. *)
Definition either : reading :=
  {| is_literal_code := zlib_literal_code;
     is_distance_code := zlib_distance_code;
     most_distance_codes := 32;
     length_values := zlib_length_table |}.

Definition either_checks : checks :=
  {| check_literal_code := check_literal_code zlib_checks;
     check_distance_code := check_distance_code zlib_checks;
     distance_code_limit := 32;
     length_rows := zlib_length_table |}.

Lemma either_checks_cover : covers either_checks either.
Proof.
  destruct zlib_checks_cover as [Hliteral [Hdistance _]].
  split; [exact Hliteral | split; [exact Hdistance | split]];
    [apply Nat.le_refl | reflexivity].
Qed.

Lemma either_unambiguous : unambiguous either.
Proof.
  destruct zlib_unambiguous as [Hliteral [Hdistance [Hrows Habove]]].
  split; [exact Hliteral | split; [exact Hdistance | split]];
    [exact Hrows | exact Habove].
Qed.

Lemma rfc_either : allows_more rfc_1951 either.
Proof.
  split; [|split; [|split]].
  - intros lens H. change (is_literal_code zlib_1_4 lens).
    apply literal_codes_differ. now left.
  - intros lens H. change (is_distance_code zlib_1_4 lens).
    apply distance_codes_differ. now left.
  - apply Nat.le_refl.
  - intros s bits v H. change (table_value (length_values zlib_1_4) s bits v).
    apply length_values_differ. now left.
Qed.

Lemma zlib_either : allows_more zlib_1_4 either.
Proof.
  split; [|split; [|split]]; try (intros; assumption).
  cbn. lia.
Qed.

(** The data of a block depends on the reading only through its table of
    lengths. *)
Lemma compressed_same_table (r r' : reading) (litlen dist : list nat)
    bits out out' rest :
  length_values r = length_values r' ->
  compressed r litlen dist bits out out' rest ->
  compressed r' litlen dist bits out out' rest.
Proof.
  intro Hvalues.
  induction 1 as [c out rest Hc
                 | s c out bits out' rest Hs Hc _ IH
                 | s c lbits len d cd dbits distance out bits out' rest
                     Hc Hlen Hcd Hdistance Hback _ IH].
  - now apply end_of_block.
  - now apply literal_byte with (s := s).
  - apply length_and_distance with (s := s) (len := len) (d := d)
      (distance := distance); try assumption.
    now rewrite <- Hvalues.
Qed.

(** How many distance codes the head of a dynamic block declares is read
    from its bits, and is within what the reading allows. *)
Lemma dynamic_codes_limit (r : reading) bits litlen dist rest :
  dynamic_codes r bits litlen dist rest ->
  forall hlit hdist tail,
    bits = number_bits 5 hlit ++ number_bits 5 hdist ++ tail ->
    hlit < 2 ^ 5 -> hdist < 2 ^ 5 ->
    hdist + 1 <= most_distance_codes r.
Proof.
  intros H hlit hdist tail E Hhlit Hhdist.
  destruct H as [hlit0 hdist0 hclen given bits0 lens rest0 Hlit Hdist Hlimit
                   Hclen Hcount Hgiven Hcl Hlens Hlitlen Hdistances].
  apply (f_equal (read_number 5)) in E.
  rewrite !read_number_complete in E
    by (assumption || (change (2 ^ 5) with 32; lia)).
  match type of E with
  | Ok (_, ?a) = Ok (_, ?b) => assert (E' : a = b) by congruence
  end.
  apply (f_equal (read_number 5)) in E'.
  rewrite !read_number_complete in E' by assumption.
  assert (hdist0 = hdist) by congruence. subst hdist. exact Hlimit.
Qed.

(** The head of a dynamic block that both readings take is one for
    [common]: the two derivations read the same number of distance codes
    from the same bits. *)
Lemma dynamic_codes_both bits litlen dist rest litlen' dist' rest' :
  dynamic_codes rfc_1951 bits litlen dist rest ->
  dynamic_codes zlib_1_4 bits litlen' dist' rest' ->
  dynamic_codes common bits litlen dist rest.
Proof.
  intros H H'.
  destruct H as [hlit hdist hclen given bits0 lens rest0 Hlit Hdist Hlimit
                   Hclen Hcount Hgiven Hcl Hlens Hlitlen Hdistances].
  pose proof (dynamic_codes_limit _ _ _ _ _ H' hlit hdist _ eq_refl
                ltac:(change (2 ^ 5) with 32; lia) Hdist) as Hlimit'.
  now apply dynamic_header with (hclen := hclen).
Qed.

(** A block that both readings take is a block for [common], and the two
    readings give it the same output and the same place to end. *)
Lemma block_body_both btype bits out out1 rest1 out2 rest2 :
  block_body rfc_1951 btype bits out out1 rest1 ->
  block_body zlib_1_4 btype bits out out2 rest2 ->
  block_body common btype bits out out1 rest1 /\ out2 = out1 /\ rest2 = rest1.
Proof.
  intros H1 H2. split.
  - destruct H1 as [bits0 data out0 rest0 Hstored
                   | bits0 out0 out0' rest0 Hdata
                   | bits0 litlen dist middle out0 out0' rest0 Hcodes Hdata].
    + now apply stored_body.
    + apply fixed_body. now apply (compressed_same_table rfc_1951).
    + inversion H2; subst.
      apply (dynamic_body common _ litlen dist middle).
      * eapply dynamic_codes_both; eassumption.
      * now apply (compressed_same_table rfc_1951).
  - pose proof (decode_block_body_complete either_checks either _ _ _ _ _
                  either_checks_cover either_unambiguous
                  (block_body_more _ _ _ _ _ _ _ rfc_either H1)) as E1.
    pose proof (decode_block_body_complete either_checks either _ _ _ _ _
                  either_checks_cover either_unambiguous
                  (block_body_more _ _ _ _ _ _ _ zlib_either H2)) as E2.
    rewrite E1 in E2. injection E2 as Eout Erest. now split.
Qed.

(** The same for a series of blocks. *)
Lemma blocks_both bits out out1 rest1 :
  blocks rfc_1951 bits out out1 rest1 ->
  forall out2 rest2,
    blocks zlib_1_4 bits out out2 rest2 ->
    blocks common bits out out1 rest1 /\ out2 = out1 /\ rest2 = rest1.
Proof.
  induction 1 as [btype bits out out1 rest1 Hbody
                 | btype bits out middle remaining out1 rest1 Hbody _ IH];
    intros out2 rest2 H2;
    match goal with
    | H : blocks zlib_1_4 ?b _ _ _ |- _ => remember b as all eqn:Eall
    end;
    destruct H2 as [bt bs o o' r Hb | bt bs o mid rem o' r Hb Hr];
    try discriminate Eall;
    apply (f_equal (@tl bool)) in Eall; cbn [tl] in Eall;
    apply (f_equal (read_number 2)) in Eall;
    rewrite !read_number_complete in Eall
      by (eapply block_type_small; eassumption);
    injection Eall as Ebt Ebs; subst.
  - destruct (block_body_both _ _ _ _ _ _ _ Hbody Hb) as [Hcommon [-> ->]].
    split; [now apply last_block | now split].
  - destruct (block_body_both _ _ _ _ _ _ _ Hbody Hb) as [Hcommon [-> ->]].
    destruct (IH _ _ Hr) as [Hrest [-> ->]].
    split; [|now split].
    now apply block_then_more with (middle := middle) (remaining := remaining).
Qed.

(** Bytes that are a stream under both readings are a stream under
    [common], and stand for the same data under both. *)
Theorem both_is_common (bytes data data' : list Z) :
  deflate bytes data -> zlib_deflate bytes data' ->
  data' = data /\ deflate_as common bytes data.
Proof.
  intros [Hbytes [rest [Hblocks Hrest]]] [_ [rest' [Hblocks' _]]].
  destruct (blocks_both _ _ _ _ Hblocks _ _ Hblocks') as [Hcommon [E _]].
  split; [exact E|]. split; [exact Hbytes|]. now exists rest.
Qed.

(** So [common] is exactly what both readings take. *)
Theorem common_exactly_both (bytes data : list Z) :
  deflate_as common bytes data <->
  deflate bytes data /\ zlib_deflate bytes data.
Proof.
  split; [apply common_is_both|].
  intros [H H']. exact (proj2 (both_is_common bytes data data H H')).
Qed.
