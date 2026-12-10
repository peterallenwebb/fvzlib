(** * uncompress and uncompress2: facts about the API behavior (Layer 2)

    Nothing in this file needs to be read to understand what is claimed.
    It is evidence that the specifications in [Uncompress.v] are sound and
    usable.

    Main results:

    - [begins_with_decoded]: the source begins with a stream exactly when
      the decoder of zlib's reading decodes it.  So whether it does can be
      computed, and [begins_with_unique]: the stream at the beginning of a
      source is one stream, with one length and one sequence of data.
    - [uncompress2_reference_meets_spec]: the specification can be met for
      every call, and without ever returning [Z_MEM_ERROR].
    - [mem_error_meets_spec]: it is also met by returning [Z_MEM_ERROR],
      for any call.  The specification allows that, and says so.
    - [uncompress2_ok], [uncompress_data_error], [uncompress_buf_error]:
      what each return code means.  [Z_OK] is returned only for a source
      that begins with a stream, with its data and its length.
      [Z_DATA_ERROR] is returned only for a source that begins with no
      stream.
    - [uncompress_codes]: the result is one of the four codes.
    - [uncompress2_spec_deterministic]: for a source that begins with a
      stream, two calls that do not run out of memory return the same
      code, and the same in everything the specification speaks of.
    - [uncompress2_check_iff]: a function that computes whether what a
      call gave back meets the specification.  The differential test uses
      it on what zlib gives back.
    - [uncompress_takes_common]: a stream that both readings of Deflate
      take is decoded, by whatever meets the relation without a memory error.

    What is not proven here:

    - anything about zlib.  That [uncompress] of zlib 1.4 meets this
      specification is for the proof of [uncompr.c], in a later milestone;
    - that a source which begins with no stream is answered with
      [Z_DATA_ERROR] when there is room.  The specification does not
      promise it: see reading note Z3.

    This file may depend on the Rocq standard library and Layers 1 and 2
    only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateZlibFacts ZlibStream
  ZlibDecode ZlibDecodeFacts.
From fvzlib.api Require Import Uncompress.
Import ListNotations.

(** ** The stream at the beginning of the source *)

Lemma begins_with_decoded (source : list Z) (used : nat) (data : list Z) :
  all_bytes source ->
  (begins_with source used data <->
   decode_zlib_1_4 source = Zlib_decoded data used).
Proof.
  intro H. unfold begins_with. symmetry.
  now apply decode_zlib_1_4_exactly.
Qed.

Theorem begins_with_unique (source : list Z) (used used' : nat)
    (data data' : list Z) :
  all_bytes source ->
  begins_with source used data -> begins_with source used' data' ->
  used = used' /\ data = data'.
Proof.
  intros Hall H H'.
  apply (begins_with_decoded _ _ _ Hall) in H.
  apply (begins_with_decoded _ _ _ Hall) in H'.
  rewrite H in H'. now inversion H'.
Qed.

Lemma not_decoded_no_stream (source : list Z) :
  all_bytes source ->
  (forall data used, decode_zlib_1_4 source <> Zlib_decoded data used) ->
  begins_no_stream source.
Proof.
  intros Hall H used data Hbegins.
  apply (begins_with_decoded _ _ _ Hall) in Hbegins. now apply H in Hbegins.
Qed.

(** A source begins with a stream or with none, and which can be
    computed. *)
Lemma stream_or_none (source : list Z) :
  all_bytes source ->
  (exists used data, begins_with source used data) \/
  begins_no_stream source.
Proof.
  intro Hall. destruct (decode_zlib_1_4 source) as [data used| | |id] eqn:E.
  - left. exists used, data. now apply begins_with_decoded.
  - right. apply not_decoded_no_stream; [assumption|]. congruence.
  - right. apply not_decoded_no_stream; [assumption|]. congruence.
  - right. apply not_decoded_no_stream; [assumption|]. congruence.
Qed.

Lemma stream_not_none (source : list Z) (used : nat) (data : list Z) :
  begins_with source used data -> ~ begins_no_stream source.
Proof. intros H Hnone. exact (Hnone used data H). Qed.

(** ** What a call gives back *)

Record returned : Type := {
  code : Z;               (* the value returned *)
  buffer : list Z;        (* the destination buffer on exit *)
  buffer_len : nat;       (* [*destLen] on exit *)
  consumed : nat          (* [*sourceLen] on return, for [uncompress2] *)
}.

Definition meets (source : list Z) (room : nat) (a : returned) : Prop :=
  uncompress_spec source room (code a) (buffer a) (buffer_len a).

Definition meets2 (source : list Z) (room : nat) (a : returned) : Prop :=
  uncompress2_spec source room (code a) (buffer a) (buffer_len a)
    (consumed a).

Lemma meets2_meets (source : list Z) (room : nat) (a : returned) :
  meets2 source room a -> meets source room a.
Proof. intros [H _]. exact H. Qed.

(** ** The specification can be met

    A function that runs the decoder.  It returns [Z_OK] and the data if
    the source is decoded and there is room, [Z_BUF_ERROR] and as much of
    the data as there is room for if there is not, and [Z_DATA_ERROR]
    otherwise.  It never returns [Z_MEM_ERROR]. *)
Definition answer_for (o : zlib_outcome) (room : nat) : returned :=
  match o with
  | Zlib_decoded data used =>
      if length data <=? room
      then {| code := Z_OK; buffer := data; buffer_len := length data;
              consumed := used |}
      else {| code := Z_BUF_ERROR; buffer := firstn room data;
              buffer_len := room; consumed := 0 |}
  | _ => {| code := Z_DATA_ERROR; buffer := []; buffer_len := 0;
            consumed := 0 |}
  end.

Definition uncompress2_reference (source : list Z) (room : nat) : returned :=
  answer_for (decode_zlib_1_4 source) room.

Theorem uncompress2_reference_meets_spec (source : list Z) (room : nat) :
  meets2 source room (uncompress2_reference source room).
Proof.
  unfold meets2, uncompress2_spec, uncompress_spec, uncompress2_reference.
  destruct (decode_zlib_1_4 source) as [data used| | |id] eqn:E.
  - cbn [answer_for].
    destruct (length data <=? room) eqn:L; cbn [code buffer buffer_len consumed].
    + apply Nat.leb_le in L. split.
      * intro Hall. right. split.
        -- intros used' data' H.
           apply (begins_with_decoded _ _ _ Hall) in H.
           rewrite E in H. inversion H; subst used' data'. split.
           ++ intros _. split; [reflexivity | split; [reflexivity|]].
              apply firstn_all.
           ++ intro Hless. lia.
        -- intro Hnone. exfalso. apply (Hnone used data).
           now apply begins_with_decoded.
      * intros Hall _ used' data' H.
        apply (begins_with_decoded _ _ _ Hall) in H.
        rewrite E in H. now inversion H.
    + apply Nat.leb_gt in L. split.
      * intro Hall. right. split.
        -- intros used' data' H.
           apply (begins_with_decoded _ _ _ Hall) in H.
           rewrite E in H. inversion H; subst used' data'. split.
           ++ intro Hfits. lia.
           ++ intros _. split; [reflexivity|].
              apply firstn_all2. rewrite length_firstn. lia.
        -- intro Hnone. exfalso. apply (Hnone used data).
           now apply begins_with_decoded.
      * intros _ Hok. discriminate Hok.
  - cbn. split.
    + intro Hall. right. split.
      * intros used data H. apply (begins_with_decoded _ _ _ Hall) in H.
        congruence.
      * intros _. now left.
    + intros _ Hok. discriminate Hok.
  - cbn. split.
    + intro Hall. right. split.
      * intros used data H. apply (begins_with_decoded _ _ _ Hall) in H.
        congruence.
      * intros _. now left.
    + intros _ Hok. discriminate Hok.
  - cbn. split.
    + intro Hall. right. split.
      * intros used data H. apply (begins_with_decoded _ _ _ Hall) in H.
        congruence.
      * intros _. now left.
    + intros _ Hok. discriminate Hok.
Qed.

Theorem uncompress_reference_meets_spec (source : list Z) (room : nat) :
  meets source room (uncompress2_reference source room).
Proof. apply meets2_meets, uncompress2_reference_meets_spec. Qed.

Theorem uncompress2_reference_no_mem_error (source : list Z) (room : nat) :
  code (uncompress2_reference source room) <> Z_MEM_ERROR.
Proof.
  unfold uncompress2_reference.
  destruct (decode_zlib_1_4 source) as [data used| | |id]; cbn;
    try discriminate.
  destruct (length data <=? room); cbn; discriminate.
Qed.

(** The specification is also met by any call that returns
    [Z_MEM_ERROR].  It promises nothing of such a call. *)
Theorem mem_error_meets_spec (source : list Z) (room : nat) (a : returned) :
  code a = Z_MEM_ERROR -> meets2 source room a.
Proof.
  intro H. split.
  - intros _. now left.
  - intros _ Hok. rewrite H in Hok. discriminate Hok.
Qed.

(** ** What each return code means *)

(** [Z_OK]: the source begins with a stream, there was room for its data,
    and the data and its length are given back. *)
Theorem uncompress_ok (source : list Z) (room : nat) (a : returned) :
  all_bytes source -> meets source room a -> code a = Z_OK ->
  exists used data,
    begins_with source used data /\ length data <= room /\
    buffer_len a = length data /\ firstn (buffer_len a) (buffer a) = data.
Proof.
  intros Hall H Hok. destruct (H Hall) as [Hmem | [Hstream Hnone]].
  - rewrite Hok in Hmem. discriminate Hmem.
  - destruct (stream_or_none source Hall) as [[used [data Hbegins]] | Hno].
    + exists used, data. destruct (Hstream used data Hbegins) as [Hfits Hnot].
      destruct (Nat.le_gt_cases (length data) room) as [L | L].
      * destruct (Hfits L) as [_ [Hlen Hdata]].
        split; [exact Hbegins | split; [exact L | now split]].
      * destruct (Hnot L) as [Hbuf _]. rewrite Hok in Hbuf. discriminate Hbuf.
    + destruct (Hnone Hno) as [Hbad | Hbad]; rewrite Hok in Hbad;
        discriminate Hbad.
Qed.

(** For [uncompress2], also the number of bytes of the source that the
    stream takes up. *)
Theorem uncompress2_ok (source : list Z) (room : nat) (a : returned) :
  all_bytes source -> meets2 source room a -> code a = Z_OK ->
  exists used data,
    begins_with source used data /\ length data <= room /\
    buffer_len a = length data /\ firstn (buffer_len a) (buffer a) = data /\
    consumed a = used.
Proof.
  intros Hall [H Hconsumed] Hok.
  destruct (uncompress_ok source room a Hall H Hok)
    as [used [data [Hbegins [Hfits [Hlen Hdata]]]]].
  exists used, data.
  split; [exact Hbegins | split; [exact Hfits | split; [exact Hlen|]]].
  split; [exact Hdata | exact (Hconsumed Hall Hok used data Hbegins)].
Qed.

(** [Z_DATA_ERROR]: the source begins with no stream.  A data error is
    never returned for a source that begins with one. *)
Theorem uncompress_data_error (source : list Z) (room : nat) (a : returned) :
  all_bytes source -> meets source room a -> code a = Z_DATA_ERROR ->
  begins_no_stream source.
Proof.
  intros Hall H Hbad. destruct (H Hall) as [Hmem | [Hstream Hnone]].
  - rewrite Hbad in Hmem. discriminate Hmem.
  - intros used data Hbegins.
    destruct (Hstream used data Hbegins) as [Hfits Hnot].
    destruct (Nat.le_gt_cases (length data) room) as [L | L].
    + destruct (Hfits L) as [Hok _]. rewrite Hbad in Hok. discriminate Hok.
    + destruct (Hnot L) as [Hbuf _]. rewrite Hbad in Hbuf. discriminate Hbuf.
Qed.

(** [Z_BUF_ERROR]: either the source begins with a stream whose data
    there was not room for, and the destination was filled with the data
    as far as there was room, or the source begins with no stream. *)
Theorem uncompress_buf_error (source : list Z) (room : nat) (a : returned) :
  all_bytes source -> meets source room a -> code a = Z_BUF_ERROR ->
  (exists used data,
     begins_with source used data /\ room < length data /\
     firstn room (buffer a) = firstn room data) \/
  begins_no_stream source.
Proof.
  intros Hall H Hbuf. destruct (H Hall) as [Hmem | [Hstream _]].
  - rewrite Hbuf in Hmem. discriminate Hmem.
  - destruct (stream_or_none source Hall) as [[used [data Hbegins]] | Hno];
      [left | now right].
    exists used, data. destruct (Hstream used data Hbegins) as [Hfits Hnot].
    destruct (Nat.le_gt_cases (length data) room) as [L | L].
    + destruct (Hfits L) as [Hok _]. rewrite Hbuf in Hok. discriminate Hok.
    + destruct (Hnot L) as [_ Hdata].
      split; [exact Hbegins | now split].
Qed.

(** The result is one of the four codes the manual names. *)
Theorem uncompress_codes (source : list Z) (room : nat) (a : returned) :
  all_bytes source -> meets source room a ->
  code a = Z_OK \/ code a = Z_MEM_ERROR \/ code a = Z_BUF_ERROR \/
  code a = Z_DATA_ERROR.
Proof.
  intros Hall H. destruct (H Hall) as [Hmem | [Hstream Hnone]].
  - now right; left.
  - destruct (stream_or_none source Hall) as [[used [data Hbegins]] | Hno].
    + destruct (Hstream used data Hbegins) as [Hfits Hnot].
      destruct (Nat.le_gt_cases (length data) room) as [L | L].
      * destruct (Hfits L) as [Hok _]. now left.
      * destruct (Hnot L) as [Hbuf _]. now right; right; left.
    + destruct (Hnone Hno) as [Hbad | Hbad].
      * now right; right; right.
      * now right; right; left.
Qed.

(** ** Where the manual makes a promise, it fixes the result *)

(** A source that begins with a stream, with room for its data. *)
Theorem uncompress2_stream_fits (source : list Z) (room : nat) (a : returned)
    (used : nat) (data : list Z) :
  all_bytes source -> begins_with source used data -> length data <= room ->
  meets2 source room a -> code a <> Z_MEM_ERROR ->
  code a = Z_OK /\ buffer_len a = length data /\
  firstn (buffer_len a) (buffer a) = data /\ consumed a = used.
Proof.
  intros Hall Hbegins Hfits [H Hconsumed] Hnot.
  destruct (H Hall) as [Hmem | [Hstream _]]; [contradiction|].
  destruct (Hstream used data Hbegins) as [Hyes _].
  destruct (Hyes Hfits) as [Hok [Hlen Hdata]].
  repeat split; try assumption.
  exact (Hconsumed Hall Hok used data Hbegins).
Qed.

(** A source that begins with a stream, without room for its data. *)
Theorem uncompress_stream_no_room (source : list Z) (room : nat)
    (a : returned) (used : nat) (data : list Z) :
  all_bytes source -> begins_with source used data -> room < length data ->
  meets source room a -> code a <> Z_MEM_ERROR ->
  code a = Z_BUF_ERROR /\ firstn room (buffer a) = firstn room data.
Proof.
  intros Hall Hbegins Hless H Hnot.
  destruct (H Hall) as [Hmem | [Hstream _]]; [contradiction|].
  destruct (Hstream used data Hbegins) as [_ Hno]. exact (Hno Hless).
Qed.

(** A source that begins with no stream. *)
Theorem uncompress_no_stream (source : list Z) (room : nat) (a : returned) :
  all_bytes source -> begins_no_stream source ->
  meets source room a -> code a <> Z_MEM_ERROR ->
  code a = Z_DATA_ERROR \/ code a = Z_BUF_ERROR.
Proof.
  intros Hall Hno H Hnot.
  destruct (H Hall) as [Hmem | [_ Hnone]]; [contradiction|].
  exact (Hnone Hno).
Qed.

(** [said room a]: what the specification speaks of in what a call gave
    back, for a source that begins with a stream.  For [Z_OK] that is the
    data, its length, and the bytes consumed.  For [Z_BUF_ERROR] it is the
    destination as far as there was room. *)
Definition said (room : nat) (a : returned) : Z * list Z * nat * nat :=
  if (code a =? Z_OK)%Z
  then (code a, firstn (buffer_len a) (buffer a), buffer_len a, consumed a)
  else (code a, firstn room (buffer a), 0, 0).

(** For a source that begins with a stream, two calls with the same room
    that do not run out of memory give back the same. *)
Theorem uncompress2_spec_deterministic (source : list Z) (room : nat)
    (a a' : returned) (used : nat) (data : list Z) :
  all_bytes source -> begins_with source used data ->
  meets2 source room a -> meets2 source room a' ->
  code a <> Z_MEM_ERROR -> code a' <> Z_MEM_ERROR ->
  said room a = said room a'.
Proof.
  intros Hall Hbegins H H' Hnot Hnot'. unfold said.
  destruct (Nat.le_gt_cases (length data) room) as [L | L].
  - destruct (uncompress2_stream_fits _ _ _ _ _ Hall Hbegins L H Hnot)
      as [Hok [Hlen [Hdata Hused]]].
    destruct (uncompress2_stream_fits _ _ _ _ _ Hall Hbegins L H' Hnot')
      as [Hok' [Hlen' [Hdata' Hused']]].
    rewrite Hok, Hok'. cbn. congruence.
  - destruct (uncompress_stream_no_room _ _ _ _ _ Hall Hbegins L
                (meets2_meets _ _ _ H) Hnot) as [Hbuf Hdata].
    destruct (uncompress_stream_no_room _ _ _ _ _ Hall Hbegins L
                (meets2_meets _ _ _ H') Hnot') as [Hbuf' Hdata'].
    rewrite Hbuf, Hbuf'. cbn. congruence.
Qed.

(** ** Whether what a call gave back meets the specification

    This can be computed, with the decoder.  [check_against] takes the
    decoder's answer for the source, so that several calls on one source
    need the decoder to run once. *)

Fixpoint same (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y)%Z && same a' b'
  | _, _ => false
  end.

Lemma same_iff (a b : list Z) : same a b = true <-> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b]; cbn;
    try (split; [discriminate | discriminate]); try tauto.
  rewrite andb_true_iff, Z.eqb_eq, IH. split.
  - intros [-> ->]. reflexivity.
  - intro H. inversion H. now split.
Qed.

Definition check_against (o : zlib_outcome) (room : nat) (a : returned)
  : bool :=
  (code a =? Z_MEM_ERROR)%Z ||
  match o with
  | Zlib_decoded data used =>
      if length data <=? room
      then (code a =? Z_OK)%Z && (buffer_len a =? length data)
           && same (firstn (buffer_len a) (buffer a)) data
           && (consumed a =? used)
      else (code a =? Z_BUF_ERROR)%Z
           && same (firstn room (buffer a)) (firstn room data)
  | _ => (code a =? Z_DATA_ERROR)%Z || (code a =? Z_BUF_ERROR)%Z
  end.

Definition uncompress2_check (source : list Z) (room : nat) (a : returned)
  : bool := check_against (decode_zlib_1_4 source) room a.

Theorem uncompress2_check_iff (source : list Z) (room : nat) (a : returned) :
  all_bytes source ->
  (uncompress2_check source room a = true <-> meets2 source room a).
Proof.
  intro Hall. unfold uncompress2_check, check_against. split.
  - intro H. apply orb_true_iff in H. destruct H as [H | H].
    { apply Z.eqb_eq in H. now apply mem_error_meets_spec. }
    destruct (decode_zlib_1_4 source) as [data used| | |id] eqn:E.
    + assert (Hbegins : begins_with source used data)
        by now apply begins_with_decoded.
      destruct (length data <=? room) eqn:L.
      * apply Nat.leb_le in L.
        repeat (apply andb_true_iff in H; destruct H as [H ?]).
        apply Z.eqb_eq in H. apply Nat.eqb_eq in H0, H2.
        apply same_iff in H1. split.
        -- intros _. right. split.
           ++ intros used' data' H'.
              destruct (begins_with_unique _ _ _ _ _ Hall Hbegins H')
                as [<- <-].
              split; [now intros _ | intro; lia].
           ++ intro Hnone. now apply stream_not_none in Hbegins.
        -- intros _ _ used' data' H'.
           destruct (begins_with_unique _ _ _ _ _ Hall Hbegins H')
             as [<- <-].
           assumption.
      * apply Nat.leb_gt in L. apply andb_true_iff in H.
        destruct H as [H H1]. apply Z.eqb_eq in H. apply same_iff in H1.
        split.
        -- intros _. right. split.
           ++ intros used' data' H'.
              destruct (begins_with_unique _ _ _ _ _ Hall Hbegins H')
                as [<- <-].
              split; [intro; lia | now intros _].
           ++ intro Hnone. now apply stream_not_none in Hbegins.
        -- intros _ Hok. rewrite H in Hok. discriminate Hok.
    + assert (Hno : begins_no_stream source)
        by (apply not_decoded_no_stream; [assumption | congruence]).
      apply orb_true_iff in H. rewrite !Z.eqb_eq in H. split.
      * intros _. right. split; [|now intros _].
        intros used data H'. now apply Hno in H'.
      * intros _ Hok. destruct H as [H | H]; rewrite H in Hok;
          discriminate Hok.
    + assert (Hno : begins_no_stream source)
        by (apply not_decoded_no_stream; [assumption | congruence]).
      apply orb_true_iff in H. rewrite !Z.eqb_eq in H. split.
      * intros _. right. split; [|now intros _].
        intros used data H'. now apply Hno in H'.
      * intros _ Hok. destruct H as [H | H]; rewrite H in Hok;
          discriminate Hok.
    + assert (Hno : begins_no_stream source)
        by (apply not_decoded_no_stream; [assumption | congruence]).
      apply orb_true_iff in H. rewrite !Z.eqb_eq in H. split.
      * intros _. right. split; [|now intros _].
        intros used data H'. now apply Hno in H'.
      * intros _ Hok. destruct H as [H | H]; rewrite H in Hok;
          discriminate Hok.
  - intros [H Hconsumed]. apply orb_true_iff.
    destruct (H Hall) as [Hmem | [Hstream Hnone]].
    { left. now apply Z.eqb_eq. }
    right. destruct (decode_zlib_1_4 source) as [data used| | |id] eqn:E.
    + assert (Hbegins : begins_with source used data)
        by now apply begins_with_decoded.
      destruct (Hstream used data Hbegins) as [Hfits Hnot].
      destruct (length data <=? room) eqn:L.
      * apply Nat.leb_le in L. destruct (Hfits L) as [Hok [Hlen Hdata]].
        rewrite !andb_true_iff, Z.eqb_eq, !Nat.eqb_eq, same_iff.
        repeat split; try assumption.
        exact (Hconsumed Hall Hok used data Hbegins).
      * apply Nat.leb_gt in L. destruct (Hnot L) as [Hbuf Hdata].
        rewrite andb_true_iff, Z.eqb_eq, same_iff. now split.
    + rewrite orb_true_iff, !Z.eqb_eq. apply Hnone.
      apply not_decoded_no_stream; [assumption | congruence].
    + rewrite orb_true_iff, !Z.eqb_eq. apply Hnone.
      apply not_decoded_no_stream; [assumption | congruence].
    + rewrite orb_true_iff, !Z.eqb_eq. apply Hnone.
      apply not_decoded_no_stream; [assumption | congruence].
Qed.

(** ** Streams of the RFCs

    The specification is stated with zlib's reading of Deflate.  A stream
    under the reading [common] of [DeflateZlibFacts.v] is a stream under
    both readings, so it is a zlib stream as the RFCs have it, and what
    meets the relation and does not return [Z_MEM_ERROR] decodes it. *)

Lemma common_begins_with (source : list Z) (used : nat) (data : list Z) :
  used <= length source ->
  zlib_stream_as common (firstn used source) data ->
  zlib_stream (firstn used source) data /\ begins_with source used data.
Proof.
  intros Hused H. split; [|split; [exact Hused|]].
  - now apply (zlib_stream_as_more common); [apply common_rfc|].
  - now apply (zlib_stream_as_more common); [apply common_zlib|].
Qed.

Theorem uncompress_takes_common (source : list Z) (room : nat)
    (a : returned) (used : nat) (data : list Z) :
  all_bytes source -> used <= length source ->
  zlib_stream_as common (firstn used source) data -> length data <= room ->
  meets2 source room a -> code a <> Z_MEM_ERROR ->
  code a = Z_OK /\ buffer_len a = length data /\
  firstn (buffer_len a) (buffer a) = data /\ consumed a = used.
Proof.
  intros Hall Hused H Hfits Hmeets Hnot.
  apply (uncompress2_stream_fits source room a used data); try assumption.
  now apply common_begins_with.
Qed.
