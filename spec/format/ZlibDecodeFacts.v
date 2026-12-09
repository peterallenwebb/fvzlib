(** * The zlib stream: the decoder answers as the relation says (Layer 1)

    [ZlibStream.v] says which bytes are a zlib stream.  [ZlibDecode.v] is
    a function that decodes one.  This file proves that the two agree.

    The theorems are stated for any checks and any reading of Deflate
    that go together, and then for RFC 1951 and for zlib's reading.

    - [decode_zlib_as_exactly]: the decoder answers [Zlib_decoded data
      used] exactly when the first [used] bytes of the input are a zlib
      stream that stands for [data].  One direction is
      [decode_zlib_as_decoded] and the other [decode_zlib_as_complete].
    - [decode_zlib_as_dictionary]: it answers [Needs_dictionary id]
      exactly when the input begins with a header that names a preset
      dictionary, with the identifier [id].
    - [zlib_stream_as_unique]: a zlib stream stands for one sequence of
      data only.
    - [decode_zlib_as_kept]: an answer other than [Zlib_incomplete] is
      final.  The decoder gives the same answer when bytes follow.
    - [invalid_begins_no_zlib_stream_as]: if the decoder answers
      [Zlib_invalid], no zlib stream begins with the input.
    - [zlib_stream_beginning_incomplete_as]: every beginning of a zlib
      stream, short of the whole, is answered [Zlib_incomplete].
    - [bad_header_invalid], [wrong_check_invalid]: the decoder answers
      [Zlib_invalid] for a header that is not one, and for a checksum
      that is not that of the data.
    - [flevel_not_needed]: what a stream stands for does not depend on
      the FLEVEL field of its header.

    Nearly all of the work was done for Deflate.  The proofs here take
    the theorems of [DeflateDecodeFacts.v], [DeflateDecodeComplete.v] and
    [DeflateDecodeContinued.v], and add the header and the checksum.

    What is not proven here:

    - anything about zlib.  [zlib_1_4_stream] is what zlib is read to
      accept.  [tools/zlib_differential.py] compares the decoder for it
      with zlib on a fixed set of inputs, which is a test and not a
      proof;
    - that every sequence of data has a zlib stream.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Adler32Facts Deflate
  DeflateDecode DeflateDecodeFacts DeflateCodeFacts DeflateZlib
  DeflateZlibFacts DeflateDecodeComplete DeflateDecodeContinued
  DeflateStreamFacts ZlibStream ZlibDecode.
Import ListNotations.

(** ** Bytes *)

Lemma checked_bytes (bytes : list Z) :
  forallb is_byteb bytes = true -> all_bytes bytes.
Proof.
  intro H. apply Forall_forall. intros z Hz. rewrite forallb_forall in H.
  now apply is_byteb_ok, H.
Qed.

Lemma bytes_checked (bytes : list Z) :
  all_bytes bytes -> forallb is_byteb bytes = true.
Proof.
  intro H. apply forallb_forall. intros z Hz. apply is_byteb_complete.
  unfold all_bytes in H. rewrite Forall_forall in H. now apply H.
Qed.

Lemma all_bytes_app (a b : list Z) :
  all_bytes (a ++ b) <-> all_bytes a /\ all_bytes b.
Proof. apply Forall_app. Qed.

Lemma all_bytes_firstn (count : nat) (bytes : list Z) :
  all_bytes bytes -> all_bytes (firstn count bytes).
Proof.
  intro H. rewrite <- (firstn_skipn count bytes) in H.
  now apply all_bytes_app in H.
Qed.

Lemma all_bytes_skipn (count : nat) (bytes : list Z) :
  all_bytes bytes -> all_bytes (skipn count bytes).
Proof.
  intro H. rewrite <- (firstn_skipn count bytes) in H.
  now apply all_bytes_app in H.
Qed.

(** ** The header

    The relation gives the fields of the header by their bits.  The
    decoder finds them by division.  These lemmas show that the two are
    the same. *)

(** The bits of a byte are [bits] exactly when the byte is the number
    that [bits] stand for. *)
Lemma byte_bits (byte : Z) (bits : list bool) :
  is_byte byte -> length bits = 8 ->
  (bits_of_byte byte = bits <-> Z.to_nat byte = value_of bits).
Proof.
  intros Hbyte Hlength. unfold bits_of_byte. split.
  - intro E. rewrite <- E. symmetry. apply value_of_number_bits.
    unfold is_byte in Hbyte. change (2 ^ 8) with 256. lia.
  - intros ->. rewrite <- Hlength. apply number_bits_value_of.
Qed.

Lemma is_cmf_iff (cmf : Z) (cm cinfo : nat) :
  is_byte cmf ->
  (is_cmf cmf cm cinfo <->
   cm < 16 /\ cinfo < 16 /\ Z.to_nat cmf = cm + 16 * cinfo).
Proof.
  intro Hbyte. unfold is_cmf. change (2 ^ 4) with 16.
  assert (E : forall bits,
             bits = number_bits 4 cm ++ number_bits 4 cinfo ->
             cm < 16 -> cinfo < 16 ->
             length bits = 8 /\ value_of bits = cm + 16 * cinfo).
  { intros bits -> Hcm Hcinfo. split.
    - now rewrite length_app, !number_bits_length.
    - rewrite value_of_app, number_bits_length, !value_of_number_bits
        by (change (2 ^ 4) with 16; assumption).
      reflexivity. }
  split.
  - intros [Hcm [Hcinfo H]].
    destruct (E _ eq_refl Hcm Hcinfo) as [Hlength Hvalue].
    apply byte_bits in H; [|assumption..]. rewrite Hvalue in H. auto.
  - intros [Hcm [Hcinfo H]].
    destruct (E _ eq_refl Hcm Hcinfo) as [Hlength Hvalue].
    split; [exact Hcm | split; [exact Hcinfo|]].
    apply byte_bits; [assumption.. |]. now rewrite Hvalue.
Qed.

Lemma is_flg_iff (flg : Z) (fcheck : nat) (fdict : bool) (flevel : nat) :
  is_byte flg ->
  (is_flg flg fcheck fdict flevel <->
   fcheck < 32 /\ flevel < 4 /\
   Z.to_nat flg = fcheck + 32 * (Nat.b2n fdict + 2 * flevel)).
Proof.
  intro Hbyte. unfold is_flg. change (2 ^ 5) with 32. change (2 ^ 2) with 4.
  assert (E : forall bits,
             bits = number_bits 5 fcheck ++ [fdict] ++ number_bits 2 flevel ->
             fcheck < 32 -> flevel < 4 ->
             length bits = 8 /\
             value_of bits = fcheck + 32 * (Nat.b2n fdict + 2 * flevel)).
  { intros bits -> Hfcheck Hflevel. split.
    - now rewrite !length_app, !number_bits_length.
    - rewrite !value_of_app, number_bits_length.
      rewrite (value_of_number_bits 5) by (change (2 ^ 5) with 32; assumption).
      rewrite (value_of_number_bits 2) by (change (2 ^ 2) with 4; assumption).
      cbn [value_of length]. change (2 ^ 5) with 32. change (2 ^ 1) with 2.
      lia. }
  split.
  - intros [Hfcheck [Hflevel H]].
    destruct (E _ eq_refl Hfcheck Hflevel) as [Hlength Hvalue].
    apply byte_bits in H; [|assumption..]. rewrite Hvalue in H. auto.
  - intros [Hfcheck [Hflevel H]].
    destruct (E _ eq_refl Hfcheck Hflevel) as [Hlength Hvalue].
    split; [exact Hfcheck | split; [exact Hflevel|]].
    apply byte_bits; [assumption.. |]. now rewrite Hvalue.
Qed.

(** The decoder's two tests of a header say what the relation says. *)
(** [lia], after division and remainder by a number are put as equations. *)
Ltac lia_div := Z.div_mod_to_equations; lia.

Lemma header_ok_iff (cmf flg : Z) (fdict : bool) :
  is_byte cmf -> is_byte flg ->
  (zlib_header cmf flg fdict <->
   header_ok cmf flg = true /\ fdict_set flg = fdict).
Proof.
  intros Hcmf Hflg. unfold zlib_header, header_ok, fdict_set, msb_first.
  cbn [fold_left]. unfold is_byte in Hcmf, Hflg.
  rewrite !andb_true_iff, !Z.eqb_eq, Z.leb_le. split.
  - intros [_ [_ [cinfo [fcheck [flevel [C [Hcinfo [F [k Hk]]]]]]]]].
    apply is_cmf_iff in C; [|exact Hcmf]. destruct C as [_ [_ C]].
    apply is_flg_iff in F; [|exact Hflg]. destruct F as [Hfcheck [Hflevel F]].
    destruct fdict; cbn [Nat.b2n] in F; (split; [split; [split|]|]);
      lia_div.
  - intros [[[Hcm Hcinfo] Hcheck] Hfdict].
    split; [exact Hcmf | split; [exact Hflg|]].
    exists (Z.to_nat (cmf / 16)), (Z.to_nat (flg mod 32)),
      (Z.to_nat (flg / 64)).
    split; [|split; [|split]].
    + apply is_cmf_iff; [exact Hcmf | lia_div].
    + lia_div.
    + apply is_flg_iff; [exact Hflg|].
      destruct (32 <=? flg mod 64)%Z eqn:E; subst fdict; cbn [Nat.b2n];
        [apply Z.leb_le in E | apply Z.leb_gt in E]; lia_div.
    + exists (((0 * 256 + cmf) * 256 + flg) / 31)%Z. lia_div.
Qed.

(** ** What the decoder decodes is a stream *)

Theorem decode_zlib_as_decoded (how : checks) (r : reading)
    (bytes data : list Z) (used : nat) :
  follows how r ->
  decode_zlib_as how bytes = Zlib_decoded data used ->
  used <= length bytes /\ zlib_stream_as r (firstn used bytes) data.
Proof.
  intro Hfollows. unfold decode_zlib_as.
  destruct (forallb is_byteb bytes) eqn:B; [|discriminate].
  apply checked_bytes in B.
  destruct bytes as [|cmf [|flg rest]]; try discriminate.
  destruct (header_ok cmf flg) eqn:Hok; [|discriminate].
  destruct (fdict_set flg) eqn:Hfdict.
  { destruct (length rest <? 4); discriminate. }
  destruct (inflate_as how rest) as [data' u| |] eqn:E; try discriminate.
  cbv zeta.
  destruct (length (skipn u rest) <? 4) eqn:L; [discriminate|].
  destruct (msb_first (firstn 4 (skipn u rest)) =? update 1 data')%Z eqn:C;
    [|discriminate].
  intro H.
  assert (Hdata : data' = data) by congruence.
  assert (Hused : 2 + u + 4 = used) by congruence.
  subst data' used. clear H.
  apply Nat.ltb_ge in L. rewrite length_skipn in L.
  apply Z.eqb_eq in C. rewrite update_1 in C.
  pose proof (inflate_as_used how rest data u E) as Hu.
  unfold all_bytes in B. apply Forall_cons_iff in B. destruct B as [Hcmf B].
  apply Forall_cons_iff in B. destruct B as [Hflg Hrest].
  split; [cbn [length]; lia|].
  exists cmf, flg, (firstn u rest), (firstn 4 (skipn u rest)).
  split; [|split; [|split; [|split; [|split]]]].
  - change (2 + u + 4) with (S (S (u + 4))). cbn [firstn app].
    now rewrite firstn_add.
  - apply header_ok_iff; [assumption.. |]. now split.
  - now apply inflate_as_decoded with (how := how).
  - now apply all_bytes_firstn, all_bytes_skipn.
  - rewrite length_firstn, length_skipn. lia.
  - exact C.
Qed.

(** ** The decoder decodes every stream *)

(** A stream is bytes. *)
Lemma zlib_stream_bytes (r : reading) (bytes data : list Z) :
  zlib_stream_as r bytes data -> all_bytes bytes.
Proof.
  intros [cmf [flg [compressed [trailer
            [-> [[Hcmf [Hflg _]] [[Hcompressed _] [Htrailer _]]]]]]]].
  unfold all_bytes in *. cbn [app].
  repeat apply Forall_cons; try assumption. now apply Forall_app.
Qed.

Theorem decode_zlib_as_complete (how : checks) (r : reading)
    (bytes data more : list Z) :
  covers how r -> unambiguous r ->
  zlib_stream_as r bytes data -> all_bytes more ->
  decode_zlib_as how (bytes ++ more) = Zlib_decoded data (length bytes).
Proof.
  intros Hcovers Hun Hstream Hmore.
  pose proof (zlib_stream_bytes r bytes data Hstream) as Hbytes.
  destruct Hstream as [cmf [flg [compressed [trailer
                         [-> [Hheader [Hdeflate [Htrailer [Hlength Hcheck]]]]]]]]].
  pose proof Hheader as [Hcmf [Hflg _]].
  apply header_ok_iff in Hheader; [|assumption..].
  destruct Hheader as [Hok Hfdict].
  unfold decode_zlib_as.
  rewrite bytes_checked by (apply all_bytes_app; now split).
  cbn [app]. rewrite Hok, Hfdict, <- app_assoc.
  rewrite (inflate_as_complete how r compressed data (trailer ++ more)
             Hcovers Hun Hdeflate) by (apply all_bytes_app; now split).
  cbv zeta. rewrite skipn_exact by reflexivity.
  assert (L : (length (trailer ++ more) <? 4) = false)
    by (apply Nat.ltb_ge; rewrite length_app; lia).
  rewrite L, firstn_exact by (now symmetry).
  rewrite Hcheck, update_1, Z.eqb_refl. f_equal.
  cbn [length]. rewrite length_app. lia.
Qed.

(** ** The theorem *)

(** The decoder answers [Zlib_decoded data used] exactly when the first
    [used] bytes are a zlib stream that stands for [data]. *)
Theorem decode_zlib_as_exactly (how : checks) (r : reading)
    (bytes data : list Z) (used : nat) :
  follows how r -> covers how r -> unambiguous r ->
  all_bytes bytes ->
  (decode_zlib_as how bytes = Zlib_decoded data used <->
   used <= length bytes /\ zlib_stream_as r (firstn used bytes) data).
Proof.
  intros Hfollows Hcovers Hun Hall. split.
  - now apply decode_zlib_as_decoded.
  - intros [Hused H].
    rewrite <- (firstn_skipn used bytes) at 1.
    rewrite (decode_zlib_as_complete how r _ data (skipn used bytes)
               Hcovers Hun H) by (now apply all_bytes_skipn).
    f_equal. rewrite length_firstn. lia.
Qed.

(** A zlib stream stands for one sequence of data only. *)
Theorem zlib_stream_as_unique (how : checks) (r : reading)
    (bytes data data' : list Z) :
  covers how r -> unambiguous r ->
  zlib_stream_as r bytes data -> zlib_stream_as r bytes data' ->
  data = data'.
Proof.
  intros Hcovers Hun H H'.
  pose proof (decode_zlib_as_complete how r bytes data [] Hcovers Hun H
                (Forall_nil _)) as E.
  pose proof (decode_zlib_as_complete how r bytes data' [] Hcovers Hun H'
                (Forall_nil _)) as E'.
  rewrite E in E'. congruence.
Qed.

(** ** A header that names a preset dictionary *)

Theorem decode_zlib_as_dictionary (how : checks) (bytes : list Z) (id : Z) :
  all_bytes bytes ->
  (decode_zlib_as how bytes = Needs_dictionary id <->
   names_dictionary bytes id).
Proof.
  intro Hall. unfold decode_zlib_as. rewrite (bytes_checked bytes Hall). split.
  - destruct bytes as [|cmf [|flg rest]]; try discriminate.
    unfold all_bytes in Hall. apply Forall_cons_iff in Hall.
    destruct Hall as [Hcmf Hall]. apply Forall_cons_iff in Hall.
    destruct Hall as [Hflg Hrest].
    destruct (header_ok cmf flg) eqn:Hok; [|discriminate].
    destruct (fdict_set flg) eqn:Hfdict.
    + destruct (length rest <? 4) eqn:L; [discriminate|].
      apply Nat.ltb_ge in L. intro H.
      assert (Hid : msb_first (firstn 4 rest) = id) by congruence.
      exists cmf, flg, (firstn 4 rest), (skipn 4 rest).
      split; [|split; [|split; [|split]]].
      * cbn [app]. now rewrite firstn_skipn.
      * apply header_ok_iff; [assumption.. |]. now split.
      * now apply all_bytes_firstn.
      * rewrite length_firstn. lia.
      * exact Hid.
    + destruct (inflate_as how rest) as [data u| |]; try discriminate.
      cbv zeta. destruct (length (skipn u rest) <? 4); [discriminate|].
      destruct (msb_first (firstn 4 (skipn u rest)) =? update 1 data)%Z;
        discriminate.
  - intros [cmf [flg [dictid [rest [-> [Hheader [_ [Hlength Hid]]]]]]]].
    pose proof Hheader as [Hcmf [Hflg _]].
    apply header_ok_iff in Hheader; [|assumption..].
    destruct Hheader as [Hok Hfdict].
    cbn [app]. rewrite Hok, Hfdict.
    assert (L : (length (dictid ++ rest) <? 4) = false)
      by (apply Nat.ltb_ge; rewrite length_app; lia).
    rewrite L, firstn_exact by (now symmetry). now rewrite Hid.
Qed.

(** ** An answer other than incomplete is final *)

(** The number of bytes used is never more than there are. *)
Lemma decode_zlib_as_used (how : checks) (bytes data : list Z) (used : nat) :
  decode_zlib_as how bytes = Zlib_decoded data used -> used <= length bytes.
Proof.
  unfold decode_zlib_as.
  destruct (forallb is_byteb bytes); [|discriminate].
  destruct bytes as [|cmf [|flg rest]]; try discriminate.
  destruct (header_ok cmf flg); [|discriminate].
  destruct (fdict_set flg).
  { destruct (length rest <? 4); discriminate. }
  destruct (inflate_as how rest) as [data' u| |] eqn:E; try discriminate.
  cbv zeta.
  destruct (length (skipn u rest) <? 4) eqn:L; [discriminate|].
  destruct (msb_first (firstn 4 (skipn u rest)) =? update 1 data')%Z;
    [|discriminate].
  intro H. assert (Hused : 2 + u + 4 = used) by congruence. subst used.
  apply Nat.ltb_ge in L. rewrite length_skipn in L.
  apply inflate_as_used in E. cbn [length]. lia.
Qed.

Theorem decode_zlib_as_kept (how : checks) (r : reading)
    (bytes more : list Z) :
  follows how r -> unambiguous r ->
  all_bytes more ->
  decode_zlib_as how bytes <> Zlib_incomplete ->
  decode_zlib_as how (bytes ++ more) = decode_zlib_as how bytes.
Proof.
  intros Hfollows Hun Hmore. unfold decode_zlib_as.
  rewrite forallb_app, (bytes_checked more Hmore), andb_true_r.
  destruct (forallb is_byteb bytes); [|reflexivity].
  destruct bytes as [|cmf [|flg rest]];
    [intro Hnot; exfalso; now apply Hnot.. |].
  cbn [app].
  destruct (header_ok cmf flg); [|reflexivity].
  destruct (fdict_set flg).
  { destruct (length rest <? 4) eqn:L; [intro Hnot; exfalso; now apply Hnot|].
    intros _. apply Nat.ltb_ge in L.
    assert (L' : (length (rest ++ more) <? 4) = false)
      by (apply Nat.ltb_ge; rewrite length_app; lia).
    rewrite L', firstn_app.
    replace (4 - length rest) with 0 by lia.
    now rewrite firstn_O, app_nil_r. }
  destruct (inflate_as how rest) as [data u| |] eqn:E.
  - rewrite (decoded_kept how r rest more data u Hfollows Hun Hmore E).
    cbv zeta. apply inflate_as_used in E.
    rewrite skipn_app. replace (u - length rest) with 0 by lia.
    rewrite skipn_O.
    destruct (length (skipn u rest) <? 4) eqn:L;
      [intro Hnot; exfalso; now apply Hnot|].
    intros _. apply Nat.ltb_ge in L.
    assert (L' : (length (skipn u rest ++ more) <? 4) = false)
      by (apply Nat.ltb_ge; rewrite length_app; lia).
    rewrite L', firstn_app.
    replace (4 - length (skipn u rest)) with 0 by lia.
    now rewrite firstn_O, app_nil_r.
  - now rewrite (invalid_kept how r rest more Hfollows Hun E).
  - intro Hnot. exfalso. now apply Hnot.
Qed.

(** If the decoder answers [Zlib_invalid], no zlib stream begins with the
    bytes. *)
Theorem invalid_begins_no_zlib_stream_as (how : checks) (r : reading)
    (bytes : list Z) :
  follows how r -> covers how r -> unambiguous r ->
  decode_zlib_as how bytes = Zlib_invalid ->
  forall more data, ~ zlib_stream_as r (bytes ++ more) data.
Proof.
  intros Hfollows Hcovers Hun H more data Hstream.
  pose proof (zlib_stream_bytes r _ data Hstream) as Hall.
  apply all_bytes_app in Hall. destruct Hall as [_ Hmore].
  assert (K : decode_zlib_as how (bytes ++ more) = Zlib_invalid).
  { rewrite (decode_zlib_as_kept how r bytes more Hfollows Hun Hmore);
      [exact H | rewrite H; discriminate]. }
  pose proof (decode_zlib_as_complete how r (bytes ++ more) data [] Hcovers
                Hun Hstream (Forall_nil _)) as D.
  rewrite app_nil_r, K in D. discriminate.
Qed.

(** Every beginning of a zlib stream, short of the whole, is answered
    [Zlib_incomplete].  Any other answer would be final, and the answer
    for the whole stream is [Zlib_decoded] with all of its bytes used. *)
Theorem zlib_stream_beginning_incomplete_as (how : checks) (r : reading)
    (stream data : list Z) (count : nat) :
  follows how r -> covers how r -> unambiguous r ->
  zlib_stream_as r stream data -> count < length stream ->
  decode_zlib_as how (firstn count stream) = Zlib_incomplete.
Proof.
  intros Hfollows Hcovers Hun Hstream Hcount.
  pose proof (zlib_stream_bytes r stream data Hstream) as Hall.
  pose proof (decode_zlib_as_complete how r stream data [] Hcovers Hun Hstream
                (Forall_nil _)) as D.
  rewrite app_nil_r in D.
  pose proof (decode_zlib_as_kept how r (firstn count stream)
                (skipn count stream) Hfollows Hun
                (all_bytes_skipn count stream Hall)) as K.
  rewrite firstn_skipn, D in K.
  destruct (decode_zlib_as how (firstn count stream)) as [data' used| | |id]
    eqn:E; [exfalso | exfalso | reflexivity | exfalso].
  - apply decode_zlib_as_used in E. rewrite length_firstn in E.
    assert (K' : Zlib_decoded data (length stream) = Zlib_decoded data' used)
      by (apply K; discriminate).
    assert (length stream = used) by congruence. lia.
  - assert (K' : Zlib_decoded data (length stream) = Zlib_invalid)
      by (apply K; discriminate).
    discriminate.
  - assert (K' : Zlib_decoded data (length stream) = Needs_dictionary id)
      by (apply K; discriminate).
    discriminate.
Qed.

(** ** What the decoder checks

    "A compliant decompressor must check CMF, FLG, and ADLER32, and
    provide an error indication if any of these have incorrect values." *)

(** Two bytes that are not a header, with or without FDICT. *)
Theorem bad_header_invalid (how : checks) (cmf flg : Z) (rest : list Z) :
  all_bytes (cmf :: flg :: rest) ->
  (forall fdict, ~ zlib_header cmf flg fdict) ->
  decode_zlib_as how (cmf :: flg :: rest) = Zlib_invalid.
Proof.
  intros Hall Hnot. unfold decode_zlib_as. rewrite (bytes_checked _ Hall).
  unfold all_bytes in Hall. apply Forall_cons_iff in Hall.
  destruct Hall as [Hcmf Hall]. apply Forall_cons_iff in Hall.
  destruct Hall as [Hflg _].
  destruct (header_ok cmf flg) eqn:Hok; [exfalso | reflexivity].
  apply (Hnot (fdict_set flg)). apply header_ok_iff; [assumption.. |].
  now split.
Qed.

(** "A compliant decompressor must give an error indication if CM is not
    one of the values defined in this specification (only the value 8 is
    permitted in this version)". *)
Theorem cm_not_8_invalid (how : checks) (cmf flg : Z) (rest : list Z) :
  all_bytes (cmf :: flg :: rest) ->
  (forall cinfo, ~ is_cmf cmf 8 cinfo) ->
  decode_zlib_as how (cmf :: flg :: rest) = Zlib_invalid.
Proof.
  intros Hall Hnot. apply bad_header_invalid; [exact Hall|].
  intros fdict [_ [_ [cinfo [_ [_ [H _]]]]]]. exact (Hnot cinfo H).
Qed.

(** A header, a Deflate stream, and four bytes that are not the Adler-32
    of the data. *)
Theorem wrong_check_invalid (how : checks) (r : reading) (cmf flg : Z)
    (compressed data trailer more : list Z) :
  covers how r -> unambiguous r ->
  zlib_header cmf flg false ->
  deflate_as r compressed data ->
  all_bytes trailer -> length trailer = 4 ->
  msb_first trailer <> adler32 data ->
  all_bytes more ->
  decode_zlib_as how ([cmf; flg] ++ compressed ++ trailer ++ more)
  = Zlib_invalid.
Proof.
  intros Hcovers Hun Hheader Hdeflate Htrailer Hlength Hcheck Hmore.
  pose proof Hheader as [Hcmf [Hflg _]].
  apply header_ok_iff in Hheader; [|assumption..].
  destruct Hheader as [Hok Hfdict].
  pose proof Hdeflate as [Hcompressed _].
  unfold decode_zlib_as.
  rewrite bytes_checked.
  2:{ unfold all_bytes in *. cbn [app]. repeat apply Forall_cons;
        try assumption. repeat (apply Forall_app; split); assumption. }
  cbn [app]. rewrite Hok, Hfdict.
  rewrite (inflate_as_complete how r compressed data (trailer ++ more)
             Hcovers Hun Hdeflate) by (apply all_bytes_app; now split).
  cbv zeta. rewrite skipn_exact by reflexivity.
  assert (L : (length (trailer ++ more) <? 4) = false)
    by (apply Nat.ltb_ge; rewrite length_app; lia).
  rewrite L, firstn_exact by (now symmetry).
  rewrite update_1.
  destruct (msb_first trailer =? adler32 data)%Z eqn:C; [|reflexivity].
  apply Z.eqb_eq in C. contradiction.
Qed.

(** ** FLEVEL

    "The information in FLEVEL is not needed for decompression".  "A
    decompressor may ignore FLEVEL and still be compliant."

    FLEVEL is two bits of FLG, and FCHECK is chosen to fit.  So take any
    two second bytes that make a header with the same first byte, both
    with FDICT clear.  What follows them is a stream for the same data
    with either. *)
Theorem flevel_not_needed (r : reading) (cmf flg flg' : Z)
    (rest data : list Z) :
  zlib_header cmf flg false -> zlib_header cmf flg' false ->
  (zlib_stream_as r ([cmf; flg] ++ rest) data <->
   zlib_stream_as r ([cmf; flg'] ++ rest) data).
Proof.
  assert (One : forall a b,
            zlib_header cmf b false ->
            zlib_stream_as r ([cmf; a] ++ rest) data ->
            zlib_stream_as r ([cmf; b] ++ rest) data).
  { intros a b Hb [cmf0 [flg0 [compressed [trailer [E [_ H]]]]]].
    cbn [app] in E. injection E as _ _ E. subst rest.
    exists cmf, b, compressed, trailer. split; [reflexivity|].
    split; [exact Hb | exact H]. }
  intros H H'. split; now apply One.
Qed.

(** ** For RFC 1950 with RFC 1951 *)

Theorem decode_zlib_exactly (bytes data : list Z) (used : nat) :
  all_bytes bytes ->
  (decode_zlib bytes = Zlib_decoded data used <->
   used <= length bytes /\ zlib_stream (firstn used bytes) data).
Proof.
  apply (decode_zlib_as_exactly rfc_checks rfc_1951);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** The case in which all of the input is used. *)
Corollary decode_zlib_exactly_all (bytes data : list Z) :
  decode_zlib bytes = Zlib_decoded data (length bytes) <->
  zlib_stream bytes data.
Proof.
  split.
  - intro H.
    apply (decode_zlib_as_decoded rfc_checks rfc_1951) in H;
      [|apply rfc_checks_follow].
    destruct H as [_ H]. now rewrite firstn_all in H.
  - intro H.
    pose proof (decode_zlib_as_complete rfc_checks rfc_1951 bytes data []
                  rfc_checks_cover rfc_unambiguous H (Forall_nil _)) as D.
    now rewrite app_nil_r in D.
Qed.

Theorem decode_zlib_dictionary (bytes : list Z) (id : Z) :
  all_bytes bytes ->
  (decode_zlib bytes = Needs_dictionary id <-> names_dictionary bytes id).
Proof. apply decode_zlib_as_dictionary. Qed.

Theorem zlib_stream_unique (bytes data data' : list Z) :
  zlib_stream bytes data -> zlib_stream bytes data' -> data = data'.
Proof.
  apply (zlib_stream_as_unique rfc_checks);
    [apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

Theorem decode_zlib_kept (bytes more : list Z) :
  all_bytes more -> decode_zlib bytes <> Zlib_incomplete ->
  decode_zlib (bytes ++ more) = decode_zlib bytes.
Proof.
  apply (decode_zlib_as_kept rfc_checks rfc_1951);
    [apply rfc_checks_follow | apply rfc_unambiguous].
Qed.

Theorem invalid_begins_no_zlib_stream (bytes : list Z) :
  decode_zlib bytes = Zlib_invalid ->
  forall more data, ~ zlib_stream (bytes ++ more) data.
Proof.
  apply (invalid_begins_no_zlib_stream_as rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

Theorem zlib_stream_beginning_incomplete (stream data : list Z) (count : nat) :
  zlib_stream stream data -> count < length stream ->
  decode_zlib (firstn count stream) = Zlib_incomplete.
Proof.
  apply (zlib_stream_beginning_incomplete_as rfc_checks);
    [apply rfc_checks_follow | apply rfc_checks_cover | apply rfc_unambiguous].
Qed.

(** ** For what zlib 1.4 takes *)

(** The decoder with zlib's reading of Deflate. *)
Definition decode_zlib_1_4 (bytes : list Z) : zlib_outcome :=
  decode_zlib_as zlib_checks bytes.

Theorem decode_zlib_1_4_exactly (bytes data : list Z) (used : nat) :
  all_bytes bytes ->
  (decode_zlib_1_4 bytes = Zlib_decoded data used <->
   used <= length bytes /\ zlib_1_4_stream (firstn used bytes) data).
Proof.
  apply (decode_zlib_as_exactly zlib_checks zlib_1_4);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
Qed.

Corollary decode_zlib_1_4_exactly_all (bytes data : list Z) :
  decode_zlib_1_4 bytes = Zlib_decoded data (length bytes) <->
  zlib_1_4_stream bytes data.
Proof.
  split.
  - intro H.
    apply (decode_zlib_as_decoded zlib_checks zlib_1_4) in H;
      [|apply zlib_checks_follow].
    destruct H as [_ H]. now rewrite firstn_all in H.
  - intro H.
    pose proof (decode_zlib_as_complete zlib_checks zlib_1_4 bytes data []
                  zlib_checks_cover zlib_unambiguous H (Forall_nil _)) as D.
    now rewrite app_nil_r in D.
Qed.

Theorem zlib_1_4_stream_unique (bytes data data' : list Z) :
  zlib_1_4_stream bytes data -> zlib_1_4_stream bytes data' -> data = data'.
Proof.
  apply (zlib_stream_as_unique zlib_checks);
    [apply zlib_checks_cover | apply zlib_unambiguous].
Qed.

Theorem invalid_begins_no_zlib_1_4_stream (bytes : list Z) :
  decode_zlib_1_4 bytes = Zlib_invalid ->
  forall more data, ~ zlib_1_4_stream (bytes ++ more) data.
Proof.
  apply (invalid_begins_no_zlib_stream_as zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
Qed.

Theorem zlib_1_4_stream_beginning_incomplete (stream data : list Z)
    (count : nat) :
  zlib_1_4_stream stream data -> count < length stream ->
  decode_zlib_1_4 (firstn count stream) = Zlib_incomplete.
Proof.
  apply (zlib_stream_beginning_incomplete_as zlib_checks);
    [apply zlib_checks_follow | apply zlib_checks_cover
    | apply zlib_unambiguous].
Qed.

(** ** The two kinds of zlib stream differ only in the Deflate stream

    A zlib stream under one reading of Deflate is one under any reading
    that allows more.  So the theorems of [DeflateZlibFacts.v] about the
    two readings carry over. *)
Theorem zlib_stream_as_more (r r' : reading) (bytes data : list Z) :
  allows_more r r' ->
  zlib_stream_as r bytes data -> zlib_stream_as r' bytes data.
Proof.
  intros Hmore [cmf [flg [compressed [trailer [E [Hheader [Hdeflate H]]]]]]].
  exists cmf, flg, compressed, trailer.
  split; [exact E | split; [exact Hheader | split; [|exact H]]].
  now apply (deflate_as_more r r').
Qed.

(** And the other direction carries over too.  Bytes that are a zlib
    stream under both readings of Deflate are one under [common], and
    stand for the same data under both.  The two bytes of the header and
    the four of the checksum leave one place for the compressed data, so
    both readings are of the same Deflate stream, and [both_is_common] of
    [DeflateStreamFacts.v] applies. *)
Theorem zlib_stream_both_is_common (bytes data data' : list Z) :
  zlib_stream bytes data -> zlib_1_4_stream bytes data' ->
  data' = data /\ zlib_stream_as common bytes data.
Proof.
  intros [cmf [flg [compressed [trailer
            [E [Hheader [Hdeflate [Hall [Hlen Hadler]]]]]]]]]
         [cmf' [flg' [compressed' [trailer'
            [E' [_ [Hdeflate' [_ [Hlen' _]]]]]]]]].
  assert (Ec : compressed' = compressed).
  { rewrite E in E'. cbn [app] in E'.
    assert (Et : compressed ++ trailer = compressed' ++ trailer')
      by congruence.
    assert (Hl : length compressed = length compressed').
    { apply (f_equal (@length Z)) in Et. rewrite !length_app in Et. lia. }
    transitivity (firstn (length compressed) (compressed' ++ trailer')).
    - symmetry. now apply firstn_exact.
    - rewrite <- Et. now apply firstn_exact. }
  subst compressed'.
  destruct (both_is_common _ _ _ Hdeflate Hdeflate') as [Edata Hcommon].
  split; [exact Edata|]. exists cmf, flg, compressed, trailer.
  split; [exact E | split; [exact Hheader | split; [exact Hcommon|]]].
  split; [exact Hall | split; [exact Hlen | exact Hadler]].
Qed.

(** So a zlib stream under [common] is exactly a zlib stream under both
    readings of Deflate. *)
Theorem zlib_stream_common_exactly_both (bytes data : list Z) :
  zlib_stream_as common bytes data <->
  zlib_stream bytes data /\ zlib_1_4_stream bytes data.
Proof.
  split.
  - intro H. split.
    + now apply (zlib_stream_as_more common); [apply common_rfc|].
    + now apply (zlib_stream_as_more common); [apply common_zlib|].
  - intros [H H'].
    exact (proj2 (zlib_stream_both_is_common bytes data data H H')).
Qed.
