(** * Deflate as zlib 1.4 reads it: the decoder, and how the readings differ
    (Layer 1)

    This file has three parts.

    - The decoder of [DeflateDecode.v] with the checks of zlib's reading,
      [zlib_inflate], and the theorem that what it decodes is a stream
      under that reading, [zlib_inflate_decoded].
    - How the reading [zlib_1_4] differs from [rfc_1951], field by field.
      There are four lemmas, one for each field, and each says exactly
      what one reading has that the other has not.
    - What follows for streams.  [common] is the RFC's reading with at
      most 30 distance codes, which is also zlib's reading without its
      three leniencies.  A stream under [common] is a stream under both.

    What is not proven here:

    - the other way round: that bytes which are a stream under both
      readings, for the same data, are a stream under [common];
    - that any of the four differences is real, in the sense that some
      bytes are a stream under one reading and not under the other.  That
      needs the other direction of the theorem about the decoder, which
      comes after this file.  It is proven in [DeflateStreamFacts.v] for
      the readings, and in [DeflateZlibTests.v] for each of the four.

    This file may depend on the Rocq standard library and Layer 1 only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib.
Import ListNotations.

(** ** The decoder under zlib's reading *)

Definition end_onlyb (lens : list nat) : bool :=
  single_codeb lens && (nth 256 lens 0 =? 1).

Definition no_codesb (lens : list nat) : bool :=
  forallb (fun l => l =? 0) lens.

Definition zlib_checks : checks :=
  {| check_literal_code := fun lens => fullb 15 lens || end_onlyb lens;
     check_distance_code :=
       fun lens => fullb 15 lens || single_codeb lens || no_codesb lens;
     distance_code_limit := 30;
     length_rows := zlib_length_table |}.

(** The decoder for Deflate as zlib 1.4 has it. *)
Definition zlib_inflate (bytes : list Z) : outcome :=
  inflate_as zlib_checks bytes.

Lemma end_onlyb_ok (lens : list nat) : end_onlyb lens = true -> end_only lens.
Proof.
  unfold end_onlyb. intro H. apply andb_prop in H. destruct H as [H1 H2].
  apply single_codeb_ok in H1. apply Nat.eqb_eq in H2.
  destruct H1 as [n [Hn Hothers]].
  destruct (Nat.eq_dec 256 n) as [E|E].
  - subst n. split; assumption.
  - rewrite (Hothers 256 E) in H2. discriminate.
Qed.

Lemma no_codesb_ok (lens : list nat) : no_codesb lens = true -> no_codes lens.
Proof.
  unfold no_codesb, no_codes. intro H. apply Forall_forall. intros l Hl.
  rewrite forallb_forall in H. now apply Nat.eqb_eq, H.
Qed.

Lemma zlib_checks_follow : follows zlib_checks zlib_1_4.
Proof.
  split; [|split; [|split]].
  - intros lens H.
    change (fullb 15 lens || end_onlyb lens = true) in H.
    change (full 15 lens \/ end_only lens).
    apply orb_prop in H. destruct H as [H|H].
    + left. now apply fullb_ok.
    + right. now apply end_onlyb_ok.
  - intros lens H.
    change (fullb 15 lens || single_codeb lens || no_codesb lens = true) in H.
    change (full 15 lens \/ single_code lens \/ no_codes lens).
    apply orb_prop in H. destruct H as [H|H].
    + apply orb_prop in H. destruct H as [H|H].
      * left. now apply fullb_ok.
      * right. left. now apply single_codeb_ok.
    + right. right. now apply no_codesb_ok.
  - apply Nat.le_refl.
  - reflexivity.
Qed.

(** If the decoder under zlib's reading answers [Decoded data used], then
    the first [used] bytes of the input are a Deflate stream as zlib has
    it, and the stream stands for [data]. *)
Theorem zlib_inflate_decoded (bytes data : list Z) (used : nat) :
  zlib_inflate bytes = Decoded data used ->
  zlib_deflate (firstn used bytes) data.
Proof. apply inflate_as_decoded, zlib_checks_follow. Qed.

Corollary zlib_inflate_decoded_all (bytes data : list Z) :
  zlib_inflate bytes = Decoded data (length bytes) -> zlib_deflate bytes data.
Proof. apply inflate_as_decoded_all, zlib_checks_follow. Qed.

(** ** How the two readings differ, field by field *)

(** Reading note R1: zlib has one kind of literal and length code more. *)
Lemma literal_codes_differ (lens : list nat) :
  is_literal_code zlib_1_4 lens <->
  is_literal_code rfc_1951 lens \/ end_only lens.
Proof. split; intro H; exact H. Qed.

(** Reading note R1: zlib has distance codes with several lengths that are
    all zero.  The RFC's reading has the one with a single length. *)
Lemma distance_codes_differ (lens : list nat) :
  is_distance_code zlib_1_4 lens <->
  is_distance_code rfc_1951 lens \/ no_codes lens.
Proof.
  change (zlib_distance_code lens <-> distance_code lens \/ no_codes lens).
  unfold zlib_distance_code, distance_code, no_code, no_codes. split.
  - intros [H|[H|H]]; auto.
  - intros [[H|[H|H]]|H]; auto.
    subst lens. right. right. repeat constructor.
Qed.

(** Reading note R2: zlib has fewer distance codes in a dynamic block. *)
Lemma most_distance_codes_differ :
  most_distance_codes zlib_1_4 = 30 /\ most_distance_codes rfc_1951 = 32.
Proof. split; reflexivity. Qed.

(** Reading note R4: zlib has one length value more, and it is this one.
    The proof needs to know the one row of the RFC's table for code 284. *)

Definition same_row (a b : nat * nat * Z * Z) : bool :=
  let '(s, w, f, l) := a in
  let '(s', w', f', l') := b in
  (s =? s') && (w =? w') && (f =? f')%Z && (l =? l')%Z.

Lemma same_row_ok (a b : nat * nat * Z * Z) : same_row a b = true -> a = b.
Proof.
  destruct a as [[[s w] f] l], b as [[[s' w'] f'] l']. unfold same_row.
  intro H. repeat (apply andb_prop in H; destruct H as [H ?]).
  apply Nat.eqb_eq in H. apply Nat.eqb_eq in H2.
  apply Z.eqb_eq in H1. apply Z.eqb_eq in H0. congruence.
Qed.

Lemma row_284 (w : nat) (f l : Z) :
  In (284, w, f, l) length_table -> w = 5 /\ f = 227%Z /\ l = 257%Z.
Proof.
  assert (All : forallb (fun row => negb (row_code row =? 284)
                                    || same_row row (284, 5, 227%Z, 257%Z))
                        length_table = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in All. intro Hin. apply All in Hin.
  unfold row_code in Hin. cbn [fst] in Hin.
  rewrite Nat.eqb_refl in Hin. cbn [negb orb] in Hin.
  apply same_row_ok in Hin. now inversion Hin.
Qed.

Lemma row_284_there : In (284, 5, 227%Z, 257%Z) length_table.
Proof.
  assert (E : existsb (fun row => same_row row (284, 5, 227%Z, 257%Z))
                      length_table = true) by (vm_compute; reflexivity).
  apply existsb_exists in E. destruct E as [row [Hin Hsame]].
  apply same_row_ok in Hsame. now subst row.
Qed.

Lemma length_values_differ (s : nat) (bits : list bool) (v : Z) :
  table_value (length_values zlib_1_4) s bits v <->
  table_value (length_values rfc_1951) s bits v \/
  (s = 284 /\ bits = number_bits 5 31 /\ v = 258%Z).
Proof.
  change (length_values zlib_1_4) with zlib_length_table.
  change (length_values rfc_1951) with length_table.
  unfold table_value, zlib_length_table. split.
  - intros [width [first [last [extra [Hin [Hnumber [Hv Hlast]]]]]]].
    apply in_map_iff in Hin. destruct Hin as [[[[s0 w0] f0] l0] [Hrow Hin]].
    destruct (s0 =? 284) eqn:E.
    + apply Nat.eqb_eq in E. subst s0. inversion Hrow; subst; clear Hrow.
      destruct (row_284 _ _ _ Hin) as [-> [-> ->]].
      pose proof Hnumber as [Hextra Hbits].
      change (2 ^ 5) with 32 in Hextra.
      destruct (Z.le_gt_cases (227 + Z.of_nat extra) 257) as [Hle|Hgt].
      * left. exists 5, 227%Z, 257%Z, extra.
        split; [exact Hin|]. split; [exact Hnumber|].
        split; [reflexivity | exact Hle].
      * right. assert (extra = 31) by lia. subst extra.
        split; [reflexivity|]. split; [exact Hbits | reflexivity].
    + inversion Hrow; subst; clear Hrow. left.
      exists width, first, last, extra.
      split; [exact Hin|]. split; [exact Hnumber|].
      split; [reflexivity | exact Hlast].
  - intros [[width [first [last [extra [Hin [Hnumber [Hv Hlast]]]]]]]
           |[-> [-> ->]]].
    + destruct (s =? 284) eqn:E.
      * apply Nat.eqb_eq in E. subst s.
        destruct (row_284 _ _ _ Hin) as [-> [-> ->]].
        exists 5, 227%Z, 258%Z, extra.
        split.
        { apply in_map_iff. exists (284, 5, 227%Z, 257%Z).
          split; [reflexivity | exact Hin]. }
        split; [exact Hnumber|]. split; [exact Hv | lia].
      * exists width, first, last, extra.
        split.
        { apply in_map_iff. exists (s, width, first, last).
          split; [|exact Hin]. cbv beta iota. now rewrite E. }
        split; [exact Hnumber|]. split; assumption.
    + exists 5, 227%Z, 258%Z, 31.
      split.
      { apply in_map_iff. exists (284, 5, 227%Z, 257%Z).
        split; [reflexivity | apply row_284_there]. }
      split.
      { split; [change (2 ^ 5) with 32; lia | reflexivity]. }
      split; [reflexivity | lia].
Qed.

(** ** A reading that allows more has more streams *)

(** [allows_more r r']: whatever the reading [r] allows, [r'] allows. *)
Definition allows_more (r r' : reading) : Prop :=
  (forall lens, is_literal_code r lens -> is_literal_code r' lens) /\
  (forall lens, is_distance_code r lens -> is_distance_code r' lens) /\
  most_distance_codes r <= most_distance_codes r' /\
  (forall s bits v, table_value (length_values r) s bits v ->
                    table_value (length_values r') s bits v).

Lemma compressed_more (r r' : reading) (litlen dist : list nat)
    bits out out' rest :
  allows_more r r' ->
  compressed r litlen dist bits out out' rest ->
  compressed r' litlen dist bits out out' rest.
Proof.
  intros [_ [_ [_ Hvalues]]].
  induction 1 as [c out rest Hc
                 | s c out bits out' rest Hs Hc _ IH
                 | s c lbits len d cd dbits distance out bits out' rest
                     Hc Hlen Hcd Hdistance Hback _ IH].
  - now apply end_of_block.
  - now apply literal_byte with (s := s).
  - apply length_and_distance with (s := s) (len := len) (d := d)
      (distance := distance); try assumption.
    now apply Hvalues.
Qed.

Lemma dynamic_codes_more (r r' : reading) bits litlen dist rest :
  allows_more r r' ->
  dynamic_codes r bits litlen dist rest ->
  dynamic_codes r' bits litlen dist rest.
Proof.
  intros [Hliteral [Hdistance [Hmost _]]].
  intros [hlit hdist hclen given bits' lens rest' Hlit Hdist Hlimit Hclen
            Hcount Hgiven Hcl Hlens Hlitlen Hdistances].
  apply dynamic_header with (hclen := hclen); try assumption.
  - lia.
  - now apply Hliteral.
  - now apply Hdistance.
Qed.

Lemma block_body_more (r r' : reading) btype bits out out' rest :
  allows_more r r' ->
  block_body r btype bits out out' rest ->
  block_body r' btype bits out out' rest.
Proof.
  intros Hmore
         [bits' data out0 rest' Hstored
         | bits' out0 out0' rest' Hcompressed
         | bits' litlen dist middle out0 out0' rest' Hcodes Hcompressed].
  - now apply stored_body.
  - apply fixed_body. now apply compressed_more with (r := r).
  - apply dynamic_body with (litlen := litlen) (dist := dist)
      (middle := middle).
    + now apply dynamic_codes_more with (r := r).
    + now apply compressed_more with (r := r).
Qed.

Lemma blocks_more (r r' : reading) bits out out' rest :
  allows_more r r' ->
  blocks r bits out out' rest -> blocks r' bits out out' rest.
Proof.
  intro Hmore.
  induction 1 as [btype bits out out' rest Hbody
                 | btype bits out middle remaining out' rest Hbody _ IH].
  - apply last_block. now apply block_body_more with (r := r).
  - apply block_then_more with (middle := middle) (remaining := remaining).
    + now apply block_body_more with (r := r).
    + exact IH.
Qed.

Theorem deflate_as_more (r r' : reading) (bytes data : list Z) :
  allows_more r r' -> deflate_as r bytes data -> deflate_as r' bytes data.
Proof.
  intros Hmore [Hbytes [rest [Hblocks Hrest]]].
  split; [exact Hbytes|]. exists rest. split; [|exact Hrest].
  now apply blocks_more with (r := r).
Qed.

(** ** What both readings take

    [common] is the RFC's reading, except that a dynamic block may declare
    at most 30 distance codes.  It is also zlib's reading without its
    three leniencies.  So it differs from each reading only where that
    reading allows more than the other. *)
Definition common : reading :=
  {| is_literal_code := full 15;
     is_distance_code := distance_code;
     most_distance_codes := 30;
     length_values := length_table |}.

Lemma common_rfc : allows_more common rfc_1951.
Proof.
  split; [|split; [|split]]; try (intros; assumption).
  cbn. lia.
Qed.

Lemma common_zlib : allows_more common zlib_1_4.
Proof.
  split; [|split; [|split]].
  - intros lens H. apply literal_codes_differ. now left.
  - intros lens H. apply distance_codes_differ. now left.
  - apply Nat.le_refl.
  - intros s bits v H. apply length_values_differ. now left.
Qed.

(** An RFC stream in which no dynamic block declares more than 30 distance
    codes is a stream for zlib, with the same data.  And a stream for zlib
    that uses none of its three leniencies is an RFC stream.

    The other direction is [both_is_common] of [DeflateStreamFacts.v]:
    what both readings take is a stream under [common]. *)
Theorem common_is_both (bytes data : list Z) :
  deflate_as common bytes data ->
  deflate bytes data /\ zlib_deflate bytes data.
Proof.
  intro H. split.
  - now apply deflate_as_more with (r := common); [apply common_rfc|].
  - now apply deflate_as_more with (r := common); [apply common_zlib|].
Qed.
