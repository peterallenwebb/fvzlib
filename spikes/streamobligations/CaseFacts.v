(** * Facts for checking a run of calls that is written out

    A DRAFT.  Proofs, not trusted text.

    A run written out as a list is checked against the obligations with
    the decoders of Milestone 2, which say by computation whether bytes
    begin with a stream. *)

From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode.
From fvzlib.format Require Import DeflateZlib DeflateZlibFacts ZlibStream.
From fvzlib.format Require Import ZlibDecode ZlibDecodeFacts.
From fvzlib.format Require Import DeflateDecodeComplete DeflateStreamFacts.
From fvzlib.api Require Uncompress UncompressFacts.
Require Import InflateStream InflateLoop.
Import ListNotations.

(** ** Every call, given the calls before it *)

Fixpoint each_from (P : list event -> event -> Prop) (h t : list event)
  : Prop :=
  match t with
  | [] => True
  | e :: t' => P h e /\ each_from P (h ++ [e]) t'
  end.

Lemma each_from_all (P : list event -> event -> Prop) (t : list event) :
  forall h0, each_from P h0 t ->
  forall h e rest, t = h ++ e :: rest -> P (h0 ++ h) e.
Proof.
  induction t as [|x t IH]; intros h0 H h e rest Heq.
  - destruct h; discriminate.
  - destruct H as (Hx & Ht). destruct h as [|y h]; simpl in Heq.
    + inversion Heq; subst. now rewrite app_nil_r.
    + inversion Heq; subst.
      replace (h0 ++ y :: h) with ((h0 ++ [y]) ++ h)
        by (now rewrite <- app_assoc).
      now apply (IH (h0 ++ [y]) Ht h e rest).
Qed.

Lemma meets_by_each (k : kind) (t : list event) :
  each_from (fun h e => never_done k h e /\ always_done k h e) [] t ->
  meets k t.
Proof.
  intros H h e rest Heq _.
  exact (each_from_all _ t [] H h e rest Heq).
Qed.

(** ** The decoders, by kind *)

Definition decode (k : kind) (bytes : list Z) : option (list Z * nat) :=
  match k with
  | Zlib_wrapped =>
      match decode_zlib_1_4 bytes with
      | Zlib_decoded d n => Some (d, n)
      | _ => None
      end
  | Raw =>
      match zlib_inflate bytes with
      | Decoded d n => Some (d, n)
      | _ => None
      end
  end.

Lemma whole_decode (k : kind) (bytes : list Z) (n : nat) (data : list Z) :
  all_bytes bytes ->
  (n <= length bytes /\ whole k (firstn n bytes) data) <->
  decode k bytes = Some (data, n).
Proof.
  intro Hb. destruct k; simpl.
  - split; intro H.
    + apply (UncompressFacts.begins_with_decoded bytes n data Hb) in H.
      now rewrite H.
    + apply (UncompressFacts.begins_with_decoded bytes n data Hb).
      destruct (decode_zlib_1_4 bytes); now inversion H.
  - split; intro H.
    + apply (zlib_inflate_exactly bytes data n Hb) in H. now rewrite H.
    + apply (zlib_inflate_exactly bytes data n Hb).
      destruct (zlib_inflate bytes); now inversion H.
Qed.

Lemma whole_all_bytes (k : kind) (bytes data : list Z) :
  whole k bytes data -> all_bytes bytes.
Proof.
  destruct k; simpl.
  - intros (cmf & flg & compressed & trailer & -> & (Hc & Hf & _) & Hd & Ht & _).
    simpl. constructor; [exact Hc|]. constructor; [exact Hf|].
    apply Forall_app. split; [apply Hd | exact Ht].
  - intro H. apply H.
Qed.

Lemma whole_is_decoded (k : kind) (bytes data : list Z) :
  whole k bytes data -> decode k bytes = Some (data, length bytes).
Proof.
  intro H. apply whole_decode; [exact (whole_all_bytes _ _ _ H)|].
  split; [lia|]. now rewrite firstn_all.
Qed.

Lemma decoded_is_whole (k : kind) (bytes data : list Z) :
  all_bytes bytes -> decode k bytes = Some (data, length bytes) ->
  whole k bytes data.
Proof.
  intros Hb H. apply (whole_decode k bytes _ data Hb) in H.
  destruct H as (_ & H). now rewrite firstn_all in H.
Qed.

(** A stream at the beginning of some bytes, wherever the bytes are cut. *)
Lemma whole_front_decoded (k : kind) (bytes : list Z) (n : nat)
    (data : list Z) :
  all_bytes bytes -> whole k (firstn n bytes) data ->
  exists m, decode k bytes = Some (data, m).
Proof.
  intros Hb H. destruct (Nat.le_gt_cases n (length bytes)) as [Hn | Hn].
  - exists n. now apply whole_decode.
  - exists (length bytes). apply whole_decode; [exact Hb|].
    split; [lia|]. rewrite firstn_all. now rewrite firstn_all2 in H by lia.
Qed.

(** A stream made of what was used and some of what is given. *)
Lemma in_hand_decoded (k : kind) (Ih G : list Z) (n : nat) (data : list Z) :
  all_bytes (Ih ++ G) -> whole k (Ih ++ firstn n G) data ->
  exists m, decode k (Ih ++ G) = Some (data, m).
Proof.
  intros Hb H. rewrite <- firstn_app_2 in H.
  exact (whole_front_decoded k _ _ data Hb H).
Qed.

(** ** What settles obligation 4 *)
Lemma no_more_than_a_stream (k : kind) (I : list Z) :
  all_bytes I ->
  (decode k I = None \/ exists d, decode k I = Some (d, length I)) ->
  forall n data, n <= length I -> whole k (firstn n I) data -> n = length I.
Proof.
  intros Hb Hd n data Hn H.
  assert (H' : decode k I = Some (data, n)) by (now apply whole_decode).
  destruct Hd as [Hd | (d & Hd)]; rewrite Hd in H'; [discriminate|].
  now inversion H'.
Qed.

(** ** What settles obligation 2 *)

(** Bytes that are a whole stream: nothing can follow them. *)
Lemma stream_then_all (k : kind) (S D more data : list Z) :
  whole k S D -> whole k (S ++ more) data -> data = D /\ more = [].
Proof.
  intros HS H. assert (Hb := whole_all_bytes _ _ _ H).
  destruct (whole_at_start_unique k (S ++ more) (length S)
              (length (S ++ more)) D data Hb) as (Hl & Hd).
  - rewrite length_app. lia.
  - lia.
  - rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
    now rewrite app_nil_r.
  - now rewrite firstn_all.
  - split; [now symmetry|]. rewrite length_app in Hl.
    destruct more; [reflexivity | simpl in Hl; lia].
Qed.

Lemma written_of_whole (k : kind) (I O D : list Z) :
  whole k I D -> (exists rest, D = O ++ rest) ->
  forall more data, whole k (I ++ more) data -> exists rest, data = O ++ rest.
Proof.
  intros HI HO more data H.
  destruct (stream_then_all k I D more data HI H) as (-> & _). exact HO.
Qed.

(** The bytes of a zlib stream after its header begin with a whole Deflate
    stream: its data is settled, and what follows is the check. *)
Lemma deflate_part_then (cmf flg : Z) (comp D rest data : list Z) :
  zlib_deflate comp D ->
  zlib_1_4_stream (cmf :: flg :: comp ++ rest) data ->
  data = D /\ length rest = 4 /\ msb_first rest = adler32 D.
Proof.
  intros Hc (c & f & compressed & trailer & Heq & _ & Hd & Ht & Hlen & Hsum).
  simpl in Heq. injection Heq as _ _ Heq.
  assert (Hb : all_bytes (comp ++ rest)).
  { rewrite Heq. apply Forall_app. split; [apply Hd | exact Ht]. }
  destruct (zlib_stream_at_start_unique (comp ++ rest) D data (length comp)
              (length compressed) Hb) as (Hl & HD).
  - rewrite length_app. lia.
  - rewrite Heq, length_app. lia.
  - rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
    now rewrite app_nil_r.
  - rewrite Heq, firstn_app, firstn_all, Nat.sub_diag. simpl.
    now rewrite app_nil_r.
  - assert (Hsame : comp = compressed).
    { apply (f_equal (firstn (length comp))) in Heq.
      rewrite firstn_app, firstn_all, Nat.sub_diag in Heq. simpl in Heq.
      rewrite app_nil_r in Heq. rewrite Heq, Hl.
      rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
      now rewrite app_nil_r. }
    subst compressed. apply app_inv_head in Heq. subst trailer.
    subst data. now repeat split.
Qed.

Lemma written_of_deflate_part (cmf flg : Z) (comp D rest O : list Z) :
  zlib_deflate comp D -> (exists r, D = O ++ r) ->
  forall more data,
    whole Zlib_wrapped ((cmf :: flg :: comp ++ rest) ++ more) data ->
    exists r, data = O ++ r.
Proof.
  intros Hc HO more data H. simpl in H. rewrite <- app_assoc in H.
  destruct (deflate_part_then _ _ _ _ _ _ Hc H) as (-> & _). exact HO.
Qed.

(** ** What settles obligation 5 *)
Lemma invalid_begins_nothing (bytes : list Z) :
  decode_zlib_1_4 bytes = Zlib_invalid -> ~ begins Zlib_wrapped bytes.
Proof.
  intros H (more & data & Hw).
  exact (invalid_begins_no_zlib_1_4_stream bytes H more data Hw).
Qed.

(** ** What settles obligation 15 *)

(** Two Deflate streams at the beginning of the same bytes are one. *)
Lemma deflate_front_shorter (a b x y D D' : list Z) :
  length a <= length b ->
  zlib_deflate a D -> zlib_deflate b D' -> a ++ x = b ++ y ->
  a = b /\ D = D' /\ x = y.
Proof.
  intros Hle Ha Hb Heq.
  assert (Hbb : all_bytes b) by apply Hb.
  assert (Hpa : a = firstn (length a) b).
  { apply (f_equal (firstn (length a))) in Heq.
    rewrite firstn_app, firstn_all, Nat.sub_diag in Heq. simpl in Heq.
    rewrite app_nil_r in Heq. rewrite Heq at 1. rewrite firstn_app.
    replace (length a - length b) with 0 by lia. simpl. now rewrite app_nil_r. }
  destruct (zlib_stream_at_start_unique b D D' (length a) (length b) Hbb Hle
              (le_n _)) as (Hl & HD).
  - now rewrite <- Hpa.
  - now rewrite firstn_all.
  - assert (Hab : a = b) by (rewrite Hpa, Hl; apply firstn_all).
    subst b. split; [reflexivity|]. split; [exact HD|].
    now apply app_inv_head in Heq.
Qed.

Lemma deflate_front_unique (a b x y D D' : list Z) :
  zlib_deflate a D -> zlib_deflate b D' -> a ++ x = b ++ y ->
  a = b /\ D = D' /\ x = y.
Proof.
  intros Ha Hb Heq.
  destruct (Nat.le_gt_cases (length a) (length b)) as [Hle | Hgt].
  - now apply (deflate_front_shorter a b x y D D').
  - destruct (deflate_front_shorter b a y x D' D ltac:(lia) Hb Ha
                (eq_sym Heq)) as (-> & -> & ->).
    now repeat split.
Qed.

(** Obligation 15, of what has been used and what has been written. *)
Definition ob15 (I O : list Z) : Prop :=
  (forall more data after, data_in (I ++ more) data after ->
     exists rest, data = O ++ rest) /\
  (forall data after, data_in I data after ->
     (after <> [] -> O = data) /\ length after <= 4).

(** Where what has been used holds a header, a whole Deflate stream and
    [t0] after it. *)
Lemma ob15_settled (cmf flg : Z) (comp D t0 O : list Z) :
  zlib_deflate comp D -> (exists r, D = O ++ r) -> (t0 <> [] -> O = D) ->
  length t0 <= 4 ->
  ob15 ([cmf; flg] ++ comp ++ t0) O.
Proof.
  intros Hc Hpre Hall Hfour. split.
  - intros more data after (c & f & comp' & Heq & _ & Hd).
    simpl in Heq. injection Heq as _ _ Heq. rewrite <- app_assoc in Heq.
    destruct (deflate_front_unique _ _ _ _ _ _ Hc Hd Heq) as (_ & <- & _).
    exact Hpre.
  - intros data after (c & f & comp' & Heq & _ & Hd).
    simpl in Heq. injection Heq as _ _ Heq.
    destruct (deflate_front_unique _ _ _ _ _ _ Hc Hd Heq) as (_ & <- & <-).
    now split.
Qed.

(** Where nothing has been written, and what has been used holds no whole
    Deflate stream after its first two bytes. *)
Lemma ob15_none (I O : list Z) :
  all_bytes I -> O = [] ->
  (forall d m, zlib_inflate (skipn 2 I) <> Decoded d m) ->
  ob15 I O.
Proof.
  intros Hb -> Hno. split.
  - intros more data after _. now exists data.
  - intros data after (c & f & comp & Heq & _ & Hd). exfalso. subst I.
    simpl in Hno, Hb. apply (Hno data (length comp)).
    apply zlib_inflate_exactly.
    + inversion Hb as [|? ? _ Hb']. now inversion Hb'.
    + split; [rewrite length_app; lia|].
      rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
      now rewrite app_nil_r.
Qed.

(** ** What settles obligations 18 and 19 *)

Lemma plain_header_no_dictionary (cmf flg : Z) (bytes : list Z) (id : Z) :
  zlib_header cmf flg false ->
  names_dictionary (firstn 6 (cmf :: flg :: bytes)) id -> False.
Proof.
  intros Hh (c & f & dictid & rest & Heq & Hh' & _).
  simpl in Heq. injection Heq as -> -> _.
  exact (header_one_flag _ _ Hh' Hh).
Qed.

Lemma dictionary_needs_six (bytes : list Z) (id : Z) :
  names_dictionary (firstn 6 bytes) id -> 6 <= length bytes.
Proof.
  intros (c & f & dictid & rest & Heq & _ & _ & Hlen & _).
  apply (f_equal (@length Z)) in Heq.
  rewrite length_firstn, !length_app in Heq.
  change (length [c; f]) with 2 in Heq. lia.
Qed.

Lemma dictionary_id (bytes : list Z) (id : Z) :
  names_dictionary bytes id -> id = msb_first (firstn 4 (skipn 2 bytes)).
Proof.
  intros (c & f & dictid & rest & -> & _ & _ & Hlen & <-).
  change (skipn 2 ([c; f] ++ dictid ++ rest)) with (dictid ++ rest).
  rewrite firstn_app, firstn_all2 by lia.
  replace (4 - length dictid) with 0 by lia. simpl. now rewrite app_nil_r.
Qed.

(** ** What settles obligation 21 *)

(** If the Deflate data of a zlib stream and four bytes after it are
    among the bytes in hand, the decoder finds the data in the bytes in
    hand, the four bytes are those that follow it there, and the bytes
    up to the fourth are known. *)
Lemma check_in_hand (Ih G : list Z) (n : nat) (data after : list Z) :
  all_bytes (Ih ++ G) ->
  data_in (Ih ++ firstn n G) data after -> length after = 4 ->
  exists m, zlib_inflate (skipn 2 (Ih ++ G)) = Decoded data m /\
            after = firstn 4 (skipn (2 + m) (Ih ++ G)) /\
            Ih ++ firstn n G = firstn (2 + m + 4) (Ih ++ G).
Proof.
  intros Hb (cmf & flg & comp & Heq & _ & Hd) H4.
  assert (Hall : Ih ++ G = ([cmf; flg] ++ comp ++ after) ++ skipn n G).
  { rewrite <- Heq, <- app_assoc, firstn_skipn. reflexivity. }
  rewrite Hall in Hb. rewrite Hall, Heq. clear Hall Heq.
  exists (length comp). set (T := skipn n G) in *.
  change (skipn 2 (([cmf; flg] ++ comp ++ after) ++ T))
    with ((comp ++ after) ++ T).
  change (skipn (2 + length comp) (([cmf; flg] ++ comp ++ after) ++ T))
    with (skipn (length comp) ((comp ++ after) ++ T)).
  change (firstn (2 + length comp + 4) (([cmf; flg] ++ comp ++ after) ++ T))
    with (cmf :: flg :: firstn (length comp + 4) ((comp ++ after) ++ T)).
  change ([cmf; flg] ++ comp ++ after) with (cmf :: flg :: comp ++ after).
  assert (Hb2 : all_bytes ((comp ++ after) ++ T)).
  { change (all_bytes (cmf :: flg :: (comp ++ after) ++ T)) in Hb.
    inversion Hb as [|? ? _ Hb']. now inversion Hb'. }
  split; [|split].
  - apply zlib_inflate_exactly; [exact Hb2|]. split.
    + rewrite !length_app. lia.
    + rewrite <- app_assoc, firstn_app, firstn_all, Nat.sub_diag. simpl.
      now rewrite app_nil_r.
  - rewrite <- app_assoc, skipn_app, skipn_all, Nat.sub_diag.
    change (after = firstn 4 (after ++ T)).
    rewrite <- H4, firstn_app, firstn_all, Nat.sub_diag. simpl.
    now rewrite app_nil_r.
  - do 2 f_equal.
    replace (length comp + 4) with (length (comp ++ after))
      by (rewrite length_app, H4; reflexivity).
    rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
    now rewrite app_nil_r.
Qed.

(** ** What settles obligation 22 *)

(** If the Deflate data of a zlib stream is among the bytes in hand, the
    decoder finds the data in them, and what follows it is known. *)
Lemma data_in_hand (A data after : list Z) :
  all_bytes A -> data_in A data after ->
  exists m, zlib_inflate (skipn 2 A) = Decoded data m /\
            after = skipn (2 + m) A.
Proof.
  intros Hb (cmf & flg & comp & Heq & _ & Hd). subst A.
  exists (length comp).
  change (skipn 2 ([cmf; flg] ++ comp ++ after)) with (comp ++ after).
  change (skipn (2 + length comp) ([cmf; flg] ++ comp ++ after))
    with (skipn (length comp) (comp ++ after)).
  assert (Hb2 : all_bytes (comp ++ after)).
  { change (all_bytes (cmf :: flg :: comp ++ after)) in Hb.
    inversion Hb as [|? ? _ Hb']. now inversion Hb'. }
  split.
  - apply zlib_inflate_exactly; [exact Hb2|]. split.
    + rewrite length_app. lia.
    + rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
      now rewrite app_nil_r.
  - now rewrite skipn_app, skipn_all, Nat.sub_diag.
Qed.
