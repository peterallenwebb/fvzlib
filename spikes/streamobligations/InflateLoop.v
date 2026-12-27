(** * The caller's loop: what follows from the obligations

    A DRAFT.  Proofs, not trusted text.

    The question: do the obligations of [InflateStream.v] say enough for
    a caller's loop to end, and to end right?  The first draft's rules did
    not.  Here it is proven from [meets] alone, with no decoder in hand. *)

From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateZlib ZlibStream.
From fvzlib.format Require Import DeflateDecodeFacts DeflateStreamFacts.
From fvzlib.api Require Uncompress UncompressFacts.
Require Import InflateStream.
Import ListNotations.

(** ** The loop

    [follows inp t]: the calls [t] are those of a loop over the input
    [inp].  At each call the loop

    - gives input that begins where the calls before left off;
    - gives some, while any is left;
    - gives room for at least one byte;
    - uses [Z_NO_FLUSH] or [Z_SYNC_FLUSH];
    - is granted the memory a call asks for, if it asks;
    - and has gone on only because every call before returned [Z_OK].

    So the loop stops at the end, at an error, at [Z_NEED_DICT] and at
    [Z_BUF_ERROR].  It is not the loop of a caller that waits for more
    input to arrive, nor of one that uses [Z_FINISH].

    [follows] says what the calls made so far are.  It does not say that
    the loop makes another: that a next call can always be made is for
    the function of step 4. *)
Definition follows (inp : list Z) (t : list event) : Prop :=
  forall h e rest, t = h ++ e :: rest ->
    let c := fst e in
    (exists n, given c = firstn n (skipn (length (all_used h)) inp)) /\
    (given c = [] -> length inp <= length (all_used h)) /\
    0 < room c /\ how c <> Finish /\
    (asked (snd e) = true -> granted c = true) /\
    (forall e', In e' h -> ret (snd e') = Z_OK).

(** Every call meets the obligations, given the calls before it. *)
Definition steps (k : kind) (t : list event) : Prop :=
  forall h e rest, t = h ++ e :: rest ->
    never_done k h e /\ always_done k h e.

Ltac obl H :=
  destruct H as (O0 & O1u & O1w & O1b & O2 & O3 & O4 & O5 & O6 & O7 & O7r &
                 O7a & O7w & O8 & O9 & O10i & O10o & O10a & O15 & O17 & O24).

(** ** Small facts about lists and histories *)

Lemma all_bytes_firstn (n : nat) (l : list Z) :
  all_bytes l -> all_bytes (firstn n l).
Proof.
  intro H. unfold all_bytes in *. rewrite <- (firstn_skipn n l) in H.
  now apply Forall_app in H.
Qed.

Lemma all_bytes_skipn (n : nat) (l : list Z) :
  all_bytes l -> all_bytes (skipn n l).
Proof.
  intro H. unfold all_bytes in *. rewrite <- (firstn_skipn n l) in H.
  now apply Forall_app in H.
Qed.

Lemma all_used_snoc (h : list event) (e : event) :
  all_used (h ++ [e]) = all_used h ++ taken e.
Proof. unfold all_used. rewrite flat_map_app. simpl. now rewrite app_nil_r. Qed.

Lemma all_written_snoc (h : list event) (e : event) :
  all_written (h ++ [e]) = all_written h ++ written (snd e).
Proof.
  unfold all_written. rewrite flat_map_app. simpl. now rewrite app_nil_r.
Qed.

Lemma steps_front (k : kind) (t t2 : list event) :
  steps k (t ++ t2) -> steps k t.
Proof.
  intros H h e rest ->. apply (H h e (rest ++ t2)).
  now rewrite <- app_assoc.
Qed.

Lemma follows_front (inp : list Z) (t t2 : list event) :
  follows inp (t ++ t2) -> follows inp t.
Proof.
  intros H h e rest ->. apply (H h e (rest ++ t2)).
  now rewrite <- app_assoc.
Qed.

Lemma follows_bytes (inp : list Z) (t : list event) :
  all_bytes inp -> follows inp t ->
  forall e, In e t -> all_bytes (given (fst e)).
Proof.
  intros Hb Hf e Hin. apply in_split in Hin as (h & rest & ->).
  destruct (Hf h e rest eq_refl) as ((n & ->) & _).
  now apply all_bytes_firstn, all_bytes_skipn.
Qed.

Lemma meets_steps (k : kind) (inp : list Z) (t : list event) :
  all_bytes inp -> follows inp t -> meets k t -> steps k t.
Proof.
  intros Hb Hf Hm h e rest Heq. apply (Hm h e rest Heq).
  intros e' Hin. apply (follows_bytes inp t Hb Hf). subst t.
  apply in_app_or in Hin as [Hin | [<- | []]]; apply in_or_app.
  - now left.
  - right. now left.
Qed.

(** ** What follows from the obligations at one call *)

(** A whole stream holds all its data. *)
Lemma whole_all_data (k : kind) (bytes data : list Z) :
  whole k bytes data -> all_data k bytes data.
Proof.
  destruct k; simpl; [|exact (fun H => H)].
  intros (cmf & flg & compressed & trailer & -> & Hh & Hd & _).
  exists trailer, cmf, flg, compressed.
  split; [reflexivity | split; [exact Hh | exact Hd]].
Qed.

(** Obligation 15 of the first text: when a whole zlib stream has been
    used, all its data has been written. *)
Lemma check_after_data (h : list event) (e : event) (data : list Z) :
  never_done Zlib_wrapped h e ->
  whole Zlib_wrapped (all_used (h ++ [e])) data ->
  all_written (h ++ [e]) = data.
Proof.
  intros Hn (cmf & flg & compressed & trailer & HI & Hh & Hd & _ & Hlen & _).
  obl Hn. destruct (O15 eq_refl) as (_ & Hb).
  apply (Hb data trailer).
  - exists cmf, flg, compressed.
    split; [exact HI | split; [exact Hh | exact Hd]].
  - intros ->. discriminate.
Qed.

(** Obligation 12 of the first text: with [Z_NO_FLUSH] or [Z_SYNC_FLUSH],
    a call that returns [Z_BUF_ERROR] was given no input or no room. *)
Lemma buf_error_nothing_to_do (k : kind) (h : list event) (e : event) :
  never_done k h e -> how (fst e) <> Finish ->
  ret (snd e) = Z_BUF_ERROR ->
  (used (snd e) = 0 /\ written (snd e) = []) /\
  (given (fst e) = [] \/ room (fst e) = 0).
Proof.
  intros Hn Hflush H. obl Hn.
  assert (Hnone : used (snd e) = 0 /\ written (snd e) = [])
    by (destruct (how (fst e)); [apply O9, H | apply O9, H | congruence]).
  split; [exact Hnone|]. destruct Hnone as (Hu & Hw).
  destruct (O17 (or_intror H)) as [H' | H'].
  - left. rewrite Hu in H'. now destruct (given (fst e)).
  - right. rewrite Hw in H'. now symmetry.
Qed.

(** Obligations 13 and 16 together, as the first text had 13: if what has
    been used is a whole stream and there is room, the call returns the
    end or writes something. *)
Lemma drains_or_ends (k : kind) (h : list event) (e : event) (data : list Z) :
  never_done k h e -> always_done k h e ->
  (forall e', In e' h -> ~ final (ret (snd e'))) ->
  (asked (snd e) = true -> granted (fst e) = true) ->
  how (fst e) <> Finish ->
  whole k (all_used h) data -> 0 < room (fst e) ->
  ret (snd e) = Z_STREAM_END \/ written (snd e) <> [].
Proof.
  intros Hn Ha Hnf Hg Hflush Hw Hroom.
  destruct (Ha Hnf) as (_ & _ & _ & Hrest). destruct (Hrest Hg) as (H16 & _ & H13).
  destruct (list_eq_dec Z.eq_dec (all_written h) data) as [Heq | Hne].
  - left. apply (H16 0 data).
    + simpl. now rewrite app_nil_r.
    + rewrite Heq. lia.
  - right.
    assert (H13' : forall data, all_data k (all_used h) data ->
                     all_written h <> data -> 0 < room (fst e) ->
                     written (snd e) <> [])
      by (destruct (how (fst e)); [exact H13 | exact H13 | congruence]).
    exact (H13' data (whole_all_data _ _ _ Hw) Hne Hroom).
Qed.

(** What has been used is the beginning of the input. *)
Lemma used_is_beginning (inp : list Z) (t : list event) :
  follows inp t -> exists rest, inp = all_used t ++ rest.
Proof.
  induction t as [|e t IH] using rev_ind; intro Hf.
  - now exists inp.
  - destruct (IH (follows_front _ _ _ Hf)) as (r & Hr).
    destruct (Hf t e [] eq_refl) as ((n & Hg) & _).
    rewrite Hr in Hg. rewrite skipn_app, skipn_all, Nat.sub_diag in Hg.
    simpl in Hg.
    rewrite all_used_snoc. unfold taken. rewrite Hg, firstn_firstn.
    exists (skipn (Nat.min (used (snd e)) n) r).
    now rewrite <- app_assoc, firstn_skipn.
Qed.

(** ** Each call that returns [Z_OK] did some work *)

Lemma ok_calls_work (k : kind) (inp : list Z) (t : list event) :
  steps k t -> follows inp t ->
  (forall e, In e t -> ret (snd e) = Z_OK) ->
  length t <= length (all_used t) + length (all_written t).
Proof.
  induction t as [|e t IH] using rev_ind; intros Hs Hf Hok.
  - simpl. lia.
  - assert (IH' := IH (steps_front _ _ _ Hs) (follows_front _ _ _ Hf)
                      (fun e' H => Hok e' (in_or_app _ _ _ (or_introl H)))).
    destruct (Hs t e [] eq_refl) as (Hn & _). obl Hn.
    destruct (Hf t e [] eq_refl) as (_ & _ & _ & Hflush & _).
    assert (Hret : ret (snd e) = Z_OK) by (apply Hok, in_or_app; right; now left).
    assert (Hwork : 0 < used (snd e) \/ written (snd e) <> []).
    { destruct (how (fst e)); [apply O9, Hret | apply O9, Hret | congruence]. }
    rewrite all_used_snoc, all_written_snoc, !length_app. simpl.
    unfold taken. rewrite firstn_length_le by exact O1u.
    destruct Hwork as [H | H]; [lia|].
    destruct (written (snd e)); [congruence | simpl; lia].
Qed.

(** ** One stream at the beginning *)

Lemma whole_at_start_unique (k : kind) (bytes : list Z) (n n' : nat)
    (data data' : list Z) :
  all_bytes bytes -> n <= length bytes -> n' <= length bytes ->
  whole k (firstn n bytes) data -> whole k (firstn n' bytes) data' ->
  n = n' /\ data = data'.
Proof.
  intros Hb Hn Hn' H H'. destruct k; simpl in *.
  - apply (UncompressFacts.begins_with_unique bytes n n' data data' Hb);
      split; assumption.
  - now apply (zlib_stream_at_start_unique bytes data data' n n').
Qed.

Lemma same_place {A : Type} (a a' b b' : list A) (x y : A) :
  length a = length a' -> a ++ x :: b = a' ++ y :: b' -> x = y.
Proof.
  revert a'. induction a as [|z a IH]; intros [|z' a'] Hl H;
    simpl in *; try discriminate.
  - now inversion H.
  - inversion H. apply (IH a'); [lia | assumption].
Qed.

(** A header says of itself whether it names a dictionary. *)
Lemma header_one_flag (cmf flg : Z) :
  zlib_header cmf flg true -> zlib_header cmf flg false -> False.
Proof.
  intros (_ & _ & c & f & l & _ & _ & (_ & _ & H) & _)
         (_ & _ & c' & f' & l' & _ & _ & (_ & _ & H') & _).
  rewrite H in H'. apply same_place in H'; [discriminate|].
  now rewrite !number_bits_length.
Qed.

Lemma dictionary_begins_no_stream (bytes : list Z) (id : Z) :
  names_dictionary bytes id -> ~ begins Zlib_wrapped bytes.
Proof.
  intros (cmf & flg & dictid & rest & -> & Hh & _)
         (more & data & cmf' & flg' & compressed & trailer & Heq & Hh' & _).
  simpl in Heq. inversion Heq; subst.
  exact (header_one_flag _ _ Hh Hh').
Qed.

(** ** Where a stream begins the input

    [inp] begins with a stream of [N] bytes that stands for [data]. *)
Section Stream.

Variables (k : kind) (inp : list Z) (N : nat) (data : list Z).
Hypothesis Hbytes : all_bytes inp.
Hypothesis HN : N <= length inp.
Hypothesis Hstream : whole k (firstn N inp) data.

(** After any call of the loop, no more than the stream has been used, and
    what is written is the beginning of its data. *)
Lemma within_the_stream (h : list event) (e : event) :
  steps k (h ++ [e]) -> follows inp (h ++ [e]) ->
  exists more rest,
    firstn N inp = all_used (h ++ [e]) ++ more /\
    data = all_written (h ++ [e]) ++ rest.
Proof.
  intros Hs Hf.
  destruct (used_is_beginning _ _ Hf) as (r & Hr).
  destruct (Hs h e [] eq_refl) as (Hn & _). obl Hn.
  set (I := all_used (h ++ [e])) in *.
  assert (Hle : length I <= N).
  { destruct (Nat.le_gt_cases (length I) N) as [H | H]; [exact H|].
    exfalso. assert (N = length I); [|lia].
    apply (O4 N data); [lia|].
    replace (firstn N I) with (firstn N inp); [exact Hstream|].
    rewrite Hr, firstn_app.
    replace (N - length I) with 0 by lia. simpl. now rewrite app_nil_r. }
  assert (Hfirst : firstn N inp = I ++ firstn (N - length I) r).
  { rewrite Hr at 1. rewrite firstn_app. f_equal. now apply firstn_all2. }
  exists (firstn (N - length I) r).
  rewrite Hfirst in Hstream. destruct (O2 _ _ Hstream) as (rest & Hrest).
  now exists rest.
Qed.

(** *** The loop makes at most N + M + 1 calls *)
Theorem loop_calls_stream (t : list event) :
  meets k t -> follows inp t ->
  length t <= N + length data + 1.
Proof.
  intros Hm Hf. assert (Hs := meets_steps _ _ _ Hbytes Hf Hm).
  destruct t as [|e t] using rev_ind; [simpl; lia|]. clear IHt.
  rewrite length_app. simpl.
  assert (Hok : forall e', In e' t -> ret (snd e') = Z_OK)
    by (destruct (Hf t e [] eq_refl) as (_ & _ & _ & _ & _ & H); exact H).
  assert (Hw := ok_calls_work k inp t (steps_front _ _ _ Hs)
                  (follows_front _ _ _ Hf) Hok).
  destruct t as [|e' t] using rev_ind; [simpl; lia|]. clear IHt.
  destruct (within_the_stream t e' (steps_front _ _ _ Hs)
              (follows_front _ _ _ Hf)) as (more & rest & HI & HO).
  apply (f_equal (@length Z)) in HI, HO.
  rewrite length_app in HI, HO. rewrite firstn_length_le in HI by exact HN.
  lia.
Qed.

(** *** And when it stops, it has the stream's data and no more *)
Theorem loop_ends_stream (h : list event) (e : event) :
  meets k (h ++ [e]) -> follows inp (h ++ [e]) ->
  ret (snd e) <> Z_OK ->
  ret (snd e) = Z_STREAM_END /\
  all_written (h ++ [e]) = data /\
  all_used (h ++ [e]) = firstn N inp.
Proof.
  intros Hm Hf Hstop. assert (Hs := meets_steps _ _ _ Hbytes Hf Hm).
  destruct (within_the_stream h e Hs Hf) as (more & rest & HI & HO).
  destruct (used_is_beginning _ _ Hf) as (r & Hr).
  destruct (Hs h e [] eq_refl) as (Hn & Ha). assert (Hn' := Hn). obl Hn.
  destruct (Hf h e [] eq_refl) as (_ & Hsome & Hroom & Hflush & Hgrant & Hok).
  assert (Hnotfinal : forall e', In e' h -> ~ final (ret (snd e'))).
  { intros e' Hin. rewrite (Hok e' Hin).
    unfold final, Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_MEM_ERROR, Z_NEED_DICT.
    lia. }
  assert (Hbegins : begins k (all_used (h ++ [e]))).
  { exists more, data. now rewrite <- HI. }
  assert (Hend : ret (snd e) = Z_STREAM_END).
  { destruct O0 as [H | [H | [H | [H | [H | H]]]]]; try congruence.
    - (* Z_BUF_ERROR *)
      exfalso.
      destruct (buf_error_nothing_to_do k h e Hn' Hflush H) as (Hnone & [Hg | Hz]); [|lia].
      specialize (Hsome Hg).
      assert (Hsame : all_used (h ++ [e]) = all_used h).
      { rewrite all_used_snoc. unfold taken. rewrite Hg.
        rewrite firstn_nil. now rewrite app_nil_r. }
      destruct (used_is_beginning _ _ (follows_front _ _ _ Hf)) as (r' & Hr').
      assert (r' = []).
      { apply (f_equal (@length Z)) in Hr'. rewrite length_app in Hr'.
        destruct r'; [reflexivity | simpl in Hr'; lia]. }
      subst r'. rewrite app_nil_r in Hr'.
      assert (HNall : N = length (all_used (h ++ [e]))).
      { apply (O4 N data).
        - rewrite Hsame, <- Hr'. exact HN.
        - rewrite Hsame, <- Hr'. exact Hstream. }
      assert (Hwhole : whole k (all_used h) data).
      { rewrite <- Hr'. rewrite <- (firstn_all inp).
        rewrite Hsame, <- Hr' in HNall. now rewrite <- HNall. }
      destruct (drains_or_ends k h e data Hn' Ha Hnotfinal Hgrant Hflush Hwhole Hroom) as [H' | H'].
      + rewrite H in H'. discriminate.
      + now apply H', Hnone.
    - (* Z_DATA_ERROR *)
      exfalso. exact (O5 H Hbegins).
    - (* Z_MEM_ERROR *)
      exfalso. destruct (O7 H) as [(Hask & Hno) | (e' & Hin & He')].
      + rewrite (Hgrant Hask) in Hno. discriminate.
      + rewrite (Hok e' Hin) in He'. discriminate.
    - (* Z_NEED_DICT *)
      exfalso. destruct (O6 H) as (-> & _ & Hd).
      exact (dictionary_begins_no_stream _ _ Hd Hbegins). }
  split; [exact Hend|].
  assert (Hwhole := O3 Hend).
  set (I := all_used (h ++ [e])) in *.
  assert (HIlen : length I <= length inp)
    by (rewrite Hr, length_app; lia).
  assert (HIfirst : firstn (length I) inp = I)
    by (rewrite Hr; rewrite firstn_app, firstn_all, Nat.sub_diag;
        simpl; now rewrite app_nil_r).
  rewrite <- HIfirst in Hwhole.
  destruct (whole_at_start_unique k inp N (length I) _ _ Hbytes HN HIlen
              Hstream Hwhole) as (HNI & Hdata).
  split; [now symmetry|]. now rewrite HNI.
Qed.

(** *** So two loops over the same input come to the same end *)
Corollary same_end_however_cut (h h' : list event) (e e' : event) :
  meets k (h ++ [e]) -> follows inp (h ++ [e]) -> ret (snd e) <> Z_OK ->
  meets k (h' ++ [e']) -> follows inp (h' ++ [e']) -> ret (snd e') <> Z_OK ->
  ret (snd e) = ret (snd e') /\
  all_written (h ++ [e]) = all_written (h' ++ [e']) /\
  all_used (h ++ [e]) = all_used (h' ++ [e']).
Proof.
  intros Hm Hf Hs Hm' Hf' Hs'.
  destruct (loop_ends_stream h e Hm Hf Hs) as (-> & -> & ->).
  destruct (loop_ends_stream h' e' Hm' Hf' Hs') as (-> & -> & ->).
  now repeat split.
Qed.

End Stream.

(** ** Any input at all

    The loop makes at most one call for each byte used and each byte
    written, and one. *)
Theorem loop_calls_work (k : kind) (inp : list Z) (t : list event) :
  all_bytes inp -> meets k t -> follows inp t ->
  length t <= length (all_used t) + length (all_written t) + 1.
Proof.
  intros Hbytes Hm Hf. assert (Hs := meets_steps _ _ _ Hbytes Hf Hm).
  destruct t as [|e t] using rev_ind; [simpl; lia|]. clear IHt.
  assert (Hok : forall e', In e' t -> ret (snd e') = Z_OK)
    by (destruct (Hf t e [] eq_refl) as (_ & _ & _ & _ & _ & H); exact H).
  assert (Hw := ok_calls_work k inp t (steps_front _ _ _ Hs)
                  (follows_front _ _ _ Hf) Hok).
  rewrite all_used_snoc, all_written_snoc, !length_app. simpl. lia.
Qed.

(** If no more than 1,032 bytes are written for each byte used, the loop
    makes at most 1033 calls for each byte of input, and one.  The
    premise is [expands_within], which is not established. *)
Theorem loop_calls_any (k : kind) (inp : list Z) (t : list event) :
  all_bytes inp -> meets k t -> follows inp t -> expands_within t ->
  length t <= 1033 * length inp + 1.
Proof.
  intros Hbytes Hm Hf Hx.
  assert (Hw := loop_calls_work k inp t Hbytes Hm Hf).
  destruct t as [|e t] using rev_ind; [simpl; lia|]. clear IHt.
  destruct (used_is_beginning _ _ Hf) as (r & Hr).
  specialize (Hx t e [] eq_refl).
  apply (f_equal (@length Z)) in Hr. rewrite length_app in Hr.
  lia.
Qed.

(** ** The check at the end of a zlib stream

    At the call that returns the end of a zlib stream, what was used is a
    whole stream, what was written is its data, and [adler] is the
    Adler-32 of that data.  It is what the last four bytes of the stream
    hold, by the definition of a stream. *)
Lemma counted_all (t : list event) :
  (forall e, In e t -> ret (snd e) <> Z_MEM_ERROR) -> counted t = t.
Proof.
  induction t as [|x t IH]; intro H; [reflexivity|].
  unfold counted in *. simpl.
  destruct (Z.eqb_spec (ret (snd x)) Z_MEM_ERROR) as [Heq | Hne].
  - exfalso. apply (H x); [now left | exact Heq].
  - simpl. rewrite IH; [reflexivity|]. intros e Hin. apply H. now right.
Qed.

Theorem end_check (h : list event) (e : event) :
  never_done Zlib_wrapped h e -> ret (snd e) = Z_STREAM_END ->
  whole Zlib_wrapped (all_used (h ++ [e])) (all_written (h ++ [e])) /\
  adler (snd e) = adler32 (all_written (h ++ [e])).
Proof.
  intros Hn Hend. obl Hn. split; [exact (O3 Hend)|].
  rewrite (O10a eq_refl ltac:(rewrite Hend; discriminate)).
  rewrite counted_all; [reflexivity|].
  intros x Hin Hx. apply in_app_or in Hin as [Hin | [<- | []]].
  - destruct (O8 x Hin ltac:(right; right; left; exact Hx)) as (Hr & _).
    rewrite Hend, Hx in Hr. discriminate Hr.
  - rewrite Hend in Hx. discriminate Hx.
Qed.
