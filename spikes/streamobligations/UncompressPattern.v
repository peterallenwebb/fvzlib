(** * The loop of uncompr.c, over any decoder that meets the obligations

    A DRAFT.  Proofs, not trusted text.

    The question: do the obligations of [InflateStream.v] say enough for
    [uncompress]?  [uncompress2] is [inflate] called in a loop.  Here the
    loop is run over any calls that meet the obligations, with no decoder
    in hand, and what it gives back is shown to meet the second relation,
    [Uncompress2.v].  The loop itself is written down in
    [Uncompress2Calls.v].

    Two obligations were added because this proof could not be done
    without them: 15 and 16. *)

From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateZlib ZlibStream.
From fvzlib.format Require Import DeflateDecode DeflateZlibFacts ZlibDecode
  ZlibDecodeFacts.
From fvzlib.api Require Uncompress UncompressFacts.
Require Import InflateStream InflateLoop CaseFacts Unread Uncompress2
  Uncompress2Calls.
Import ListNotations.

(** ** Small facts *)

Lemma pattern_front (source : list Z) (room0 : nat) (t t2 : list event) :
  pattern source room0 (t ++ t2) -> pattern source room0 t.
Proof.
  intros H h e rest ->. apply (H h e (rest ++ t2)).
  now rewrite <- app_assoc.
Qed.

Lemma pattern_beginning (source : list Z) (room0 : nat) (t : list event) :
  pattern source room0 t -> exists r, source = all_used t ++ r.
Proof.
  induction t as [|e t IH] using rev_ind; intro Hf.
  - now exists source.
  - destruct (IH (pattern_front _ _ _ _ Hf)) as (r & Hr).
    destruct (Hf t e [] eq_refl) as (Hg & _).
    rewrite Hr in Hg. rewrite skipn_app, skipn_all, Nat.sub_diag in Hg.
    simpl in Hg. rewrite all_used_snoc. unfold taken. rewrite Hg.
    exists (skipn (used (snd e)) r).
    now rewrite <- app_assoc, firstn_skipn.
Qed.

Lemma pattern_steps (k : kind) (source : list Z) (room0 : nat)
    (t : list event) :
  all_bytes source -> pattern source room0 t -> meets k t -> steps k t.
Proof.
  intros Hb Hf Hm h e rest Heq. apply (Hm h e rest Heq).
  intros e' Hin.
  assert (Hin' : In e' t).
  { rewrite Heq. apply in_app_or in Hin as [H | [<- | []]].
    - apply in_or_app. now left.
    - apply in_or_app. right. now left. }
  clear Heq. apply in_split in Hin' as (h' & rest' & ->).
  destruct (Hf h' e' rest' eq_refl) as (-> & _).
  now apply all_bytes_skipn.
Qed.

Lemma firstn_past {A : Type} (a b : list A) (n : nat) :
  length a <= n -> firstn n (a ++ b) = a ++ firstn (n - length a) b.
Proof. intro H. rewrite firstn_app. now rewrite firstn_all2. Qed.

(** A call that did not return [Z_OK] is the last of the loop. *)
Lemma first_alone (source : list Z) (room0 : nat) (e0 : event)
    (rest0 : list event) :
  pattern source room0 (e0 :: rest0) -> ret (snd e0) <> Z_OK -> rest0 = [].
Proof.
  intros Hp Hne. destruct rest0 as [|x r]; [reflexivity|]. exfalso.
  destruct (exists_last (l := x :: r) ltac:(discriminate)) as (r' & y & Hr).
  apply Hne.
  destruct (Hp (e0 :: r') y [] ltac:(simpl; now rewrite Hr))
    as (_ & _ & _ & Hok).
  apply Hok. now left.
Qed.

(** ** The two headers with a result of their own

    The first call has all the source in hand, so obligations 18 and 19
    settle it, and the loop makes no other call. *)
Definition two_headers (source : list Z) (result : Z)
    (dest_len source_len : nat) : Prop :=
  (forall id, names_dictionary (firstn 6 source) id ->
     result = Uncompress.Z_DATA_ERROR /\ source_len = 6 /\ dest_len = 0) /\
  (forall cmf flg rest, source = cmf :: flg :: rest ->
     (forall fdict, ~ zlib_header cmf flg fdict) ->
     result = Uncompress.Z_DATA_ERROR /\ source_len = 2 /\ dest_len = 0).

Theorem pattern_own (source : list Z) (room0 : nat) (t : list event) (z : Z) :
  all_bytes source -> meets Zlib_wrapped t -> pattern source room0 t ->
  t <> [] -> (forall h e, t = h ++ [e] -> z = ret (snd e)) ->
  two_headers source (result_of source t z)
    (length (all_written t)) (length (all_used t)).
Proof.
  intros Hb Hm Hp Hne Hz. assert (Hs := pattern_steps _ _ _ _ Hb Hp Hm).
  destruct t as [|e0 rest0]; [contradiction|].
  destruct (Hs [] e0 rest0 eq_refl) as (_ & Ha).
  destruct (Hp [] e0 rest0 eq_refl) as (Hg & _). simpl in Hg.
  destruct (Ha ltac:(intros ? [])) as (H18 & H19 & _).
  simpl in H18, H19. rewrite Hg in H18, H19.
  split.
  - intros id Hd.
    destruct (H18 eq_refl id Hd) as (Hret & HI & HO & _).
    assert (rest0 = []) by
      (apply (first_alone source room0 e0); [exact Hp | rewrite Hret; discriminate]).
    subst rest0. rewrite (Hz [] e0 eq_refl), Hret.
    split; [reflexivity|]. split; [exact HI | exact (f_equal (@length Z) HO)].
  - intros cmf flg rest Hsrc Hno.
    destruct (H19 eq_refl cmf flg rest Hsrc Hno) as (Hret & HI & HO & _).
    assert (rest0 = []) by
      (apply (first_alone source room0 e0); [exact Hp | rewrite Hret; discriminate]).
    subst rest0. rewrite (Hz [] e0 eq_refl), Hret.
    split; [reflexivity|]. split; [exact HI | exact (f_equal (@length Z) HO)].
Qed.

Lemma pattern_room (k : kind) (source : list Z) (room0 : nat)
    (t : list event) :
  steps k t -> pattern source room0 t -> length (all_written t) <= room0.
Proof.
  induction t as [|e t IH] using rev_ind; intros Hs Hf.
  - simpl. lia.
  - assert (IH' := IH (steps_front _ _ _ Hs) (pattern_front _ _ _ _ Hf)).
    destruct (Hs t e [] eq_refl) as (Hn & _). obl Hn.
    destruct (Hf t e [] eq_refl) as (_ & Hroom & _).
    rewrite all_written_snoc, length_app. lia.
Qed.

(** ** The loop ends

    It makes at most one call for each byte of the source and each byte
    of room, and one more. *)
Lemma pattern_ok_work (k : kind) (source : list Z) (room0 : nat)
    (t : list event) :
  steps k t -> pattern source room0 t ->
  (forall e, In e t -> ret (snd e) = Z_OK) ->
  length t <= length (all_used t) + length (all_written t).
Proof.
  induction t as [|e t IH] using rev_ind; intros Hs Hf Hok.
  - simpl. lia.
  - assert (IH' := IH (steps_front _ _ _ Hs) (pattern_front _ _ _ _ Hf)
                      (fun e' H => Hok e' (in_or_app _ _ _ (or_introl H)))).
    destruct (Hs t e [] eq_refl) as (Hn & _). obl Hn.
    destruct (Hf t e [] eq_refl) as (_ & _ & Hflush & _).
    assert (Hret : ret (snd e) = Z_OK) by (apply Hok, in_or_app; right; now left).
    rewrite Hflush in O9. destruct (proj1 O9 Hret) as [H | H];
      rewrite all_used_snoc, all_written_snoc, !length_app; simpl;
      unfold taken; rewrite firstn_length_le by exact O1u; [lia|].
    destruct (written (snd e)); [congruence | simpl; lia].
Qed.

Theorem pattern_calls (k : kind) (source : list Z) (room0 : nat)
    (t : list event) :
  all_bytes source -> meets k t -> pattern source room0 t ->
  length t <= length source + room0 + 1.
Proof.
  intros Hb Hm Hf. assert (Hs := pattern_steps _ _ _ _ Hb Hf Hm).
  destruct t as [|e t] using rev_ind; [simpl; lia|]. clear IHt.
  rewrite length_app. simpl.
  assert (Hok : forall e', In e' t -> ret (snd e') = Z_OK)
    by (destruct (Hf t e [] eq_refl) as (_ & _ & _ & H); exact H).
  assert (Hw := pattern_ok_work k source room0 t (steps_front _ _ _ Hs)
                  (pattern_front _ _ _ _ Hf) Hok).
  assert (Hroom := pattern_room k source room0 t (steps_front _ _ _ Hs)
                     (pattern_front _ _ _ _ Hf)).
  destruct (pattern_beginning _ _ _ (pattern_front _ _ _ _ Hf)) as (r & Hr).
  apply (f_equal (@length Z)) in Hr. rewrite length_app in Hr. lia.
Qed.

(** ** One run of the loop, to its end *)
Section Run.

Variables (source : list Z) (room0 : nat) (h : list event) (e : event).
Hypothesis Hbytes : all_bytes source.
Hypothesis Hmeets : meets Zlib_wrapped (h ++ [e]).
Hypothesis Hpattern : pattern source room0 (h ++ [e]).
Hypothesis Hstop : ret (snd e) <> Z_OK.

Let I := all_used (h ++ [e]).
Let O := all_written (h ++ [e]).
Let result := result_of source (h ++ [e]) (ret (snd e)).

Lemma run_steps : steps Zlib_wrapped (h ++ [e]).
Proof. exact (pattern_steps _ _ _ _ Hbytes Hpattern Hmeets). Qed.

Lemma run_never : never_done Zlib_wrapped h e.
Proof. exact (proj1 (run_steps h e [] eq_refl)). Qed.

Lemma run_always : always_done Zlib_wrapped h e.
Proof. exact (proj2 (run_steps h e [] eq_refl)). Qed.

Lemma run_beginning : exists r, source = I ++ r.
Proof. exact (pattern_beginning _ _ _ Hpattern). Qed.

Lemma run_ok_before : forall e', In e' h -> ret (snd e') = Z_OK.
Proof. now destruct (Hpattern h e [] eq_refl) as (_ & _ & _ & H). Qed.

Lemma run_not_final_before : forall e', In e' h -> ~ final (ret (snd e')).
Proof.
  intros e' Hin. rewrite (run_ok_before e' Hin).
  unfold final, Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_MEM_ERROR, Z_NEED_DICT.
  lia.
Qed.

Lemma run_I_length : length I <= length source.
Proof. destruct run_beginning as (r & ->). rewrite length_app. lia. Qed.

Lemma run_I_first : firstn (length I) source = I.
Proof.
  destruct run_beginning as (r & Hr). rewrite Hr.
  rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
  now rewrite app_nil_r.
Qed.

(** If the source begins with a stream, no more than it was used, and
    what was written begins its data. *)
Lemma run_within (n : nat) (data : list Z) :
  Uncompress.begins_with source n data ->
  length I <= n /\
  firstn n source = I ++ firstn (n - length I) (skipn (length I) source) /\
  exists rest, data = O ++ rest.
Proof.
  intros (Hn & Hstream). assert (Hnever := run_never). obl Hnever.
  fold I in O2, O4. fold O in O2.
  destruct run_beginning as (r & Hr).
  assert (Hle : length I <= n).
  { destruct (Nat.le_gt_cases (length I) n) as [H | H]; [exact H|].
    exfalso. assert (n = length I); [|lia].
    apply (O4 n data); [lia|].
    replace (firstn n I) with (firstn n source); [exact Hstream|].
    rewrite Hr, firstn_app.
    replace (n - length I) with 0 by lia. simpl. now rewrite app_nil_r. }
  assert (Hfirst : firstn n source =
                   I ++ firstn (n - length I) (skipn (length I) source)).
  { rewrite Hr at 1. rewrite firstn_app. f_equal; [now apply firstn_all2|].
    rewrite Hr at 1. now rewrite skipn_app, skipn_all, Nat.sub_diag. }
  split; [exact Hle|]. split; [exact Hfirst|].
  apply (O2 (firstn (n - length I) (skipn (length I) source)) data).
  simpl. now rewrite <- Hfirst.
Qed.

Lemma run_no_stream :
  ~ begins Zlib_wrapped I -> Uncompress.begins_no_stream source.
Proof.
  intros Hno n data Hb. apply Hno.
  destruct (run_within n data Hb) as (_ & Hfirst & _).
  destruct Hb as (_ & Hstream). rewrite Hfirst in Hstream.
  now exists (firstn (n - length I) (skipn (length I) source)), data.
Qed.

(** *** What the last call returned, and what the loop makes of it *)

(** The last call used nothing and wrote nothing. *)
Lemma run_buf_nothing :
  ret (snd e) = Z_BUF_ERROR ->
  all_used h = I /\ all_written h = O /\
  given (fst e) = skipn (length I) source.
Proof.
  intro H. assert (Hnever := run_never). obl Hnever.
  destruct (Hpattern h e [] eq_refl) as (Hg & _ & Hflush & _).
  rewrite Hflush in O9. destruct (proj2 O9 H) as (Hu & Hw).
  assert (HI : all_used h = I).
  { unfold I. rewrite all_used_snoc. unfold taken. rewrite Hu. simpl.
    now rewrite app_nil_r. }
  assert (HO : all_written h = O).
  { unfold O. rewrite all_written_snoc, Hw. now rewrite app_nil_r. }
  split; [exact HI|]. split; [exact HO|]. now rewrite <- HI.
Qed.

Lemma run_end :
  ret (snd e) = Z_STREAM_END -> Uncompress.begins_with source (length I) O.
Proof.
  intro H. assert (Hnever := run_never). obl Hnever.
  split; [exact run_I_length|]. rewrite run_I_first. exact (O3 H).
Qed.

Lemma run_mem : ret (snd e) = Z_MEM_ERROR -> refused e = true.
Proof.
  intro H. assert (Hnever := run_never). obl Hnever.
  destruct (O7 H) as [(Ha & Hg) | (e' & Hin & He')].
  - unfold refused. now rewrite Ha, Hg.
  - rewrite (run_ok_before e' Hin) in He'. discriminate.
Qed.

(** With [Z_NO_FLUSH], a call given input and room does not return
    [Z_BUF_ERROR].  It was obligation 12 of the first text. *)
Lemma run_ob12 :
  given (fst e) <> [] -> 0 < room (fst e) -> ret (snd e) <> Z_BUF_ERROR.
Proof.
  intros Hg Hr H. destruct (Hpattern h e [] eq_refl) as (_ & _ & Hflush & _).
  destruct (buf_error_nothing_to_do _ h e run_never
              ltac:(rewrite Hflush; discriminate) H) as (_ & [H' | H']);
    [contradiction | lia].
Qed.

(** The data of a stream whose check may be wrong or missing. *)
Lemma run_data_in (cmf flg : Z) (compressed after data : list Z) :
  source = [cmf; flg] ++ compressed ++ after ->
  zlib_header cmf flg false -> zlib_deflate compressed data ->
  (exists rest, data = O ++ rest) /\
  (2 + length compressed < length I -> O = data) /\
  length I <= 2 + length compressed + 4.
Proof.
  intros Hsrc Hh Hd. assert (Hnever := run_never). obl Hnever.
  fold I in O15. fold O in O15.
  destruct (O15 eq_refl) as (H15a & H15b).
  destruct run_beginning as (r & Hr).
  assert (Hpre : exists rest, data = O ++ rest).
  { apply (H15a r data after). exists cmf, flg, compressed.
    split; [now rewrite <- Hr | split; [exact Hh | exact Hd]]. }
  split; [exact Hpre|].
  assert (HI0 := run_I_first). rewrite Hsrc in HI0.
  remember (length I) as n eqn:Hn.
  destruct (Nat.le_gt_cases n (2 + length compressed)) as [Hle | Hgt];
    [split; lia|].
  assert (HI : I = [cmf; flg] ++ compressed ++
                   firstn (n - (2 + length compressed)) after).
  { rewrite <- HI0.
    replace ([cmf; flg] ++ compressed ++ after)
      with (([cmf; flg] ++ compressed) ++ after) by (now rewrite <- app_assoc).
    rewrite firstn_past by (rewrite length_app; simpl; lia).
    rewrite <- app_assoc, length_app. reflexivity. }
  assert (Hdi : data_in I data (firstn (n - (2 + length compressed)) after)).
  { exists cmf, flg, compressed. split; [exact HI | split; [exact Hh | exact Hd]]. }
  destruct (H15b _ _ Hdi) as (Hall & Hfour).
  apply (f_equal (@length Z)) in HI. rewrite <- Hn, !length_app in HI.
  change (length [cmf; flg]) with 2 in HI.
  split; [|lia].
  intros _. apply Hall. intro Hnil. rewrite Hnil in HI.
  change (length (@nil Z)) with 0 in HI. lia.
Qed.

Section Not_refused.

Hypothesis Hgranted : asked (snd e) = true -> granted (fst e) = true.

Lemma run_ob16 :
  forall n data,
    whole Zlib_wrapped (all_used h ++ firstn n (given (fst e))) data ->
    length data <= length (all_written h) + room (fst e) ->
    ret (snd e) = Z_STREAM_END.
Proof.
  destruct (run_always run_not_final_before) as (_ & _ & _ & Hrest).
  exact (proj1 (Hrest Hgranted)).
Qed.

(** A whole wrong check, with room for the data: obligation 21 at the
    last call.  The loop gives each call all that is left of the source
    and of the room, so the check is in hand and there is room. *)
Lemma run_wrong_check (cmf flg : Z) (compressed after rest data : list Z) :
  source = [cmf; flg] ++ compressed ++ after ++ rest ->
  zlib_header cmf flg false -> zlib_deflate compressed data ->
  length after = 4 -> msb_first after <> adler32 data ->
  length data <= room0 ->
  ret (snd e) = Z_DATA_ERROR /\ O = data /\
  length I = 2 + length compressed + 4.
Proof.
  intros Hsrc Hh Hd H4 Hne Hfits.
  destruct (run_data_in cmf flg compressed (after ++ rest) data Hsrc Hh Hd)
    as (_ & _ & HIle).
  destruct (run_always run_not_final_before) as (_ & _ & _ & Hrest).
  destruct (Hrest Hgranted) as (_ & H21 & _).
  destruct (Hpattern h e [] eq_refl) as (Hgiven & Hroom & _).
  destruct (pattern_beginning _ _ _ (pattern_front _ _ _ _ Hpattern))
    as (r & Hr).
  assert (Hg : given (fst e) = r).
  { rewrite Hgiven, Hr, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  set (L := 2 + length compressed + 4) in *.
  assert (HhL : length (all_used h) <= L).
  { unfold I in HIle. rewrite all_used_snoc, length_app in HIle. lia. }
  assert (HL : firstn L source = [cmf; flg] ++ compressed ++ after).
  { rewrite Hsrc.
    replace ([cmf; flg] ++ compressed ++ after ++ rest)
      with (([cmf; flg] ++ compressed ++ after) ++ rest)
      by (now rewrite <- !app_assoc).
    replace L with (length ([cmf; flg] ++ compressed ++ after))
      by (unfold L; rewrite !length_app, H4; simpl; lia).
    rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
    now rewrite app_nil_r. }
  assert (Hfront : all_used h ++ firstn (L - length (all_used h)) r
                   = [cmf; flg] ++ compressed ++ after).
  { rewrite <- HL, Hr, firstn_app, (firstn_all2 (all_used h)) by exact HhL.
    reflexivity. }
  destruct (proj1 (H21 eq_refl) (L - length (all_used h)) data after)
    as (Hret & HO & HI).
  - exists cmf, flg, compressed. rewrite Hg.
    split; [exact Hfront | split; [exact Hh | exact Hd]].
  - exact H4.
  - exact Hne.
  - rewrite Hroom. lia.
  - split; [exact Hret | split; [exact HO|]].
    unfold I. rewrite HI, Hg, Hfront, !length_app, H4. simpl. lia.
Qed.

(** A check that is cut short, with room for the data: obligation 22 at
    the last call.  The loop gives each call all that is left of the
    source and of the room, so the call has all the source in hand.  It
    does not return [Z_OK], being the last, so it returns "no progress"
    with no input left, and the loop answers "bad data". *)
Lemma run_short_check (cmf flg : Z) (compressed after data : list Z) :
  source = [cmf; flg] ++ compressed ++ after ->
  zlib_header cmf flg false -> zlib_deflate compressed data ->
  length after < 4 -> length data <= room0 ->
  result = Uncompress.Z_DATA_ERROR /\ O = data /\ I = source.
Proof.
  intros Hsrc Hh Hd H4 Hfits.
  destruct (run_always run_not_final_before) as (_ & _ & _ & Hrest).
  destruct (Hrest Hgranted) as (_ & H21 & _).
  destruct (Hpattern h e [] eq_refl) as (Hgiven & Hroom & _).
  destruct (pattern_beginning _ _ _ (pattern_front _ _ _ _ Hpattern))
    as (r & Hr).
  assert (Hg : all_used h ++ given (fst e) = source).
  { rewrite Hgiven, Hr, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (proj2 (H21 eq_refl) data after) as (HI & HO & Hret).
  - rewrite Hg. exists cmf, flg, compressed.
    split; [exact Hsrc | split; [exact Hh | exact Hd]].
  - exact H4.
  - rewrite Hroom. lia.
  - rewrite Hg in HI. split; [|split; [exact HO | exact HI]].
    destruct Hret as [Hok | Hbuf]; [contradiction (Hstop Hok)|].
    unfold result, result_of. rewrite Hbuf, HI, Nat.eqb_refl. reflexivity.
Qed.

(** No progress, and input left: the destination is full. *)
Lemma run_buf_full :
  ret (snd e) = Z_BUF_ERROR -> length I <> length source ->
  length O = room0.
Proof.
  intros H Hleft. destruct (run_buf_nothing H) as (HI & HO & Hg).
  assert (Hroom := pattern_room _ _ _ _ run_steps Hpattern). fold O in Hroom.
  destruct (Hpattern h e [] eq_refl) as (_ & Hr & _).
  destruct (Nat.eq_dec (room (fst e)) 0) as [Hz | Hnz].
  - rewrite HO in Hr. lia.
  - exfalso. apply (run_ob12); [|lia|exact H].
    rewrite Hg. destruct run_beginning as (r & Hsrc).
    rewrite Hsrc at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. simpl.
    intro Hnil. subst r. rewrite app_nil_r in Hsrc.
    now rewrite <- Hsrc in Hleft.
Qed.

(** No progress, and no input left: the source is incomplete.  This is
    where obligations 15 and 16 are needed. *)
Lemma run_buf_incomplete :
  ret (snd e) = Z_BUF_ERROR -> length I = length source ->
  Uncompress.begins_no_stream source.
Proof.
  intros H Hall n data Hb.
  destruct (run_buf_nothing H) as (HI & HO & Hg).
  destruct (run_within n data Hb) as (Hle & Hfirst & _).
  assert (Hn : n = length I) by (destruct Hb as (Hn & _); lia).
  destruct Hb as (_ & Hstream).
  rewrite Hn, run_I_first in Hstream.
  assert (HOdata : O = data)
    by exact (check_after_data h e data run_never Hstream).
  assert (Hend : ret (snd e) = Z_STREAM_END).
  { apply (run_ob16 0 data).
    - simpl. rewrite app_nil_r, HI. exact Hstream.
    - rewrite HO, HOdata. lia. }
  rewrite H in Hend. discriminate.
Qed.

(** A stream at the beginning and room for its data: the end. *)
Lemma run_complete (n : nat) (data : list Z) :
  Uncompress.begins_with source n data -> length data <= room0 ->
  ret (snd e) = Z_BUF_ERROR -> length I <> length source -> False.
Proof.
  intros Hb Hfits H Hleft.
  destruct (run_buf_nothing H) as (HI & HO & Hg).
  destruct (run_within n data Hb) as (Hle & Hfirst & (rest & Hrest)).
  assert (Hfull := run_buf_full H Hleft).
  assert (Hdata : O = data).
  { apply (f_equal (@length Z)) in Hrest as Hlen. rewrite length_app in Hlen.
    destruct rest; [now rewrite app_nil_r in Hrest | simpl in Hlen; lia]. }
  destruct Hb as (_ & Hstream).
  assert (Hend : ret (snd e) = Z_STREAM_END).
  { apply (run_ob16 (n - length I) data).
    - rewrite HI, Hg, <- Hfirst. exact Hstream.
    - rewrite HO, Hdata. lia. }
  rewrite H in Hend. discriminate.
Qed.

End Not_refused.

(** *** The five ways the loop can end *)
Lemma run_cases :
  (ret (snd e) = Z_STREAM_END /\ result = Uncompress.Z_OK) \/
  ((ret (snd e) = Z_DATA_ERROR \/ ret (snd e) = Z_NEED_DICT) /\
   result = Uncompress.Z_DATA_ERROR) \/
  (ret (snd e) = Z_BUF_ERROR /\ length I = length source /\
   result = Uncompress.Z_DATA_ERROR) \/
  (ret (snd e) = Z_BUF_ERROR /\ length I <> length source /\
   result = Uncompress.Z_BUF_ERROR) \/
  (ret (snd e) = Z_MEM_ERROR /\ result = Uncompress.Z_MEM_ERROR).
Proof.
  assert (Hnever := run_never). obl Hnever.
  unfold result, result_of. fold I.
  destruct O0 as [H | [H | [H | [H | [H | H]]]]]; [congruence | | | | |];
    rewrite H.
  - destruct (Nat.eqb_spec (length I) (length source)) as [Heq | Hne].
    + right. right. left. now repeat split.
    + right. right. right. left. now repeat split.
  - left. now split.
  - right. left. split; [now left | reflexivity].
  - right. right. right. right. now split.
  - right. left. split; [now right | reflexivity].
Qed.

(** "Buffer error" needs more room, whatever comes after the bytes
    used: by obligation 24, the last call has read as far as a byte
    that it must write. *)
Lemma run_buf_more :
  result = Uncompress.Z_BUF_ERROR ->
  forall more data,
    zlib_1_4_stream (firstn (length I) source ++ more) data ->
    room0 < length data.
Proof.
  intros B more data W.
  destruct run_cases as
    [[_ R] | [[_ R] | [[_ [_ R]] | [[R [L _]] | [_ R]]]]];
    try (rewrite R in B; discriminate).
  rewrite run_I_first in W.
  rewrite <- (run_buf_full R L).
  assert (Hn := run_never).
  refine (not_all_written _ _ _ Hn (or_intror R) _ _ _ W).
  obl Hn.
  destruct (Hpattern h e [] eq_refl) as (G & _ & F & _).
  rewrite F in O9. destruct (proj2 O9 R) as [U _].
  rewrite U, G, length_skipn.
  unfold I in L. rewrite all_used_snoc in L. unfold taken in L.
  rewrite U, length_app in L. cbn in L.
  assert (Hle := run_I_length).
  unfold I in Hle. rewrite all_used_snoc, length_app in Hle. lia.
Qed.

(** *** What the loop gives back

    The destination on exit begins with what was written. *)
Variable dest : list Z.
Hypothesis Hdest : firstn (length O) dest = O.
Hypothesis Hdest_len : length O <= length dest.

Theorem run_set_up : set_up source room0 dest (length O) (length I).
Proof.
  split; [exact run_I_length|].
  split; [exact (pattern_room _ _ _ _ run_steps Hpattern)|].
  split; [exact Hdest_len|].
  split.
  - intros n data Hb. destruct (run_within n data Hb) as (Hle & _ & Hrest).
    split; [exact Hle|]. now rewrite Hdest.
  - intros cmf flg compressed after data Hsrc Hh Hd. rewrite Hdest.
    exact (run_data_in cmf flg compressed after data Hsrc Hh Hd).
Qed.

Theorem run_refused : refused e = true -> result = Uncompress.Z_MEM_ERROR.
Proof.
  unfold refused. intro Hr. apply andb_prop in Hr as (Hasked & Hno).
  apply negb_true_iff in Hno.
  assert (Hnever := run_never). obl Hnever.
  unfold result, result_of. rewrite (O7r Hasked Hno). reflexivity.
Qed.

(** A call that asked for memory wrote something. *)
Lemma run_refused_wrote : refused e = true -> 0 < length O.
Proof.
  unfold refused. intro Hr. apply andb_prop in Hr as (Hasked & _).
  assert (Hnever := run_never). obl Hnever.
  unfold O. rewrite all_written_snoc, length_app.
  destruct (written (snd e)); [now contradiction (O7w Hasked) | simpl; lia].
Qed.

Theorem run_with_memory :
  (asked (snd e) = true -> granted (fst e) = true) ->
  with_memory source room0 result dest (length O) (length I).
Proof.
  intro Hgranted.
  assert (Hnot : refused e <> true).
  { unfold refused. intro Hr. apply andb_prop in Hr as (Ha & Hg).
    rewrite (Hgranted Ha) in Hg. discriminate. }
  assert (Hdata : result = Uncompress.Z_DATA_ERROR ->
                  Uncompress.begins_no_stream source).
  { intro Hr.
    destruct run_cases as [(_ & H) | [(Hret & _) | [(Hret & Hall & _) |
                          [(_ & _ & H) | (_ & H)]]]];
      try (rewrite H in Hr; discriminate).
    - assert (Hnever := run_never). obl Hnever. fold I in O5, O6.
      apply run_no_stream. destruct Hret as [Hret | Hret].
      + exact (O5 Hret).
      + destruct (O6 Hret) as (_ & _ & Hd).
        exact (dictionary_begins_no_stream _ _ Hd).
    - exact (run_buf_incomplete Hgranted Hret Hall). }
  split; [|split; [|split; [|split; [exact Hdata | split; [|split; [|split]]]]]].
  - destruct run_cases as [(_ & H) | [(_ & H) | [(_ & _ & H) |
                          [(_ & _ & H) | (Hret & _)]]]]; auto.
    exfalso. exact (Hnot (run_mem Hret)).
  - intro Hr.
    destruct run_cases as [(Hret & _) | [(_ & H) | [(_ & _ & H) |
                          [(_ & _ & H) | (_ & H)]]]];
      try (rewrite H in Hr; discriminate).
    rewrite Hdest. exact (run_end Hret).
  - intro Hr.
    destruct run_cases as [(_ & H) | [(_ & H) | [(_ & _ & H) |
                          [(Hret & Hleft & _) | (_ & H)]]]];
      try (rewrite H in Hr; discriminate).
    split; [exact (run_buf_full Hret Hleft)|].
    assert (H := run_I_length). lia.
  - intros n data Hb.
    destruct run_cases as [(Hret & Hres) | [(_ & Hres) | [(_ & _ & Hres) |
                          [(Hret & Hleft & Hres) | (Hret & _)]]]].
    + split; [intros _; exact Hres|]. intro Hsmall. exfalso.
      destruct (UncompressFacts.begins_with_unique source _ _ _ _ Hbytes
                  (run_end Hret) Hb) as (_ & HOdata).
      assert (Hroom := pattern_room _ _ _ _ run_steps Hpattern).
      fold O in Hroom. rewrite HOdata in Hroom. lia.
    + exfalso. exact (Hdata Hres n data Hb).
    + exfalso. exact (Hdata Hres n data Hb).
    + split; [|intros _; exact Hres]. intro Hfits. exfalso.
      exact (run_complete Hgranted n data Hb Hfits Hret Hleft).
    + exfalso. exact (Hnot (run_mem Hret)).
  - intros cmf flg compressed after rest data Hsrc Hh Hd H4 Hne Hfits.
    destruct (run_wrong_check Hgranted cmf flg compressed after rest data
                Hsrc Hh Hd H4 Hne Hfits) as (Hret & HO & HI).
    split; [|split; [rewrite Hdest; exact HO | exact HI]].
    unfold result, result_of. rewrite Hret. reflexivity.
  - intros cmf flg compressed after data Hsrc Hh Hd H4 Hfits.
    destruct (run_short_check Hgranted cmf flg compressed after data
                Hsrc Hh Hd H4 Hfits) as (Hret & HO & HI).
    split; [exact Hret|]. fold I. fold O. rewrite HI, HO.
    split; [reflexivity | split; [reflexivity|]].
    rewrite <- HO. exact Hdest.
  - exact run_buf_more.
Qed.

End Run.

(** The loop of [uncompr.c]: "buffer error" needs more room, whatever
    comes after the bytes used. *)
Theorem buffer_error_needs_more (source : list Z) (cap : nat)
    (h : list event) (e : event) :
  all_bytes source -> meets Zlib_wrapped (h ++ [e]) ->
  pattern source cap (h ++ [e]) -> ret (snd e) <> Z_OK ->
  result_of source (h ++ [e]) (ret (snd e)) = Uncompress.Z_BUF_ERROR ->
  forall more data,
    zlib_1_4_stream
      (firstn (length (all_used (h ++ [e]))) source ++ more) data ->
    cap < length data.
Proof.
  intros Hb Hm Hp Hs. exact (run_buf_more source cap h e Hb Hm Hp Hs).
Qed.

(** The same of a call of [uncompress2]. *)
Theorem calls_buffer_error_needs_more (source : list Z) (cap : nat)
    (l : life) (result : Z) (dest : list Z) (dl sl : nat) :
  all_bytes source -> lives Zlib_wrapped l ->
  uncompress2_calls source cap l result dest dl sl ->
  result = Uncompress.Z_BUF_ERROR ->
  forall more data,
    zlib_1_4_stream (firstn sl source ++ more) data -> cap < length data.
Proof.
  intros Hb Hl Hc R. unfold lives in Hl. unfold uncompress2_calls in Hc.
  destruct (state_granted l).
  - destruct Hl as (_ & Hm & _).
    destruct Hc as (h & e & E & Hp & Stop & -> & -> & -> & _).
    rewrite E in *.
    exact (buffer_error_needs_more source cap h e Hb Hm Hp Stop R).
  - destruct Hc as (Hr & _). rewrite Hr in R. discriminate R.
Qed.

(** ** A source that is short

    No more than two bytes, or part of a header that names a dictionary.
    The loop answers "bad data" with all the source used and nothing
    written, whatever the room and whatever the allocator answered
    after the stream was set up.  The collaborator's proof, of
    2026-12-26.  It rests on obligations 2, 19, 20 and 23, and on none
    that came after them. *)
Lemma header_can_end_empty (cmf flg : Z) : zlib_header cmf flg false ->
  whole Zlib_wrapped ([cmf; flg] ++ [3; 0; 0; 0; 0; 1]%Z) [].
Proof.
  intro H. exists cmf, flg, [3; 0]%Z, [0; 0; 0; 1]%Z.
  split; [reflexivity|]. split; [assumption|].
  split; [apply (decoded_is_whole Raw);
          [repeat (apply Forall_cons; [unfold is_byte; lia|]); apply Forall_nil
          | vm_compute; reflexivity]|].
  split; [repeat (apply Forall_cons; [unfold is_byte; lia|]); apply Forall_nil|].
  split; reflexivity.
Qed.

Theorem short_result source cap l result dest dl sl :
  all_bytes source -> (length source <= 2 \/ part_of_header source) ->
  lives Zlib_wrapped l -> state_granted l = true ->
  uncompress2_calls source cap l result dest dl sl ->
  result = Uncompress.Z_DATA_ERROR /\ sl = length source /\ dl = 0.
Proof.
  intros Hb Hshort Hl Hstate Hc.
  unfold lives in Hl. unfold uncompress2_calls in Hc.
  rewrite Hstate in Hl, Hc.
  destruct Hl as (_ & Hm & _).
  destruct Hc as (h & e & E & Hp & Stop & -> & -> & -> & _).
  rewrite E in *.
  assert (A : all_used h ++ given (fst e) = source).
  { destruct (pattern_beginning _ _ _ (pattern_front _ _ _ _ Hp)) as [r Er].
    rewrite (proj1 (Hp h e [] eq_refl)).
    rewrite Er, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  pose proof (run_never source cap h e Hb Hm Hp) as N.
  destruct (run_always source cap h e Hb Hm Hp
      (run_not_final_before _ _ _ _ Hp)) as (_ & H19 & H20 & _).
  destruct (H20 eq_refl) as [P T]. rewrite A in P, T, H19.
  assert (Part : part_of_header source ->
    length (all_used (h ++ [e])) = length source /\ all_written (h ++ [e]) = []).
  { intro H. destruct (P H) as [U [O _]]. split; [|assumption].
    rewrite all_used_snoc. unfold taken. now rewrite U, firstn_all, A. }
  assert (Q : length (all_used (h ++ [e])) = length source /\
              all_written (h ++ [e]) = []).
  { destruct Hshort as [Hlen | H]; [|exact (Part H)].
    destruct source as [|c [|f [|d r]]].
    - apply Part. left. simpl. lia.
    - apply Part. left. simpl. lia.
    - assert (L : length (all_used (h ++ [e])) = length [c;f]).
      { pose proof (run_I_length _ _ _ _ Hb Hp). specialize (T (le_n 2)).
        change (length [c;f]) with 2 in *. lia. }
      split; [exact L|].
      inversion Hb as [|? ? C F]; subst. inversion F as [|? ? D _]; subst.
      assert (Hiff := fun b => header_ok_iff c f b C D).
      destruct (header_ok c f) eqn:Ok.
      + destruct (fdict_set f) eqn:Flag.
        * refine (proj2 (Part _)). right. split; [simpl; lia|].
          exists c, f, []. split; [reflexivity|].
          apply Hiff. auto.
        * assert (HH : zlib_header c f false) by (apply Hiff; auto).
          pose proof (run_I_first _ _ _ _ Hp) as Ieq.
          rewrite L, firstn_all in Ieq. obl N. rewrite <- Ieq in O2.
          destruct (O2 _ _ (header_can_end_empty _ _ HH)) as [r Hr].
          symmetry in Hr. now apply app_eq_nil in Hr as [-> _].
      + assert (Hbad : forall b, ~ zlib_header c f b).
        { intros b H. apply Hiff in H. intuition discriminate. }
        exact (proj1 (proj2 (proj2 (H19 eq_refl c f [] eq_refl Hbad)))).
    - simpl in Hlen. lia. }
  destruct Q as [L O]. split; [|split; [assumption | now rewrite O]].
  destruct (run_cases source cap h e Hb Hm Hp Stop) as
    [[R _] | [[_ R] | [[_ [_ R]] | [[_ [D _]] | [R _]]]]]; try exact R.
  - destruct (run_end _ _ _ _ Hb Hm Hp R) as
        [_ (c & f & comp & tr & Eq & _ & _ & _ & Len & _)].
    rewrite L, firstn_all in Eq.
    apply (f_equal (@length Z)) in Eq. rewrite !length_app, Len in Eq.
    change (length [c;f]) with 2 in Eq.
    destruct Hshort as [? | [? | [? _]]]; lia.
  - contradiction.
  - pose proof (run_mem _ _ _ _ Hb Hm Hp R) as Href.
    pose proof (run_refused_wrote _ _ _ _ Hb Hm Hp Stop _ (le_n _) Href) as W.
    rewrite O in W. inversion W.
Qed.

(** ** The call of uncompress2

    Whatever is [uncompress2_calls] of a stream that [lives] meets the
    second relation, with the allocator's part read off the life. *)
Theorem calls_strong (source : list Z) (room : nat) (l : life)
    (result : Z) (dest : list Z) (dest_len source_len : nat) :
  lives Zlib_wrapped l ->
  uncompress2_calls source room l result dest dest_len source_len ->
  uncompress2_strong source room (memory_of l) result dest dest_len
    source_len.
Proof.
  intros Hl Hc Hb.
  assert (Hshort : state_granted l = true ->
            length source <= 2 \/ part_of_header source ->
            result = Uncompress.Z_DATA_ERROR /\ source_len = length source /\
            dest_len = 0).
  { intros Hst Hs0. exact (short_result _ _ _ _ _ _ _ Hb Hs0 Hl Hst Hc). }
  unfold lives in Hl. unfold uncompress2_calls in Hc.
  unfold memory_of. destruct (state_granted l); [|exact Hc].
  specialize (Hshort eq_refl).
  destruct Hl as (_ & Hm & _).
  destruct Hc as (h & e & Ht & Hp & Hstop & -> & -> & -> & Hdest).
  rewrite Ht in *.
  assert (Hdl : length (all_written (h ++ [e])) <= length dest).
  { apply (f_equal (@length Z)) in Hdest. rewrite length_firstn in Hdest. lia. }
  assert (Hsu := run_set_up source room h e Hb Hm Hp Hstop dest Hdest Hdl).
  assert (Hown : own_results source (result_of source (h ++ [e]) (ret (snd e)))
                   (length (all_written (h ++ [e])))
                   (length (all_used (h ++ [e])))).
  { assert (Htwo : two_headers source
                     (result_of source (h ++ [e]) (ret (snd e)))
                     (length (all_written (h ++ [e])))
                     (length (all_used (h ++ [e])))).
    { apply (pattern_own source room); try assumption.
      - intro H. symmetry in H. now apply app_cons_not_nil in H.
      - intros h' e' H. apply app_inj_tail in H as (_ & ->). reflexivity. }
    destruct Htwo as [H6 H2]. split; [exact H6|]. split; [exact H2|].
    intros [Hlen | Hpart]; apply Hshort; [left; exact Hlen|].
    right. right. exact Hpart. }
  assert (Hs := pattern_steps _ _ _ _ Hb Hp Hm).
  destruct (existsb refused (h ++ [e])) eqn:Hex.
  - (* a call was refused: it is the last *)
    assert (Hlast : refused e = true).
    { apply existsb_exists in Hex as (x & Hin & Hx).
      apply in_app_or in Hin as [Hin | [<- | []]]; [exfalso | exact Hx].
      destruct (Hp h e [] eq_refl) as (_ & _ & _ & Hok).
      specialize (Hok x Hin).
      apply in_split in Hin as (h1 & h2 & ->).
      destruct (Hs h1 x (h2 ++ [e]) ltac:(now rewrite <- app_assoc))
        as (Hn & _).
      obl Hn. unfold refused in Hx. apply andb_prop in Hx as (Ha & Hg).
      apply negb_true_iff in Hg. rewrite (O7r Ha Hg) in Hok.
      discriminate Hok. }
    split; [apply (run_refused source room h e); assumption|].
    split; [apply (run_refused_wrote source room h e) with (dest := dest);
            assumption|].
    split; [exact Hsu | exact Hown].
  - split; [exact Hsu|]. split; [|exact Hown].
    apply (run_with_memory source room h e Hb Hm Hp Hstop dest Hdest Hdl).
    intro Ha. destruct (granted (fst e)) eqn:Hg; [reflexivity|].
    assert (Hr : refused e = true) by (unfold refused; now rewrite Ha, Hg).
    rewrite (proj2 (existsb_exists refused (h ++ [e]))) in Hex;
      [discriminate|].
    exists e. split; [apply in_or_app; right; now left | exact Hr].
Qed.

(** ** The second relation is at least the first

    Whatever meets [uncompress2_strong] meets [uncompress2_spec] of
    [Uncompress.v].  This does not use the two headers' own results. *)
Theorem strong_is_stronger (source : list Z) (room : nat) (m : memory)
    (result : Z) (dest : list Z) (dest_len source_len : nat) :
  uncompress2_strong source room m result dest dest_len source_len ->
  Uncompress.uncompress2_spec source room result dest dest_len source_len.
Proof.
  intro H.
  assert (Hmem : all_bytes source -> m <> Granted ->
                 result = Uncompress.Z_MEM_ERROR).
  { intros Hb Hm. specialize (H Hb). destruct m; [congruence | apply H | apply H]. }
  assert (Hgood : all_bytes source -> m = Granted ->
            (source_len <= length source /\ dest_len <= room /\
             dest_len <= length dest /\
             (forall used data, Uncompress.begins_with source used data ->
                source_len <= used /\
                exists rest, data = firstn dest_len dest ++ rest)) /\
            with_memory source room result dest dest_len source_len).
  { intros Hb ->. destruct (H Hb) as ((H1 & H2 & H3 & H4 & _) & Hw & _).
    split; [|exact Hw]. split; [exact H1|]. split; [exact H2|].
    split; [exact H3 | exact H4]. }
  assert (Hdec : m = Granted \/ m <> Granted)
    by (destruct m; [now left | right; discriminate | right; discriminate]).
  split.
  - intro Hb. destruct Hdec as [Hm | Hm]; [|left; exact (Hmem Hb Hm)].
    right. destruct (Hgood Hb Hm) as ((_ & _ & Hdl & Hin) &
                                     (Hcodes & Hok & Hbuf & _ & Hcomplete & _)).
    split.
    + intros used data Hbw. destruct (Hcomplete used data Hbw) as (Hfits & Hnot).
      split.
      * intro Hle. specialize (Hfits Hle). split; [exact Hfits|].
        destruct (UncompressFacts.begins_with_unique source _ _ _ _ Hb
                    (Hok Hfits) Hbw) as (_ & Hd).
        split; [|exact Hd]. rewrite <- Hd. now rewrite firstn_length_le.
      * intro Hlt. specialize (Hnot Hlt). split; [exact Hnot|].
        destruct (Hbuf Hnot) as (Hfull & _). subst dest_len.
        destruct (Hin used data Hbw) as (_ & rest & ->).
        rewrite firstn_app, firstn_firstn, Nat.min_id.
        rewrite firstn_length_le by exact Hdl.
        rewrite Nat.sub_diag. simpl. now rewrite app_nil_r.
    + intro Hno. destruct Hcodes as [Hr | [Hr | Hr]]; [|now left | now right].
      exfalso. exact (Hno _ _ (Hok Hr)).
  - intros Hb Hr used data Hbw.
    destruct Hdec as [Hm | Hm];
      [|rewrite (Hmem Hb Hm) in Hr; discriminate].
    destruct (Hgood Hb Hm) as (_ & (_ & Hok & _)).
    now destruct (UncompressFacts.begins_with_unique source _ _ _ _ Hb
                    (Hok Hr) Hbw).
Qed.
