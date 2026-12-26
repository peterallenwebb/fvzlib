(** * Less room than the data: what [uncompress2] answers

    The collaborator's, from the review of the branch of 2026-12-26, as
    it was given.  It answers a question the design left to the owner.

    A run of the loop of [uncompress2] that has ended, on a stream that
    lives, with bytes for input and every request for memory granted.
    The source is a header that names no dictionary, then the Deflate
    data whole, then anything at all where the check goes.  The room is
    less than the data.  Then:

    - no byte after the Deflate data has been used;
    - the answer is "bad data" if all the source was used, and "buffer
      error" otherwise;
    - so with even one byte after the data, be it of a wrong check or
      part of one, the answer is "buffer error".

    Why.  Obligation 15 keeps the check from being reached while data
    waits for room.  So the bytes used can be made a whole stream with a
    right check after them, and a call that answered "bad data" would
    break obligation 5.  The loop turns "buffer error" into "bad data"
    when it has no input left.

    It is of the run tied to the calls, [uncompress2_calls].  The
    relation that stands alone says less.

    Nothing is assumed of the bytes where the check goes. *)
From Stdlib Require Import ZArith List Bool Lia.
From fvzlib.format Require Import Bytes Adler32 Adler32Facts Deflate DeflateZlib ZlibStream.
From fvzlib.api Require Uncompress.
Require Import InflateStream InflateLoop Uncompress2 Uncompress2Calls UncompressPattern CaseFacts.
Import ListNotations.

Lemma make_check d :
  exists trailer, all_bytes trailer /\ length trailer = 4 /\
                  msb_first trailer = adler32 d.
Proof.
  pose proof (adler32_range d) as B.
  set (x := adler32 d) in *.
  set (a := (x / 256)%Z).
  set (b := (a / 256)%Z).
  set (c := (b / 256)%Z).
  exists [c; (b mod 256)%Z; (a mod 256)%Z; (x mod 256)%Z].
  pose proof (Z.div_mod x 256 ltac:(lia)) as Ex.
  pose proof (Z.div_mod a 256 ltac:(lia)) as Ea.
  pose proof (Z.div_mod b 256 ltac:(lia)) as Eb.
  pose proof (Z.mod_pos_bound x 256 ltac:(lia)) as Mx.
  pose proof (Z.mod_pos_bound a 256 ltac:(lia)) as Ma.
  pose proof (Z.mod_pos_bound b 256 ltac:(lia)) as Mb.
  fold a in Ex. fold b in Ea. fold c in Eb.
  split.
  - unfold all_bytes. repeat constructor; unfold is_byte; lia.
  - split; [reflexivity|]. cbn [msb_first fold_left]. lia.
Qed.

Lemma short_run source cap h e cmf flg compressed after data :
  all_bytes source ->
  meets Zlib_wrapped (h ++ [e]) ->
  pattern source cap (h ++ [e]) ->
  ret (snd e) <> Z_OK ->
  refused e = false ->
  source = [cmf; flg] ++ compressed ++ after ->
  zlib_header cmf flg false -> zlib_deflate compressed data ->
  cap < length data ->
  length (all_used (h ++ [e])) <= 2 + length compressed /\
  ret (snd e) = Z_BUF_ERROR.
Proof.
  intros Hb Hm Hp Hstop Hg Hsrc Hh Hd Hsmall.
  pose proof (pattern_steps _ _ _ _ Hb Hp Hm) as S.
  pose proof (pattern_room _ _ _ _ S Hp) as Bound.
  destruct (run_data_in _ _ _ _ Hb Hm Hp Hstop _ _ _ _ _ Hsrc Hh Hd)
    as (_ & All & _).
  assert (Le : length (all_used (h ++ [e])) <= 2 + length compressed).
  { destruct (Nat.le_gt_cases (length (all_used (h ++ [e]))) (2 + length compressed));
      [assumption|]. rewrite All in Bound by lia. lia. }
  split; [exact Le|].
  (* Repair the trailer without changing any consumed byte. *)
  destruct (make_check data) as [tr [Bt [Lt Et]]].
  set (body := [cmf; flg] ++ compressed).
  assert (Good : whole Zlib_wrapped (body ++ tr) data).
  { exists cmf, flg, compressed, tr. split; [unfold body; now rewrite app_assoc|].
    exact (conj Hh (conj Hd (conj Bt (conj Lt Et)))). }
  set (i := all_used (h ++ [e])).
  fold i in Le.
  assert (Blen : length body = 2 + length compressed) by reflexivity.
  assert (Pre : firstn (length i) (body ++ tr) = i).
  { pose proof (run_I_first _ _ _ _ Hp) as Hi. fold i in Hi.
    rewrite Hsrc, app_assoc in Hi. fold body in Hi.
    rewrite firstn_app in Hi. replace (length i - length body) with 0 in Hi by lia.
    rewrite firstn_app. replace (length i - length body) with 0 by lia.
    exact Hi. }
  assert (Ext : begins Zlib_wrapped i).
  { exists (skipn (length i) (body ++ tr)), data.
    rewrite <- Pre at 1. now rewrite firstn_skipn. }
  pose proof (proj1 (S h e [] eq_refl)) as H. obl H.
  destruct O0 as [Ok|[Buf|[End|[Bad|[Mem|Dict]]]]]; try congruence; exfalso.
  - pose proof (O3 End) as Ended.
    assert (W : whole Zlib_wrapped (firstn (length i) (body ++ tr)) (all_written (h ++ [e])))
      by (rewrite Pre; exact Ended).
    destruct (whole_at_start_unique _ (body ++ tr) (length i) (length (body ++ tr))
          _ data (whole_all_bytes _ _ _ Good) ltac:(rewrite length_app; lia)
          (Nat.le_refl _) W ltac:(now rewrite firstn_all)) as [_ E].
    rewrite E in Bound. lia.
  - exact (O5 Bad Ext).
  - rewrite (run_mem _ _ _ _ Hb Hm Hp Mem) in Hg. discriminate.
  - destruct (O6 Dict) as (_ & _ & Name).
    exact (dictionary_begins_no_stream _ _ Name Ext).
Qed.

Theorem too_little_room source cap l result dest dl sl cmf flg compressed after data :
  all_bytes source -> lives Zlib_wrapped l -> memory_of l = Granted ->
  uncompress2_calls source cap l result dest dl sl ->
  source = [cmf; flg] ++ compressed ++ after ->
  zlib_header cmf flg false -> zlib_deflate compressed data ->
  cap < length data ->
  sl <= 2 + length compressed /\
  result = (if sl =? length source then Z_DATA_ERROR else Z_BUF_ERROR) /\
  (after <> [] -> result = Z_BUF_ERROR).
Proof.
  intros Hb Hl Hg Hc Eq Hh Hd Lt.
  unfold lives in Hl. unfold uncompress2_calls in Hc. unfold memory_of in Hg.
  destruct (state_granted l); [|discriminate].
  destruct Hl as (_ & Hm & _).
  destruct Hc as (h & e & E & Hp & Stop & -> & -> & _).
  rewrite E in Hm, Hp, Hg |- *.
  assert (Gr : refused e = false).
  { rewrite existsb_app in Hg. cbn [existsb] in Hg.
    destruct (existsb refused h), (refused e); first [reflexivity | discriminate]. }
  destruct (short_run _ _ _ _ _ _ _ _ _ Hb Hm Hp Stop Gr Eq Hh Hd Lt) as [Le Buf].
  split; [exact Le|]. rewrite Buf.
  split; [reflexivity|]. intro Nonempty.
  assert (Short : (length (all_used (h ++ [e])) =? length source) = false).
  { apply Nat.eqb_neq. rewrite Eq, !length_app.
    change (length [cmf;flg]) with 2.
    destruct after; [contradiction|]. cbn [length]. lia. }
  change ((if length (all_used (h ++ [e])) =? length source
           then Z_DATA_ERROR else Z_BUF_ERROR) = Z_BUF_ERROR).
  now rewrite Short.
Qed.
