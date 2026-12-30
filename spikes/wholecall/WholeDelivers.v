(** * Every run of the function keeps back no data it must write

    Rules 25 and 26 of [InflateStream.v], of [spikes/streamobligations]:
    a call that goes on has written the data of the whole blocks it has
    used, and of a stored block so far, or has filled the room.

    **Every run of [whole_call] from the start, on a zlib stream or on a
    raw one, meets them:** [run_delivers].  As with [meets], it is said
    of a call that was given bytes, as were the calls before it.

    Nothing here is about a stream after a dictionary is given: that is
    [ddelivers] and [rdelivers] of [spikes/dictionary], which are
    proven of the function there, in [DDelivers.v]. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateDecodeFacts
  DeflateZlib DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne CallTook CallRefuse CallAny Whole WholeFacts WholeMeets WholeRaw.
Require InflateStream.
Require Import DeliversItems DeliversSeen DeliversData DeliversZlib.
Import ListNotations.

Module S := InflateStream.
Module D := InflateStream.

Local Abbreviation Cs := (shaped (K := kept_state)).

Lemma from_both B O c a (full : Prop) :
  (full -> length (S.written a) = S.room c) ->
  both B O full ->
  D.delivered [] B O c a /\ D.stored_delivered [] B O c a.
Proof.
  intros F [A1 A2]. split.
  - intros Dd rest Th. destruct (A1 Dd rest Th) as [Ag [L|Fl]];
      (split; [exact Ag|]); [left; exact L | right; exact (F Fl)].
  - intros Dd So. destruct (A2 Dd So) as [Ag [L|Fl]];
      (split; [exact Ag|]); [left; exact L | right; exact (F Fl)].
Qed.

Lemma memory_goes_not_on a : S.ret a = S.Z_MEM_ERROR -> ~ D.goes_on a.
Proof. intros Rm [G|G]; rewrite Rm in G; vm_compute in G; discriminate G. Qed.

(** A header that asks for no dictionary has the flag for one clear. *)
Lemma header_names_none cmf flg :
  is_byte cmf -> is_byte flg -> zlib_header cmf flg false ->
  fdict_set flg = false.
Proof.
  intros Bc Bf Hh. apply header_ok_iff in Hh; [|exact Bc | exact Bf].
  exact (proj2 Hh).
Qed.

(** ** A zlib stream *)
Theorem whole_call_delivers h s c a s' B :
  ran S.Zlib_wrapped h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  D.goes_on a ->
  D.deflate_part S.Zlib_wrapped (S.all_used (h ++ [(c, a)])) B ->
  D.delivered [] B (S.all_written (h ++ [(c, a)])) c a /\
  D.stored_delivered [] B (S.all_written (h ++ [(c, a)])) c a.
Proof.
  intros R H Bs G [cmf [flg [Hh EU]]].
  destruct (ran_tracks _ _ R) as [w T].
  destruct (apart _ _ _ _ _ _ T H)
    as [[_ [_ [Rm _]]]
       |[_ [stop [w' [taken [room' [more
          [E [Em [T' [Eu [Ew [_ [_ [_ Cases]]]]]]]]]]]]]]].
  { exfalso. exact (memory_goes_not_on _ Rm G). }
  assert (St : stop = ZWants \/ stop = ZFull).
  { destruct Cases as [[_ [_ [Rm _]]] | [_ [R0 _]]].
    - exfalso. exact (memory_goes_not_on _ Rm G).
    - unfold D.goes_on in G. rewrite R0 in G.
      exact (ret_of_goes_on _ _ _ _ G). }
  assert (Bu : all_bytes (S.all_used (h ++ [(c, a)])))
    by (apply used_bytes; exact Bs).
  rewrite all_used_snoc in EU, Bu. unfold S.taken in EU, Bu.
  cbn [fst snd] in EU, Bu. rewrite Eu in EU, Bu. rewrite EU in Bu.
  pose proof (Forall_inv Bu) as Bc.
  pose proof (Forall_inv (Forall_inv_tail Bu)) as Bf.
  pose proof (header_names_none _ _ Bc Bf Hh) as Hd.
  pose proof (slow_delivers true w _ _ _ stop w' _ room'
                (t_calls _ _ _ T) E St cmf flg B EU Hd) as Bo.
  rewrite (t_written _ _ _ T').
  apply (from_both _ _ _ _ (stop = ZFull)); [|exact Bo].
  intro F. rewrite Ew. destruct w as [p c0].
  destruct (wrapped_adds _ _ _ _ _ _ _ _ _ _ _ E) as [more' [Em' [_ Fm]]].
  cbn [snd] in Em. rewrite Em in Em'. apply app_inv_head in Em'. subst more'.
  exact (Fm F).
Qed.

(** ** A raw stream *)
Lemma ran_seen h s :
  ran S.Raw h s -> (forall e, In e h -> all_bytes (S.given (fst e))) ->
  exists c : Cs, rbase h s c /\ rfin h s c /\
    (snd c = false -> seen c (S.all_used h)).
Proof.
  induction 1 as [|h s c a s' R IH H]; intro B.
  - exists shaped_start. split; [exact start_base|].
    split; [split; [intros e [] | intros _ e []]|].
    intros _. exact seen_start.
  - destruct IH as [c0 [T [Fn Sn]]];
      [intros e Ie; apply B; apply in_or_app; now left|].
    assert (Bg : all_bytes (S.all_used h ++ S.given c)).
    { apply Forall_app. split.
      - apply used_bytes. intros e Ie. apply B. apply in_or_app. now left.
      - exact (B (c, a) ltac:(apply in_or_app; right; now left)). }
    destruct (apart_r _ _ _ _ _ _ T Fn H Bg)
      as [[_ [T' [Fn' [_ [U0 _]]]]]
         |[_ [stop [c' [tk [rm [more [E [_ [T' [Fn' [Eu _]]]]]]]]]]]].
    + exists c0. split; [exact T' | split; [exact Fn'|]].
      intro F. rewrite all_used_snoc. unfold S.taken. cbn [fst snd].
      rewrite U0. cbn [firstn]. rewrite app_nil_r. exact (Sn F).
    + exists c'. split; [exact T' | split; [exact Fn'|]].
      intro F'. rewrite all_used_snoc. unfold S.taken. cbn [fst snd].
      rewrite Eu.
      destruct (snd c0) eqn:F0.
      * rewrite (failed_call _ _ _ F0) in E. inversion E. subst. congruence.
      * apply (seen_kept true _ _ _ _ _ _ _ _ (Sn eq_refl) E).
        intros ->. rewrite (refused_fails _ _ _ _ _ _ E) in F'.
        discriminate F'.
Qed.

Theorem raw_call_delivers h s c a s' B :
  ran S.Raw h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  D.goes_on a ->
  D.deflate_part S.Raw (S.all_used (h ++ [(c, a)])) B ->
  D.delivered [] B (S.all_written (h ++ [(c, a)])) c a /\
  D.stored_delivered [] B (S.all_written (h ++ [(c, a)])) c a.
Proof.
  intros R H Bs G EB. cbn [D.deflate_part] in EB. subst B.
  assert (Bh : forall e, In e h -> all_bytes (S.given (fst e)))
    by (intros e Ie; apply Bs; apply in_or_app; now left).
  destruct (ran_seen _ _ R Bh) as [c0 [T [Fn Sn]]].
  assert (Bg : all_bytes (S.all_used h ++ S.given c)).
  { apply Forall_app. split.
    - now apply used_bytes.
    - exact (Bs (c, a) ltac:(apply in_or_app; right; now left)). }
  destruct (apart_r _ _ _ _ _ _ T Fn H Bg)
    as [[_ [_ [_ [Rm _]]]]
       |[_ [stop [c' [tk [rm [more
          [E [Em [T' [_ [Eu [Ew [_ [_ [_ Cases]]]]]]]]]]]]]]]].
  { exfalso. exact (memory_goes_not_on _ Rm G). }
  assert (St : stop = RWants \/ stop = RFull).
  { destruct Cases as [[_ [_ [Rm _]]] | [_ [R0 _]]].
    - exfalso. exact (memory_goes_not_on _ Rm G).
    - unfold D.goes_on in G. rewrite R0 in G.
      destruct (ret_of_goes_on _ _ _ _ G) as [X|X];
        destruct stop; cbn in X; try discriminate X; auto. }
  destruct (snd c0) eqn:F0.
  { rewrite (failed_call _ _ _ F0) in E. inversion E. subst.
    destruct St; discriminate. }
  pose proof (data_delivers true _ _ _ _ _ _ _ _ (Sn eq_refl) E St) as Bo.
  rewrite all_used_snoc. unfold S.taken. cbn [fst snd]. rewrite Eu.
  rewrite (b_written _ _ _ T').
  apply (from_both _ _ _ _ (stop = RFull)); [|exact Bo].
  intro F. rewrite Ew.
  destruct (call_room _ _ _ _ _ _ _ _ _ _ E) as [L [_ Z0]].
  specialize (Z0 F). rewrite Em, length_app in L. lia.
Qed.

(** ** Every run *)
Theorem run_delivers k cs es :
  run (start k) cs = Some es -> D.delivers k es.
Proof.
  intros R h c a rest B E By G P.
  destruct (run_is_ran _ _ _ R h (c, a) rest E) as [s1 [s2 [Rn W]]].
  cbn [fst snd] in W. destruct k.
  - exact (whole_call_delivers _ _ _ _ _ _ Rn W By G P).
  - exact (raw_call_delivers _ _ _ _ _ _ Rn W By G P).
Qed.
