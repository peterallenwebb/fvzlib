(** * A stream with a dictionary, by the whole call's answers

    A DRAFT, for step 7 of the design of Milestone 4.  Seen by no
    review.

    [DStream.v] is of the zlib wrapper.  This file is of the whole
    call, [dwhole_call] and [set_dictionary] of [DWhole.v]: of what the
    calls answer that they used and wrote.

    Calls of [inflate] are made on a new zlib stream until one returns
    [Z_NEED_DICT].  [inflateSetDictionary] returns [Z_OK].  Calls of
    [inflate] are made until one returns [Z_STREAM_END].  Every request
    for memory is granted.  Then the bytes the calls used, in order,
    are a zlib stream that names the dictionary, and with it stands for
    the bytes that the calls after the dictionary wrote.

    And for a raw stream, given a dictionary before its first call:
    the bytes used are a series of Deflate blocks that, with the
    dictionary before it, stands for the bytes written. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 Adler32Facts Deflate
  DeflateDecode DeflateZlib DeflateZlibFacts DeflateDecodeFacts
  DeflateDecodeComplete DeflateDecodeContinued ZlibStream ZlibDecode
  ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne Needs CallTook.
Require Import Whole WholeFacts DWhole DWholeSame DHistory DData DStream.
Require InflateStream.
Import ListNotations.

(** ** Where a stop leaves the stream *)

Definition stop_leaves (stop : zstop) (p' : zplace) : Prop :=
  match stop with
  | ZDone => p' = ZEnd
  | ZDict => exists id, p' = ZAsked id
  | _ => True
  end.

Lemma check_part_leaves c got gv rm before st (w1 : dwrapped) t rm' :
  check_part ddata c got gv rm before = Some (st, w1, t, rm') ->
  stop_leaves st (fst w1) /\ snd w1 = c.
Proof.
  unfold check_part. destruct (fill 4 got gv) as [got' n].
  destruct (length got' <? 4); [|destruct (_ =? _)%Z];
    intro H; inversion H; subst; cbn;
    (split; [first [reflexivity | exact Logic.I] | reflexivity]).
Qed.

Lemma id_part_leaves (c : dshaped) got gv rm before st (w1 : dwrapped) t rm' :
  id_part c got gv rm before = Some (st, w1, t, rm') ->
  stop_leaves st (fst w1).
Proof.
  unfold id_part. destruct (fill 4 got gv) as [got' n].
  destruct (length got' <? 4); intro H; inversion H; subst; cbn;
    [exact Logic.I | eexists; reflexivity].
Qed.

Lemma data_part_leaves c gv rm before st (w1 : dwrapped) t rm' :
  data_part dcall ddata c gv rm before = Some (st, w1, t, rm') ->
  stop_leaves st (fst w1).
Proof.
  unfold data_part.
  destruct (dcall c gv rm) as [[[[s0 c1] tk] rm0]|]; [|discriminate].
  destruct s0; intro H;
    first [exact (proj1 (check_part_leaves _ _ _ _ _ _ _ _ _ H))
          | inversion H; subst; exact Logic.I].
Qed.

Lemma dwrapped_leaves w given room stop w' taken room' :
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  stop_leaves stop (fst w').
Proof.
  destruct w as [p c]. unfold dwrapped_call, wrapped_call.
  destruct p as [got|got|id| |got| |]; intro H.
  - unfold head_part in H. destruct (fill 2 got given) as [got' n].
    destruct got' as [|cmf [|flg [|z l]]];
      try (inversion H; subst; exact Logic.I).
    destruct (header_ok cmf flg).
    + destruct (fdict_set flg);
        [exact (id_part_leaves _ _ _ _ _ _ _ _ _ H)
        | exact (data_part_leaves _ _ _ _ _ _ _ _ H)].
    + inversion H; subst; exact Logic.I.
  - exact (id_part_leaves _ _ _ _ _ _ _ _ _ H).
  - inversion H; subst. cbn. eexists; reflexivity.
  - exact (data_part_leaves _ _ _ _ _ _ _ _ H).
  - exact (proj1 (check_part_leaves _ _ _ _ _ _ _ _ _ H)).
  - inversion H; subst. reflexivity.
  - inversion H; subst. exact Logic.I.
Qed.

Lemma ret_end how stop taken wrote :
  ret_of how stop taken wrote = InflateStream.Z_STREAM_END -> stop = ZDone.
Proof.
  intro H. destruct stop; try reflexivity; unfold ret_of in H;
    try destruct (is_finish how || nothing taken wrote);
    vm_compute in H; discriminate.
Qed.

Lemma ret_dict how stop taken wrote :
  ret_of how stop taken wrote = InflateStream.Z_NEED_DICT -> stop = ZDict.
Proof.
  intro H. destruct stop; try reflexivity; unfold ret_of in H;
    try destruct (is_finish how || nothing taken wrote);
    vm_compute in H; discriminate.
Qed.

(** ** One call that is granted its memory

    [had_its_memory c a]: the call asked for no memory, or what it
    asked for was granted.  What the allocator would have answered a
    call that asked for nothing does not matter. *)
Definition had_its_memory (c : InflateStream.call) (a : InflateStream.answer)
  : Prop :=
  InflateStream.asked a = false \/ InflateStream.granted c = true.

Lemma granted_call s c a s1 :
  ddead s = false -> had_its_memory c a ->
  dwhole_call s c = Some (a, s1) ->
  exists stop u' taken,
    dstep (enter (dunder s)) (InflateStream.given c) (InflateStream.room c)
    = Some (stop, u', taken) /\
    dunder s1 = u' /\ ddead s1 = false /\
    InflateStream.used a = taken /\
    InflateStream.written a
    = skipn (length (dall (enter (dunder s)))) (dall u') /\
    InflateStream.ret a
    = ret_of (InflateStream.how c) stop taken (InflateStream.written a).
Proof.
  intros Dd G. unfold dwhole_call. cbv zeta. rewrite Dd.
  destruct (dstep (enter (dunder s)) (InflateStream.given c)
              (InflateStream.room c)) as [[[stop u'] taken]|];
    [|discriminate].
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:A end.
  - (* memory was asked for and refused: not a call that had its memory *)
    intro H. exfalso. apply andb_true_iff in A. destruct A as [_ A].
    injection H as <- _. destruct G as [G|G]; [discriminate G|].
    rewrite G in A. discriminate A.
  - intro H. inversion H; subst. cbn.
    exists stop, u', taken. repeat split.
Qed.

Lemma dall_wrapped w h : dall (DWrapped w h) = data_f (fst (snd w)).
Proof. now destruct w. Qed.

(** ** Calls of [inflate], one after another, each granted its memory

    [ran s s' U W r]: from [s] the calls leave [s'], having used the
    bytes [U] and written [W]; [r] is what the last returned. *)
Inductive ran : dwhole -> dwhole -> list Z -> list Z -> option Z -> Prop :=
| ran_none s : ran s s [] [] None
| ran_call s c a s1 s' U W r :
    had_its_memory c a ->
    dwhole_call s c = Some (a, s1) ->
    ran s1 s' U W r ->
    ran s s'
        (firstn (InflateStream.used a) (InflateStream.given c) ++ U)
        (InflateStream.written a ++ W)
        (match r with None => Some (InflateStream.ret a) | Some _ => r end).

Lemma ran_no_call s s' U W : ran s s' U W None -> s' = s /\ U = [] /\ W = [].
Proof.
  intro R. remember None as r eqn:Er.
  destruct R as [s|s c a s1 s' U W r0 G H R].
  - repeat split.
  - destruct r0; discriminate.
Qed.

Lemma wcalls_then a Ta b Tb given room stop b' taken room' :
  wcalls a Ta b Tb ->
  dwrapped_call b given room = Some (stop, b', taken, room') ->
  wcalls a Ta b' (Tb ++ firstn taken given).
Proof.
  induction 1 as [w T|w T g r s w1 tk r' w' T' H _ IH]; intro D.
  - eapply w_call; [exact D | constructor].
  - eapply w_call; [exact H | exact (IH D)].
Qed.

(** ** Before the dictionary *)

Definition zstart : dwrapped := (ZHead [], (shaped_start_f, 0)).

Definition before_dict (s : dwhole) (U : list Z) : Prop :=
  ddead s = false /\
  exists w, dunder s = DWrapped w None /\ wcalls zstart [] w U.

Lemma before_step s U c a s1 :
  before_dict s U -> had_its_memory c a ->
  dwhole_call s c = Some (a, s1) ->
  before_dict s1 (U ++ firstn (InflateStream.used a) (InflateStream.given c)) /\
  exists stop w1,
    dunder s1 = DWrapped w1 None /\ stop_leaves stop (fst w1) /\
    InflateStream.ret a
    = ret_of (InflateStream.how c) stop (InflateStream.used a)
        (InflateStream.written a).
Proof.
  intros [Dd [w [Eu Cw]]] G H.
  destruct (granted_call _ _ _ _ Dd G H)
    as [stop [u' [taken [St [Eu1 [Dd1 [Us [Wr Rt]]]]]]]].
  rewrite Eu, enter_none in St. cbn [dstep] in St.
  destruct (dwrapped_call w (InflateStream.given c) (InflateStream.room c))
    as [[[[st w'] tk] rm]|] eqn:Ew; [|discriminate].
  injection St as <- <- <-. rewrite Us.
  split.
  - split; [exact Dd1|]. exists w'. split; [exact Eu1|].
    exact (wcalls_then _ _ _ _ _ _ _ _ _ _ Cw Ew).
  - exists st, w'. split; [exact Eu1|].
    split; [exact (dwrapped_leaves _ _ _ _ _ _ _ Ew)|]. exact Rt.
Qed.

Lemma before_run s s' U W r :
  ran s s' U W r -> forall U0, before_dict s U0 ->
  before_dict s' (U0 ++ U) /\
  (r = Some InflateStream.Z_NEED_DICT ->
   exists id c, dunder s' = DWrapped (ZAsked id, c) None).
Proof.
  induction 1 as [s|s c a s1 s' U W r G H R IH]; intros U0 B.
  - rewrite app_nil_r. split; [exact B | discriminate].
  - destruct (before_step _ _ _ _ _ B G H) as [B1 [stop [w1 [Eu1 [Lv Rt]]]]].
    destruct (IH _ B1) as [B' N]. rewrite <- app_assoc in B'.
    split; [exact B'|].
    destruct r as [r0|]; [exact N|].
    intro E. injection E as E.
    destruct (ran_no_call _ _ _ _ R) as [-> _].
    rewrite E in Rt. symmetry in Rt. apply ret_dict in Rt. subst stop.
    destruct w1 as [p cc]. cbn in Lv. destruct Lv as [id ->].
    now exists id, cc.
Qed.

(** ** Nothing is written before the dictionary *)

Lemma past_header_stays w given room stop w' taken room' :
  past_header w ->
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  past_header w'.
Proof.
  destruct w as [p c]. unfold dwrapped_call, wrapped_call.
  destruct p as [got|got|id| |got| |]; intros P H; try (exfalso; exact P).
  - exact (data_part_past _ _ _ _ _ _ _ _ H).
  - exact (check_part_past _ _ _ _ _ _ _ _ _ H).
  - inversion H; subst. exact Logic.I.
  - inversion H; subst. exact Logic.I.
Qed.

Lemma ran_past s s' U W r :
  ran s s' U W r -> forall w,
  ddead s = false -> dunder s = DWrapped w None -> past_header w ->
  exists w', dunder s' = DWrapped w' None /\ past_header w'.
Proof.
  induction 1 as [s|s c a s1 s' U W r G H R IH]; intros w Dd Eu P.
  - now exists w.
  - destruct (granted_call _ _ _ _ Dd G H)
      as [stop [u' [taken [St [Eu1 [Dd1 _]]]]]].
    rewrite Eu, enter_none in St. cbn [dstep] in St.
    destruct (dwrapped_call w (InflateStream.given c) (InflateStream.room c))
      as [[[[st w1] tk] rm]|] eqn:Ew; [|discriminate].
    injection St as <- <- <-.
    exact (IH w1 Dd1 Eu1 (past_header_stays _ _ _ _ _ _ _ P Ew)).
Qed.

(** Calls that end at a request for a dictionary have written
    nothing. *)
Lemma before_writes s s' U W r :
  ran s s' U W r -> forall U0 w,
  ddead s = false -> dunder s = DWrapped w None ->
  hplace (shaped_start_f, 0) w U0 -> data_f (fst (snd w)) = [] ->
  (exists id c, dunder s' = DWrapped (ZAsked id, c) None) -> W = [].
Proof.
  induction 1 as [s|s c a s1 s' U W r G H R IH]; intros U0 w Dd Eu P Ed N;
    [reflexivity|].
  destruct (granted_call _ _ _ _ Dd G H)
    as [stop [u' [taken [St [Eu1 [Dd1 [Us [Wr _]]]]]]]].
  rewrite Eu, enter_none in St, Wr. cbn [dstep] in St.
  destruct (dwrapped_call w (InflateStream.given c) (InflateStream.room c))
    as [[[[st w1] tk] rm]|] eqn:Ew; [|discriminate].
  injection St as <- <- <-.
  pose proof (hstep_place _ _ _ _ _ _ _ _ _ Ew P) as P1.
  rewrite !dall_wrapped, Ed in Wr. cbn [length skipn] in Wr.
  assert (Past : past_header w1 -> False).
  { intro Pp. destruct (ran_past _ _ _ _ _ R w1 Dd1 Eu1 Pp) as [w2 [E2 P2]].
    destruct N as [id [cc E]]. rewrite E in E2. injection E2 as <-.
    exact P2. }
  assert (E1 : data_f (fst (snd w1)) = []).
  { destruct w1 as [p1 c1]. unfold hplace in P1. cbn [fst snd] in P1 |- *.
    destruct p1; try (exfalso; apply Past; exact Logic.I);
      destruct P1 as [-> _]; reflexivity. }
  rewrite Wr, E1. cbn [app].
  exact (IH _ w1 Dd1 Eu1 P1 E1 N).
Qed.

(** ** The dictionary is taken *)

Lemma some3 {A B C : Type} (a a' : A) (b b' : B) (c c' : C) :
  Some (a, b, c) = Some (a', b', c') -> a = a' /\ c = c'.
Proof. intro H. inversion H. split; reflexivity. Qed.

Lemma dictionary_taken s id c dict granted asked s2 :
  dunder s = DWrapped (ZAsked id, c) None -> ddead s = false ->
  set_dictionary s dict granted = Some (InflateStream.Z_OK, asked, s2) ->
  update 1 dict = id /\
  dunder s2 = DWrapped (ZAsked id, c) (Some dict) /\ ddead s2 = false.
Proof.
  intros Eu Dd. unfold set_dictionary. rewrite Eu, Dd.
  destruct (update 1 dict =? id)%Z eqn:E;
    [|intro H; apply some3 in H; destruct H as [R _]; vm_compute in R;
      discriminate].
  apply Z.eqb_eq in E. unfold with_window.
  destruct (dmade s); [|destruct granted]; intro H; apply some3 in H;
    destruct H as [R S2];
    first [vm_compute in R; discriminate
          | subst s2; cbn; repeat split;
            first [exact E | exact Dd | reflexivity]].
Qed.

(** ** After the dictionary *)

Definition after_dict (dict : list Z) (s : dwhole) (U W : list Z) : Prop :=
  ddead s = false /\
  exists w,
    enter (dunder s) = DWrapped w None /\
    wcalls (ZBody, (seed shaped_start_f dict, length dict)) [] w U /\
    data_f (fst (snd w)) = dict ++ W /\
    snd (snd w) = length dict.

(** A call of the wrapper, where the calls after a dictionary can
    bring it, only adds to the data, and keeps the dictionary's
    length. *)
Lemma dwrapped_extends dict w T given room stop w' taken room' :
  dplace dict w T ->
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  (exists more, data_f (fst (snd w')) = data_f (fst (snd w)) ++ more) /\
  snd (snd w') = snd (snd w).
Proof.
  destruct w as [p c]. unfold dwrapped_call, wrapped_call.
  destruct p as [got|got|id| |got| |]; intros P H; try (exfalso; exact P);
    cbn [fst snd].
  - unfold dplace in P. cbn [fst snd] in P. unfold data_part in H.
    destruct (dcall c given room) as [[[[s c'] tk] rm]|] eqn:E;
      [|discriminate].
    assert (X : (exists more, data_f (fst c') = data_f (fst c) ++ more) /\
                snd c' = snd c).
    { rewrite seed_start in P.
      destruct (dcalls_slow _ _ _ _ P _ _ eq_refl) as [cs [-> Ss]].
      destruct (dcall_slow _ _ _ _ _ _ _ _ E) as [cs' [-> Hs]].
      destruct (call_extends _ _ _ _ _ _ _ _ _ _ Hs) as [m Em].
      split; [|reflexivity]. exists m. cbn [fst]. now rewrite !data_f_same. }
    destruct s.
    + destruct (check_part_leaves _ _ _ _ _ _ _ _ _ H) as [_ ->]. exact X.
    + inversion H; subst. exact X.
    + inversion H; subst. exact X.
    + inversion H; subst. exact X.
  - destruct (check_part_leaves _ _ _ _ _ _ _ _ _ H) as [_ ->].
    split; [|reflexivity]. exists []. now rewrite app_nil_r.
  - inversion H; subst. split; [|reflexivity]. exists [].
    now rewrite app_nil_r.
  - inversion H; subst. split; [|reflexivity]. exists [].
    now rewrite app_nil_r.
Qed.

Lemma after_step dict s U W c a s1 :
  after_dict dict s U W ->
  all_bytes (U ++ firstn (InflateStream.used a) (InflateStream.given c)) ->
  had_its_memory c a ->
  dwhole_call s c = Some (a, s1) ->
  after_dict dict s1
    (U ++ firstn (InflateStream.used a) (InflateStream.given c))
    (W ++ InflateStream.written a) /\
  exists stop w1,
    enter (dunder s1) = DWrapped w1 None /\ stop_leaves stop (fst w1) /\
    InflateStream.ret a
    = ret_of (InflateStream.how c) stop (InflateStream.used a)
        (InflateStream.written a).
Proof.
  intros [Dd [w [Eu [Cw [Ed En]]]]] AB G H.
  destruct (granted_call _ _ _ _ Dd G H)
    as [stop [u' [taken [St [Eu1 [Dd1 [Us [Wr Rt]]]]]]]].
  rewrite Eu in St, Wr. cbn [dstep] in St.
  destruct (dwrapped_call w (InflateStream.given c) (InflateStream.room c))
    as [[[[st w'] tk] rm]|] eqn:Ew; [|discriminate].
  injection St as <- <- <-.
  assert (P : dplace dict w U).
  { apply (wcalls_place dict _ _ _ _ Cw).
    - apply Forall_app in AB. exact (proj1 AB).
    - unfold dplace. cbn [fst snd]. constructor. }
  destruct (dwrapped_extends dict _ _ _ _ _ _ _ _ P Ew) as [[more Em] En'].
  assert (Wm : InflateStream.written a = more).
  { rewrite Wr, !dall_wrapped, Em.
    now rewrite skipn_app, skipn_all, Nat.sub_diag. }
  rewrite Us. split.
  - split; [exact Dd1|]. exists w'. rewrite Eu1, enter_none.
    split; [reflexivity|].
    split; [exact (wcalls_then _ _ _ _ _ _ _ _ _ _ Cw Ew)|].
    split; [|now rewrite En'].
    now rewrite Em, Ed, Wm, app_assoc.
  - exists st, w'. rewrite Eu1, enter_none. split; [reflexivity|].
    split; [exact (dwrapped_leaves _ _ _ _ _ _ _ Ew)|]. exact Rt.
Qed.

Lemma after_run dict s s' U W r :
  ran s s' U W r -> forall U0 W0, after_dict dict s U0 W0 ->
  all_bytes (U0 ++ U) ->
  after_dict dict s' (U0 ++ U) (W0 ++ W) /\
  (r = Some InflateStream.Z_STREAM_END ->
   exists c', enter (dunder s') = DWrapped (ZEnd, c') None).
Proof.
  induction 1 as [s|s c a s1 s' U W r G H R IH]; intros U0 W0 A AB.
  - rewrite !app_nil_r. split; [exact A | discriminate].
  - rewrite app_assoc in AB.
    assert (AB1 : all_bytes (U0 ++ firstn (InflateStream.used a)
                                     (InflateStream.given c)))
      by (apply Forall_app in AB; exact (proj1 AB)).
    destruct (after_step dict _ _ _ _ _ _ A AB1 G H)
      as [A1 [stop [w1 [Eu1 [Lv Rt]]]]].
    destruct (IH _ _ A1 AB) as [A' N]. rewrite <- !app_assoc in A'.
    split; [exact A'|].
    destruct r as [r0|]; [exact N|].
    intro E. injection E as E.
    destruct (ran_no_call _ _ _ _ R) as [-> _].
    rewrite E in Rt. symmetry in Rt. apply ret_end in Rt. subst stop.
    destruct w1 as [p cc]. cbn in Lv. subst p.
    now exists cc.
Qed.

(** ** The theorem

    **A stream with a dictionary, by the whole call's answers.**  Calls
    of [inflate] on a new zlib stream, the last of which returns
    [Z_NEED_DICT]: they used [U1].  [inflateSetDictionary] is given
    [dict] and returns [Z_OK].  Then calls of [inflate], the last of
    which returns [Z_STREAM_END]: they used [U2] and wrote [W2].  Every
    request for memory was granted, and the bytes used are bytes.
    Then the calls before the dictionary wrote nothing, and the bytes
    used in all are a zlib stream that names [dict], and with it stands
    for [W2]. *)
Theorem a_run_with_its_dictionary s1 U1 W1 dict granted asked s2 s3 U2 W2 :
  ran (dstart InflateStream.Zlib_wrapped) s1 U1 W1
      (Some InflateStream.Z_NEED_DICT) ->
  set_dictionary s1 dict granted = Some (InflateStream.Z_OK, asked, s2) ->
  ran s2 s3 U2 W2 (Some InflateStream.Z_STREAM_END) ->
  all_bytes (U1 ++ U2) ->
  W1 = [] /\ zlib_stream_after dict (U1 ++ U2) W2.
Proof.
  intros R1 Sd R2 AB.
  assert (B0 : before_dict (dstart InflateStream.Zlib_wrapped) []).
  { split; [reflexivity|]. exists zstart. split; [reflexivity | constructor]. }
  destruct (before_run _ _ _ _ _ R1 [] B0) as [[Dd1 [w1 [Eu1 Cw1]]] N].
  cbn [app] in Cw1.
  destruct (N eq_refl) as [id [c Eu1']].
  rewrite Eu1' in Eu1. injection Eu1 as <-.
  assert (P0 : hplace (shaped_start_f, 0) zstart [])
    by (unfold hplace, zstart; cbn; repeat split; lia).
  split.
  { apply (before_writes _ _ _ _ _ R1 [] zstart eq_refl eq_refl P0 eq_refl).
    now exists id, c. }
  pose proof (wcalls_hplace _ _ _ _ _ Cw1 P0) as Q.
  unfold hplace in Q. cbn [fst snd] in Q. destruct Q as [-> _].
  destruct (dictionary_taken _ _ _ _ _ _ _ Eu1' Dd1 Sd) as [Id [Eu2 Dd2]].
  assert (A0 : after_dict dict s2 [] []).
  { split; [exact Dd2|]. rewrite Eu2. cbn [enter]. eexists.
    split; [reflexivity|]. split; [constructor|]. cbn [fst snd].
    split; [|reflexivity].
    rewrite seed_start, data_f_same.
    cbn [data_s shaped_with start_with written fst snd].
    now rewrite app_nil_r. }
  assert (AB2 : all_bytes U2) by (apply Forall_app in AB; exact (proj2 AB)).
  destruct (after_run dict _ _ _ _ _ R2 [] [] A0 AB2)
    as [[_ [w3 [Eu3 [Cw3 [Ed3 En3]]]]] E].
  destruct (E eq_refl) as [c' Eu3']. rewrite Eu3' in Eu3.
  injection Eu3 as <-. cbn [app fst snd] in Cw3, Ed3, En3.
  pose proof (a_stream_with_its_dictionary dict id (shaped_start_f, 0)
                U1 c' U2 Cw1 Id Cw3 AB) as Z.
  unfold ddata in Z. rewrite En3, Ed3 in Z.
  now rewrite skipn_app, skipn_all, Nat.sub_diag in Z.
Qed.

(** ** A run the theorem is of, computed

    The dictionary is the six letters [abcdef].  The stream is thirteen
    bytes: a header that names a dictionary, the Adler-32 of [abcdef],
    one copy of three bytes from three back, and the Adler-32 of
    [def].  One call of [inflate] is given all of it and asks for the
    dictionary, with six bytes used.  The dictionary is taken.  One
    more call is given the rest and ends the stream with [def]
    written.  So the theorem says the thirteen bytes are a zlib stream
    that names [abcdef] and with it stands for [def]. *)
Definition abcdef : list Z := [97; 98; 99; 100; 101; 102]%Z.
Definition names_abcdef_def : list Z :=
  [120; 187; 8; 30; 2; 86; 3; 34; 0; 2; 95; 1; 48]%Z.
Definition all_at_once (given : list Z) : InflateStream.call :=
  {| InflateStream.given := given; InflateStream.room := 64;
     InflateStream.how := InflateStream.No_flush;
     InflateStream.granted := true |}.

Lemma ran_one s c a s1 :
  had_its_memory c a -> dwhole_call s c = Some (a, s1) ->
  ran s s1 (firstn (InflateStream.used a) (InflateStream.given c))
      (InflateStream.written a) (Some (InflateStream.ret a)).
Proof.
  intros G H.
  pose proof (ran_call s c a s1 s1 [] [] None G H (ran_none s1)) as R.
  now rewrite !app_nil_r in R.
Qed.

Example a_stream_that_names_abcdef :
  zlib_stream_after abcdef names_abcdef_def [100; 101; 102]%Z.
Proof.
  destruct (dwhole_call (dstart InflateStream.Zlib_wrapped)
              (all_at_once names_abcdef_def)) as [[a1 s1]|] eqn:E1;
    [|vm_compute in E1; discriminate].
  pose proof E1 as C1. vm_compute in C1. injection C1 as <- <-.
  pose proof (ran_one _ (all_at_once names_abcdef_def) _ _ (or_intror eq_refl) E1) as R1.
  match type of E1 with _ = Some (_, ?s) =>
    destruct (set_dictionary s abcdef true) as [[[r asked] s2]|] eqn:E2;
      [|vm_compute in E2; discriminate]
  end.
  pose proof E2 as C2. vm_compute in C2. injection C2 as <- <- <-.
  match type of E2 with _ = Some (_, _, ?s) =>
    destruct (dwhole_call s (all_at_once (skipn 6 names_abcdef_def)))
      as [[a2 s3]|] eqn:E3; [|vm_compute in E3; discriminate]
  end.
  pose proof E3 as C3. vm_compute in C3. injection C3 as <- <-.
  pose proof (ran_one _ (all_at_once (skipn 6 names_abcdef_def)) _ _ (or_intror eq_refl) E3)
    as R2.
  assert (AB : all_bytes names_abcdef_def).
  { unfold names_abcdef_def.
    repeat (constructor; [unfold is_byte; lia|]). constructor. }
  exact (proj2 (a_run_with_its_dictionary _ _ _ _ _ _ _ _ _ _ R1 E2 R2 AB)).
Qed.

(** ** A raw stream given a dictionary first

    A raw stream has no header to ask for a dictionary.  One is given
    before the first call of [inflate], and stands as data before the
    stream. *)

Lemma dcall_extends dict c T given room s c' tk rm :
  dcalls (seed shaped_start_f dict, length dict) [] c T ->
  dcall c given room = Some (s, c', tk, rm) ->
  (exists more, data_f (fst c') = data_f (fst c) ++ more) /\ snd c' = snd c.
Proof.
  intros P E. rewrite seed_start in P.
  destruct (dcalls_slow _ _ _ _ P _ _ eq_refl) as [cs [-> Ss]].
  destruct (dcall_slow _ _ _ _ _ _ _ _ E) as [cs' [-> Hs]].
  destruct (call_extends _ _ _ _ _ _ _ _ _ _ Hs) as [m Em].
  split; [|reflexivity]. exists m. cbn [fst]. now rewrite !data_f_same.
Qed.

Lemma raw_dictionary_taken dict granted asked s2 :
  set_dictionary (dstart InflateStream.Raw) dict granted
  = Some (InflateStream.Z_OK, asked, s2) ->
  dunder s2 = DBare (seed shaped_start_f dict) /\ ddead s2 = false.
Proof.
  unfold set_dictionary.
  change (dunder (dstart InflateStream.Raw)) with (DBare shaped_start_f).
  cbv beta iota.
  assert (C : can_seed shaped_start_f = true) by reflexivity. rewrite C.
  unfold with_window.
  change (dmade (dstart InflateStream.Raw)) with false.
  destruct granted; cbv iota; intro H; apply some3 in H;
    destruct H as [R S2]; [|vm_compute in R; discriminate].
  subst s2. split; reflexivity.
Qed.

Definition raw_after (dict : list Z) (s : dwhole) (U W : list Z) : Prop :=
  ddead s = false /\
  exists c,
    dunder s = DBare c /\
    dcalls (seed shaped_start_f dict, length dict) [] (c, length dict) U /\
    data_f c = dict ++ W.

Lemma raw_step dict s U W c a s1 :
  raw_after dict s U W -> had_its_memory c a ->
  dwhole_call s c = Some (a, s1) ->
  raw_after dict s1
    (U ++ firstn (InflateStream.used a) (InflateStream.given c))
    (W ++ InflateStream.written a) /\
  (InflateStream.ret a = InflateStream.Z_STREAM_END ->
   all_bytes (U ++ firstn (InflateStream.used a) (InflateStream.given c)) ->
   deflate_after zlib_1_4 dict
     (U ++ firstn (InflateStream.used a) (InflateStream.given c))
     (W ++ InflateStream.written a)).
Proof.
  intros [Dd [c0 [Eu [Cs Ed]]]] G H.
  destruct (granted_call _ _ _ _ Dd G H)
    as [stop [u' [taken [St [Eu1 [Dd1 [Us [Wr Rt]]]]]]]].
  rewrite Eu in St, Wr. cbn [enter dstep] in St.
  destruct (call_fast zlib_checks as_zlib true c0 (InflateStream.given c)
              (InflateStream.room c)) as [[[[st c'] tk] rm]|] eqn:Ec;
    [|discriminate].
  injection St as <- <- <-.
  assert (Dc : dcall (c0, length dict) (InflateStream.given c)
                 (InflateStream.room c)
               = Some (st, (c', length dict), tk, rm))
    by (unfold dcall; cbn [fst snd]; now rewrite Ec).
  destruct (dcall_extends dict _ _ _ _ _ _ _ _ Cs Dc) as [[more Em] _].
  cbn [fst] in Em.
  assert (Wm : InflateStream.written a = more).
  { rewrite Wr. cbn [enter dall]. rewrite Em.
    now rewrite skipn_app, skipn_all, Nat.sub_diag. }
  rewrite Us. split.
  - split; [exact Dd1|]. exists c'. split; [exact Eu1|].
    split; [exact (dcalls_then _ _ _ _ _ _ _ _ _ _ Cs Dc)|].
    now rewrite Em, Ed, Wm, app_assoc.
  - intros E AB. rewrite E in Rt. symmetry in Rt. apply ret_end in Rt.
    destruct st; try discriminate.
    pose proof (the_data_with_a_dictionary dict _ _ _ _ _ _ _ Cs Dc AB) as X.
    unfold ddata in X. cbn [fst snd] in X.
    rewrite Em, Ed, <- app_assoc, skipn_app, skipn_all, Nat.sub_diag in X.
    rewrite Wm. exact X.
Qed.

Lemma raw_run dict s s' U W r :
  ran s s' U W r -> forall U0 W0, raw_after dict s U0 W0 ->
  all_bytes (U0 ++ U) ->
  raw_after dict s' (U0 ++ U) (W0 ++ W) /\
  (r = Some InflateStream.Z_STREAM_END ->
   deflate_after zlib_1_4 dict (U0 ++ U) (W0 ++ W)).
Proof.
  induction 1 as [s|s c a s1 s' U W r G H R IH]; intros U0 W0 A AB.
  - rewrite !app_nil_r. split; [exact A | discriminate].
  - rewrite app_assoc in AB.
    destruct (raw_step dict _ _ _ _ _ _ A G H) as [A1 Dn].
    destruct (IH _ _ A1 AB) as [A' N]. rewrite <- !app_assoc in A', N.
    split; [exact A'|].
    destruct r as [r0|]; [exact N|].
    intro E. injection E as E.
    destruct (ran_no_call _ _ _ _ R) as [_ [-> ->]].
    rewrite !app_nil_r in *. exact (Dn E AB).
Qed.

(** **A raw stream with a dictionary, by the whole call's answers.**
    [inflateSetDictionary] is given [dict] on a new raw stream and
    returns [Z_OK].  Then calls of [inflate], the last of which returns
    [Z_STREAM_END]: they used [U] and wrote [W].  Every request for
    memory was granted, and the bytes used are bytes.  Then [U] is a
    series of Deflate blocks that, with [dict] before it, stands for
    [W], with fewer than eight bits left over. *)
Theorem a_raw_run_with_its_dictionary dict granted asked s2 s3 U W :
  set_dictionary (dstart InflateStream.Raw) dict granted
  = Some (InflateStream.Z_OK, asked, s2) ->
  ran s2 s3 U W (Some InflateStream.Z_STREAM_END) ->
  all_bytes U ->
  deflate_after zlib_1_4 dict U W.
Proof.
  intros Sd R AB.
  destruct (raw_dictionary_taken _ _ _ _ Sd) as [Eu Dd].
  assert (A0 : raw_after dict s2 [] []).
  { split; [exact Dd|]. exists (seed shaped_start_f dict).
    split; [exact Eu|]. split; [constructor|].
    rewrite seed_start, data_f_same.
    cbn [data_s shaped_with start_with written fst snd].
    now rewrite app_nil_r. }
  exact (proj2 (raw_run dict _ _ _ _ _ R [] [] A0 AB) eq_refl).
Qed.

(** A run it is of, computed.  The raw stream is [abc] in a stored
    block and then a copy of three bytes from six back.  The dictionary
    [XYZ] is given first.  One call ends the stream with [abcXYZ]
    written. *)
Definition xyz : list Z := [88; 89; 90]%Z.
Definition abc_then_six_back : list Z :=
  [0; 3; 0; 252; 255; 97; 98; 99; 3; 146; 0]%Z.

Example a_raw_stream_after_xyz :
  deflate_after zlib_1_4 xyz abc_then_six_back [97; 98; 99; 88; 89; 90]%Z.
Proof.
  destruct (set_dictionary (dstart InflateStream.Raw) xyz true)
    as [[[r asked] s2]|] eqn:E2; [|vm_compute in E2; discriminate].
  pose proof E2 as C2. vm_compute in C2. injection C2 as <- <- <-.
  match type of E2 with _ = Some (_, _, ?s) =>
    destruct (dwhole_call s (all_at_once abc_then_six_back))
      as [[a2 s3]|] eqn:E3; [|vm_compute in E3; discriminate]
  end.
  pose proof E3 as C3. vm_compute in C3. injection C3 as <- <-.
  pose proof (ran_one _ (all_at_once abc_then_six_back) _ _ (or_intror eq_refl) E3) as R2.
  assert (AB : all_bytes abc_then_six_back).
  { unfold abc_then_six_back.
    repeat (constructor; [unfold is_byte; lia|]). constructor. }
  exact (a_raw_run_with_its_dictionary _ _ _ _ _ _ _ E2 R2 AB).
Qed.
