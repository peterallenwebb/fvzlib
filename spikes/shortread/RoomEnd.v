(** * The function with room: what it writes is right

    [Room.v] is a function tried against zlib.  This file proves two
    things of it, and they are not all that the design asks of the
    function of step 4.

    [room_end_is_right]: give the function bytes in any pieces, with any
    room at each call.  If a call answers that the stream has ended,
    then the data written is exactly the data that the Milestone 2
    decoder gives for the input whole, and none is left to write.

    [room_written_is_right]: give the function the start of a stream in
    any pieces, with any room at each call.  Whatever the calls answer,
    the data written, and the data read and still to write after it, are
    the start of that stream's data.

    Both hold with the three switches of [Room.v] set any way.

    What is not proven: that a stream is ever brought to its end; that
    input which is no stream is refused; anything about how many bytes a
    call uses or writes.  Those are on test only. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts DeflateDecodeComplete.
Require Import Resume Items Timing Room.
Import ListNotations.

(** ** An item only adds to the data *)

Lemma copy_extends : forall count out distance,
  exists more, copy out distance count = out ++ more.
Proof.
  induction count as [|c IH]; intros out distance; cbn [copy].
  - exists []. now rewrite app_nil_r.
  - destruct (IH (out ++ [nth (length out - distance) out 0%Z]) distance)
      as [more E].
    exists ([nth (length out - distance) out 0%Z] ++ more).
    now rewrite E, <- app_assoc.
Qed.

Lemma item_extends how p out bits p' out' bits' :
  item how (p, out) bits = Ok ((p', out'), bits') ->
  exists more, out' = out ++ more.
Proof.
  intro H.
  assert (Same : exists more : list Z, out = out ++ more)
    by (exists []; now rewrite app_nil_r).
  destruct p as [|last|last todo|last|last litlen dist|]; cbn [item] in H.
  - destruct bits as [|b bits1]; [discriminate|].
    bind_in H x Hx. destruct x as [btype bits2]. cbv beta iota in H.
    destruct btype as [|[|[|btype]]]; inversion H; subst; exact Same.
  - cbv zeta in H. bind_in H x Hx. destruct x as [len bits1].
    cbv beta iota in H. bind_in H y Hy. destruct y as [nlen bits2].
    cbv beta iota in H.
    destruct (nlen =? 2 ^ 16 - 1 - len); inversion H; subst. exact Same.
  - destruct todo as [|todo']; [discriminate|].
    bind_in H x Hx. destruct x as [b bits1]. cbv beta iota in H.
    inversion H; subst. now eexists.
  - bind_in H x Hx. destruct x as [[ll dl] middle].
    cbv beta iota in H. inversion H; subst. exact Same.
  - bind_in H x Hx. destruct x as [s bits1]. cbv beta iota in H.
    destruct (s <? 256); [inversion H; subst; now eexists|].
    destruct (s =? 256); [inversion H; subst; exact Same|].
    bind_in H x Hlen. destruct x as [len bits2]. cbv beta iota in H.
    bind_in H x Hd. destruct x as [d bits3]. cbv beta iota in H.
    bind_in H x Hdistance. destruct x as [distance bits4].
    cbv beta iota in H.
    destruct (distance <=? Z.of_nat (length out))%Z; [|discriminate].
    inversion H; subst. apply copy_extends.
  - discriminate.
Qed.

Lemma item_z_extends how p out bits p' out' bits' :
  item_z how (p, out) bits = Ok ((p', out'), bits') ->
  exists more, out' = out ++ more.
Proof. intro H. apply item_z_ok in H. exact (item_extends _ _ _ _ _ _ _ H). Qed.

(** ** One call reads items, and nothing else

    The data a kept state stands for is what is written and what is still
    to write.  A call takes the decoder from one such state to another by
    reading items of [item_z], whatever the room.

    [mid] is where the reading stood.  It is the bits the call leaves,
    unless the call passed over a copy from too far back. *)

Definition reads_z (how : checks) := Resume.reads ended (item_z how).

Lemma go_room_reads how r : forall fuel p out pend bits room
    stop' p' out' pend' far' bits' room',
  go_room how r fuel p out pend false bits room
  = Some (stop', (p', out', pend', far'), bits', room') ->
  exists mid,
    reads_z how (p, out ++ pend) bits (p', out' ++ pend') mid /\
    (far' = false -> mid = bits') /\
    (stop' = RDone ->
     ended (p', out' ++ pend') = true /\ pend' = [] /\ far' = false).
Proof.
  assert (Stay : forall p all bits (X : rstop) (pend' : list Z)
                   (FAR : bool) (BITS : list bool),
            (FAR = false -> bits = BITS) ->
            (X = RDone ->
             ended (p, all) = true /\ pend' = [] /\ FAR = false) ->
            exists mid,
              reads_z how (p, all) bits (p, all) mid /\
              (FAR = false -> mid = BITS) /\
              (X = RDone ->
               ended (p, all) = true /\ pend' = [] /\ FAR = false)).
  { intros p all bits X pend' FAR BITS HB HX. exists bits.
    split; [constructor | split; assumption]. }
  induction fuel as [|f IH];
    intros p out pend bits room stop' p' out' pend' far' bits' room' H;
    cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    pose proof (firstn_skipn k pend) as FS;
    (destruct (skipn k pend) as [|x pend1] eqn:Sk;
     [rewrite app_nil_r in FS; rewrite FS in H
     |inversion H; subst; clear H;
      replace ((out ++ firstn k pend) ++ x :: pend1) with (out ++ pend)
        by (now rewrite <- app_assoc, FS);
      apply Stay; [reflexivity | discriminate]]);
    cbv beta iota in H;
    (destruct (ended (p, out ++ pend)) eqn:E;
     [inversion H; subst; clear H; rewrite app_nil_r;
      apply Stay; [reflexivity | intros _; now repeat split]|]);
    (destruct ((negb (reads_on r) || (stored_waits r && is_data p))
               && (room - k =? 0));
     [inversion H; subst; clear H; rewrite app_nil_r;
      apply Stay; [reflexivity | discriminate]|]);
    (destruct (item_z how (p, out ++ pend) bits) as [[[p1 out1] bits1]| |]
       eqn:I;
     [| inversion H; subst; clear H; rewrite app_nil_r;
        apply Stay; [reflexivity | discriminate]
      | destruct (if far_waits r && (room - k =? 0)
                  then far_back how (p, out ++ pend) bits else None)
          as [bits''|];
        (inversion H; subst; clear H; rewrite app_nil_r;
         apply Stay; [discriminate || reflexivity | discriminate])]).
  - discriminate.
  - destruct (item_z_extends _ _ _ _ _ _ _ I) as [more Em].
    assert (Eo : (out ++ pend) ++ skipn (length (out ++ pend)) out1 = out1).
    { rewrite Em, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
      reflexivity. }
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ H) as [mid [R [Hf Hd]]].
    rewrite Eo in R.
    exists mid. split; [|split; assumption].
    eapply reads_one; [exact E | exact I | exact R].
Qed.

(** After a copy from too far back has been passed over, no call says
    that the stream has ended. *)
Lemma far_never_done how r : forall fuel p out pend bits room
    stop' s' bits' room',
  go_room how r fuel p out pend true bits room
  = Some (stop', s', bits', room') ->
  stop' <> RDone /\ snd s' = true.
Proof.
  intros fuel p out pend bits room stop' s' bits' room' H.
  destruct fuel; cbn [go_room] in H; cbv zeta in H;
    (destruct (skipn (Nat.min room (length pend)) pend);
     [destruct (room - Nat.min room (length pend) =? 0)|]);
    inversion H; subst; split; (discriminate || reflexivity).
Qed.

(** ** Calls *)

(** [room_calls how r s held calls stop' s' rest]: the function is at [s]
    and holds the bits [held].  It is called once for each of [calls], a
    piece of input and the room for that call, whatever each call
    answers.  [stop'], [s'] and [rest] are what the last call gives. *)
Inductive room_calls (how : checks) (r : rules) :
  kept_state -> list bool -> list (list Z * nat) -> rstop -> kept_state ->
  list bool -> Prop :=
| room_last s held piece room stop' s' rest room' :
    room_call how r s held piece room = Some (stop', s', rest, room') ->
    room_calls how r s held [(piece, room)] stop' s' rest
| room_more s held piece room calls stop1 s1 rest1 room1 stop' s' rest :
    calls <> [] ->
    room_call how r s held piece room = Some (stop1, s1, rest1, room1) ->
    room_calls how r s1 rest1 calls stop' s' rest ->
    room_calls how r s held ((piece, room) :: calls) stop' s' rest.

Definition place_of (s : kept_state) : place := fst (fst (fst s)).
Definition written (s : kept_state) : list Z := snd (fst (fst s)).
Definition pending (s : kept_state) : list Z := snd (fst s).
Definition passed_far (s : kept_state) : bool := snd s.
(** The data a kept state stands for. *)
Definition all_data (s : kept_state) : list Z := written s ++ pending s.

(** A call made after a copy from too far back was passed over reads
    nothing: the place is the same, and so is the data. *)
Lemma far_keeps how r fuel p out pend bits room stop' s' bits' room' :
  go_room how r fuel p out pend true bits room
  = Some (stop', s', bits', room') ->
  place_of s' = p /\ all_data s' = out ++ pend /\ passed_far s' = true.
Proof.
  intro H.
  destruct fuel; cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    pose proof (firstn_skipn k pend) as FS;
    (destruct (skipn k pend) as [|x l] eqn:Sk;
     [rewrite app_nil_r in FS|]);
    inversion H; subst; clear H;
    unfold place_of, all_data, written, pending, passed_far;
    cbn [fst snd];
    rewrite <- ?app_assoc, ?app_nil_r, ?FS; repeat split; reflexivity.
Qed.

(** The data only grows as items are read. *)
Lemma reads_extends how s bits s' bits' :
  Resume.reads ended (item how) s bits s' bits' ->
  exists more, snd s' = snd s ++ more.
Proof.
  induction 1 as [s bits|s bits [p1 out1] b1 s2 b2 E I R IH].
  - exists []. now rewrite app_nil_r.
  - destruct s as [p out].
    destruct (item_extends _ _ _ _ _ _ _ I) as [m1 E1].
    destruct IH as [m2 E2]. cbn [snd] in *.
    exists (m1 ++ m2). now rewrite E2, E1, <- app_assoc.
Qed.

(** What has been read lies on the way to the end. *)
Lemma reads_then_done how s bits s1 b1 s2 b2 :
  Resume.reads ended (item how) s bits s1 b1 ->
  Resume.reads ended (item how) s bits s2 b2 ->
  ended s2 = true ->
  Resume.reads ended (item how) s1 b1 s2 b2.
Proof.
  intro R1. revert s2 b2.
  induction R1 as [|s bits sa ba s1 b1 E I R IH]; intros s2 b2 R2 En;
    [exact R2|].
  inversion R2; subst.
  - congruence.
  - match goal with
    | I2 : item how s bits = Ok _ |- _ =>
        rewrite I in I2; inversion I2; subst
    end.
    now apply IH.
Qed.

Section End.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.

  Let reads := Resume.reads ended (item how).

  Lemma far_calls_never_done calls : forall s held stop' s' rest,
    passed_far s = true ->
    room_calls how r s held calls stop' s' rest -> stop' <> RDone.
  Proof.
    induction calls as [|c calls IH]; intros s held stop' s' rest F H;
      inversion H; subst.
    - destruct s as [[[p out] pend] far]. cbn in F. subst far.
      unfold room_call in *.
      match goal with
      | E : go_room _ _ _ _ _ _ _ _ _ = Some _ |- _ =>
          exact (proj1 (far_never_done _ _ _ _ _ _ _ _ _ _ _ _ E))
      end.
    - destruct s as [[[p out] pend] far]. cbn in F. subst far.
      unfold room_call in *.
      match goal with
      | E : go_room _ _ _ _ _ _ _ _ _ = Some (_, s1, _, _) |- _ =>
          pose proof (proj2 (far_never_done _ _ _ _ _ _ _ _ _ _ _ _ E)) as F1
      end.
      eapply IH; [exact F1 | eassumption].
  Qed.

  (** What the calls have read, from the start of the stream. *)
  Lemma calls_read calls : forall s held given s' rest,
    passed_far s = false ->
    reads (Block, []) given (place_of s, all_data s) held ->
    room_calls how r s held calls RDone s' rest ->
    reads (Block, [])
      (given ++ bits_of_bytes (concat (map fst calls)))
      (place_of s', all_data s') rest /\
    ended (place_of s', all_data s') = true /\ pending s' = [].
  Proof.
    induction calls as [|c calls IH]; intros s held given s' rest F R H;
      inversion H; subst; clear H;
      destruct s as [[[p out] pend] far]; cbn in F; subst far;
      match goal with
      | E : room_call _ _ _ _ _ _ = Some (_, ?t, _, _) |- _ =>
          unfold room_call in E; destruct t as [[[p1 out1] pend1] far1];
          destruct (go_room_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)
            as [mid [Rz [Hf Hd]]]
      end;
      apply reads_z_reads in Rz;
      pose proof (reads_kept good ended (item how)
                    (item_good how rd Hfollows Hun) (item_kept how)
                    (Block, []) _ _ _ (bits_of_bytes piece) Logic.I
                    (whole_bytes piece) R) as R';
      pose proof (reads_trans _ _ _ _ _ _ _ _ R' Rz) as Rall.
    - destruct (Hd eq_refl) as [En [Pn Fn]]. rewrite (Hf Fn) in Rall.
      cbn [map fst concat]. rewrite app_nil_r.
      split; [exact Rall | split; [exact En | exact Pn]].
    - match goal with
      | C : room_calls _ _ _ _ calls _ _ _ |- _ => rename C into Rest
      end.
      destruct far1.
      + exfalso.
        exact (far_calls_never_done calls (p1, out1, pend1, true) rest1
                 RDone s' rest eq_refl Rest eq_refl).
      + rewrite (Hf eq_refl) in Rall.
        cbn [map fst concat]. rewrite bits_of_bytes_app, app_assoc.
        exact (IH (p1, out1, pend1, false) rest1 _ s' rest eq_refl Rall
                 Rest).
  Qed.

  (** If a call says the stream has ended, the data written is the data
      of the stream, and none is left to write. *)
  Theorem room_end_is_right calls s' rest :
    forallb is_byteb (concat (map fst calls)) = true ->
    room_calls how r room_start [] calls RDone s' rest ->
    pending s' = [] /\
    exists used,
      inflate_as how (concat (map fst calls)) = Decoded (written s') used.
  Proof.
    intros B H.
    destruct (calls_read calls room_start [] [] s' rest eq_refl
                ltac:(constructor) H) as [R [En Pn]].
    split; [exact Pn|].
    cbn [app] in R.
    assert (Run : Resume.run ended (item how) (Block, [])
                    (bits_of_bytes (concat (map fst calls))) Done
                    (place_of s', all_data s') rest)
      by (split; [exact R | exact En]).
    unfold all_data in Run. rewrite Pn, app_nil_r in Run.
    pose proof (whole_agrees how rd Hfollows Hun _ B) as W.
    destruct (inflate_as how (concat (map fst calls))) as [data used| |].
    - destruct W as [rest0 [Run0 _]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [_ [Es _]].
      inversion Es; subst. now exists used.
    - destruct W as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
    - destruct W as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
  Qed.

  (** What holds between calls, whatever they answer.  [given] is all
      the bits given so far.  The decoder of [Items.v] reads them from
      the start to the place kept, with the data kept, the written and
      the pending together.  The bits it leaves are the bits held,
      unless a copy from too far back was passed over. *)
  Definition between_calls (s : kept_state) (held given : list bool)
    : Prop :=
    exists mid,
      reads (Block, []) given (place_of s, all_data s) mid /\
      (passed_far s = false -> mid = held).

  Lemma call_keeps s held given piece room stop1 s1 rest1 room1 :
    room_call how r s held piece room = Some (stop1, s1, rest1, room1) ->
    between_calls s held given ->
    between_calls s1 rest1 (given ++ bits_of_bytes piece).
  Proof.
    intros C [mid [R F]]. destruct s as [[[p out] pend] far].
    unfold room_call in C.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes piece) Logic.I
                  (whole_bytes piece) R) as R'.
    destruct far.
    - destruct (far_keeps _ _ _ _ _ _ _ _ _ _ _ _ C) as [Ep [Ed Ef]].
      exists (mid ++ bits_of_bytes piece). rewrite Ep, Ed.
      split; [exact R'|]. intro X. rewrite Ef in X. discriminate.
    - specialize (F eq_refl). subst mid.
      destruct s1 as [[[p1 out1] pend1] far1].
      destruct (go_room_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C)
        as [mid0 [Rz [Hf _]]].
      apply reads_z_reads in Rz.
      exists mid0. split; [exact (reads_trans _ _ _ _ _ _ _ _ R' Rz)|].
      exact Hf.
  Qed.

  Lemma calls_keep calls : forall s held given stop' s' rest,
    between_calls s held given ->
    room_calls how r s held calls stop' s' rest ->
    exists mid,
      reads (Block, [])
        (given ++ bits_of_bytes (concat (map fst calls)))
        (place_of s', all_data s') mid.
  Proof.
    induction calls as [|c calls IH]; intros s held given stop' s' rest V H;
      inversion H; subst; clear H.
    - match goal with
      | C : room_call _ _ _ _ _ _ = Some _ |- _ =>
          destruct (call_keeps _ _ given _ _ _ _ _ _ C V) as [mid [R _]]
      end.
      cbn [map fst concat]. rewrite app_nil_r. now exists mid.
    - match goal with
      | C : room_call _ _ _ _ _ _ = Some _ |- _ =>
          pose proof (call_keeps _ _ given _ _ _ _ _ _ C V) as V1
      end.
      cbn [map fst concat]. rewrite bits_of_bytes_app, app_assoc.
      match goal with
      | Rest : room_calls _ _ _ _ calls _ _ _ |- _ =>
          exact (IH _ _ _ _ _ _ V1 Rest)
      end.
  Qed.

  (** Whatever the calls answer, what is written, and what is read and
      still to write, are the start of the stream's data.  [more] is the
      rest of the stream, not yet given. *)
  Theorem room_written_is_right calls stop' s' rest more data used :
    forallb is_byteb (concat (map fst calls) ++ more) = true ->
    inflate_as how (concat (map fst calls) ++ more) = Decoded data used ->
    room_calls how r room_start [] calls stop' s' rest ->
    exists tail, data = written s' ++ pending s' ++ tail.
  Proof.
    intros B D H.
    assert (V : between_calls room_start [] [])
      by (exists []; split; [constructor | reflexivity]).
    destruct (calls_keep calls _ _ _ _ _ _ V H) as [mid R].
    cbn [app] in R.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes more) Logic.I
                  (whole_bytes more) R) as R'.
    rewrite <- bits_of_bytes_app in R'.
    pose proof (whole_agrees how rd Hfollows Hun _ B) as W.
    rewrite D in W. destruct W as [rest0 [[R0 E0] _]].
    pose proof (reads_then_done _ _ _ _ _ _ _ R' R0 E0) as R2.
    destruct (reads_extends _ _ _ _ _ R2) as [tail T]. cbn [snd] in T.
    exists tail. unfold all_data in T. now rewrite T, app_assoc.
  Qed.
End End.

(** For the two readings of the project. *)
Definition rfc_room_end_is_right :=
  room_end_is_right rfc_checks rfc_1951 rfc_checks_follow rfc_unambiguous.
Definition zlib_room_end_is_right :=
  room_end_is_right zlib_checks zlib_1_4 zlib_checks_follow zlib_unambiguous.
Definition rfc_room_written_is_right :=
  room_written_is_right rfc_checks rfc_1951 rfc_checks_follow
    rfc_unambiguous.
Definition zlib_room_written_is_right :=
  room_written_is_right zlib_checks zlib_1_4 zlib_checks_follow
    zlib_unambiguous.
