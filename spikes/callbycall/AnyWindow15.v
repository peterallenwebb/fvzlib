(** * Asked for 15, the whole call with any window is the whole call

    [AnyWindow.v] puts the whole call of [Whole.v] around the function
    with a window.  Here: with 15 asked for, of a zlib stream or of a
    raw one, every call answers what [Whole.v]'s answers, whatever the
    calls.  So what is proven of [Whole.run] is proven of
    [AnyWindow.run_any] at 15, which is the function the test of step 5
    runs against zlib.

    Nothing is proven here of a smaller window. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne.
Require Import Window WindowFast WindowCall WindowZ.
Require InflateStream.
Require Import Whole AnyWindow.
Import ListNotations.

(** ** Two functions for the data that answer alike give the same zlib
    stream's call

    [ZCallOne.same_wrapped] is of a function from one state to the
    other.  Here the states are tied by a relation, since the tie
    between the two functions holds only of states that are fine. *)
Section Related.
  Context {C1 C2 : Type}.
  Variable call1 : C1 -> list Z -> nat -> option (rstop * C1 * nat * nat).
  Variable call2 : C2 -> list Z -> nat -> option (rstop * C2 * nat * nat).
  Variable data1 : C1 -> list Z.
  Variable data2 : C2 -> list Z.
  Variable R : C1 -> C2 -> Prop.

  Definition alike {S : Type} (a1 : option (S * C1 * nat * nat))
      (a2 : option (S * C2 * nat * nat)) : Prop :=
    match a1, a2 with
    | Some (s1, c1, t1, r1), Some (s2, c2, t2, r2) =>
        s1 = s2 /\ t1 = t2 /\ r1 = r2 /\ R c1 c2
    | None, None => True
    | _, _ => False
    end.

  Definition alike_w (a1 : option (zstop * wrapped (C := C1) * nat * nat))
      (a2 : option (zstop * wrapped (C := C2) * nat * nat)) : Prop :=
    match a1, a2 with
    | Some (s1, (p1, c1), t1, r1), Some (s2, (p2, c2), t2, r2) =>
        s1 = s2 /\ p1 = p2 /\ t1 = t2 /\ r1 = r2 /\ R c1 c2
    | None, None => True
    | _, _ => False
    end.

  Hypothesis call_alike : forall c1 c2 given room,
    R c1 c2 -> alike (call1 c1 given room) (call2 c2 given room).
  Hypothesis data_alike : forall c1 c2, R c1 c2 -> data1 c1 = data2 c2.

  Lemma check_part_alike c1 c2 got given room before :
    R c1 c2 ->
    alike_w (check_part data1 c1 got given room before)
            (check_part data2 c2 got given room before).
  Proof.
    intro H. unfold check_part. destruct (fill 4 got given) as [got' n].
    rewrite (data_alike _ _ H). destruct (_ <? 4); [cbn; auto|].
    destruct (_ =? _)%Z; cbn; auto.
  Qed.

  Lemma data_part_alike c1 c2 given room before :
    R c1 c2 ->
    alike_w (data_part call1 data1 c1 given room before)
            (data_part call2 data2 c2 given room before).
  Proof.
    intro H. unfold data_part.
    pose proof (call_alike c1 c2 given room H) as A. unfold alike in A.
    destruct (call1 c1 given room) as [[[[s1 c1'] t1] r1]|];
      destruct (call2 c2 given room) as [[[[s2 c2'] t2] r2]|];
      try contradiction; [|exact I].
    destruct A as [-> [-> [-> H']]].
    destruct s2; try (cbn; auto; fail). now apply check_part_alike.
  Qed.

  Lemma id_part_alike c1 c2 got given room before :
    R c1 c2 ->
    alike_w (id_part c1 got given room before)
            (id_part c2 got given room before).
  Proof.
    intro H. unfold id_part. destruct (fill 4 got given) as [got' n].
    destruct (_ <? 4); cbn; auto.
  Qed.

  Lemma head_part_alike c1 c2 got given room :
    R c1 c2 ->
    alike_w (head_part call1 data1 c1 got given room)
            (head_part call2 data2 c2 got given room).
  Proof.
    intro H. unfold head_part. destruct (fill 2 got given) as [got' n].
    destruct got' as [|cmf [|flg [|x l]]]; try (cbn; auto; fail).
    destruct (header_ok cmf flg); [|cbn; auto].
    destruct (fdict_set flg);
      [now apply id_part_alike | now apply data_part_alike].
  Qed.

  Theorem wrapped_alike p c1 c2 given room :
    R c1 c2 ->
    alike_w (wrapped_call call1 data1 (p, c1) given room)
            (wrapped_call call2 data2 (p, c2) given room).
  Proof.
    intro H. destruct p; unfold wrapped_call; cbv beta iota.
    - now apply head_part_alike.
    - now apply id_part_alike.
    - cbn; auto.
    - now apply data_part_alike.
    - now apply check_part_alike.
    - cbn; auto.
    - cbn; auto.
  Qed.
End Related.

(** ** The two functions for the data, at 32K

    What the function of [Call.v] keeps and what the function with a
    window keeps are tied when both are the fast forms of one state of
    [Window.v] that is fine. *)
Definition tied (f : shaped (K := fkept)) (fw : shaped (K := fkept_w)) : Prop :=
  exists c : shaped (K := kept_w),
    fine_shaped c /\ fw = shaped_fast_w c /\ f = shaped_fast (forget_shaped c).

Lemma tied_start : tied shaped_start_f shaped_start_wf.
Proof.
  exists shaped_start_w. split; [|split; reflexivity].
  cbn. lia.
Qed.

Lemma data_tied f fw : tied f fw -> data_f f = data_wf fw.
Proof.
  intros [[[k held] failed] [_ [-> ->]]].
  destruct k as [[[[[p out] pend] far] dp] reach]. reflexivity.
Qed.

Lemma call_tied f fw given room :
  tied f fw ->
  alike tied (call_fast zlib_checks as_zlib true f given room)
             (data_call 32768 fw given room).
Proof.
  intros [c [F [-> ->]]]. unfold data_call, alike.
  rewrite call_wf_same, call_fast_same.
  pose proof (call_w_32k zlib_checks as_zlib as_zlib_w true c given room F)
    as S.
  destruct (call_w zlib_checks as_zlib as_zlib_w 32768 true c given room)
    as [[[[stop c'] taken] room']|].
  - destruct S as [-> F']. cbn [option_map answer_shaped_fast
      answer_shaped_fast_w].
    repeat split. exists c'. now repeat split.
  - rewrite S. exact I.
Qed.

(** ** The states of the two whole calls *)

Definition under_tied (u : inner) (uw : inner_w) : Prop :=
  match u, uw with
  | Wrapped (p, f), WrappedW (pw, (W, fw)) =>
      p = pw /\ W = 32768%Z /\ tied f fw
  | Bare f, BareW fw => tied f fw
  | _, _ => False
  end.

Definition whole_tied (s : whole) (t : whole_w) : Prop :=
  under_tied (under s) (under_w t) /\ bits t = 15%Z /\ win s = win_w t /\
  counted_in s = counted_in_w t /\ counted_out s = counted_out_w t.

Lemma start_tied k : whole_tied (start k) (start_any k 15).
Proof.
  destruct k; cbn; repeat split; try reflexivity; exact tied_start.
Qed.

Lemma data_so_far_tied u uw :
  under_tied u uw -> data_so_far u = data_so_far_w uw.
Proof.
  destruct u as [[p f]|f]; destruct uw as [[pw [W fw]]|fw]; cbn;
    try contradiction.
  - intros [_ [_ T]]. exact (data_tied _ _ T).
  - exact (data_tied _ _).
Qed.

Lemma adler_tied u uw n : under_tied u uw -> adler_of u n = adler_of_w uw n.
Proof.
  destruct u as [[p f]|f]; destruct uw as [[pw [W fw]]|fw]; cbn;
    try contradiction; [|reflexivity].
  intros [<- [_ T]]. unfold data_cw. cbn [snd].
  rewrite (data_tied _ _ T). reflexivity.
Qed.

Lemma before_check_tied u uw :
  under_tied u uw -> before_check u = before_check_w uw.
Proof.
  destruct u as [[p f]|f]; destruct uw as [[pw [W fw]]|fw]; cbn;
    try contradiction; [|reflexivity].
  now intros [<- _].
Qed.

Lemma wants_window_tied u uw stop how wrote :
  under_tied u uw ->
  wants_window u stop how wrote = wants_window_w uw stop how wrote.
Proof.
  intro T. unfold wants_window, wants_window_w.
  rewrite (before_check_tied _ _ T).
  destruct u as [[? ?]|?]; destruct uw as [[? [? ?]]|?]; cbn in T;
    try contradiction; reflexivity.
Qed.

(** One call of the function under each. *)
Lemma step_tied u uw given room :
  under_tied u uw ->
  match step u given room, step_w 15 uw given room with
  | Some (stop, u', taken), Some (stopw, uw', takenw) =>
      stop = stopw /\ taken = takenw /\ under_tied u' uw'
  | None, None => True
  | _, _ => False
  end.
Proof.
  destruct u as [[p f]|f]; destruct uw as [[pw [W fw]]|fw];
    cbn [under_tied]; try contradiction.
  - intros [<- [-> T]]. cbn [step step_w].
    change (32768%Z, fw) with (at_32k fw).
    rewrite (wrapped_call_w_15 data_call data_wf p fw given room).
    pose proof (wrapped_alike
      (call_fast zlib_checks as_zlib true) (data_call 32768) data_f data_wf
      tied (fun c1 c2 g r => call_tied c1 c2 g r) data_tied p f fw given room T)
      as A.
    unfold zlib_wrapped_call_f. unfold alike_w in A.
    destruct (wrapped_call (call_fast zlib_checks as_zlib true) data_f
                (p, f) given room) as [[[[s1 [p1 c1]] t1] r1]|];
      destruct (wrapped_call (data_call 32768) data_wf (p, fw) given room)
        as [[[[s2 [p2 c2]] t2] r2]|]; try contradiction; [|exact I].
    destruct A as [-> [-> [-> [-> T']]]].
    cbn [option_map answer_same at_32k under_tied]. now repeat split.
  - intro T. cbn [step step_w]. change (2 ^ 15)%Z with 32768%Z.
    pose proof (call_tied f fw given room T) as A. unfold alike in A.
    destruct (call_fast zlib_checks as_zlib true f given room)
      as [[[[s1 c1] t1] r1]|];
      destruct (data_call 32768 fw given room) as [[[[s2 c2] t2] r2]|];
      try contradiction; [|exact I].
    destruct A as [-> [-> [-> T']]]. now repeat split.
Qed.

(** **Asked for 15, one whole call answers what [Whole.v]'s answers,**
    and what is kept stays tied. *)
Theorem any_call_15 s t c :
  whole_tied s t ->
  match whole_call s c, any_call t c with
  | Some (a, s'), Some (aw, t') => a = aw /\ whole_tied s' t'
  | None, None => True
  | _, _ => False
  end.
Proof.
  destruct s as [u w ci co]; destruct t as [uw b ww ciw cow].
  intros [T [B [Ew [Ei Eo]]]]. cbn in T, B, Ew, Ei, Eo. subst b ww ciw cow.
  unfold whole_call, any_call.
  cbn [win win_w under under_w bits counted_in counted_in_w counted_out
       counted_out_w].
  destruct w.
  - (* not yet asked for *)
    pose proof (step_tied u uw (InflateStream.given c) (InflateStream.room c) T)
      as S.
    destruct (step u (InflateStream.given c) (InflateStream.room c))
      as [[[stop u'] taken]|];
      destruct (step_w 15 uw (InflateStream.given c) (InflateStream.room c))
        as [[[stopw uw'] takenw]|]; try contradiction; [|exact I].
    destruct S as [<- [<- T']].
    rewrite <- (data_so_far_tied _ _ T), <- (data_so_far_tied _ _ T').
    rewrite <- (wants_window_tied _ _ stop (InflateStream.how c) _ T').
    destruct (wants_window u' stop (InflateStream.how c) _ &&
              negb (InflateStream.granted c)).
    + rewrite (adler_tied _ _ co T). split; [reflexivity|].
      repeat split; assumption.
    + rewrite (adler_tied _ _ _ T'). split; [reflexivity|].
      repeat split; assumption.
  - (* made *)
    pose proof (step_tied u uw (InflateStream.given c) (InflateStream.room c) T)
      as S.
    destruct (step u (InflateStream.given c) (InflateStream.room c))
      as [[[stop u'] taken]|];
      destruct (step_w 15 uw (InflateStream.given c) (InflateStream.room c))
        as [[[stopw uw'] takenw]|]; try contradiction; [|exact I].
    destruct S as [<- [<- T']].
    rewrite <- (data_so_far_tied _ _ T), <- (data_so_far_tied _ _ T').
    cbn [andb]. rewrite (adler_tied _ _ _ T'). split; [reflexivity|].
    repeat split; assumption.
  - (* refused *)
    rewrite (adler_tied _ _ co T). split; [reflexivity|].
    repeat split; assumption.
Qed.

(** **Whatever the calls, the two runs are the same run.** *)
Theorem run_any_15 : forall cs s t,
  whole_tied s t -> run_any t cs = run s cs.
Proof.
  induction cs as [|c cs IH]; intros s t T; [reflexivity|].
  cbn [run run_any]. pose proof (any_call_15 s t c T) as A.
  destruct (whole_call s c) as [[a s']|];
    destruct (any_call t c) as [[aw t']|]; try contradiction; [|reflexivity].
  destruct A as [<- T']. now rewrite (IH s' t' T').
Qed.

Corollary run_any_15_from_start k cs :
  run_any (start_any k 15) cs = run (start k) cs.
Proof. apply run_any_15, start_tied. Qed.
