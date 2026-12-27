(** * With any window, the function reads the items the stream has

    So a smaller window can make a call refuse, and can not make it
    write a wrong byte. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts DeflateDecodeComplete.
Require Import Resume Items Timing Room RoomEnd Window.
Import ListNotations.

(** Whatever the window, what a call has written and what waits are the
    data of the items read from where the call began, as with
    [go_room_reads] of [RoomEnd.v]. *)
Lemma go_room_w_reads how r wr W n0 : forall fuel p out pend dp bits room
    stop' p' out' pend' far' dp' reach' bits' room',
  go_room_w how r wr W n0 fuel p out pend dp false bits room
  = Some (stop', (p', out', pend', far', dp', reach'), bits', room') ->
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
    intros p out pend dp bits room stop' p' out' pend' far' dp' reach' bits'
      room' H;
    cbn [go_room_w] in H; cbv zeta in H;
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
         apply Stay;
         [discriminate || reflexivity | discriminate])]);
    (destruct (Z.ltb _ _);
     [destruct (far_waits r && (room - k =? 0));
      (inversion H; subst; clear H; rewrite app_nil_r;
       apply Stay;
       [discriminate || reflexivity | discriminate])|]).
  - discriminate.
  - destruct (item_z_extends _ _ _ _ _ _ _ I) as [more Em].
    assert (Eo : (out ++ pend) ++ skipn (length (out ++ pend)) out1 = out1).
    { rewrite Em, skipn_app, skipn_all, Nat.sub_diag, skipn_O.
      reflexivity. }
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [mid [R [Hf Hd]]].
    rewrite Eo in R.
    exists mid. split; [|split; assumption].
    eapply reads_one; [exact E | exact I | exact R].
Qed.

(** A call made after a copy from too far back was passed over reads
    nothing. *)
Lemma far_keeps_w how r wr W n0 fuel p out pend dp bits room stop' s' bits' room' :
  go_room_w how r wr W n0 fuel p out pend dp true bits room
  = Some (stop', s', bits', room') ->
  place_of (forget s') = p /\ all_data (forget s') = out ++ pend /\
  passed_far (forget s') = true.
Proof.
  intro H.
  destruct fuel; cbn [go_room_w] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    pose proof (firstn_skipn k pend) as FS;
    (destruct (skipn k pend) as [|x l] eqn:Sk;
     [rewrite app_nil_r in FS|]);
    inversion H; subst; clear H;
    unfold place_of, all_data, written, pending, passed_far;
    cbn [forget fst snd];
    rewrite <- ?app_assoc, ?app_nil_r, ?FS; repeat split; reflexivity.
Qed.

(** ** Calls *)

(** As [room_calls] of [RoomEnd.v], of the function with a window. *)
Inductive room_calls_w (how : checks) (r : rules) (wr : wrules) (W : Z) :
  kept_w -> list bool -> list (list Z * nat) -> rstop -> kept_w ->
  list bool -> Prop :=
| room_last_w s held piece room stop' s' rest room' :
    room_call_w how r wr W s held piece room = Some (stop', s', rest, room') ->
    room_calls_w how r wr W s held [(piece, room)] stop' s' rest
| room_more_w s held piece room calls stop1 s1 rest1 room1 stop' s' rest :
    calls <> [] ->
    room_call_w how r wr W s held piece room = Some (stop1, s1, rest1, room1) ->
    room_calls_w how r wr W s1 rest1 calls stop' s' rest ->
    room_calls_w how r wr W s held ((piece, room) :: calls) stop' s' rest.

Section Sound.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.
  Variable wr : wrules.
  Variable W : Z.

  Let reads := Resume.reads ended (item how).

  (** What holds between calls, whatever they answer and whatever the
      window: [between_calls] of [RoomEnd.v], of what is kept without
      the window's two numbers. *)
  Definition between_calls_w (s : kept_w) (held given : list bool) : Prop :=
    exists mid,
      reads (Block, []) given (place_of (forget s), all_data (forget s)) mid /\
      (passed_far (forget s) = false -> mid = held).

  Lemma call_keeps_w s held given piece room stop1 s1 rest1 room1 :
    room_call_w how r wr W s held piece room = Some (stop1, s1, rest1, room1) ->
    between_calls_w s held given ->
    between_calls_w s1 rest1 (given ++ bits_of_bytes piece).
  Proof.
    intros C [mid [R F]]. destruct s as [[[[[p out] pend] far] dp] reach].
    cbn [forget place_of all_data written pending passed_far fst snd] in R, F.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes piece) Logic.I
                  (whole_bytes piece) R) as R'.
    assert (Go : go_room_w how r wr W (length out)
                   (S (length (held ++ bits_of_bytes piece))) p out pend dp
                   far (held ++ bits_of_bytes piece) room
                 = Some (stop1, s1, rest1, room1) ->
                 between_calls_w s1 rest1 (given ++ bits_of_bytes piece)).
    { intro G. destruct far.
      - destruct (far_keeps_w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)
          as [Ep [Ed Ef]].
        exists (mid ++ bits_of_bytes piece). rewrite Ep, Ed.
        split; [exact R'|]. intro X. rewrite Ef in X. discriminate.
      - specialize (F eq_refl). subst mid.
        destruct s1 as [[[[[p1 out1] pend1] far1] dp1] reach1].
        destruct (go_room_w_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)
          as [mid0 [Rz [Hf _]]].
        apply reads_z_reads in Rz.
        exists mid0.
        cbn [forget place_of all_data written pending passed_far fst snd].
        split; [exact (reads_trans _ _ _ _ _ _ _ _ R' Rz) | exact Hf]. }
    unfold room_call_w in C.
    destruct pend as [|x pend]; [exact (Go C)|].
    destruct (waiting_looked_at wr && (0 <? room)
              && Z.ltb (Z.min W (Z.of_nat (length out))) dp);
      [|exact (Go C)].
    inversion C; subst; clear C.
    exists (mid ++ bits_of_bytes piece).
    cbn [forget place_of all_data written pending passed_far fst snd].
    split; [exact R'|]. intro X. now rewrite (F X).
  Qed.

  Lemma calls_keep_w calls : forall s held given stop' s' rest,
    between_calls_w s held given ->
    room_calls_w how r wr W s held calls stop' s' rest ->
    exists mid,
      reads (Block, [])
        (given ++ bits_of_bytes (concat (map fst calls)))
        (place_of (forget s'), all_data (forget s')) mid.
  Proof.
    induction calls as [|c calls IH]; intros s held given stop' s' rest V H;
      inversion H; subst; clear H.
    - match goal with
      | C : room_call_w _ _ _ _ _ _ _ _ = Some _ |- _ =>
          destruct (call_keeps_w _ _ given _ _ _ _ _ _ C V) as [mid [R _]]
      end.
      cbn [map fst concat]. rewrite app_nil_r. now exists mid.
    - match goal with
      | C : room_call_w _ _ _ _ _ _ _ _ = Some _ |- _ =>
          pose proof (call_keeps_w _ _ given _ _ _ _ _ _ C V) as V1
      end.
      cbn [map fst concat]. rewrite bits_of_bytes_app, app_assoc.
      match goal with
      | Rest : room_calls_w _ _ _ _ _ _ calls _ _ _ |- _ =>
          exact (IH _ _ _ _ _ _ V1 Rest)
      end.
  Qed.

  (** **Whatever the window, and whatever the calls answer, what is
      written, and what is read and still to write, are the start of
      the stream's data.**  [more] is the rest of the stream, not yet
      given.  So a smaller window can make a call refuse, and can not
      make it write a wrong byte. *)
  Theorem window_written_is_right calls stop' s' rest more data used :
    forallb is_byteb (concat (map fst calls) ++ more) = true ->
    inflate_as how (concat (map fst calls) ++ more) = Decoded data used ->
    room_calls_w how r wr W start_w [] calls stop' s' rest ->
    exists tail,
      data = written (forget s') ++ pending (forget s') ++ tail.
  Proof.
    intros B D H.
    assert (V : between_calls_w start_w [] [])
      by (exists []; split; [constructor | reflexivity]).
    destruct (calls_keep_w calls _ _ _ _ _ _ V H) as [mid R].
    cbn [app] in R.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, []) _ _ _ (bits_of_bytes more) Logic.I
                  (whole_bytes more) R) as R'.
    rewrite <- bits_of_bytes_app in R'.
    pose proof (whole_agrees how rd Hfollows Hun _ B) as Wh.
    rewrite D in Wh. destruct Wh as [rest0 [[R0 E0] _]].
    pose proof (reads_then_done _ _ _ _ _ _ _ R' R0 E0) as R2.
    destruct (reads_extends _ _ _ _ _ R2) as [tail T]. cbn [snd] in T.
    exists tail. unfold all_data in T. now rewrite T, app_assoc.
  Qed.
End Sound.

(** For zlib's reading of Deflate. *)
Definition zlib_window_written_is_right :=
  window_written_is_right zlib_checks zlib_1_4 zlib_checks_follow
    zlib_unambiguous.
