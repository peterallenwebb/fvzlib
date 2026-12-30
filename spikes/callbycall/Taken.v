(** * The window settings zlib takes, and the window the function then has

    [AnyWindow.v] carries the setting given to [inflateInit2] as a
    number, and says nothing of which numbers zlib takes.  The trial
    asks zlib: it takes 8 to 15 for a raw stream, and 0 or 8 to 15 for
    a zlib stream, where 0 takes the window from the header.  [taken]
    is that, as a predicate to state theorems under.

    **With a setting that is taken, the window of every state a run
    comes to is one zlib makes,** a power of two from 256 bytes to
    32,768: [the_window_is_one_zlib_makes].  **With a size asked for,
    the window is of that size,** of a raw stream always and of a zlib
    stream once its header is read and not refused:
    [the_window_is_the_one_asked_for].  Whatever the calls, if what
    they are given is bytes.

    This is of the function.  That zlib takes these settings and no
    others is on test: [edge.c] asks it.  Nothing here says what
    a smaller window does to the data: that is still on test only.

    Written in scratch on 2026-12-29 and brought here on 2026-12-30,
    when the eighth review asked that further theorems of windows
    carry the settings as a predicate. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall.
Require Import Window WindowFast WindowCall WindowZ.
Require InflateStream.
Require Import Whole AnyWindow.
Import ListNotations.

Module S := InflateStream.

(** ** The settings that are taken *)

(** [taken k asked]: [inflateInit2] takes the setting [asked] for a
    stream of kind [k].  For raw Deflate the caller writes it negative:
    here it is the logarithm of the window's size, as in [AnyWindow.v]. *)
Definition taken (k : S.kind) (asked : Z) : Prop :=
  match k with
  | S.Raw => (8 <= asked <= 15)%Z
  | S.Zlib_wrapped => (asked = 0 \/ 8 <= asked <= 15)%Z
  end.

Definition taken_b (k : S.kind) (asked : Z) : bool :=
  match k with
  | S.Raw => ((8 <=? asked) && (asked <=? 15))%Z
  | S.Zlib_wrapped => ((asked =? 0) || ((8 <=? asked) && (asked <=? 15)))%Z
  end.

Lemma taken_decided k asked : taken_b k asked = true <-> taken k asked.
Proof.
  destruct k; unfold taken_b, taken;
    rewrite ?orb_true_iff, ?andb_true_iff, ?Z.eqb_eq, ?Z.leb_le; tauto.
Qed.

(** A window zlib makes: 256 bytes to 32768, a power of two. *)
Definition a_window (W : Z) : Prop := exists b, (8 <= b <= 15)%Z /\ W = (2 ^ b)%Z.

Lemma a_window_bounds W : a_window W -> (256 <= W <= 32768)%Z.
Proof.
  intros [b [Hb ->]]. split.
  - change 256%Z with (2 ^ 8)%Z. apply Z.pow_le_mono_r; lia.
  - change 32768%Z with (2 ^ 15)%Z. apply Z.pow_le_mono_r; lia.
Qed.

(** ** The window of a header *)

Lemma window_of_fine asked cmf flg W :
  (0 <= cmf)%Z -> header_ok cmf flg = true ->
  (asked = 0 \/ 8 <= asked <= 15)%Z ->
  window_of asked cmf = Some W ->
  a_window W /\ (asked <> 0%Z -> W = (2 ^ asked)%Z).
Proof.
  intros P Ok T. unfold header_ok in Ok.
  rewrite !andb_true_iff, Z.leb_le in Ok. destruct Ok as [[_ Le] _].
  assert (0 <= cmf / 16)%Z by (apply Z.div_pos; lia).
  unfold window_of. cbv zeta.
  destruct (asked =? 0)%Z eqn:E0.
  - intro H'. injection H' as <-. split; [|apply Z.eqb_eq in E0; lia].
    exists (cmf / 16 + 8)%Z. split; [lia | reflexivity].
  - destruct (asked <? cmf / 16 + 8)%Z; [discriminate|].
    intro H'. injection H' as <-. apply Z.eqb_neq in E0.
    split; [|reflexivity]. exists asked. split; [lia | reflexivity].
Qed.

Lemma forall_firstn {A : Type} (P : A -> Prop) n : forall l,
  Forall P l -> Forall P (firstn n l).
Proof.
  induction n as [|n IH]; intros l H; [constructor|].
  destruct H; cbn [firstn]; constructor; auto.
Qed.

(** ** The wrapper keeps the window, once the header is read *)

Definition not_head (p : zplace) : Prop := forall g, p <> ZHead g.

Section Keeps.
  Context {C : Type}.
  Variable call : Z -> C -> list Z -> nat -> option (rstop * C * nat * nat).
  Variable data_of : C -> list Z.

  Local Abbreviation cw := (call_cw call).
  Local Abbreviation dw := (data_cw data_of).
  Local Abbreviation WC := (with_window (C := C)).

  Lemma check_keeps (c : WC) got given room before stop p' (c' : WC) t r :
    check_part dw c got given room before = Some (stop, (p', c'), t, r) ->
    c' = c /\ not_head p'.
  Proof.
    unfold check_part. destruct (fill 4 got given) as [got' n].
    destruct (length got' <? 4); [|destruct (_ =? _)%Z];
      intro H; injection H as _ <- <- _ _; (split; [reflexivity|]);
      intros g; discriminate.
  Qed.

  Lemma data_keeps (c : WC) given room before stop p' (c' : WC) t r :
    data_part cw dw c given room before = Some (stop, (p', c'), t, r) ->
    fst c' = fst c /\ not_head p'.
  Proof.
    unfold data_part.
    destruct (cw c given room) as [[[[st c1] tk] rm]|] eqn:E; [|discriminate].
    assert (F : fst c1 = fst c).
    { destruct c as [W c0]. unfold call_cw in E.
      destruct (call W c0 given room) as [[[[s0 c0'] t0] r0]|];
        [|discriminate].
      cbn [option_map] in E. injection E as _ <- _ _. reflexivity. }
    destruct st.
    - intro H. destruct (check_keeps _ _ _ _ _ _ _ _ _ _ H) as [-> N].
      split; [exact F | exact N].
    - intro H; injection H as _ <- <- _ _. split; [exact F|]. intros g; discriminate.
    - intro H; injection H as _ <- <- _ _. split; [exact F|]. intros g; discriminate.
    - intro H; injection H as _ <- <- _ _. split; [exact F|]. intros g; discriminate.
  Qed.

  Lemma id_keeps (c : WC) got given room before stop p' (c' : WC) t r :
    id_part c got given room before = Some (stop, (p', c'), t, r) ->
    c' = c /\ not_head p'.
  Proof.
    unfold id_part. destruct (fill 4 got given) as [got' n].
    destruct (length got' <? 4);
      intro H; injection H as _ <- <- _ _; (split; [reflexivity|]);
      intros g; discriminate.
  Qed.

  Lemma wrapped_keeps p (c : WC) given room stop p' (c' : WC) t r :
    not_head p ->
    wrapped_call cw dw (p, c) given room = Some (stop, (p', c'), t, r) ->
    fst c' = fst c /\ not_head p'.
  Proof.
    intro N. unfold wrapped_call.
    destruct p as [g|g|id| |g| |].
    - exfalso. exact (N g eq_refl).
    - intro H. destruct (id_keeps _ _ _ _ _ _ _ _ _ _ H) as [-> N'].
      split; [reflexivity | exact N'].
    - intro H. injection H as _ <- <- _ _. split; [reflexivity | exact N].
    - apply data_keeps.
    - intro H. destruct (check_keeps _ _ _ _ _ _ _ _ _ _ H) as [-> N'].
      split; [reflexivity | exact N'].
    - intro H. injection H as _ <- <- _ _. split; [reflexivity | exact N].
    - intro H. injection H as _ <- <- _ _. split; [reflexivity | exact N].
  Qed.

  (** The header: the stream stays in it, or is refused, or has a
      window zlib makes; and with a size asked for, that size. *)
  Lemma head_keeps asked (c : WC) got given room stop p' (c' : WC) t r :
    all_bytes got -> all_bytes given ->
    (asked = 0 \/ 8 <= asked <= 15)%Z ->
    head_part_w call data_of asked c got given room
    = Some (stop, (p', c'), t, r) ->
    (exists g, p' = ZHead g /\ all_bytes g /\ c' = c) \/
    (p' = ZBad /\ c' = c) \/
    (not_head p' /\ a_window (fst c') /\
     (asked <> 0%Z -> fst c' = (2 ^ asked)%Z)).
  Proof.
    intros Bg Bv T. unfold head_part_w.
    destruct (fill 2 got given) as [got' n] eqn:Ef.
    assert (Bg' : all_bytes got').
    { unfold fill in Ef. injection Ef as <- _. apply Forall_app. split;
        [exact Bg | apply forall_firstn; exact Bv]. }
    destruct got' as [|cmf [|flg [|x l]]].
    - intro H. injection H as _ <- <- _ _. left. exists []. repeat split. exact Bg'.
    - intro H. injection H as _ <- <- _ _. left. exists [cmf]. repeat split. exact Bg'.
    - destruct (header_ok cmf flg) eqn:Ok.
      + assert (P : (0 <= cmf)%Z).
        { inversion Bg' as [|? ? Hc _]. destruct Hc. assumption. }
        destruct (window_of asked cmf) as [W|] eqn:Ew.
        * destruct (window_of_fine _ _ _ _ P Ok T Ew) as [AW As].
          destruct (fdict_set flg).
          -- intro H. right. right. destruct (id_keeps _ _ _ _ _ _ _ _ _ _ H) as [-> N'].
             split; [exact N'|]. split; [exact AW | exact As].
          -- intro H. right. right.
             destruct (data_keeps _ _ _ _ _ _ _ _ _ H) as [F N'].
             cbn [fst] in F. rewrite F.
             split; [exact N'|]. split; [exact AW | exact As].
        * intro H. injection H as _ <- <- _ _. right. left. split; reflexivity.
      + intro H. injection H as _ <- <- _ _. right. left. split; reflexivity.
    - intro H. injection H as _ <- <- _ _. left. exists (cmf :: flg :: x :: l).
      repeat split. exact Bg'.
  Qed.
End Keeps.

(** ** Every state a run comes to *)

(** The calls made of a stream, one after another. *)
Inductive ran : whole_w -> list S.call -> whole_w -> Prop :=
| ran_nil s : ran s [] s
| ran_cons s c a s1 cs s' :
    any_call s c = Some (a, s1) -> ran s1 cs s' -> ran s (c :: cs) s'.

(** What holds of the function's state, with [asked] set.  A zlib
    stream: its window is one zlib makes; in the header, what is held
    is bytes; past the header, and not refused, with a size asked for
    the window is of that size.  A raw stream: the setting is 8 to 15. *)
Definition fine (asked : Z) (s : whole_w) : Prop :=
  bits s = asked /\
  match under_w s with
  | WrappedW (p, (W, _)) =>
      (asked = 0 \/ 8 <= asked <= 15)%Z /\ a_window W /\
      match p with
      | ZHead got => all_bytes got
      | ZBad => True
      | _ => asked <> 0%Z -> W = (2 ^ asked)%Z
      end
  | BareW _ => (8 <= asked <= 15)%Z
  end.

Lemma start_fine k asked : taken k asked -> fine asked (start_any k asked).
Proof.
  intro T. split; [reflexivity|]. destruct k; cbn [start_any under_w].
  - split; [exact T|]. split; [|constructor].
    exists 15%Z. split; [lia | reflexivity].
  - exact T.
Qed.

(** One call changes the setting never, and what is under it only by
    its step. *)
Lemma any_call_under s c a s1 :
  any_call s c = Some (a, s1) ->
  bits s1 = bits s /\
  (under_w s1 = under_w s \/
   exists stop taken,
     step_w (bits s) (under_w s) (S.given c) (S.room c)
     = Some (stop, under_w s1, taken)).
Proof.
  unfold any_call.
  assert (Go : match step_w (bits s) (under_w s) (S.given c) (S.room c) with
               | None => None
               | Some (stop, u', taken) =>
                   let wrote := skipn (length (data_so_far_w (under_w s)))
                                  (data_so_far_w u') in
                   let ask := match win_w s with
                              | Unasked =>
                                  wants_window_w u' stop (S.how c) wrote
                              | _ => false
                              end in
                   if ask && negb (S.granted c) then
                     Some ({| S.ret := S.Z_MEM_ERROR;
                              S.used := taken; S.written := wrote;
                              S.asked := true;
                              S.total_in := counted_in_w s;
                              S.total_out := counted_out_w s;
                              S.adler :=
                                adler_of_w (under_w s) (counted_out_w s) |},
                           {| under_w := u'; bits := bits s; win_w := No_memory;
                              counted_in_w := counted_in_w s;
                              counted_out_w := counted_out_w s |})
                   else
                     let tin := counted_in_w s + taken in
                     let tout := counted_out_w s + length wrote in
                     Some ({| S.ret := ret_of (S.how c) stop taken wrote;
                              S.used := taken; S.written := wrote;
                              S.asked := ask;
                              S.total_in := tin; S.total_out := tout;
                              S.adler := adler_of_w u' tout |},
                           {| under_w := u'; bits := bits s;
                              win_w := if ask then Made else win_w s;
                              counted_in_w := tin; counted_out_w := tout |})
               end = Some (a, s1) ->
               bits s1 = bits s /\
               (under_w s1 = under_w s \/
                exists stop taken,
                  step_w (bits s) (under_w s) (S.given c) (S.room c)
                  = Some (stop, under_w s1, taken))).
  { destruct (step_w (bits s) (under_w s) (S.given c) (S.room c))
      as [[[stop u'] taken]|]; [|discriminate].
    cbv zeta.
    match goal with |- (if ?b then _ else _) = _ -> _ => destruct b end;
      intro H; injection H as _ <-; cbn [bits under_w];
      (split; [reflexivity|]); right; exists stop, taken; reflexivity. }
  destruct (win_w s); try exact Go.
  intro H. injection H as _ <-. split; [reflexivity | left; reflexivity].
Qed.

Lemma step_fine asked s c a s1 :
  fine asked s -> all_bytes (S.given c) ->
  any_call s c = Some (a, s1) -> fine asked s1.
Proof.
  intros [Eb F] Bv H.
  destruct (any_call_under _ _ _ _ H) as [Eb1 [Eu | [stop [tk St]]]].
  - split; [congruence|]. rewrite Eu. exact F.
  - split; [congruence|]. rewrite Eb in St.
    revert St. generalize (under_w s1). intros u1 St.
    destruct (under_w s) as [[p [W c0]]|c0]; revert St; unfold step_w.
    + destruct F as [T [AW Fp]].
      match goal with
      | |- match ?t with _ => _ end = _ -> _ =>
          destruct t as [[[[st [p' [W' c0']]] t0] r0]|] eqn:E
      end; [|intro St; discriminate St].
      intro St. injection St as _ <- _. split; [exact T|].
      unfold wrapped_call_w in E.
      destruct p as [g|g|id| |g| |].
      * destruct (head_keeps _ _ _ _ _ _ _ _ _ _ _ _ Fp Bv T E)
          as [[g' [-> [Bg' Ec]]] | [[-> Ec] | [N [AW' As]]]].
        -- injection Ec as -> _. split; [exact AW | exact Bg'].
        -- injection Ec as -> _. split; [exact AW | exact I].
        -- cbn [fst] in AW', As. split; [exact AW'|].
           destruct p'; try exact As; try exact I.
           exfalso. exact (N got eq_refl).
      * assert (Np : not_head (ZId g)) by (intros g'; discriminate).
        destruct (wrapped_keeps _ _ _ _ _ _ _ _ _ _ _ Np E) as [Ew N].
        cbn [fst] in Ew. subst W'. split; [exact AW|].
        destruct p'; try exact Fp; try exact I. exfalso. exact (N got eq_refl).
      * assert (Np : not_head (ZAsked id)) by (intros g'; discriminate).
        destruct (wrapped_keeps _ _ _ _ _ _ _ _ _ _ _ Np E) as [Ew N].
        cbn [fst] in Ew. subst W'. split; [exact AW|].
        destruct p'; try exact Fp; try exact I. exfalso. exact (N got eq_refl).
      * assert (Np : not_head (ZBody)) by (intros g'; discriminate).
        destruct (wrapped_keeps _ _ _ _ _ _ _ _ _ _ _ Np E) as [Ew N].
        cbn [fst] in Ew. subst W'. split; [exact AW|].
        destruct p'; try exact Fp; try exact I. exfalso. exact (N got eq_refl).
      * assert (Np : not_head (ZCheck g)) by (intros g'; discriminate).
        destruct (wrapped_keeps _ _ _ _ _ _ _ _ _ _ _ Np E) as [Ew N].
        cbn [fst] in Ew. subst W'. split; [exact AW|].
        destruct p'; try exact Fp; try exact I. exfalso. exact (N got eq_refl).
      * assert (Np : not_head (ZEnd)) by (intros g'; discriminate).
        destruct (wrapped_keeps _ _ _ _ _ _ _ _ _ _ _ Np E) as [Ew N].
        cbn [fst] in Ew. subst W'. split; [exact AW|].
        destruct p'; try exact Fp; try exact I. exfalso. exact (N got eq_refl).
      * (* refused: it stays refused *)
        unfold wrapped_call in E. injection E as _ <- <- _ _ _.
        split; [exact AW | exact I].
    + match goal with
      | |- match ?t with _ => _ end = _ -> _ =>
          destruct t as [[[[st c0'] t0] r0]|]
      end; [|intro St; discriminate St].
      intro St. injection St as _ <- _. exact F.
Qed.

Lemma ran_fine asked cs : forall s s',
  fine asked s -> (forall c, In c cs -> all_bytes (S.given c)) ->
  ran s cs s' -> fine asked s'.
Proof.
  induction cs as [|c cs IH]; intros s s' F B R;
    inversion R as [|s0 c0 a s1 cs0 s0' H R']; subst; [exact F|].
  apply (IH s1 s'); [|intros c' I'; apply B; right; exact I' | exact R'].
  exact (step_fine _ _ _ _ _ F (B c (or_introl eq_refl)) H).
Qed.

(** **With a setting that zlib takes, the window of every state a run
    comes to is one zlib makes: a power of two from 256 bytes to
    32768.**  Whatever the calls, if what they are given is bytes. *)
Theorem the_window_is_one_zlib_makes k asked cs s :
  taken k asked -> (forall c, In c cs -> all_bytes (S.given c)) ->
  ran (start_any k asked) cs s ->
  a_window (window_bytes s) /\ (256 <= window_bytes s <= 32768)%Z.
Proof.
  intros T B R.
  pose proof (ran_fine asked cs _ _ (start_fine k asked T) B R) as [Eb F].
  assert (A : a_window (window_bytes s)).
  { unfold window_bytes. destruct (under_w s) as [[p [W c0]]|c0].
    - exact (proj1 (proj2 F)).
    - exists asked. split; [exact F | now rewrite Eb]. }
  split; [exact A | exact (a_window_bounds _ A)].
Qed.

(** **With a size asked for, the window is of that size:** of a raw
    stream always, and of a zlib stream once its header is read and
    not refused. *)
Theorem the_window_is_the_one_asked_for k asked cs s :
  taken k asked -> asked <> 0%Z ->
  (forall c, In c cs -> all_bytes (S.given c)) ->
  ran (start_any k asked) cs s ->
  match under_w s with
  | WrappedW (ZHead _, _) | WrappedW (ZBad, _) => True
  | _ => window_bytes s = (2 ^ asked)%Z
  end.
Proof.
  intros T N B R.
  pose proof (ran_fine asked cs _ _ (start_fine k asked T) B R) as [Eb F].
  unfold window_bytes. destruct (under_w s) as [[p [W c0]]|c0].
  - destruct F as [_ [_ Fp]]. destruct p; try exact I; exact (Fp N).
  - now rewrite Eb.
Qed.
