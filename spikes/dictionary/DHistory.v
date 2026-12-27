(** * The data a stream gives with a dictionary before it

    A DRAFT, for step 7 of the design of Milestone 4.  Seen by no
    review.

    The function for the data of [spikes/shortread], started with data
    already before it.  If its calls say the stream has ended, what it
    holds is what the trusted text of Deflate gives for the bytes with
    that data before them: [blocks] of [spec/format/Deflate.v], whose
    third argument is the data before the blocks. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne Needs CallTook.
Import ListNotations.

Section History.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.

  Let reads := Resume.reads ended (item how).

  (** The function started with [before] as the data so far. *)
  Definition start_with (before : list Z) : kept_state :=
    (Block, before, [], false).

  (** What the calls have read, from the start of a stream that has
      [before] before it.  [calls_read] of [RoomEnd.v], with [before]
      for the empty data. *)
  Lemma calls_read_from before calls : forall s held given s' rest,
    passed_far s = false ->
    reads (Block, before) given (place_of s, all_data s) held ->
    room_calls how r s held calls RDone s' rest ->
    reads (Block, before)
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
                    (Block, before) _ _ _ (bits_of_bytes piece) Logic.I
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
        exact (far_calls_never_done how r calls (p1, out1, pend1, true) rest1
                 RDone s' rest eq_refl Rest eq_refl).
      + rewrite (Hf eq_refl) in Rall.
        cbn [map fst concat]. rewrite bits_of_bytes_app, app_assoc.
        exact (IH (p1, out1, pend1, false) rest1 _ s' rest eq_refl Rall
                 Rest).
  Qed.

  (** **The end, with data before.**  Give the function bytes in any
      pieces, with any room, from a start that has [before] as the data
      so far.  If a call says the stream has ended, then none is left to
      write, and what the function holds is what the trusted relation
      gives for those bytes as a series of blocks with [before] before
      them. *)
  Theorem end_with_history before calls s' rest :
    room_calls how r (start_with before) [] calls RDone s' rest ->
    pending s' = [] /\
    blocks rd (bits_of_bytes (concat (map fst calls))) before (written s')
      rest.
  Proof.
    intro H.
    assert (R0 : reads (Block, before) []
                   (place_of (start_with before), all_data (start_with before))
                   []).
    { unfold start_with, place_of, all_data, written, pending.
      cbn [fst snd]. rewrite app_nil_r. constructor. }
    destruct (calls_read_from before calls (start_with before) [] [] s' rest
                eq_refl R0 H) as [R [En Pn]].
    split; [exact Pn|].
    cbn [app] in R.
    set (bits := bits_of_bytes (concat (map fst calls))) in *.
    assert (Run : Resume.run ended (item how) (Block, before) bits Done
                    (place_of s', all_data s') rest)
      by (split; [exact R | exact En]).
    unfold all_data in Run. rewrite Pn, app_nil_r in Run.
    pose proof (blocks_reads how rd Hfollows Hun (S (length bits)) bits before)
      as W.
    destruct (decode_blocks how (S (length bits)) bits before)
      as [[out' rest0]| |] eqn:D.
    - assert (Run0 : Resume.run ended (item how) (Block, before) bits Done
                       (End, out') rest0)
        by (split; [exact W | reflexivity]).
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [_ [Es Er]].
      injection Es as _ Ed. subst rest0. rewrite Ed.
      exact (decode_blocks_ok how rd _ Hfollows _ _ _ _ D).
    - destruct W as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
    - destruct (W ltac:(lia)) as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
  Qed.
End History.

(** ** In the decided shape, for any calls

    [took] and [took_kept] of [CallTook.v], with data before the
    stream.  The proofs are those, with [before] for the empty data. *)
Section Shaped.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.
  Variable exact : bool.

  Local Abbreviation reads := (Resume.reads ended (item how)).

  (** [took_after before c T]: the function, started with [before] as
      the data so far, has taken exactly the bytes [T]. *)
  Definition took_after (before : list Z) (c : shaped (K := kept_state))
      (T : list Z) : Prop :=
    let '(k, held, failed) := c in
    failed = false /\ fine_kept k /\
    (passed_far k = false ->
     reads (Block, before) (bits_of_bytes T) (place_of k, all_data k) held /\
     tight how k held).

  Definition shaped_with (before : list Z) : shaped (K := kept_state) :=
    (start_with before, [], false).

  Lemma took_after_start before : took_after before (shaped_with before) [].
  Proof.
    split; [reflexivity | split; [exact I|]].
    intros _. split; [|left; cbn; lia].
    unfold start_with, place_of, all_data, written, pending.
    cbn [fst snd]. rewrite app_nil_r. constructor.
  Qed.

  Lemma took_after_kept before c T given room stop c' taken room' :
    took_after before c T ->
    call_slow how r exact c given room = Some (stop, c', taken, room') ->
    stop <> RRefused -> took_after before c' (T ++ firstn taken given).
  Proof.
    destruct c as [[k held] failed]. intros [Ef [F Tk]] C NR. subst failed.
    destruct c' as [[k' held'] failed'].
    pose proof C as C0. unfold call_slow, shaped_call in C.
    destruct (room_call how r k held given room)
      as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
    destruct (room_call_leaves_an_end how rd Hfollows Hun r _ _ _ _ _ _ _ _
                F Un) as [F' [front Efront]].
    assert (Lrest : length rest <= length held + 8 * length given).
    { apply (f_equal (@length bool)) in Efront.
      rewrite !length_app, bits_of_bytes_length in Efront. lia. }
    (* what the call answered *)
    assert (A : stop0 = stop /\ k0 = k' /\ failed' = false /\
                (stop = RWants -> held' = rest) /\
                (stop <> RWants ->
                 held' = firstn (length rest
                                 - 8 * Nat.min (length given)
                                         (length rest / 8)) rest)).
    { destruct stop0; inversion C; subst;
        repeat split; try reflexivity; try discriminate;
        try (intro X; exfalso; now apply X); try (exfalso; now apply NR). }
    destruct A as [-> [-> [-> [HW HN]]]].
    pose proof (slow_nothing_lost how rd Hfollows Hun r exact _ _ _ _ _ _ _
                  _ _ _ _ F C0 Un) as NL.
    split; [reflexivity | split; [exact F'|]]. intro Far'.
    destruct k as [[[p out] pend] far].
    destruct k' as [[[p' out'] pend'] far'].
    cbn [passed_far snd] in Far'. subst far'.
    unfold room_call in Un.
    destruct far.
    { destruct (far_keeps _ _ _ _ _ _ _ _ _ _ _ _ Un) as [_ [_ X]].
      discriminate X. }
    destruct (Tk eq_refl) as [R Ti]. clear Tk.
    cbn [place_of all_data written pending fst snd] in R |- *.
    destruct (go_room_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Un)
      as [mid [Rz [Hmid _]]].
    specialize (Hmid eq_refl). subst mid. apply reads_z_reads in Rz.
    pose proof (reads_kept good ended (item how)
                  (item_good how rd Hfollows Hun) (item_kept how)
                  (Block, before) _ _ _ (bits_of_bytes given) Logic.I
                  (whole_bytes given) R) as R'.
    pose proof (reads_trans _ _ _ _ _ _ _ _ R' Rz) as R2.
    assert (EB : bits_of_bytes T ++ bits_of_bytes given
                 = bits_of_bytes (T ++ firstn taken given)
                   ++ bits_of_bytes (skipn taken given)).
    { transitivity (bits_of_bytes T
                    ++ bits_of_bytes (firstn taken given
                                      ++ skipn taken given));
        [now rewrite firstn_skipn|].
      rewrite !bits_of_bytes_app. apply app_assoc. }
    split.
    - exact (reads_without how rd Hfollows Hcovers Hun _
               (whole_bytes (skipn taken given)) _ _ _ _ R2
               _ _ Logic.I EB (eq_sym NL)).
    - destruct stop.
      + (* done *)
        rewrite (HN ltac:(discriminate)).
        destruct Ti as [Ti|[Ep Sh]].
        * left. apply few_kept. lia.
        * cbn [pending snd fst] in Ep. subst pend.
          cbn [place_of written fst snd] in Sh.
          destruct (after_short how rd Hfollows Hcovers Hun r
                      _ _ _ _ _ _ _ _ _ _ F (whole_bytes given)
                      Sh Un eq_refl ltac:(discriminate) ltac:(discriminate))
            as [[Er [Ep' Sh']]|L].
          -- right. rewrite Er, all_kept.
             split; [exact Ep' | exact Sh'].
          -- left. apply few_kept. rewrite bits_of_bytes_length in L. lia.
      + (* wants *)
        rewrite (HW eq_refl). right.
        exact (go_room_wants _ _ _ _ _ _ _ _ _ _ _ _ Un).
      + exfalso. now apply NR.
      + (* full *)
        rewrite (HN ltac:(discriminate)).
        destruct Ti as [Ti|[Ep Sh]].
        * left. apply few_kept. lia.
        * cbn [pending snd fst] in Ep. subst pend.
          cbn [place_of written fst snd] in Sh.
          destruct (after_short how rd Hfollows Hcovers Hun r
                      _ _ _ _ _ _ _ _ _ _ F (whole_bytes given)
                      Sh Un eq_refl ltac:(discriminate) ltac:(discriminate))
            as [[Er [Ep' Sh']]|L].
          -- right. rewrite Er, all_kept.
             split; [exact Ep' | exact Sh'].
          -- left. apply few_kept. rewrite bits_of_bytes_length in L. lia.
  Qed.

  (** Bits read to the end of the stream, from a start with [before]
      before it: the trusted relation gives the data kept for those
      bits, as a series of blocks with [before] before them. *)
  Lemma ended_with_history before T p' d' held' :
    reads (Block, before) (bits_of_bytes T) (p', d') held' ->
    ended (p', d') = true ->
    blocks rd (bits_of_bytes T) before d' held'.
  Proof.
    intros R En.
    set (bits := bits_of_bytes T) in *.
    assert (Run : Resume.run ended (item how) (Block, before) bits Done
                    (p', d') held')
      by (split; [exact R | exact En]).
    pose proof (blocks_reads how rd Hfollows Hun (S (length bits)) bits before)
      as W.
    destruct (decode_blocks how (S (length bits)) bits before)
      as [[out' rest0]| |] eqn:D.
    - assert (Run0 : Resume.run ended (item how) (Block, before) bits Done
                       (End, out') rest0)
        by (split; [exact W | reflexivity]).
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [_ [Es Er]].
      injection Es as _ Ed. subst rest0. rewrite Ed.
      exact (decode_blocks_ok how rd _ Hfollows _ _ _ _ D).
    - destruct W as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
    - destruct (W ltac:(lia)) as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
  Qed.

  (** A Deflate stream with data before it: [deflate_as] of the
      trusted text, with [before] where it has the empty data.  A
      DRAFT of what could be trusted text for a dictionary: the owner
      has not read it. *)
  Definition deflate_after (before bytes data : list Z) : Prop :=
    all_bytes bytes /\
    exists rest,
      blocks rd (bits_of_bytes bytes) before (before ++ data) rest /\
      length rest < 8.

  (** With nothing before, it is the trusted text's. *)
  Lemma deflate_after_nothing bytes data :
    deflate_after [] bytes data <-> deflate_as rd bytes data.
  Proof. reflexivity. Qed.

  (** A call that says the stream has ended: the bytes taken in all
      are a Deflate stream, with [before] before it, of the data
      written after [before]. *)
  Lemma took_after_end before c T given room c' taken room' :
    took_after before c T ->
    call_slow how r exact c given room = Some (RDone, c', taken, room') ->
    exists rest,
      blocks rd (bits_of_bytes (T ++ firstn taken given)) before (data_s c')
        rest /\
      length rest < 8.
  Proof.
    intros Tk C.
    pose proof (took_after_kept _ _ _ _ _ _ _ _ _ Tk C ltac:(discriminate))
      as Tk'.
    destruct c as [[k held] failed]. destruct Tk as [Ef _]. subst failed.
    destruct c' as [[k' held'] failed'].
    unfold call_slow, shaped_call in C.
    destruct (room_call how r k held given room)
      as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
    assert (A : stop0 = RDone /\ k0 = k')
      by (destruct stop0; inversion C; subst; split; reflexivity).
    destruct A as [-> ->]. clear C.
    destruct k as [[[p out] pend] far].
    destruct k' as [[[p' out'] pend'] far'].
    unfold room_call in Un.
    assert (D : ended (p', out' ++ pend') = true /\ pend' = [] /\
                far' = false).
    { destruct far.
      - destruct (far_never_done _ _ _ _ _ _ _ _ _ _ _ _ Un) as [X _].
        exfalso. now apply X.
      - destruct (go_room_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Un)
          as [mid [_ [_ HD]]].
        exact (HD eq_refl). }
    destruct D as [En [-> ->]].
    destruct Tk' as [_ [_ Tk']]. destruct (Tk' eq_refl) as [R Ti].
    cbn [place_of all_data written pending fst snd] in R.
    assert (L : length held' < 8).
    { destruct Ti as [Ti|[_ Sh]]; [exact Ti | exfalso].
      cbn [place_of written fst snd] in Sh.
      unfold ended in En. cbn [fst] in En.
      destruct p'; try discriminate En.
      cbn [item_z item] in Sh. discriminate Sh. }
    exists held'. split; [|exact L].
    cbn [data_s written fst snd].
    unfold all_data in R. cbn [written pending fst snd] in R.
    rewrite app_nil_r in R, En.
    exact (ended_with_history _ _ _ _ _ R En).
  Qed.
End Shaped.

(** ** The fast function, and any calls

    The function that the whole call uses, started with a dictionary
    before it: [seed] of [DWhole.v] at the start.  Calls one after
    another, the caller giving what bytes it will at each call with
    what room it will.  When a call says the stream has ended, the
    bytes taken in all are a Deflate stream, with the dictionary before
    it, of the data written after the dictionary. *)
Section Fast.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.
  Variable exact : bool.

  (** Calls of the slow function, one after another.  [T] is the bytes
      taken before, and [T'] those taken by the end. *)
  Inductive slow_calls : shaped (K := kept_state) -> list Z ->
      shaped (K := kept_state) -> list Z -> Prop :=
  | slow_none c T : slow_calls c T c T
  | slow_call c T given room stop c1 taken room' c' T' :
      call_slow how r exact c given room = Some (stop, c1, taken, room') ->
      slow_calls c1 (T ++ firstn taken given) c' T' ->
      slow_calls c T c' T'.

  Definition failed_of {K : Type} (c : shaped (K := K)) : bool := snd c.

  Lemma failed_stays c T c' T' :
    slow_calls c T c' T' -> failed_of c = true -> failed_of c' = true.
  Proof.
    induction 1 as [|c T given room stop c1 taken room' c' T' H _ IH];
      intro F; [exact F|].
    apply IH. destruct c as [[k held] failed]. cbn [failed_of snd] in F.
    subst failed. unfold call_slow, shaped_call in H.
    now inversion H.
  Qed.

  Lemma refusal_fails c given room c' taken room' :
    call_slow how r exact c given room = Some (RRefused, c', taken, room') ->
    failed_of c' = true.
  Proof.
    destruct c as [[k held] failed]. unfold call_slow, shaped_call.
    destruct failed; [intro H; now inversion H|].
    destruct (room_call how r k held given room)
      as [[[[stop0 k0] rest] room0]|]; [|discriminate].
    destruct stop0; intro H; inversion H; reflexivity.
  Qed.

  Lemma slow_calls_took before c T c' T' :
    slow_calls c T c' T' -> took_after how before c T ->
    failed_of c' = false -> took_after how before c' T'.
  Proof.
    induction 1 as [|c T given room stop c1 taken room' c' T' H R IH];
      intros Tk F; [exact Tk|].
    apply IH; [|exact F].
    apply (took_after_kept how rd Hfollows Hcovers Hun r exact before
             _ _ _ _ _ _ _ _ Tk H).
    intro E. subst stop.
    pose proof (failed_stays _ _ _ _ R (refusal_fails _ _ _ _ _ _ H)) as F'.
    rewrite F in F'. discriminate.
  Qed.

  (** A call that says the stream has ended was made of a state that
      had not failed. *)
  Lemma done_not_failed c given room c' taken room' :
    call_slow how r exact c given room = Some (RDone, c', taken, room') ->
    failed_of c = false.
  Proof.
    destruct c as [[k held] failed]. unfold call_slow, shaped_call.
    destruct failed; [intro H; inversion H | reflexivity].
  Qed.

  Theorem slow_end_with_history before c T given room c' taken room' :
    slow_calls (shaped_with before) [] c T ->
    call_slow how r exact c given room = Some (RDone, c', taken, room') ->
    exists rest,
      blocks rd (bits_of_bytes (T ++ firstn taken given)) before (data_s c')
        rest /\
      length rest < 8.
  Proof.
    intros Cs H.
    apply (took_after_end how rd Hfollows Hcovers Hun r exact before
             c T given room c' taken room'); [|exact H].
    apply (slow_calls_took before _ _ _ _ Cs (took_after_start how before)).
    exact (done_not_failed _ _ _ _ _ _ H).
  Qed.
End Fast.
