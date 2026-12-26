(** * A zlib stream given in pieces: the end is right

    [ZCall.v] proves that when the calls say a zlib stream has ended,
    the bytes taken are a zlib stream of the data written, under three
    conditions on the function for the data.  [ZCallOne.v] proves it
    with no condition for a stream given whole.  **Here the three
    conditions are proven of the function of [Call.v], so the theorem
    holds for any calls:** whatever bytes the caller gives at each
    call, and whatever room.

    What it takes is [Needs.v]: a reader that says "short" needs more
    bits than it was given.  Two things follow from that.

    - The bytes a call did not take can be taken away again from the
      bits the items were read from: the items are read the same from
      the bytes taken alone.
    - The bits kept between calls hold no whole byte, but after a call
      that wants input, and then they are bits of an item that is not
      whole.  So the bytes taken are counted exactly.

    Nothing here is trusted text, and nothing here is about zlib's C.
    Nothing is said of a refusal. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete
  DeflateDecodeContinued ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne Needs.
Import ListNotations.

(** ** The function with room, when it wants input *)

Lemma go_room_wants how r : forall fuel p out pend far bits room
    k' bits' room',
  go_room how r fuel p out pend far bits room
  = Some (RWants, k', bits', room') ->
  pending k' = [] /\ item_z how (place_of k', written k') bits' = Short.
Proof.
  induction fuel as [|f IH];
    intros p out pend far bits room k' bits' room' H;
    cbn [go_room] in H; cbv zeta in H;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    (destruct (skipn k pend) as [|x pend1]; [|discriminate]);
    (destruct far; [destruct (room - k =? 0); discriminate|]);
    (destruct (ended (p, out ++ firstn k pend)); [discriminate|]);
    (destruct ((negb (reads_on r) || (stored_waits r && is_data p))
               && (room - k =? 0)); [discriminate|]);
    (destruct (item_z how (p, out ++ firstn k pend) bits)
       as [[[p1 out1] bits1]| |] eqn:It;
     [| inversion H; subst; split; [reflexivity | exact It]
      | destruct (far_waits r && (room - k =? 0));
        [destruct (far_back how (p, out ++ firstn k pend) bits)
           as [bits''|]|];
        discriminate]).
  - discriminate.
  - exact (IH _ _ _ _ _ _ _ _ _ H).
Qed.

(** ** What a call keeps: fewer than eight bits, or an item not whole *)

Lemma few_kept (given : list Z) (rest : list bool) :
  length rest < 8 + 8 * length given ->
  length (firstn (length rest
                  - 8 * Nat.min (length given) (length rest / 8)) rest) < 8.
Proof.
  intro L. pose proof (Nat.div_mod_eq (length rest) 8) as Dm.
  pose proof (Nat.mod_upper_bound (length rest) 8 ltac:(lia)) as Mb.
  rewrite length_firstn. lia.
Qed.

Lemma all_kept (given : list Z) (held : list bool) :
  firstn (length (held ++ bits_of_bytes given)
          - 8 * Nat.min (length given)
                  (length (held ++ bits_of_bytes given) / 8))
    (held ++ bits_of_bytes given) = held.
Proof.
  pose proof (Nat.div_mod_eq (length (held ++ bits_of_bytes given)) 8) as Dm.
  pose proof (Nat.mod_upper_bound (length (held ++ bits_of_bytes given)) 8
                ltac:(lia)) as Mb.
  assert (L : length (held ++ bits_of_bytes given)
              = length held + 8 * length given)
    by (rewrite length_app, bits_of_bytes_length; lia).
  replace (length (held ++ bits_of_bytes given)
           - 8 * Nat.min (length given)
                   (length (held ++ bits_of_bytes given) / 8))
    with (length held) by lia.
  now rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
Qed.

Section Took.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.
  Variable exact : bool.

  Local Abbreviation reads := (Resume.reads ended (item how)).

  (** Reading leaves no more bits than there were. *)
  Lemma reads_le s bits s' rest :
    good s -> reads s bits s' rest -> length rest <= length bits.
  Proof.
    intros G R.
    induction R as [s bits|s bits s1 bits1 s2 bits2 En It R IH]; [lia|].
    pose proof (item_shorter how rd Hfollows _ _ _ _ G It).
    specialize (IH (item_good how rd Hfollows Hun _ _ _ _ G It)). lia.
  Qed.

  (** **Taking back the bytes not taken.**  Items read from bits with
      whole bytes after them, which leave all of those bytes, are read
      the same from the bits alone. *)
  Lemma reads_without more :
    whole more ->
    forall s b0 s' r0, reads s b0 s' r0 ->
    forall bits rest, good s -> b0 = bits ++ more -> r0 = rest ++ more ->
    reads s bits s' rest.
  Proof.
    intros W s b0 s' r0 R.
    induction R as [s b0|s b0 s1 bits1 s2 r0 En It R IH];
      intros bits rest G Eb Er; subst.
    - apply app_inv_tail in Er. subst. constructor.
    - pose proof (item_kept how s bits more G W) as K.
      pose proof (item_good how rd Hfollows Hun _ _ _ _ G It) as G1.
      destruct (item how s bits) as [[s1' rest1]| |] eqn:E; cbn [kept] in K.
      + rewrite K in It. inversion It; subst.
        eapply reads_one; [exact En | exact E |].
        exact (IH _ _ G1 eq_refl eq_refl).
      + exfalso.
        pose proof (item_needs how rd Hfollows Hcovers s bits more G W E
                      _ _ It) as L.
        pose proof (reads_le _ _ _ _ G1 R) as L2.
        rewrite length_app in L2. lia.
      + rewrite K in It. discriminate.
  Qed.

  (** After a call that wanted input, the next call reads the item it
      waited for, and that item uses all the bits that were held: or
      the call changes nothing. *)
  Lemma after_short fuel p out held b2 room stop k' rest room' :
    good (p, []) -> whole b2 ->
    item_z how (p, out) held = Short ->
    go_room how r (S fuel) p out [] false (held ++ b2) room
    = Some (stop, k', rest, room') ->
    passed_far k' = false -> stop <> RRefused -> stop <> RWants ->
    (rest = held ++ b2 /\ pending k' = [] /\
     item_z how (place_of k', written k') held = Short)
    \/ length rest < length b2.
  Proof.
    intros G W Sh H Far NR NW.
    cbn [go_room] in H. cbv zeta in H. cbn [length] in H.
    rewrite Nat.min_0_r in H. cbn [skipn firstn] in H.
    rewrite app_nil_r, Nat.sub_0_r in H.
    destruct (ended (p, out)) eqn:En.
    { exfalso. unfold ended in En. cbn [fst] in En.
      destruct p; try discriminate En.
      cbn [item_z item] in Sh. discriminate Sh. }
    destruct ((negb (reads_on r) || (stored_waits r && is_data p))
              && (room =? 0)).
    { inversion H; subst. left.
      split; [reflexivity | split; [reflexivity | exact Sh]]. }
    pose proof (item_z_needs how rd Hfollows Hcovers (p, out) held b2
                  G W Sh) as N.
    destruct (item_z how (p, out) (held ++ b2))
      as [[[p1 out1] bits1]| |] eqn:It.
    - right. specialize (N _ _ eq_refl).
      assert (G1 : good (p1, [])).
      { exact (item_good how rd Hfollows Hun (p, out) _ (p1, out1) _ G
                 (item_z_ok _ _ _ _ It)). }
      destruct (go_room_end how rd Hfollows Hun r _ _ _ _ _ _ _ _ _ _ _
                  G1 H) as [_ [used E]].
      apply (f_equal (@length bool)) in E. rewrite length_app in E. lia.
    - inversion H; subst. exfalso. now apply NW.
    - destruct (far_waits r && (room =? 0));
        [destruct (far_back how (p, out) (held ++ b2)) as [bits''|]|];
        inversion H; subst;
        [cbn [passed_far snd] in Far; discriminate
        | exfalso; now apply NR | exfalso; now apply NR].
  Qed.

  (** ** The three conditions of [ZCall.v] *)

  (** What is kept of bits: fewer than eight, or the bits of an item
      that is not whole. *)
  Definition tight (k : kept_state) (held : list bool) : Prop :=
    length held < 8 \/
    (pending k = [] /\ item_z how (place_of k, written k) held = Short).

  (** [took c T]: the function, from its start, has taken exactly the
      bytes [T].  The decoder of [Items.v] reads their bits from the
      start to the place kept, with the data kept, and leaves the bits
      kept.  Nothing is said once a copy from too far back was passed
      over: no stream ends after that. *)
  Definition took (c : shaped (K := kept_state)) (T : list Z) : Prop :=
    let '(k, held, failed) := c in
    failed = false /\ fine_kept k /\
    (passed_far k = false ->
     reads (Block, []) (bits_of_bytes T) (place_of k, all_data k) held /\
     tight k held).

  Lemma took_start : took shaped_start [].
  Proof.
    split; [reflexivity | split; [exact fine_start|]].
    intros _. split; [constructor | left; cbn; lia].
  Qed.

  Lemma took_kept c T given room stop c' taken room' :
    took c T ->
    call_slow how r exact c given room = Some (stop, c', taken, room') ->
    stop <> RRefused -> took c' (T ++ firstn taken given).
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
                  (Block, []) _ _ _ (bits_of_bytes given) Logic.I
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
    - exact (reads_without _ (whole_bytes (skipn taken given)) _ _ _ _ R2
               _ _ Logic.I EB (eq_sym NL)).
    - destruct stop.
      + (* done *)
        rewrite (HN ltac:(discriminate)).
        destruct Ti as [Ti|[Ep Sh]].
        * left. apply few_kept. lia.
        * cbn [pending snd fst] in Ep. subst pend.
          cbn [place_of written fst snd] in Sh.
          destruct (after_short _ _ _ _ _ _ _ _ _ _ F (whole_bytes given)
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
          destruct (after_short _ _ _ _ _ _ _ _ _ _ F (whole_bytes given)
                      Sh Un eq_refl ltac:(discriminate) ltac:(discriminate))
            as [[Er [Ep' Sh']]|L].
          -- right. rewrite Er, all_kept.
             split; [exact Ep' | exact Sh'].
          -- left. apply few_kept. rewrite bits_of_bytes_length in L. lia.
  Qed.

  (** Bits read from the start to the end of the stream, with fewer
      than eight left: the bytes are a whole Deflate stream of the
      data, as the Milestone 2 decoder decodes it, whatever follows. *)
  Lemma ended_is_a_stream T p' d' held' :
    reads (Block, []) (bits_of_bytes T) (p', d') held' ->
    ended (p', d') = true -> length held' < 8 ->
    forall more, forallb is_byteb (T ++ more) = true ->
      inflate_as how (T ++ more) = Decoded d' (length T).
  Proof.
    intros R En L more Bm.
    rewrite forallb_app in Bm. apply andb_prop in Bm. destruct Bm as [B Bm].
    assert (Run : Resume.run ended (item how) (Block, []) (bits_of_bytes T)
                    Done (p', d') held')
      by (split; [exact R | exact En]).
    pose proof (whole_agrees how rd Hfollows Hun _ B) as W.
    destruct (inflate_as how T) as [data used| |] eqn:D.
    - destruct W as [rest0 [Run0 Eu]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [_ [Es Er]].
      injection Es as _ Ed. subst rest0.
      rewrite (Nat.div_small _ _ L), Nat.sub_0_r in Eu. subst used.
      pose proof (inflate_as_decoded how rd T data (length T) Hfollows D)
        as S.
      pose proof (inflate_as_complete how rd _ data more Hcovers Hun S
                    (forallb_all_bytes _ Bm)) as Cm.
      rewrite firstn_all in Cm. rewrite Ed. exact Cm.
    - destruct W as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
    - destruct W as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
  Qed.

  Lemma took_end c T given room c' taken room' :
    took c T ->
    call_slow how r exact c given room = Some (RDone, c', taken, room') ->
    data_ended data_s how c' (T ++ firstn taken given).
  Proof.
    intros Tk C.
    pose proof (took_kept _ _ _ _ _ _ _ _ Tk C ltac:(discriminate)) as Tk'.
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
    unfold data_ended, data_s. intros more Bm.
    cbn [written fst snd].
    pose proof (ended_is_a_stream _ _ _ _ R En L more Bm) as Z.
    unfold all_data in Z. cbn [written pending fst snd] in Z.
    now rewrite app_nil_r in Z.
  Qed.

  (** **The end of a zlib stream, for any calls.**  The function of
      [Room.v] in the decided shape, with the zlib stream around it.
      From the start, the caller gives what bytes it will at each call,
      with what room it will.  When a call says the stream has ended,
      the bytes taken in all are a zlib stream of the data written: the
      Milestone 2 decoder, given them with any bytes after, decodes
      that data and uses exactly them. *)
  Theorem end_of_a_zlib_stream c' T more :
    calls_take (call_slow how r exact) data_s (ZHead [], shaped_start) []
      (ZEnd, c') T ->
    forallb is_byteb (T ++ more) = true ->
    decode_zlib_as how (T ++ more) = Zlib_decoded (data_s c') (length T).
  Proof.
    exact (end_is_a_stream (call_slow how r exact) data_s how took
             took_kept took_end shaped_start c' T more took_start).
  Qed.
End Took.

(** ** The same of the fast function, which the trial runs *)

Section SameCalls.
  Context {C1 C2 : Type}.
  Variable call1 : C1 -> list Z -> nat -> option (rstop * C1 * nat * nat).
  Variable call2 : C2 -> list Z -> nat -> option (rstop * C2 * nat * nat).
  Variable data1 : C1 -> list Z.
  Variable data2 : C2 -> list Z.
  Variable f : C1 -> C2.
  Hypothesis call_same : forall c given room,
    call2 (f c) given room
    = option_map (fun '(s, c', t, rm) => (s, f c', t, rm))
        (call1 c given room).
  Hypothesis data_same : forall c, data2 (f c) = data1 c.

  (** Calls of the one are calls of the other. *)
  Lemma calls_take_same w2 T w2' T' :
    calls_take call2 data2 w2 T w2' T' ->
    forall p c, w2 = (p, f c) ->
    exists c', w2' = (fst w2', f c') /\
               calls_take call1 data1 (p, c) T (fst w2', c') T'.
  Proof.
    induction 1 as [w T|w T given room stop w1 taken room' w' T' H R IH];
      intros p c ->.
    - exists c. split; [reflexivity | constructor].
    - rewrite (same_wrapped call1 call2 data1 data2 f call_same data_same)
        in H.
      destruct (wrapped_call call1 data1 (p, c) given room)
        as [[[[s1 [p1 c1]] t1] rm1]|] eqn:E; [|discriminate].
      cbn [option_map answer_same] in H. inversion H; subst.
      destruct (IH p1 c1 eq_refl) as [c' [Ew R']].
      exists c'. split; [exact Ew|].
      eapply take_call; [exact E | exact R'].
  Qed.
End SameCalls.

(** **The function that the trial runs.**  From its start, whatever
    bytes and room the caller gives at each call: when a call says the
    zlib stream has ended, the bytes taken in all, with any bytes
    after, are decoded by the Milestone 2 decoder to the data written,
    and it uses exactly them.  By zlib's reading of Deflate. *)
Theorem zlib_end_of_a_zlib_stream_f exact c' T more :
  calls_take (call_fast zlib_checks as_zlib exact) data_f wrapped_start_f []
    (ZEnd, c') T ->
  forallb is_byteb (T ++ more) = true ->
  decode_zlib_as zlib_checks (T ++ more) = Zlib_decoded (data_f c') (length T).
Proof.
  intros Calls B. unfold wrapped_start_f in Calls.
  destruct (calls_take_same (call_slow zlib_checks as_zlib exact)
              (call_fast zlib_checks as_zlib exact) data_s data_f shaped_fast
              (call_fast_same zlib_checks as_zlib exact) data_f_same
              _ _ _ _ Calls (ZHead []) shaped_start eq_refl)
    as [c1 [Ew Calls1]].
  cbn [fst] in Ew, Calls1. inversion Ew; subst c'.
  rewrite data_f_same.
  exact (end_of_a_zlib_stream zlib_checks zlib_1_4 zlib_checks_follow
           zlib_checks_cover zlib_unambiguous as_zlib exact c1 T more
           Calls1 B).
Qed.

(** The same by the specification's relation: **the bytes taken are a
    zlib stream of the data written,** as [zlib_1_4_stream] of the
    trusted text says what a zlib stream is. *)
Corollary calls_took_a_zlib_stream exact c' T :
  calls_take (call_fast zlib_checks as_zlib exact) data_f wrapped_start_f []
    (ZEnd, c') T ->
  forallb is_byteb T = true ->
  zlib_1_4_stream T (data_f c').
Proof.
  intros Calls B.
  pose proof (zlib_end_of_a_zlib_stream_f exact c' T [] Calls
                ltac:(now rewrite app_nil_r)) as D.
  rewrite app_nil_r in D.
  apply decode_zlib_1_4_exactly_all. exact D.
Qed.

(** ** That there are such calls

    The stream of the letter "a" in two calls, three bytes and then
    six: run by Rocq's kernel, the calls end the stream, take its nine
    bytes and write the letter.  So the theorem above speaks of
    something. *)
Fixpoint run_calls (exact : bool) (w : wrapped (C := shaped (K := fkept)))
    (T : list Z) (pieces : list (list Z * nat))
  : option (wrapped (C := shaped (K := fkept)) * list Z) :=
  match pieces with
  | [] => Some (w, T)
  | (given, room) :: more =>
      match zlib_wrapped_call_f exact w given room with
      | Some (_, w1, taken, _) =>
          run_calls exact w1 (T ++ firstn taken given) more
      | None => None
      end
  end.

Lemma run_calls_take exact pieces : forall w T w' T',
  run_calls exact w T pieces = Some (w', T') ->
  calls_take (call_fast zlib_checks as_zlib exact) data_f w T w' T'.
Proof.
  induction pieces as [|[given room] more IH]; intros w T w' T' H;
    cbn [run_calls] in H.
  - inversion H; subst. constructor.
  - destruct (zlib_wrapped_call_f exact w given room)
      as [[[[s w1] t] rm]|] eqn:E; [|discriminate].
    eapply take_call; [exact E | exact (IH _ _ _ _ H)].
Qed.

Example a_stream_in_two_calls :
  exists c',
    calls_take (call_fast zlib_checks as_zlib true) data_f wrapped_start_f []
      (ZEnd, c') of_a /\
    data_f c' = [97]%Z.
Proof.
  assert (X : option_map (fun x => (fst (fst x), snd x, data_f (snd (fst x))))
                (run_calls true wrapped_start_f []
                   [(firstn 3 of_a, 10); (skipn 3 of_a, 10)])
              = Some (ZEnd, of_a, [97]%Z))
    by (vm_compute; reflexivity).
  destruct (run_calls true wrapped_start_f []
              [(firstn 3 of_a, 10); (skipn 3 of_a, 10)])
    as [[[p c'] T']|] eqn:E; [|discriminate].
  cbn [option_map fst snd] in X. injection X as Ep ET Ed. subst p T'.
  exists c'. split; [|exact Ed].
  exact (run_calls_take _ _ _ _ _ _ E).
Qed.
