(** * A zlib stream given whole in one call: the end is right

    [ZCall.v] proves that the bytes taken are a zlib stream of the data
    written when the calls say the stream has ended, under three
    conditions on the function for the data.  Here the same is proven
    with no condition, for the case that needs no more of that function
    than is already proven of it: **the first call, from the start, says
    the stream has ended.**  That is a stream given whole, with room
    for its data, which is how [uncompress] gives one.

    Then the bits the first call leaves are an end of the bits it was
    given ([CallEnd.v]), so the bytes it took are counted exactly; the
    function of [Room.v] is right about the data ([RoomEnd.v]); and
    the Milestone 2 decoder, which answers for those bytes whole, says
    how many of them the Deflate stream is.

    For calls after the first the three conditions are still what is
    left: they need that a reader which says "short" has used all the
    bits it was given, and Milestone 2 does not say that.

    The theorem is of the function of [Room.v] in the decided shape,
    [call_slow].  [same_wrapped] carries it to the fast function that
    the trial runs. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete ZlibStream
  ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall.
Import ListNotations.

(** The data the function of [Room.v] has written. *)
Definition data_s (c : shaped (K := kept_state)) : list Z :=
  let '(k, _, _) := c in written k.

Lemma forallb_firstn {A} (f : A -> bool) (n : nat) (l : list A) :
  forallb f l = true -> forallb f (firstn n l) = true.
Proof.
  revert l. induction n as [|n IH]; intros l H; [reflexivity|].
  destruct l as [|x l]; [reflexivity|]. cbn [firstn forallb] in *.
  apply andb_prop in H. destruct H as [Hx Hl].
  now rewrite Hx, (IH _ Hl).
Qed.

Lemma forallb_all_bytes (l : list Z) :
  forallb is_byteb l = true -> all_bytes l.
Proof. exact (checked_bytes l). Qed.

Section One.
  Variable how : checks.
  Variable rd : reading.
  Hypothesis Hfollows : follows how rd.
  Hypothesis Hcovers : covers how rd.
  Hypothesis Hun : unambiguous rd.
  Variable r : rules.
  Variable exact : bool.

  (** The first call of the function for the data, when it says the
      Deflate stream has ended: the bytes it took are that stream. *)
  Lemma first_call_ends given room c' tk rm :
    forallb is_byteb given = true ->
    call_slow how r exact shaped_start given room = Some (RDone, c', tk, rm) ->
    tk <= length given /\ data_ended data_s how c' (firstn tk given).
  Proof.
    intros B H. unfold call_slow, shaped_call, shaped_start in H.
    cbv beta iota zeta in H.
    destruct (room_call how r room_start [] given room)
      as [[[[stop k'] rest] room']|] eqn:E; [|discriminate].
    destruct (room_call_leaves_an_end how rd Hfollows Hun r _ _ _ _ _ _ _ _
                fine_start E) as [_ [front Ef]].
    cbn [app] in Ef.
    assert (Lr : length rest <= 8 * length given).
    { apply (f_equal (@length bool)) in Ef.
      rewrite length_app, bits_of_bytes_length in Ef. lia. }
    pose proof (Nat.div_mod_eq (length rest) 8) as Dm.
    assert (Lq : length rest / 8 <= length given) by lia.
    remember (length rest / 8) as q eqn:Eq. clear Dm.
    destruct stop; try discriminate.
    inversion H; subst c' tk rm; clear H.
    rewrite Nat.min_r by exact Lq.
    split; [lia|].
    assert (RC : room_calls how r room_start [] [(given, room)] RDone k' rest)
      by (eapply room_last; exact E).
    destruct (calls_read how rd Hfollows Hun r _ room_start [] [] k' rest
                eq_refl ltac:(constructor) RC) as [R [En Pn]].
    cbn [app map fst concat] in R. rewrite app_nil_r in R.
    assert (Run : Resume.run ended (item how) (Block, [])
                    (bits_of_bytes given) Done
                    (place_of k', all_data k') rest)
      by (split; [exact R | exact En]).
    unfold all_data in Run. rewrite Pn, app_nil_r in Run.
    pose proof (whole_agrees how rd Hfollows Hun _ B) as W.
    destruct (inflate_as how given) as [data used| |] eqn:D.
    - destruct W as [rest0 [Run0 Eu]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [_ [Es Er]].
      injection Es as _ Ed. subst rest0. rewrite <- Eq in Eu.
      rewrite <- Eu. unfold data_ended, data_s. intros more Bm.
      pose proof (inflate_as_decoded how rd given data used Hfollows D) as S.
      assert (Lu : used <= length given) by lia.
      rewrite length_firstn, Nat.min_l by exact Lu.
      rewrite forallb_app in Bm. apply andb_prop in Bm. destruct Bm as [_ Bm].
      pose proof (inflate_as_complete how rd _ data more Hcovers Hun S
                    (forallb_all_bytes _ Bm)) as Cm.
      rewrite length_firstn, Nat.min_l in Cm by exact Lu.
      rewrite Ed. exact Cm.
    - destruct W as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
    - destruct W as [s0 [rest0 Run0]].
      destruct (run_one _ _ _ _ _ _ _ _ _ _ Run Run0) as [Eh _].
      discriminate.
  Qed.

  (** **A zlib stream given whole.**  If the first call, from the
      start, says the stream has ended, then the bytes it took are a
      zlib stream of the data written: the Milestone 2 decoder, given
      them with any bytes after, decodes that data and uses exactly
      them.  No condition is left. *)
  Theorem whole_stream_in_one_call given room w' taken room' more :
    forallb is_byteb given = true -> forallb is_byteb more = true ->
    wrapped_call (call_slow how r exact) data_s (ZHead [], shaped_start)
      given room = Some (ZDone, w', taken, room') ->
    taken <= length given /\
    decode_zlib_as how (firstn taken given ++ more)
    = Zlib_decoded (data_s (snd w')) taken.
  Proof.
    intros Bg Bm H.
    destruct given as [|cmf [|flg rest]];
      unfold wrapped_call, head_part, fill in H;
      cbn [length Nat.sub firstn app skipn] in H; try discriminate.
    destruct (header_ok cmf flg) eqn:Hh; [|discriminate].
    destruct (fdict_set flg) eqn:Hd.
    { unfold id_part, fill in H. cbv beta iota zeta in H.
      destruct (_ <? 4) in H; discriminate. }
    cbn [forallb] in Bg. apply andb_prop in Bg. destruct Bg as [Bc Bg].
    apply andb_prop in Bg. destruct Bg as [Bf Br].
    unfold data_part in H.
    destruct (call_slow how r exact shaped_start rest room)
      as [[[[s c'] tk] rm]|] eqn:E; [|discriminate].
    destruct s; try discriminate.
    destruct (first_call_ends rest room c' tk rm Br E) as [Lt En].
    destruct (check_part_place data_s how (fun _ _ => True) c' cmf flg
                (firstn tk rest) [] (skipn tk rest) rm (2 + tk) ZDone w'
                taken room' Hh Hd En ltac:(cbn; lia) H) as [t [Et P]].
    destruct (check_part_takes data_s _ _ _ _ _ _ _ _ _ H) as [Tk _].
    rewrite length_skipn in Tk.
    assert (Ew : w' = (ZEnd, c')).
    { clear -H. unfold check_part, fill in H. cbv beta iota zeta in H.
      repeat match type of H with
             | (if ?b then _ else _) = _ => destruct b
             end; inversion H; reflexivity. }
    subst w'. unfold at_place in P. cbn [fst snd] in P |- *.
    assert (ET : firstn taken (cmf :: flg :: rest)
                 = (cmf :: flg :: firstn tk rest ++ [])
                   ++ firstn t (skipn tk rest)).
    { subst taken. cbn [Nat.add firstn]. rewrite firstn_plus, app_nil_r.
      reflexivity. }
    cbn [length]. split; [lia|].
    assert (Ln : length (firstn taken (cmf :: flg :: rest)) = taken)
      by (rewrite length_firstn; cbn [length]; lia).
    rewrite <- Ln at 2. rewrite ET. apply P. rewrite <- ET.
    rewrite forallb_app, Bm, andb_true_r.
    apply forallb_firstn. cbn [forallb]. now rewrite Bc, Bf, Br.
  Qed.
End One.

(** For zlib's reading of Deflate, with what zlib does call by call. *)
Definition zlib_whole_stream_in_one_call :=
  whole_stream_in_one_call zlib_checks zlib_1_4 zlib_checks_follow
    zlib_checks_cover zlib_unambiguous as_zlib.

(** ** The same of the fast function, which the trial runs *)

(** Two functions for the data that answer the same, each in its own
    form, make the same function for the zlib stream. *)
Section Same.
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

  Definition answer_same (a : zstop * wrapped (C := C1) * nat * nat)
    : zstop * wrapped (C := C2) * nat * nat :=
    let '(s, (p, c), t, rm) := a in (s, (p, f c), t, rm).

  Lemma check_part_same c got given room before :
    check_part data2 (f c) got given room before
    = option_map answer_same (check_part data1 c got given room before).
  Proof.
    unfold check_part. destruct (fill 4 got given) as [got' n].
    rewrite data_same. destruct (_ <? 4); [reflexivity|].
    destruct (_ =? _)%Z; reflexivity.
  Qed.

  Lemma data_part_same c given room before :
    data_part call2 data2 (f c) given room before
    = option_map answer_same (data_part call1 data1 c given room before).
  Proof.
    unfold data_part. rewrite call_same.
    destruct (call1 c given room) as [[[[s c'] t] rm]|]; [|reflexivity].
    cbn [option_map]. destruct s; try reflexivity. apply check_part_same.
  Qed.

  Lemma id_part_same c got given room before :
    id_part (f c) got given room before
    = option_map answer_same (id_part c got given room before).
  Proof.
    unfold id_part. destruct (fill 4 got given) as [got' n].
    destruct (_ <? 4); reflexivity.
  Qed.

  Lemma head_part_same c got given room :
    head_part call2 data2 (f c) got given room
    = option_map answer_same (head_part call1 data1 c got given room).
  Proof.
    unfold head_part. destruct (fill 2 got given) as [got' n].
    destruct got' as [|cmf [|flg [|x l]]]; try reflexivity.
    destruct (header_ok cmf flg); [|reflexivity].
    destruct (fdict_set flg); [apply id_part_same | apply data_part_same].
  Qed.

  Theorem same_wrapped p c given room :
    wrapped_call call2 data2 (p, f c) given room
    = option_map answer_same (wrapped_call call1 data1 (p, c) given room).
  Proof.
    destruct p; unfold wrapped_call; cbv beta iota.
    - apply head_part_same.
    - apply id_part_same.
    - reflexivity.
    - apply data_part_same.
    - apply check_part_same.
    - reflexivity.
    - reflexivity.
  Qed.
End Same.

Lemma data_f_same c : data_f (shaped_fast c) = data_s c.
Proof.
  destruct c as [[k held] failed]. destruct k as [[[p out] pend] far].
  cbn. rewrite rev_append_rev, app_nil_r. apply rev_involutive.
Qed.

(** **The function that the trial runs, given a zlib stream whole.**
    If its first call says the stream has ended, the bytes it took are
    a zlib stream of the data written, by zlib's reading of Deflate:
    the Milestone 2 decoder, given them with any bytes after, decodes
    that data and uses exactly them. *)
Theorem zlib_whole_stream_in_one_call_f exact given room w' taken room' more :
  forallb is_byteb given = true -> forallb is_byteb more = true ->
  zlib_wrapped_call_f exact wrapped_start_f given room
  = Some (ZDone, w', taken, room') ->
  taken <= length given /\
  decode_zlib_as zlib_checks (firstn taken given ++ more)
  = Zlib_decoded (data_f (snd w')) taken.
Proof.
  intros Bg Bm H. unfold zlib_wrapped_call_f, wrapped_start_f in H.
  change shaped_start_f with (shaped_fast shaped_start) in H.
  rewrite (same_wrapped (call_slow zlib_checks as_zlib exact) _ data_s
             data_f shaped_fast (call_fast_same zlib_checks as_zlib exact)
             data_f_same) in H.
  destruct (wrapped_call (call_slow zlib_checks as_zlib exact) data_s
              (ZHead [], shaped_start) given room)
    as [[[[s [p c]] t] rm]|] eqn:E; [|discriminate].
  cbn [option_map answer_same] in H. inversion H; subst s w' t rm; clear H.
  destruct (zlib_whole_stream_in_one_call exact given room _ _ _ more Bg Bm E)
    as [L D].
  split; [exact L|]. cbn [snd] in D |- *. rewrite data_f_same. exact D.
Qed.

(** The same by the specification's relation: **the bytes that call
    took are a zlib stream of the data written,** as
    [zlib_1_4_stream] of the trusted text says what a zlib stream is. *)
Corollary one_call_took_a_zlib_stream exact given room w' taken room' :
  forallb is_byteb given = true ->
  zlib_wrapped_call_f exact wrapped_start_f given room
  = Some (ZDone, w', taken, room') ->
  zlib_1_4_stream (firstn taken given) (data_f (snd w')).
Proof.
  intros Bg H.
  destruct (zlib_whole_stream_in_one_call_f exact given room w' taken room'
              [] Bg eq_refl H) as [L D].
  rewrite app_nil_r in D.
  apply decode_zlib_1_4_exactly_all. unfold decode_zlib_1_4.
  rewrite length_firstn, Nat.min_l by exact L. exact D.
Qed.
