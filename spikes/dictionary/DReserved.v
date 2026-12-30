(** * With a dictionary, a first block of the reserved type is refused at once

    Rule 27, as [DObligations.v] and [DRawObligations.v] say it where a
    stream with a dictionary stands: [drefuses] and [rrefuses].  Of a
    stream that has taken its dictionary and has used none of the
    Deflate data, the call that is given a first byte of the reserved
    type returns [Z_DATA_ERROR], has used that byte and no more, has
    written nothing and asks for no memory.

    **Whatever is done to a zlib stream, and whatever is done to a raw
    one, the function of [DWhole.v] keeps it:** [the_function_refuses]
    and [the_function_refuses_raw].  As with the two drafts, of what
    was given bytes.

    Without a dictionary this is [Reserved.v] of [spikes/wholecall],
    and it is used here for the calls before a dictionary is taken.
    After the dictionary the proof is that one's, said again of the
    function for the data at its start with the dictionary before it:
    given nothing it waits there, [with_none]; given a byte of the
    reserved type it refuses, having taken that byte, [with_refuses];
    given any other byte it takes it, [with_takes].  So calls that have
    taken nothing have left the function at that start:
    [wcalls_nothing] for a zlib stream and [dcalls_nothing] for a raw
    one.

    Nothing is said, here or in the rules, of a raw stream given a
    dictionary at another time than its start. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode
  DeflateDecodeFacts
  DeflateCodeFacts DeflateDecodeComplete DeflateZlib DeflateZlibFacts
  ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd ZCall
  ZCallOne CallTook CallRefuse CallAny Whole WholeFacts WholeMeets WholeRaw
  Reserved.
Require InflateStream.
Require Import DWhole DWholeSame DHistory DData DStream DAnswers DStored
  DAsBlocks DOfRuns DBounds DObligations DMeets DRawObligations DRawMeets.
Import ListNotations.

Module S := InflateStream.

Local Abbreviation Cs := (shaped (K := kept_state)).

(** ** The function for the data, from its start with a dictionary before it

    The lemmas of [Reserved.v] about the start, with [before] before
    the data. *)

Lemma block_item_with out x0 x1 x2 tail :
  item_z zlib_checks (Block, out) (x0 :: x1 :: x2 :: tail) =
  match x1, x2 with
  | true, true => Bad
  | false, false => Ok ((Lengths x0, out), tail)
  | true, false =>
      Ok ((Symbols x0 fixed_litlen_table fixed_dist_table, out), tail)
  | false, true => Ok ((Tables x0, out), tail)
  end.
Proof. destruct x1, x2; reflexivity. Qed.

Lemma go_room_block_with out f bits room :
  go_room zlib_checks as_zlib (S f) Block out [] false bits room =
  match item_z zlib_checks (Block, out) bits with
  | Short => Some (RWants, (Block, out, [], false), bits, room)
  | Bad => Some (RRefused, (Block, out, [], false), bits, room)
  | Ok ((p', out'), bits') =>
      go_room zlib_checks as_zlib f p' out (skipn (length out) out') false bits' room
  end.
Proof.
  cbn [go_room]. cbv zeta. cbn [length]. rewrite Nat.min_0_r.
  cbn [firstn skipn app length]. rewrite Nat.sub_0_r, app_nil_r.
  cbn [Items.ended fst as_zlib reads_on stored_waits far_waits is_data
       negb orb andb].
  destruct (item_z zlib_checks (Block, out) bits) as [[[p' out'] bits']| |];
    [reflexivity | reflexivity |].
  destruct (room =? 0); reflexivity.
Qed.

(** Given nothing, it waits where it is. *)
Lemma with_none before room :
  slow (shaped_with before) [] room = Some (RWants, shaped_with before, 0, room).
Proof.
  unfold slow, call_slow, shaped_call, shaped_with, start_with, room_call.
  cbn [app bits_of_bytes flat_map length]. rewrite go_room_block_with.
  reflexivity.
Qed.

(** **Given a byte of the reserved type, it refuses, having taken that
    byte and written nothing.** *)
Lemma with_refuses before b more room :
  S.reserved_block b ->
  slow (shaped_with before) (b :: more) room
  = Some (RRefused, (start_with before, [], true), 1, room).
Proof.
  intro R. destruct (first_bits b more) as (x0 & x1 & x2 & tail & E & L & Rv).
  destruct (proj1 Rv R) as [-> ->].
  assert (Un : room_call zlib_checks as_zlib (start_with before) [] (b :: more) room
               = Some (RRefused, start_with before, bits_of_bytes (b :: more), room)).
  { unfold room_call, start_with. cbn [app].
    rewrite go_room_block_with, E, block_item_with. reflexivity. }
  assert (R0 : refused_slow zlib_checks (start_with before) [] = false) by reflexivity.
  assert (R1 : forall t, refused_slow zlib_checks (start_with before) (x0 :: true :: true :: t)
                         = true).
  { intro t. unfold refused_slow, start_with. rewrite block_item_with.
    reflexivity. }
  unfold slow, call_slow, shaped_call, shaped_with. cbv beta iota.
  rewrite Un. cbv beta iota zeta.
  rewrite bits_div, Nat.min_id, bits_of_bytes_length, !Nat.sub_diag.
  cbn [length least_refused Nat.add Nat.mul firstn]. rewrite R0.
  destruct (length more) as [|m]; cbn [least_refused]; [reflexivity|].
  rewrite E. cbn [Nat.add Nat.mul firstn]. rewrite R1. reflexivity.
Qed.

(** **Given any other byte, it takes it.** *)
Lemma with_takes before b more room stop (c' : Cs) taken room' :
  ~ S.reserved_block b ->
  slow (shaped_with before) (b :: more) room = Some (stop, c', taken, room') ->
  1 <= taken.
Proof.
  intros NR. destruct (first_bits b more) as (x0 & x1 & x2 & tail & E & L & Rv).
  unfold slow, call_slow, shaped_call, shaped_with. cbv beta iota.
  destruct (room_call zlib_checks as_zlib (start_with before) [] (b :: more) room)
    as [[[[stop0 k0] rest] room0]|] eqn:Un; [|discriminate].
  assert (Lr : length rest <= 5 + 8 * length more).
  { unfold room_call, start_with in Un. cbn [app] in Un.
    rewrite go_room_block_with, E, block_item_with in Un.
    assert (Go : exists p' f,
              good (p', before) /\
              go_room zlib_checks as_zlib f p' before [] false tail room
              = Some (stop0, k0, rest, room0)).
    { destruct x1, x2.
      - exfalso. apply NR. apply Rv. split; reflexivity.
      - rewrite skipn_all in Un. eexists _, _. split; [|exact Un].
        exact (item_good zlib_checks zlib_1_4 zlib_checks_follow zlib_unambiguous
                 (Block, before) (x0 :: true :: false :: tail) _ tail I eq_refl).
      - rewrite skipn_all in Un. eexists _, _. split; [|exact Un]. exact I.
      - rewrite skipn_all in Un. eexists _, _. split; [|exact Un]. exact I. }
    destruct Go as (p' & f & G & Go).
    destruct (go_room_end zlib_checks zlib_1_4 zlib_checks_follow zlib_unambiguous
                as_zlib _ _ _ _ _ _ _ _ _ _ _ G Go) as [_ [front Ef]].
    rewrite Ef, length_app in L. lia. }
  assert (Ut : Nat.min (length (b :: more)) (length rest / 8) <= length more).
  { assert (length rest / 8 < S (length more))
      by (apply Nat.Div0.div_lt_upper_bound; clear - Lr; lia).
    lia. }
  cbv zeta.
  set (u := Nat.min (length (b :: more)) (length rest / 8)) in *.
  assert (Ln : length (b :: more) = S (length more)) by reflexivity.
  set (n := length (b :: more)) in *. clearbody u. clearbody n.
  intro H. destruct stop0; injection H as _ _ Et _; lia.
Qed.

(** The three ways a call from the start can go. *)
Lemma with_call before given room stop (c' : Cs) taken room' :
  slow (shaped_with before) given room = Some (stop, c', taken, room') ->
  (given = [] /\ stop = RWants /\ c' = shaped_with before /\ taken = 0)
  \/ (exists b more, given = b :: more /\ S.reserved_block b /\
        stop = RRefused /\ c' = (start_with before, [], true) /\ taken = 1)
  \/ (exists b more, given = b :: more /\ ~ S.reserved_block b /\ 1 <= taken).
Proof.
  intro H. destruct given as [|b more].
  - rewrite with_none in H. inversion H. left. repeat split; reflexivity.
  - right. destruct (reserved_dec b) as [R|NR].
    + rewrite (with_refuses _ _ _ _ R) in H. inversion H. left.
      exists b, more. split; [reflexivity|]. split; [exact R|].
      repeat split; reflexivity.
    + right. exists b, more. split; [reflexivity|]. split; [exact NR|].
      exact (with_takes _ _ _ _ _ _ _ _ NR H).
Qed.

(** ** Calls that take nothing leave it at that start *)

Lemma data_start h : data_f (shaped_fast (shaped_with h)) = h.
Proof.
  unfold shaped_with, start_with, shaped_fast, kept_fast_room, data_f.
  now rewrite rev_append_rev, rev_involutive, app_nil_r.
Qed.

(** A call that takes nothing leaves it there. *)
Lemma start_stays h given room stop c1 taken room' :
  dcall (shaped_fast (shaped_with h), length h) given room
  = Some (stop, c1, taken, room') ->
  firstn taken given = [] ->
  c1 = (shaped_fast (shaped_with h), length h) /\ stop = RWants.
Proof.
  intros D F. destruct (dcall_slow _ _ _ _ _ _ _ _ D) as [c1s [-> Sl]].
  destruct (with_call _ _ _ _ _ _ _ Sl)
    as [(-> & -> & -> & ->)
       | [(b & more & -> & R & -> & -> & ->)
         | (b & more & -> & NR & L)]].
  - split; reflexivity.
  - discriminate F.
  - destruct taken; [lia | discriminate F].
Qed.

Lemma zc_is h : zc h = (shaped_fast (shaped_with h), length h).
Proof. unfold zc. now rewrite seed_start. Qed.

Lemma firstn_more_nil {A : Type} n m (l : list A) :
  firstn (n + m) l = [] -> firstn n l = [].
Proof.
  destruct l as [|x l]; [intros _; apply firstn_nil|].
  destruct n; [reflexivity|]. cbn [Nat.add firstn]. discriminate.
Qed.

(** One call of the wrapper in the data, at the start, that takes
    nothing: the stream stays at the start of the data. *)
Lemma body_stays h given room stop w1 taken room' :
  dwrapped_call (ZBody, zc h) given room = Some (stop, w1, taken, room') ->
  firstn taken given = [] -> w1 = (ZBody, zc h).
Proof.
  unfold dwrapped_call, wrapped_call, data_part. rewrite zc_is.
  destruct (dcall (shaped_fast (shaped_with h), length h) given room)
    as [[[[st c1] tk] rm]|] eqn:D; [|discriminate].
  intros H F.
  assert (F' : firstn tk given = []).
  { destruct st.
    - unfold check_part in H.
      destruct (fill 4 [] (skipn tk given)) as [got n].
      destruct (length got <? 4); [|destruct (_ =? _)%Z];
        injection H as _ _ <- _; exact (firstn_more_nil _ _ _ F).
    - injection H as _ _ <- _. exact F.
    - injection H as _ _ <- _. exact F.
    - injection H as _ _ <- _. exact F. }
  destruct (start_stays _ _ _ _ _ _ _ D F') as [-> ->].
  injection H as _ <- _ _. reflexivity.
Qed.

(** Calls of the wrapper that have taken nothing have left it there. *)
Lemma wcalls_nothing h : forall w T w' T',
  wcalls w T w' T' -> w = (ZBody, zc h) -> T' = [] -> w' = (ZBody, zc h).
Proof.
  induction 1 as [w T|w T given room stop w1 taken room' w' T' D R IH];
    intros Ew ET; [exact Ew|].
  subst w.
  destruct (wcalls_more _ _ _ _ R) as [more Em].
  assert (F : firstn taken given = []).
  { rewrite ET in Em. symmetry in Em.
    destruct (app_eq_nil _ _ Em) as [Em' _].
    exact (proj2 (app_eq_nil _ _ Em')). }
  exact (IH (body_stays _ _ _ _ _ _ _ D F) ET).
Qed.

(** ** One call at the start of the data, given a reserved byte *)
Lemma body_refuses h b more room :
  S.reserved_block b ->
  dwrapped_call (ZBody, zc h) (b :: more) room
  = Some (ZRefused, (ZBad, (shaped_fast (start_with h, [], true), length h)),
          1, room).
Proof.
  intro R. unfold dwrapped_call, wrapped_call, data_part. rewrite zc_is.
  unfold dcall. cbn [fst snd]. rewrite call_fast_same.
  change (call_slow zlib_checks as_zlib true) with slow.
  rewrite (with_refuses _ _ _ _ R). reflexivity.
Qed.

Theorem zlib_first_reserved h s W c a s1 :
  after_dict h s [] W -> dmade s = true ->
  dwhole_call s c = Some (a, s1) -> first_reserved W c a.
Proof.
  intros [Dd [w [En [Wc [Dat Sn]]]]] Dm H b more Eg R.
  pose proof (wcalls_nothing h _ _ _ _ Wc eq_refl eq_refl) as Ew. subst w.
  destruct (made_call s _ c a s1 Dd Dm En H)
    as [st [w' [tk [rm [E [Du1 [Hu [Hw [As [Hr _]]]]]]]]]].
  rewrite Eg, (body_refuses h b more _ R) in E.
  injection E as <- <- <- _.
  assert (EW : W = []).
  { cbn [fst snd] in Dat. rewrite zc_is in Dat. cbn [fst] in Dat.
    rewrite data_start in Dat.
    destruct W; [reflexivity|].
    apply (f_equal (@length Z)) in Dat. rewrite length_app in Dat.
    cbn [length] in Dat. lia. }
  assert (Wr : S.written a = []).
  { rewrite Hw. cbn [fst snd]. rewrite zc_is. cbn [fst].
    rewrite data_start. unfold data_f.
    rewrite rev_append_rev, rev_involutive, app_nil_r. apply skipn_all. }
  split; [rewrite Hr; reflexivity|]. split; [exact Hu|].
  split; [rewrite EW, Wr; reflexivity | exact As].
Qed.

Theorem step_refuses p s d s1 :
  agrees p s -> phase_bytes p -> does s d s1 -> refused_at p d.
Proof.
  intros A Bp Dn.
  destruct Dn as [s c a s1 H | s dict granted r asked s1 H];
    [|destruct p as [|id [h|]|h [|u U] W|r0 n0 m0 ad0|id0]; exact I].
  destruct p as [|id [h|]|h [|u U] W|r0 n0 m0 ad0|id0]; try exact I.
  - destruct (asked_after id h s A) as [Af [Dm En]]. cbn [refused_at].
    exact (zlib_first_reserved h s [] c a s1 Af Dm H).
  - destruct A as [Dd [Dm [[w [Du Pw]] Af]]]. destruct Bp as [Bh BU].
    cbn [refused_at].
    exact (zlib_first_reserved h s W c a s1 (Af Bh BU) Dm H).
Qed.

Lemma no_dictionary_set_refuses k cs es :
  drun (dstart k) cs = Some es -> S.refuses_reserved k es.
Proof. rewrite dstart_is, drun_same. apply run_refuses_reserved. Qed.

(** **Whatever is done to a zlib stream, the function refuses a first
    block of the reserved type at once, after a dictionary as before
    one.** *)
Theorem the_function_refuses t s :
  druns (dstart S.Zlib_wrapped) t s -> drefuses t.
Proof.
  intro R. split.
  - intros h d rest -> B.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 R2]].
    inversion R2 as [|s0 d0 s2 t0 s0' Dn R' E1 E2]; subst.
    pose proof (runs_agree _ _ _ _ start_agrees R1) as A.
    assert (Bh : forall d', In d' h -> given_bytes d')
      by (intros d' I'; apply B; apply in_or_app; left; exact I').
    exact (step_refuses _ _ _ _ A (runs_bytes h Open I Bh) Dn).
  - intros h rest -> N. unfold stands in N.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 _]].
    pose proof (quiet_run _ _ _ _ start_agrees R1 N) as Q.
    exact (no_dictionary_set_refuses _ _ _ Q).
Qed.

(** ** A raw stream *)

Lemma dcalls_more c T c' T' : dcalls c T c' T' -> exists more, T' = T ++ more.
Proof.
  induction 1 as [c T|c T given room stop c1 taken room' c' T' _ _ IH].
  - exists []. now rewrite app_nil_r.
  - destruct IH as [more E]. exists (firstn taken given ++ more).
    now rewrite E, app_assoc.
Qed.

(** Calls that have taken nothing have left it at its start. *)
Lemma dcalls_nothing h : forall c T c' T',
  dcalls c T c' T' ->
  c = (shaped_fast (shaped_with h), length h) -> T' = [] ->
  c' = (shaped_fast (shaped_with h), length h).
Proof.
  induction 1 as [c T|c T given room stop c1 taken room' c' T' D R IH];
    intros Ec ET; [exact Ec|].
  subst c.
  destruct (dcalls_more _ _ _ _ R) as [more Em].
  assert (F : firstn taken given = []).
  { rewrite ET in Em. symmetry in Em.
    destruct (app_eq_nil _ _ Em) as [Em' _].
    exact (proj2 (app_eq_nil _ _ Em')). }
  destruct (start_stays _ _ _ _ _ _ _ D F) as [-> _].
  exact (IH eq_refl ET).
Qed.

Theorem raw_first_reserved h s W c a s1 :
  rgoing h s [] W -> dwhole_call s c = Some (a, s1) -> first_reserved W c a.
Proof.
  intros [Dm [Dd [c0 [Du [Dc Dat]]]]] H b more Eg R.
  rewrite seed_start in Dc.
  pose proof (dcalls_nothing h _ _ _ _ Dc eq_refl eq_refl) as Ec.
  assert (Ec0 : c0 = shaped_fast (shaped_with h)) by exact (f_equal fst Ec).
  clear Ec. subst c0.
  destruct (raw_call s c a s1 _ Dd Dm Du H)
    as [st [c' [tk [rm [E [Du1 [Hu [Hw [As [Hr _]]]]]]]]]].
  rewrite Eg, call_fast_same in E.
  change (call_slow zlib_checks as_zlib true) with slow in E.
  rewrite (with_refuses _ _ _ _ R) in E.
  cbn [option_map answer_shaped_fast] in E. injection E as <- <- <- _.
  rewrite data_start in Dat.
  assert (EW : W = []).
  { destruct W; [reflexivity|].
    apply (f_equal (@length Z)) in Dat. rewrite length_app in Dat.
    cbn [length] in Dat. lia. }
  assert (Wr : S.written a = []).
  { rewrite Hw, data_start. unfold data_f, shaped_fast, start_with, kept_fast_room.
    rewrite rev_append_rev, rev_involutive, app_nil_r. apply skipn_all. }
  split; [rewrite Hr; reflexivity|]. split; [exact Hu|].
  split; [rewrite EW, Wr; reflexivity | exact As].
Qed.

Theorem rstep_refuses p s d s1 :
  ragrees p s -> does s d s1 -> rrefused_at p d.
Proof.
  intros A Dn.
  destruct Dn as [s c a s1 H | s dict granted r asked s1 H];
    [|destruct p as [| | h [|u U] W | | |]; exact I].
  destruct p as [| | h [|u U] W | | |]; try exact I.
  destruct A as [_ [_ G]]. cbn [rrefused_at].
  exact (raw_first_reserved h s W c a s1 G H).
Qed.

(** **Whatever is done to a raw stream, the function refuses a first
    block of the reserved type at once: at the start, and after the
    dictionary of the start.** *)
Theorem the_function_refuses_raw t s :
  druns (dstart S.Raw) t s -> rrefuses t.
Proof.
  intro R. split.
  - intros h d rest -> B.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 R2]].
    inversion R2 as [|s0 d0 s2 t0 s0' Dn R' E1 E2]; subst.
    assert (Bh : forall d', In d' h -> given_bytes d')
      by (intros d' I'; apply B; apply in_or_app; left; exact I').
    destruct (rruns_agree h RStart _ _ eq_refl I Bh R1) as [A _].
    exact (rstep_refuses _ _ _ _ A Dn).
  - intros h rest -> N. unfold rstands in N.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 _]].
    destruct (plain_run _ _ _ _ R1 N) as [Q _].
    exact (no_dictionary_set_refuses _ _ _ Q).
Qed.
