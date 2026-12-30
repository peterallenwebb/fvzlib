(** * With a dictionary, the function keeps back no data it must write

    Rules 25 and 26, as [DObligations.v] and [DRawObligations.v] say
    them where a stream with a dictionary stands: a call of [inflate]
    that goes on has written
    the data of the whole blocks it has used, and of a stored block so
    far, or has filled its room.

    **Whatever is done to a zlib stream, and whatever is done to a raw
    one, the function of [DWhole.v] meets them:**
    [the_function_delivers] and [the_function_delivers_raw].  As with
    the two drafts, of what was given bytes.  With the rest of each
    draft, proven in [DMeets.v] and [DRawMeets.v], and with rule 27,
    proven in [DReserved.v], that is the draft whole:
    [the_function_is_obliged] and [the_raw_function_is_obliged].

    Without a dictionary this is [WholeDelivers.v] of
    [spikes/wholecall], and it is used here for the calls before a
    dictionary is taken.  After the dictionary the proof is that one
    carried over, as [DAsBlocks.v] carries the others: the dictionary
    is put in front as stored blocks, [as_blocks], and the function
    stands where the function with no dictionary stands after reading
    them.

    Nothing is said, here or in the rules, of a raw stream given a
    dictionary at another time than its start. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateDecodeFacts
  DeflateZlib DeflateZlibFacts ZlibStream Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne CallTook CallRefuse CallAny.
Require Import Whole WholeFacts WholeMeets WholeRaw.
Require InflateStream.
Require Import DeliversItems DeliversSeen DeliversData DeliversZlib
  WholeDelivers.
Require Import DWhole DWholeSame DHistory DData DStream DAnswers DStored
  DAsBlocks DOfRuns DBounds DObligations DMeets DRawObligations DRawMeets.
Require DReserved.
Import ListNotations.

Module S := InflateStream.
Module D := InflateStream.

Local Abbreviation Cs := (shaped (K := kept_state)).

(** ** The blocks of a dictionary, put in front *)

Section Front.
  Variable P : list bool -> list Z -> Prop.
  Hypothesis later : forall bt bits before middle rest,
    block_body zlib_1_4 bt bits before middle rest -> P rest middle ->
    P (false :: number_bits 2 bt ++ bits) before.

  Lemma front_stored out d tail :
    all_bytes d -> length d < 256 * 256 -> Nat.divide 8 (length tail) ->
    P tail (out ++ d) -> P (bits_of_bytes (stored d) ++ tail) out.
  Proof.
    intros AB Len Dv Bl. rewrite (stored_bits d _ Len).
    apply (later 0 _ out (out ++ d) tail); [|exact Bl].
    apply (stored_body zlib_1_4 _ d out tail).
    apply stored_block; [cbn; lia | exact Dv | exact AB |].
    change (2 ^ 16) with (256 * 256). exact Len.
  Qed.

  Lemma front_blocks tail : forall fuel d out,
    all_bytes d -> length d <= fuel -> Nat.divide 8 (length tail) ->
    P tail (out ++ d) -> P (bits_of_bytes (blocks_of fuel d) ++ tail) out.
  Proof.
    induction fuel as [|f IH]; intros d out AB Len Dv Bl.
    - destruct d; [|cbn in Len; lia]. cbn. now rewrite app_nil_r in Bl.
    - destruct d as [|x d'].
      { cbn. now rewrite app_nil_r in Bl. }
      cbn [blocks_of]. set (dd := x :: d') in *.
      destruct (bytes_split 255 dd AB) as [Ah At].
      rewrite bits_of_bytes_app, <- app_assoc.
      apply front_stored; [exact Ah | | |].
      + pose proof (firstn_le_length 255 dd). lia.
      + rewrite length_app, bits_of_bytes_length.
        apply Nat.divide_add_r;
          [now exists (length (blocks_of f (skipn 255 dd))); lia | exact Dv].
      + apply IH; [exact At | | exact Dv |].
        * rewrite length_skipn. unfold dd in *. cbn [length] in *. lia.
        * now rewrite <- app_assoc, firstn_skipn.
  Qed.
End Front.

Lemma bits_whole (B : list Z) : Nat.divide 8 (length (bits_of_bytes B)).
Proof. rewrite bits_of_bytes_length. exists (length B). lia. Qed.

Lemma through_front d B A rest :
  all_bytes d ->
  D.through_block (bits_of_bytes B) d A rest ->
  D.through_block (bits_of_bytes (as_blocks d ++ B)) [] A rest.
Proof.
  intros AB T. rewrite bits_of_bytes_app. unfold as_blocks.
  apply (front_blocks (fun bits before => D.through_block bits before A rest));
    [|exact AB | lia | apply bits_whole | exact T].
  intros bt bits before middle r Bb Th.
  exact (D.cut_later _ _ _ _ _ _ _ Bb Th).
Qed.

Lemma stored_front d B A :
  all_bytes d ->
  D.stored_so_far (bits_of_bytes B) d A ->
  D.stored_so_far (bits_of_bytes (as_blocks d ++ B)) [] A.
Proof.
  intros AB T. rewrite bits_of_bytes_app. unfold as_blocks.
  apply (front_blocks (fun bits before => D.stored_so_far bits before A));
    [|exact AB | lia | apply bits_whole | exact T].
  intros bt bits before middle r Bb Th.
  exact (D.stored_later _ _ _ _ _ _ Bb Th).
Qed.

(** ** The two rules, with [h] before the data *)
Definition dboth (h B O : list Z) (full : Prop) : Prop :=
  (forall Dt rest,
     D.through_block (bits_of_bytes B) h (h ++ Dt) rest ->
     agree Dt O /\ (length Dt <= length O \/ full)) /\
  (forall Dt,
     D.stored_so_far (bits_of_bytes B) h (h ++ Dt) ->
     agree Dt O /\ (length Dt <= length O \/ full)).

Lemma agree_after (h Dt W : list Z) : agree (h ++ Dt) (h ++ W) -> agree Dt W.
Proof.
  unfold agree. rewrite !length_app, !firstn_app_2. apply app_inv_head.
Qed.

Lemma both_after h B W (full : Prop) :
  all_bytes h -> both (as_blocks h ++ B) (h ++ W) full -> dboth h B W full.
Proof.
  intros AB [A1 A2]. split.
  - intros Dt rest Th.
    destruct (A1 (h ++ Dt) rest (through_front _ _ _ _ AB Th)) as [Ag L].
    split; [exact (agree_after _ _ _ Ag)|].
    rewrite !length_app in L. destruct L as [L|L]; [left; lia | now right].
  - intros Dt So.
    destruct (A2 (h ++ Dt) (stored_front _ _ _ AB So)) as [Ag L].
    split; [exact (agree_after _ _ _ Ag)|].
    rewrite !length_app in L. destruct L as [L|L]; [left; lia | now right].
Qed.

Lemma from_dboth h B O c a (full : Prop) :
  (full -> length (S.written a) = S.room c) ->
  dboth h B O full ->
  D.delivered h B O c a /\ D.stored_delivered h B O c a.
Proof.
  intros F [A1 A2]. split.
  - intros Dd rest Th. destruct (A1 Dd rest Th) as [Ag [L|Fl]];
      (split; [exact Ag|]); [left; exact L | right; exact (F Fl)].
  - intros Dd So. destruct (A2 Dd So) as [Ag [L|Fl]];
      (split; [exact Ag|]); [left; exact L | right; exact (F Fl)].
Qed.

(** ** What has been read, after the blocks of the dictionary *)
Lemma seen_blocks d : all_bytes d -> seen (shaped_with d) (as_blocks d).
Proof.
  intro AB. split; [exact (took_blocks d AB)|].
  pose proof (reads_blocks zlib_checks [] (length d) d [] AB
                (Nat.le_refl _) eq_refl) as R.
  fold (as_blocks d) in R. rewrite app_nil_r in R.
  cbn. exists []. rewrite app_nil_r. exact R.
Qed.

Lemma slow_calls_seen (c : Cs) T (c' : Cs) T' :
  slow_calls zlib_checks as_zlib true c T c' T' ->
  (snd c = false -> seen c T) -> snd c' = false -> seen c' T'.
Proof.
  induction 1 as [|c T given room stop c1 taken room' c' T' H _ IH];
    intros Sn F; [exact (Sn F)|].
  apply IH; [|exact F]. intro F1.
  destruct (snd c) eqn:F0.
  - pose proof (failed_call c given room F0) as X. unfold slow in X.
    rewrite X in H. inversion H; subst. congruence.
  - apply (seen_kept true _ _ _ _ _ _ _ _ (Sn eq_refl) H).
    intros ->. rewrite (refused_fails _ _ _ _ _ _ H) in F1. discriminate F1.
Qed.

Lemma seen_after h (c : Cs) U :
  all_bytes h ->
  slow_calls zlib_checks as_zlib true (shaped_with h) [] c U ->
  snd c = false -> seen c (as_blocks h ++ U).
Proof.
  intros AB Cs0 F.
  pose proof (slow_calls_before (as_blocks h) _ _ _ _ Cs0) as Cs'.
  apply (slow_calls_seen _ _ _ _ Cs'); [|exact F].
  intros _. rewrite app_nil_r. exact (seen_blocks h AB).
Qed.

(** ** One call of the function for the data *)
Lemma slow_call_delivers h (cs0 : Cs) U0 given room stop (cs' : Cs) tk rm W :
  all_bytes h ->
  slow_calls zlib_checks as_zlib true (shaped_with h) [] cs0 U0 ->
  call_slow zlib_checks as_zlib true cs0 given room = Some (stop, cs', tk, rm) ->
  stop = RWants \/ stop = RFull ->
  data_s cs' = h ++ W ->
  dboth h (U0 ++ firstn tk given) W (stop = RFull).
Proof.
  intros AB Cs0 H St Ed.
  assert (F0 : snd cs0 = false).
  { destruct (snd cs0) eqn:F0; [|reflexivity].
    pose proof (failed_call cs0 given room F0) as X. unfold slow in X.
    rewrite X in H. inversion H; subst. destruct St; discriminate. }
  pose proof (data_delivers true _ _ _ _ _ _ _ _ (seen_after _ _ _ AB Cs0 F0)
                H St) as Bo.
  rewrite <- app_assoc, Ed in Bo. exact (both_after _ _ _ _ AB Bo).
Qed.

Lemma dboth_weaken h B O (full full' : Prop) :
  (full -> full') -> dboth h B O full -> dboth h B O full'.
Proof.
  intros Wk [A1 A2]. split.
  - intros Dt rest Th. destruct (A1 Dt rest Th) as [Ag [L|F]]; auto.
  - intros Dt So. destruct (A2 Dt So) as [Ag [L|F]]; auto.
Qed.

Lemma slow_calls_then (a : Cs) Ta (b : Cs) Tb given room stop (b' : Cs) taken
    room' :
  slow_calls zlib_checks as_zlib true a Ta b Tb ->
  call_slow zlib_checks as_zlib true b given room
  = Some (stop, b', taken, room') ->
  slow_calls zlib_checks as_zlib true a Ta b' (Tb ++ firstn taken given).
Proof.
  induction 1 as [c T|c T g r s c1 tk r' c' T' H _ IH]; intro Dc.
  - eapply slow_call; [exact Dc | constructor].
  - eapply slow_call; [exact H | exact (IH Dc)].
Qed.

(** ** A raw stream, after its dictionary *)
Theorem raw_delivers_rule h s U0 W0 c a s1 :
  all_bytes h -> rgoing h s U0 W0 ->
  dwhole_call s c = Some (a, s1) ->
  both_rules h U0 W0 c a.
Proof.
  intros ABh [Dm Ra] H G.
  pose proof Ra as [Dd [c0 [Du [Dc Ed]]]].
  destruct (raw_call s c a s1 c0 Dd Dm Du H)
    as [stop [c' [tk [rm [Cf [Du1 [Hu [Hw [As [Hr [D1 M1]]]]]]]]]]].
  subst tk.
  destruct (dcalls_slow _ _ _ _ Dc (shaped_with h) (length h)
              ltac:(now rewrite seed_start)) as [cs0 [E0 Cs0]].
  injection E0 as E0. subst c0.
  assert (Dcall : dcall (shaped_fast cs0, length h) (S.given c) (S.room c)
                  = Some (stop, (c', length h), S.used a, rm)).
  { unfold dcall. cbn [fst snd]. now rewrite Cf. }
  destruct (dcall_slow _ _ _ _ _ _ _ _ Dcall) as [cs' [E' Hs]].
  injection E' as E'. subst c'.
  destruct (call_extends _ _ _ _ _ _ _ _ _ _ Hs) as [more Em].
  destruct (call_room _ _ _ _ _ _ _ _ _ _ Hs) as [Rm [_ Fu]].
  rewrite data_f_same in Ed.
  assert (Wm : S.written a = more).
  { rewrite Hw, !data_f_same, Em. apply skipn_exact. }
  assert (St : stop = RWants \/ stop = RFull).
  { unfold D.goes_on in G. rewrite Hr in G.
    destruct (ret_goes_on _ _ _ _ G) as [X|X]; destruct stop; cbn in X;
      try discriminate X; auto. }
  assert (Ed' : data_s cs' = h ++ (W0 ++ S.written a)).
  { rewrite Em, Ed, Wm. now rewrite <- app_assoc. }
  pose proof (slow_call_delivers h cs0 U0 _ _ _ _ _ _ _ ABh Cs0 Hs St Ed')
    as Bo.
  apply (from_dboth _ _ _ _ _ (stop = RFull)); [|exact Bo].
  intro F. rewrite Wm. specialize (Fu F). rewrite Em, length_app in Rm. lia.
Qed.

(** ** A zlib stream, after its dictionary *)
Definition dseen (h : list Z) (w : dwrapped) (U : list Z) : Prop :=
  match fst w with
  | ZBody =>
      exists cs : Cs, snd w = (shaped_fast cs, length h) /\
        (exists X, data_s cs = h ++ X) /\
        slow_calls zlib_checks as_zlib true (shaped_with h) [] cs U
  | ZCheck _ =>
      exists (cs : Cs) Tb X, snd w = (shaped_fast cs, length h) /\
        (exists Y, data_s cs = h ++ Y) /\
        U = Tb ++ X /\ seen cs (as_blocks h ++ Tb) /\ ended_kept cs
  | ZEnd | ZBad => True
  | ZHead _ | ZId _ | ZAsked _ => False
  end.

Lemma ddata_shaped h (cs : Cs) X :
  data_s cs = h ++ X -> ddata (shaped_fast cs, length h) = X.
Proof.
  intro E. unfold ddata. cbn [fst snd]. rewrite data_f_same, E.
  apply skipn_exact.
Qed.

Lemma dseen_step h (w : dwrapped) U given room stop (w' : dwrapped) taken
    room' :
  all_bytes h -> dseen h w U ->
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  dseen h w' (U ++ firstn taken given) /\
  snd (snd w') = snd (snd w) /\
  (stop = ZWants \/ stop = ZFull ->
   dboth h (U ++ firstn taken given) (ddata (snd w'))
     (length (ddata (snd w')) = length (ddata (snd w)) + room)).
Proof.
  intros AB Sn H. destruct w as [p cd].
  unfold dwrapped_call, wrapped_call in H.
  unfold dseen in Sn. cbn [fst snd] in Sn |- *.
  destruct p as [got|got|id| |got| |]; try contradiction.
  - (* in the data *)
    destruct Sn as [cs [-> [[X EX] Cs0]]].
    unfold data_part in H.
    destruct (dcall (shaped_fast cs, length h) given room)
      as [[[[st c1] tk] rm]|] eqn:C; [|discriminate].
    destruct (dcall_slow _ _ _ _ _ _ _ _ C) as [cs1 [-> Hs]].
    destruct (call_extends _ _ _ _ _ _ _ _ _ _ Hs) as [more Em].
    destruct (call_room _ _ _ _ _ _ _ _ _ _ Hs) as [Rm [_ Fu]].
    assert (E1 : data_s cs1 = h ++ (X ++ more))
      by (rewrite Em, EX; now rewrite <- app_assoc).
    pose proof (ddata_shaped _ _ _ E1) as Dd1.
    pose proof (ddata_shaped _ _ _ EX) as Dd0.
    pose proof (slow_calls_then _ _ _ _ _ _ _ _ _ _ Cs0 Hs) as Cs1.
    destruct st.
    + (* the data ended: the check value follows *)
      unfold check_part in H.
      destruct (fill 4 [] (skipn tk given)) as [got' n].
      cbn [Nat.add] in H.
      assert (F0 : snd cs = false).
      { destruct (snd cs) eqn:F0; [|reflexivity].
        pose proof (failed_call cs given room F0) as Y. unfold slow in Y.
        rewrite Y in Hs. discriminate Hs. }
      assert (Sn1 : seen cs1 (as_blocks h ++ U ++ firstn tk given)).
      { rewrite app_assoc.
        apply (seen_kept true _ _ _ _ _ _ _ _ (seen_after _ _ _ AB Cs0 F0) Hs).
        discriminate. }
      pose proof (done_ended true _ _ _ _ _ _ Hs) as En.
      destruct (length got' <? 4); [|destruct (_ =? _)%Z];
        inversion H; subst stop w' taken room'; cbn [fst snd dseen].
      * split; [|split; [reflexivity|]].
        -- exists cs1, (U ++ firstn tk given), (firstn n (skipn tk given)).
           split; [reflexivity|]. split; [now exists (X ++ more)|].
           split; [now rewrite firstn_plus, app_assoc|].
           split; [exact Sn1 | exact En].
        -- intros _. rewrite Dd1. apply both_after; [exact AB|].
           rewrite <- E1, firstn_plus.
           replace (as_blocks h ++ U ++ firstn tk given
                    ++ firstn n (skipn tk given))
             with ((as_blocks h ++ U ++ firstn tk given)
                   ++ firstn n (skipn tk given))
             by (now rewrite <- !app_assoc).
           exact (check_delivers _ _ _ _ Sn1 En).
      * split; [exact I | split; [reflexivity | intros [Y|Y]; discriminate Y]].
      * split; [exact I | split; [reflexivity | intros [Y|Y]; discriminate Y]].
    + (* it wants input *)
      inversion H; subst stop w' taken room'. cbn [Nat.add fst snd dseen]. split; [|split; [reflexivity|]].
      * exists cs1. split; [reflexivity|].
        split; [now exists (X ++ more) | exact Cs1].
      * intros _. rewrite Dd1.
        apply (dboth_weaken _ _ _ (RWants = RFull)); [discriminate|].
        exact (slow_call_delivers h cs U _ _ _ _ _ _ _ AB Cs0 Hs
                 (or_introl eq_refl) E1).
    + inversion H; subst stop w' taken room'. cbn [fst snd dseen].
      split; [exact I | split; [reflexivity | intros [Y|Y]; discriminate Y]].
    + (* the room is full *)
      inversion H; subst stop w' taken room'. cbn [Nat.add fst snd dseen]. split; [|split; [reflexivity|]].
      * exists cs1. split; [reflexivity|].
        split; [now exists (X ++ more) | exact Cs1].
      * intros _. rewrite Dd1, Dd0.
        apply (dboth_weaken _ _ _ (RFull = RFull)).
        { intros _. specialize (Fu eq_refl).
          rewrite E1, EX, !length_app in Rm. rewrite length_app. lia. }
        exact (slow_call_delivers h cs U _ _ _ _ _ _ _ AB Cs0 Hs
                 (or_intror eq_refl) E1).
  - (* at the check value *)
    destruct Sn as [cs [Tb [X [-> [[Y EY] [-> [Sn1 En]]]]]]].
    unfold check_part in H.
    destruct (fill 4 got given) as [got' n].
    cbn [Nat.add] in H.
    pose proof (ddata_shaped _ _ _ EY) as Dd0.
    destruct (length got' <? 4); [|destruct (_ =? _)%Z];
      inversion H; subst stop w' taken room'; cbn [fst snd dseen].
    + split; [|split; [reflexivity|]].
      * exists cs, Tb, (X ++ firstn n given).
        split; [reflexivity|]. split; [now exists Y|].
        split; [now rewrite app_assoc|]. split; [exact Sn1 | exact En].
      * intros _. rewrite Dd0. apply both_after; [exact AB|].
        rewrite <- EY.
        replace (as_blocks h ++ (Tb ++ X) ++ firstn n given)
          with ((as_blocks h ++ Tb) ++ (X ++ firstn n given))
          by (now rewrite <- !app_assoc).
        exact (check_delivers _ _ _ _ Sn1 En).
    + split; [exact I | split; [reflexivity | intros [Z0|Z0]; discriminate Z0]].
    + split; [exact I | split; [reflexivity | intros [Z0|Z0]; discriminate Z0]].
  - inversion H; subst stop w' taken room'. cbn [fst snd dseen].
    split; [exact I | split; [reflexivity | intros [Y|Y]; discriminate Y]].
  - inversion H; subst stop w' taken room'. cbn [fst snd dseen].
    split; [exact I | split; [reflexivity | intros [Y|Y]; discriminate Y]].
Qed.

Lemma dseen_start h : dseen h (ZBody, zc h) [].
Proof.
  unfold dseen, zc. cbn [fst snd]. exists (shaped_with h).
  split; [now rewrite seed_start|].
  split; [exists []; now rewrite app_nil_r | constructor].
Qed.

Lemma wcalls_dseen h w T w' T' :
  all_bytes h -> wcalls w T w' T' -> dseen h w T -> dseen h w' T'.
Proof.
  intro AB.
  induction 1 as [w T|w T given room stop w1 taken room' w' T' H _ IH];
    intro Sn; [exact Sn|].
  exact (IH (proj1 (dseen_step _ _ _ _ _ _ _ _ _ AB Sn H))).
Qed.

Theorem delivers_rule h s U0 W0 c a s1 :
  all_bytes h ->
  after_dict h s U0 W0 -> dmade s = true ->
  dwhole_call s c = Some (a, s1) ->
  both_rules h U0 W0 c a.
Proof.
  intros Bh Af Dm H G.
  pose proof Af as [Dd [w [En [Wc [Dat Sn]]]]].
  destruct (made_call s w c a s1 Dd Dm En H)
    as [st [w' [tk [rm [E [Du1 [Hu [Hw [_ [Hr' _]]]]]]]]]].
  assert (St : st = ZWants \/ st = ZFull).
  { unfold D.goes_on in G. rewrite Hr' in G. exact (ret_goes_on _ _ _ _ G). }
  pose proof (wcalls_dseen h _ _ _ _ Bh Wc (dseen_start h)) as Se.
  destruct (dseen_step h w U0 _ _ _ _ _ _ Bh Se E) as [_ [Sn' Bt]].
  specialize (Bt St). rewrite Sn in Sn'.
  pose proof (body_calls _ _ _ _ _ Wc (the_body_starts h)) as Bo.
  destruct (dwrapped_room _ _ _ _ _ _ _ _ _ Bo E) as [more [Em _]].
  assert (Wr : S.written a = more) by (rewrite Hw, Em; apply skipn_exact).
  assert (Dd0 : ddata (snd w) = W0)
    by (unfold ddata; rewrite Sn, Dat; apply skipn_exact).
  assert (Dd1 : ddata (snd w') = W0 ++ S.written a).
  { unfold ddata. rewrite Sn', Em, Dat, Wr, <- app_assoc. apply skipn_exact. }
  rewrite Dd1, Dd0, <- Hu in Bt.
  refine (from_dboth _ _ _ _ _ _ _ Bt).
  intro F. rewrite !length_app in F. lia.
Qed.

(** ** Of everything done to a stream *)
Lemma no_dictionary_set_delivers k cs es :
  drun (dstart k) cs = Some es -> D.delivers k es.
Proof. rewrite dstart_is, drun_same. apply run_delivers. Qed.

Theorem step_delivers p s d s1 :
  agrees p s -> phase_bytes p -> does s d s1 -> delivered_at p d.
Proof.
  intros A Bp Dn.
  destruct Dn as [s c a s1 H | s dict granted r asked s1 H];
    [|destruct p as [|id [h|]|h U W|r0 n0 m0 ad0|id0]; exact I].
  destruct p as [|id [h|]|h U W|r0 n0 m0 ad0|id0]; try exact I.
  - destruct (asked_after id h s A) as [Af [Dm En]]. cbn [delivered_at].
    exact (delivers_rule h s [] [] c a s1 Bp Af Dm H).
  - destruct A as [Dd [Dm [[w [Du Pw]] Af]]]. destruct Bp as [Bh BU].
    cbn [delivered_at].
    exact (delivers_rule h s U W c a s1 Bh (Af Bh BU) Dm H).
Qed.

(** **Whatever is done to a zlib stream, the function keeps back no
    data that the two rules say it must write.** *)
Theorem the_function_delivers t s :
  druns (dstart S.Zlib_wrapped) t s -> ddelivers t.
Proof.
  intro R. split.
  - intros h d rest -> B.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 R2]].
    inversion R2 as [|s0 d0 s2 t0 s0' Dn R' E1 E2]; subst.
    pose proof (runs_agree _ _ _ _ start_agrees R1) as A.
    assert (Bh : forall d', In d' h -> given_bytes d')
      by (intros d' I'; apply B; apply in_or_app; left; exact I').
    exact (step_delivers _ _ _ _ A (runs_bytes h Open I Bh) Dn).
  - intros h rest -> N. unfold stands in N.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 _]].
    pose proof (quiet_run _ _ _ _ start_agrees R1 N) as Q.
    exact (no_dictionary_set_delivers _ _ _ Q).
Qed.

Theorem rstep_delivers p s d s1 :
  ragrees p s -> does s d s1 -> rdelivered_at p d.
Proof.
  intros A Dn.
  destruct Dn as [s c a s1 H | s dict granted r asked s1 H];
    [|destruct p as [|n m dd|h U W|r0 n m| |n m dd]; exact I].
  destruct p as [|n m dd|h U W|r0 n m| |n m dd]; try exact I.
  destruct A as [Bh [BU G]]. cbn [rdelivered_at].
  exact (raw_delivers_rule h s U W c a s1 Bh G H).
Qed.

(** **And to a raw stream.** *)
Theorem the_function_delivers_raw t s :
  druns (dstart S.Raw) t s -> rdelivers t.
Proof.
  intro R. split.
  - intros h d rest -> B.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 R2]].
    inversion R2 as [|s0 d0 s2 t0 s0' Dn R' E1 E2]; subst.
    assert (Bh : forall d', In d' h -> given_bytes d')
      by (intros d' I'; apply B; apply in_or_app; left; exact I').
    destruct (rruns_agree h RStart _ _ eq_refl I Bh R1) as [A _].
    exact (rstep_delivers _ _ _ _ A Dn).
  - intros h rest -> N. unfold rstands in N.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 _]].
    destruct (plain_run _ _ _ _ R1 N) as [Q _].
    exact (no_dictionary_set_delivers _ _ _ Q).
Qed.

(** ** The two drafts, whole

    **Whatever is done to a stream, the function meets the draft for
    its kind whole: every rule, with 25, 26 and 27.** *)
Theorem the_function_is_obliged t s :
  druns (dstart S.Zlib_wrapped) t s -> dobliged t.
Proof.
  intro R. split; [|split].
  - exact (the_function_meets_the_draft _ _ R).
  - exact (the_function_delivers _ _ R).
  - exact (DReserved.the_function_refuses _ _ R).
Qed.

Theorem the_raw_function_is_obliged t s :
  druns (dstart S.Raw) t s -> robliged t.
Proof.
  intro R. split; [|split].
  - exact (the_function_meets_the_raw_draft _ _ R).
  - exact (the_function_delivers_raw _ _ R).
  - exact (DReserved.the_function_refuses_raw _ _ R).
Qed.
