(** * The function meets the draft of the obligations for a dictionary, of a raw stream

    For step 7 of the design of Milestone 4.  Written in the night to
    2026-12-28, while the owner was away.  No review has seen it.

    [DRawObligations.v] is a draft of what a caller may rely on when a
    raw stream is given one dictionary before the first call of
    [inflate].  This file proves that the function of [DWhole.v] meets
    it: [the_function_meets_the_raw_draft].

    How.  [ragrees] ties where the draft says a stream stands to the
    function's state, for a run in which all that was given is bytes.
    After the dictionary the function for the data stands where the
    function with no dictionary stands when it has taken the dictionary
    as stored blocks ([DAsBlocks.v]); what [spikes/shortread] and
    [spikes/wholecall] prove of a raw stream then gives each rule.

    What this does not show.  That the draft says enough.  Nor anything
    of zlib's C. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete DeflateCodeFacts
  ZlibStream ZlibDecode Adler32 Adler32Facts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call CallEnd
  ZCall ZCallOne CallTook CallRefuse TotalCalls CallAny.
Require Import Whole WholeFacts WholeWritten WholeEnd WholeRaw WholeBytes.
Require WholeMeets.
Require Import DWhole DWholeSame DRules DHistory DData DStream DAnswers.
Require InflateStream.
Require Import DStored DAsBlocks DOfRuns DOfZlib DBounds DExact DObligations
  DMeets DRawObligations.
Import ListNotations.

Local Abbreviation Cs := (shaped (K := kept_state)).

Definition zs (stop : rstop) : zstop :=
  match stop with
  | RDone => ZDone
  | RWants => ZWants
  | RFull => ZFull
  | RRefused => ZRefused
  end.

(** ** One call of [inflate] on a raw stream whose window is made *)
Lemma raw_call s c a s1 c0 :
  ddead s = false -> dmade s = true -> dunder s = DBare c0 ->
  dwhole_call s c = Some (a, s1) ->
  exists stop c' tk rm,
    call_fast zlib_checks as_zlib true c0 (InflateStream.given c)
      (InflateStream.room c) = Some (stop, c', tk, rm) /\
    dunder s1 = DBare c' /\
    InflateStream.used a = tk /\
    InflateStream.written a = skipn (length (data_f c0)) (data_f c') /\
    InflateStream.asked a = false /\
    InflateStream.ret a
    = ret_of (InflateStream.how c) (zs stop) tk (InflateStream.written a) /\
    ddead s1 = false /\ dmade s1 = true.
Proof.
  intros Dd Dm Du. unfold dwhole_call. cbv zeta. rewrite Dd, Du, Dm.
  cbn [enter dstep dall].
  destruct (call_fast zlib_checks as_zlib true c0 (InflateStream.given c)
              (InflateStream.room c)) as [[[[stop c'] tk] rm]|] eqn:E;
    [|discriminate].
  cbn [andb]. intro H. apply some2 in H. destruct H as [<- <-].
  exists stop, c', tk, rm. cbn. destruct stop; repeat split; reflexivity.
Qed.

Lemma bytes_skipn n (l : list Z) : all_bytes l -> all_bytes (skipn n l).
Proof.
  intro B. rewrite <- (firstn_skipn n l) in B. apply Forall_app in B.
  exact (proj2 B).
Qed.

(** ** What a call of [inflate] promises after the dictionary *)

(** The stream is live, its window is made, and the calls since the
    dictionary [h] have used [U] and written [W]. *)
Definition rgoing (h : list Z) (s : dwhole) (U W : list Z) : Prop :=
  dmade s = true /\ raw_after h s U W.

Theorem raw_data_rule h s U0 W0 c a s1 :
  all_bytes h -> all_bytes U0 -> all_bytes (InflateStream.given c) ->
  rgoing h s U0 W0 ->
  dwhole_call s c = Some (a, s1) ->
  in_raw_data h U0 W0 c a /\
  rgoing h s1 (U0 ++ InflateStream.taken (c, a))
    (W0 ++ InflateStream.written a) /\
  (InflateStream.ret a = InflateStream.Z_STREAM_END ->
   exists (cs : Cs) T,
     dunder s1 = DBare (shaped_fast cs) /\ all_bytes T /\
     took2 zlib_checks cs T /\ data_ended data_s zlib_checks cs T) /\
  (InflateStream.ret a = InflateStream.Z_DATA_ERROR ->
   exists cs : Cs, dunder s1 = DBare (shaped_fast cs) /\ snd cs = true).
Proof.
  intros ABh ABu ABg [Dm Ra] H.
  pose proof Ra as [Dd [c0 [Du [Dc Ed]]]].
  destruct (raw_call s c a s1 c0 Dd Dm Du H)
    as [stop [c' [tk [rm [Cf [Du1 [Hu [Hw [As [Hr [D1 M1]]]]]]]]]]].
  subst tk.
  destruct (after_dictionary h (c0, length h) U0 ABh Dc)
    as [cs0 [E0 [At0 _]]].
  injection E0 as E0. subst c0.
  assert (Dcall : dcall (shaped_fast cs0, length h) (InflateStream.given c)
                    (InflateStream.room c)
                  = Some (stop, (c', length h), InflateStream.used a, rm)).
  { unfold dcall. cbn [fst snd]. now rewrite Cf. }
  destruct (dcall_slow _ _ _ _ _ _ _ _ Dcall) as [cs' [E' Hs]].
  injection E' as E'. subst c'.
  destruct (call_extends _ _ _ _ _ _ _ _ _ _ Hs) as [more Em].
  destruct (call_room _ _ _ _ _ _ _ _ _ _ Hs) as [Rm [_ Fu]].
  rewrite data_f_same in Ed.
  assert (Wm : InflateStream.written a = more).
  { rewrite Hw, !data_f_same, Em. apply skipn_exact. }
  assert (Tk : InflateStream.used a <= length (InflateStream.given c))
    by (unfold call_fast in Cf; eapply takes_what_it_was_given; eassumption).
  pose proof (dcalls_then _ _ _ _ _ _ _ _ _ _ Dc Dcall) as Dc'.
  assert (Eu : InflateStream.taken (c, a)
               = firstn (InflateStream.used a) (InflateStream.given c))
    by reflexivity.
  rewrite Eu.
  assert (ABU : all_bytes (U0 ++ firstn (InflateStream.used a)
                                   (InflateStream.given c))).
  { apply Forall_app. split; [exact ABu | exact (bytes_firstn _ _ ABg)]. }
  assert (Hd : ddata (shaped_fast cs', length h)
               = W0 ++ InflateStream.written a).
  { unfold ddata. cbn [fst snd]. rewrite data_f_same, Em, Ed, Wm.
    rewrite <- app_assoc. apply skipn_exact. }
  assert (Hd0 : ddata (shaped_fast cs0, length h) = W0).
  { unfold ddata. cbn [fst snd]. rewrite data_f_same, Ed. apply skipn_exact. }
  destruct (raw_step h s U0 W0 c a s1 Ra (or_introl As) H) as [Ra1 En].
  split; [|split; [split; [exact M1 | exact Ra1]|split]].
  - unfold in_raw_data. cbv zeta. rewrite Eu. repeat apply conj.
    + exact As.
    + rewrite Hr. unfold ret_of.
      destruct stop; cbn [zs];
        try destruct (is_finish (InflateStream.how c)
                      || nothing (InflateStream.used a) (InflateStream.written a));
        auto.
    + exact Tk.
    + rewrite Wm. rewrite Em, length_app in Rm. lia.
    + assert (K : all_bytes (data_f (shaped_fast cs'))).
      { pose proof Dc' as Dx. rewrite seed_start in Dx.
        destruct (dcalls_slow _ _ _ _ Dx _ _ eq_refl) as [cx [Ex Sx]].
        injection Ex as Ex. rewrite Ex, data_f_same.
        apply kept_bytes_written.
        exact (slow_calls_bytes _ _ _ _ Sx (with_bytes _ ABh)). }
      rewrite data_f_same, Em in K. apply Forall_app in K. rewrite Wm.
      exact (proj2 K).
    + intros more0 data A.
      destruct (written_begins h ABh _ _ more0 data Dc' A) as [rest R].
      exists rest. rewrite R, Hd. reflexivity.
    + intro E. exact (En E ABU).
    + intros E more0 data.
      exact (raw_refusal_is_sound h s U0 W0 c a s1 more0 data ABh Ra
               (or_introl As) H E).
    + intros n data Ln A.
      pose proof (after_decoded_more h _ data
                    (skipn n (U0 ++ firstn (InflateStream.used a)
                                      (InflateStream.given c)))
                    ABh (bytes_skipn _ _ ABU) A) as D.
      rewrite <- app_assoc, firstn_skipn in D.
      rewrite <- (app_nil_r (as_blocks h ++ _)) in D.
      pose proof (taken_within h ABh _ _ [] _ _ Dc' D) as L.
      rewrite !length_app, !length_firstn in L.
      rewrite !length_app, !length_firstn in Ln.
      rewrite !length_app, !length_firstn. lia.
    + rewrite Hr. exact (ret_by_flush _ _ _ _).
    + intro G. rewrite Hr in G. apply ret_goes_on in G.
      destruct stop; cbn [zs] in G; destruct G as [G|G]; try discriminate G.
      * left. unfold call_fast in Cf. eapply wants_takes_all; eassumption.
      * right. rewrite Wm. specialize (Fu eq_refl).
        rewrite Em, length_app, Fu in Rm. lia.
    + intros rest extra data Eg A Rmm.
      assert (Ae : all_bytes extra).
      { rewrite Eg in ABg. apply Forall_app in ABg. exact (proj2 ABg). }
      destruct (comes_to_end_more h ABh (shaped_fast cs0, length h) U0 rest
                  extra data (InflateStream.room c) Dc A Ae
                  ltac:(rewrite Hd0; exact Rmm)) as [cd' [room' [C Edd]]].
      rewrite <- Eg, Dcall in C. injection C as Es Ec Et Er. subst stop cd'.
      split; [rewrite Hr; reflexivity|]. split; [exact Et|].
      rewrite <- Edd, Hd. reflexivity.
    + assert (Dr : forall data, raw_after_dict h U0 data -> W0 <> data ->
                0 < InflateStream.room c -> InflateStream.written a <> []).
      { intros data A Nw Pos Mt.
        apply (writes_on h ABh (shaped_fast cs0, length h) U0
                 (InflateStream.given c) (InflateStream.room c) data _ _ _ _
                 Dc A ABg ltac:(rewrite Hd0; exact Nw) Pos Dcall).
        rewrite Hd, Hd0, Mt. apply app_nil_r. }
      destruct (InflateStream.how c); [exact Dr | exact Dr | exact I].
    + (* what a call leaves unread *)
      intros G Lt. rewrite Hr in G. apply ret_goes_on in G.
      destruct stop; cbn [zs] in G; destruct G as [G|G]; try discriminate G.
      * exfalso.
        assert (X : InflateStream.used a = length (InflateStream.given c))
          by (unfold call_fast in Cf; eapply wants_takes_all; eassumption).
        lia.
      * apply settled_raw; [exact ABh|]. rewrite <- Hd, app_assoc.
        exact (settles_on h ABh (shaped_fast cs0, length h) U0
                 (InflateStream.given c) (InflateStream.room c) _ _ _ Dc Dcall).
  - intro E. rewrite Hr in E. apply ret_end in E.
    destruct stop; try discriminate E.
    destruct (at_raw_call _ _ _ _ _ _ _ _ At0 Hs) as [_ [_ [K _]]].
    destruct (K ltac:(discriminate)) as [Tk0 Tk1].
    exists cs', ((as_blocks h ++ U0)
                 ++ firstn (InflateStream.used a) (InflateStream.given c)).
    split; [exact Du1|]. split.
    { rewrite <- app_assoc. apply Forall_app. split; [|exact ABU].
      exact (blocks_of_bytes _ h ABh). }
    split; [exact Tk1|].
    exact (took2_end zlib_checks zlib_1_4 zlib_checks_follow zlib_checks_cover
             zlib_unambiguous as_zlib true _ _ _ _ _ _ _ Tk0 Hs).
  - intro E. rewrite Hr in E. apply ret_refused in E.
    destruct stop; try discriminate E.
    exists cs'. split; [exact Du1 | exact (refused_fails _ _ _ _ _ _ Hs)].
Qed.

(** ** Where the text says a raw stream stands, and the function's state

    For a run in which all that was given is bytes. *)
Definition ragrees (p : rphase) (s : dwhole) : Prop :=
  match p with
  | RStart => s = dstart InflateStream.Raw
  | RPlain => True
  | RGoing h U W => all_bytes h /\ all_bytes U /\ rgoing h s U W
  | ROver r _ _ =>
      ddead s = false /\ dmade s = true /\
      exists cs : Cs,
        dunder s = DBare (shaped_fast cs) /\
        ((r = InflateStream.Z_STREAM_END /\
          exists T, all_bytes T /\ took2 zlib_checks cs T /\
                    data_ended data_s zlib_checks cs T) \/
         (r = InflateStream.Z_DATA_ERROR /\ snd cs = true))
  | RDead => ddead s = true
  | RFree => True
  end.

(** ** Over: after the end, or after a refusal *)
Lemma raw_over_call r n m s c a s1 :
  all_bytes (InflateStream.given c) ->
  ragrees (ROver r n m) s -> dwhole_call s c = Some (a, s1) ->
  (InflateStream.ret a = r /\ InflateStream.used a = 0 /\
   InflateStream.written a = [] /\ InflateStream.asked a = false) /\
  ragrees (ROver r n m) s1.
Proof.
  intros ABg [Dd [Dm [cs [Du Or]]]] H.
  destruct (raw_call s c a s1 _ Dd Dm Du H)
    as [stop [c' [tk [rm [Cf [Du1 [Hu [Hw [As [Hr [D1 M1]]]]]]]]]]].
  assert (Dcall : dcall (shaped_fast cs, 0) (InflateStream.given c)
                    (InflateStream.room c) = Some (stop, (c', 0), tk, rm))
    by (unfold dcall; cbn [fst snd]; now rewrite Cf).
  destruct (dcall_slow _ _ _ _ _ _ _ _ Dcall) as [cs' [E' Hs]].
  injection E' as E'. subst c'.
  destruct Or as [[-> [T [ABt [Tk En]]]] | [-> Fl]].
  - assert (B : all_bytes (T ++ InflateStream.given c))
      by (apply Forall_app; split; assumption).
    destruct (done_call cs T (InflateStream.given c) (InflateStream.room c)
                Tk En B) as [c1 [rm1 [E1 Ed]]].
    pose proof (took2_kept zlib_checks zlib_1_4 zlib_checks_follow
                  zlib_checks_cover zlib_unambiguous as_zlib true _ _ _ _ _ _
                  _ _ Tk E1 ltac:(discriminate)) as Tk1.
    pose proof (took2_end zlib_checks zlib_1_4 zlib_checks_follow
                  zlib_checks_cover zlib_unambiguous as_zlib true _ _ _ _ _ _
                  _ Tk E1) as En1.
    cbn [firstn] in Tk1, En1. rewrite app_nil_r in Tk1, En1.
    unfold WholeMeets.slow in E1. rewrite Hs in E1.
    injection E1 as Es Ec Et Er. subst stop cs' rm. rewrite Et in Hu.
    assert (Wn : InflateStream.written a = []).
    { rewrite Hw, !data_f_same, Ed. apply skipn_all. }
    split.
    + split; [rewrite Hr; reflexivity|]. split; [exact Hu|].
      split; [exact Wn | exact As].
    + split; [exact D1|]. split; [exact M1|]. exists c1.
      split; [exact Du1|]. left. split; [reflexivity|]. exists T.
      split; [exact ABt|]. split; [exact Tk1 | exact En1].
  - pose proof (failed_call cs (InflateStream.given c) (InflateStream.room c)
                  Fl) as E1.
    unfold WholeMeets.slow in E1. rewrite Hs in E1.
    injection E1 as Es Ec Et Er. subst stop cs' rm. rewrite Et in Hu.
    assert (Wn : InflateStream.written a = []).
    { rewrite Hw. apply skipn_all. }
    split.
    + split; [rewrite Hr; reflexivity|]. split; [exact Hu|].
      split; [exact Wn | exact As].
    + split; [exact D1|]. split; [exact M1|]. exists cs.
      split; [exact Du1|]. right. split; [reflexivity | exact Fl].
Qed.

(** ** The dictionary given at the start *)
Lemma raw_start_gave dict granted r asked s2 :
  set_dictionary (dstart InflateStream.Raw) dict granted = Some (r, asked, s2) ->
  asked = true /\
  r = (if granted then InflateStream.Z_OK else InflateStream.Z_MEM_ERROR) /\
  (granted = true -> rgoing dict s2 [] []) /\
  (granted = false -> ddead s2 = true).
Proof.
  unfold set_dictionary.
  change (dunder (dstart InflateStream.Raw)) with (DBare shaped_start_f).
  cbv beta iota.
  assert (C : can_seed shaped_start_f = true) by reflexivity. rewrite C.
  unfold with_window.
  change (dmade (dstart InflateStream.Raw)) with false.
  destruct granted; cbv iota; intro H; inversion H; subst.
  - split; [reflexivity|]. split; [reflexivity|]. split; [|discriminate].
    intros _. split; [reflexivity|]. split; [reflexivity|].
    exists (seed shaped_start_f dict). split; [reflexivity|].
    split; [constructor|].
    rewrite seed_start, data_f_same.
    cbn [data_s shaped_with start_with written fst snd].
    now rewrite app_nil_r.
  - split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|].
    intros _. reflexivity.
Qed.

(** ** One thing done: the rule holds, and the text and the function
    stay together *)
Lemma over_code z :
  is_over z = true ->
  z = InflateStream.Z_STREAM_END \/ z = InflateStream.Z_DATA_ERROR.
Proof.
  unfold is_over. intro H. apply orb_true_iff in H.
  destruct H as [H|H]; apply Z.eqb_eq in H; auto.
Qed.

(** What the function has counted, where the text says a raw stream
    stands. *)
Definition rcounts (p : rphase) (s : dwhole) : Prop :=
  match p with
  | RGoing _ U W => din s = length U /\ dout s = length W
  | ROver _ n m => din s = n /\ dout s = m
  | RDead => din s = 0 /\ dout s = 0
  | RStart | RPlain | RFree => True
  end.

Theorem rstep p s d s1 :
  ragrees p s -> rcounts p s -> given_bytes d -> does s d s1 ->
  rrule p d /\ ragrees (rnext p d) s1 /\ rcounts (rnext p d) s1.
Proof.
  intros A Ct B D.
  destruct D as [s c a s1 H | s dict granted r asked s1 H]; cbn [given_bytes] in B.
  - destruct p as [| |h U W|r n m| |]; cbn [rrule rnext].
    + repeat split.
    + repeat split.
    + destruct A as [ABh [ABu G]]. destruct Ct as [Di Do].
      destruct (raw_data_rule h s U W c a s1 ABh ABu B G H)
        as [Rule [G1 [Oe Or]]].
      pose proof G as [_ [Dd _]].
      destruct (call_totals s c a s1 H) as [Ti To].
      assert (Cn : din s1 = length (U ++ InflateStream.taken (c, a)) /\
                   dout s1 = length (W ++ InflateStream.written a)).
      { pose proof Rule as [As [_ [Lt _]]].
        destruct (call_counts s c a s1 Dd H) as [[As' _]|[Di1 [Do1 _]]].
        { rewrite As in As'. discriminate As'. }
        rewrite !length_app, (taken_length c a Lt). split; lia. }
      destruct Cn as [Di1 Do1].
      split; [split; [exact Rule|];
              split; [rewrite Ti; exact Di1 | rewrite To; exact Do1]|].
      unfold rgoes.
      destruct (is_over (InflateStream.ret a)) eqn:Ov.
      * split; [|split; symmetry; assumption].
        destruct G1 as [M1 [D1 _]]. split; [exact D1|]. split; [exact M1|].
        destruct (over_code _ Ov) as [E|E].
        -- destruct (Oe E) as [cs [T [Du1 X]]]. exists cs.
           split; [exact Du1|]. left. split; [exact E|]. exists T. exact X.
        -- destruct (Or E) as [cs [Du1 Fl]]. exists cs.
           split; [exact Du1|]. right. split; [exact E | exact Fl].
      * split; [|split; assumption].
        split; [exact ABh|]. split; [|exact G1].
        apply Forall_app. split; [exact ABu | exact (bytes_firstn _ _ B)].
    + destruct (raw_over_call r n m s c a s1 B A H) as [[R4 [Us [Wr As]]] A1].
      destruct A as [Dd _]. destruct Ct as [Di Do].
      destruct (call_totals s c a s1 H) as [Ti To].
      destruct (call_counts s c a s1 Dd H) as [[As' _]|[Di1 [Do1 _]]].
      { rewrite As in As'. discriminate As'. }
      rewrite Us in Di1. rewrite Wr in Do1. cbn [length] in Do1.
      split; [|split; [exact A1 | split; lia]].
      repeat apply conj; try assumption; lia.
    + cbn [ragrees] in A. destruct Ct as [Di Do].
      destruct (dead_for_good s c A) as [a' [Ha [Hr [Hu [Hw Has]]]]].
      destruct (dead_counts s c a' s A Ha) as [_ [Ti [To _]]].
      rewrite Ha in H. apply some2 in H. destruct H as [<- <-].
      split; [|split; [exact A | split; assumption]].
      repeat apply conj; try assumption;
        [rewrite Ti; exact Di | rewrite To; exact Do].
    + repeat split.
  - destruct p as [| |h U W|r0 n0 m0| |]; cbn [rrule rnext];
      try solve [repeat split].
    cbn [ragrees] in A. subst s.
    destruct (gave_keeps_counts _ _ _ _ _ _ H) as [Kd Ko].
    destruct (raw_start_gave _ _ _ _ _ H) as [As [Er [Gt Gf]]].
    split; [split; [exact As | exact Er]|].
    destruct granted.
    + split; [|split; [exact Kd | exact Ko]].
      split; [exact B|]. split; [constructor | exact (Gt eq_refl)].
    + split; [exact (Gf eq_refl) | split; [exact Kd | exact Ko]].
Qed.

(** ** Over a run *)
Lemma rruns_agree t : forall p s s',
  ragrees p s -> rcounts p s ->
  (forall d, In d t -> given_bytes d) -> druns s t s' ->
  ragrees (fold_left rnext t p) s' /\ rcounts (fold_left rnext t p) s'.
Proof.
  induction t as [|d t IH]; intros p s s' A Ct B R;
    inversion R as [|s0 d0 s1 t0 s0' D R' E1 E2]; subst.
  - split; assumption.
  - cbn [fold_left].
    destruct (rstep _ _ _ _ A Ct (B d (or_introl eq_refl)) D) as [_ [A1 C1]].
    apply (IH _ s1 _ A1 C1); [intros d' I'; apply B; right; exact I' | exact R'].
Qed.

(** ** While no dictionary is given *)
Lemma plain_stays_out p d : ~ plain p -> ~ plain (rnext p d).
Proof.
  destruct p as [| |h U W|r| |]; destruct d as [c a|dict granted r0 asked];
    cbn [rnext plain]; intros N X; try exact (N I); try exact X.
  unfold rgoes in X. destruct (is_over (InflateStream.ret a)); exact X.
Qed.

Lemma plain_fold t : forall p, plain (fold_left rnext t p) -> plain p.
Proof.
  induction t as [|d t IH]; intros p N; [exact N|].
  cbn [fold_left] in N. apply IH in N.
  destruct p as [| |h U W|r| |]; try exact I;
    match goal with
    | N : plain (rnext ?p ?d) |- _ =>
        exact (plain_stays_out p d (fun X => X) N)
    end.
Qed.

(** A dictionary given leaves the plain phases. *)
Lemma gave_not_plain p dict granted r asked :
  ~ plain (rnext p (Gave dict granted r asked)).
Proof.
  destruct p as [| |h U W|r0| |]; cbn [rnext plain]; intro X; try exact X.
  destruct granted; exact X.
Qed.

Lemma plain_run h : forall p s s',
  druns s h s' -> plain (fold_left rnext h p) ->
  drun s (map fst (calls_of h)) = Some (calls_of h) /\
  dend s (map fst (calls_of h)) = Some s'.
Proof.
  induction h as [|d h IH]; intros p s s' R N.
  { inversion R; subst. split; reflexivity. }
  inversion R as [|s0 d0 s1 t0 s0' D R' E1 E2]; subst. cbn [fold_left] in N.
  destruct D as [s c a s1 H | s dict granted r asked s1 H].
  - destruct (IH _ _ _ R' N) as [Q E].
    rewrite calls_of_inflated. cbn [map fst drun dend]. rewrite H, Q.
    split; [reflexivity | exact E].
  - exfalso. exact (gave_not_plain _ _ _ _ _ (plain_fold _ _ N)).
Qed.

(** ** The theorem

    Whatever is done to a raw stream, calls of [inflate] and calls of
    [inflateSetDictionary] in any order, with any bytes, any room and
    any answers of the allocator: what the function answers is a run
    that meets the draft. *)
Theorem the_function_meets_the_raw_draft t s :
  druns (dstart InflateStream.Raw) t s -> rmeets t.
Proof.
  intro R. split.
  - intros h d rest -> B.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 R2]].
    inversion R2 as [|s0 d0 s2 t0 s0' D R' E1 E2]; subst.
    assert (Bh : forall d', In d' h -> given_bytes d')
      by (intros d' I'; apply B; apply in_or_app; left; exact I').
    assert (Bd : given_bytes d)
      by (apply B; apply in_or_app; right; left; reflexivity).
    destruct (rruns_agree h RStart _ _ eq_refl I Bh R1) as [A Ct].
    exact (proj1 (rstep _ _ _ _ A Ct Bd D)).
  - intros h rest -> N. unfold rstands in N.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 _]].
    destruct (plain_run _ _ _ _ R1 N) as [Q _].
    destruct (no_dictionary_set_meets InflateStream.Raw
                (map fst (calls_of h))) as [es [Q' [M _]]].
    rewrite Q in Q'. injection Q' as <-. exact M.
Qed.

(** ** The function answers

    So that the theorem is not of a function that answers nothing.  The
    dictionary given at the start is answered.  And where the draft
    promises something of the next call of [inflate], the function
    answers it.  After a dictionary given at another time the function
    may answer nothing: a live raw stream with data waiting is left out
    of it, as the spike's README says. *)
Theorem the_first_dictionary_is_answered dict granted :
  exists r asked s1,
    does (dstart InflateStream.Raw) (Gave dict granted r asked) s1.
Proof.
  destruct (set_dictionary (dstart InflateStream.Raw) dict granted)
    as [[[r asked] s1]|] eqn:E.
  - exists r, asked, s1. apply does_give. exact E.
  - exfalso. revert E. unfold set_dictionary.
    change (dunder (dstart InflateStream.Raw)) with (DBare shaped_start_f).
    cbv beta iota.
    assert (C : can_seed shaped_start_f = true) by reflexivity. rewrite C.
    discriminate.
Qed.

Lemma raw_live_answers s c c0 :
  ddead s = false -> dunder s = DBare c0 ->
  call_fast zlib_checks as_zlib true c0 (InflateStream.given c)
    (InflateStream.room c) <> None ->
  exists a s1, dwhole_call s c = Some (a, s1).
Proof.
  intros Dd Du N. unfold dwhole_call. cbv zeta. rewrite Dd, Du.
  cbn [enter dstep].
  destruct (call_fast zlib_checks as_zlib true c0 (InflateStream.given c)
              (InflateStream.room c)) as [[[[stop c'] tk] rm]|];
    [|contradiction].
  match goal with
  | |- exists a s1, (if ?b then _ else _) = _ => destruct b
  end; eexists; eexists; reflexivity.
Qed.

Theorem every_raw_call_answers t s c :
  druns (dstart InflateStream.Raw) t s ->
  (forall d, In d t -> given_bytes d) ->
  all_bytes (InflateStream.given c) ->
  rstands t <> RFree ->
  exists a s1, does s (Inflated c a) s1.
Proof.
  intros R B ABg NF.
  enough (X : exists a s1, dwhole_call s c = Some (a, s1)).
  { destruct X as [a [s1 X]]. exists a, s1. apply does_inflate. exact X. }
  destruct (rruns_agree t RStart _ _ eq_refl I B R) as [A _].
  unfold rstands in NF.
  assert (Plain : plain (fold_left rnext t RStart) ->
            exists a s1, dwhole_call s c = Some (a, s1)).
  { intro N. destruct (plain_run _ _ _ _ R N) as [_ E].
    destruct (no_dictionary_set_meets InflateStream.Raw
                (map fst (calls_of t) ++ [c])) as [es [Q _]].
    assert (X : dwhole_call s c <> None)
      by (apply (drun_last _ _ _ _ E); rewrite Q; discriminate).
    destruct (dwhole_call s c) as [[a s1]|];
      [eexists; eexists; reflexivity | contradiction]. }
  remember (fold_left rnext t RStart) as p eqn:Ph.
  destruct p as [| |h U W|r n m| |].
  - exact (Plain I).
  - exact (Plain I).
  - destruct A as [ABh [_ [_ [Dd [c0 [Du [Dc _]]]]]]].
    apply (raw_live_answers s c c0 Dd Du).
    pose proof (always_answers h ABh (c0, length h) U (InflateStream.given c)
                  (InflateStream.room c) Dc) as N.
    unfold dcall in N. cbn [fst snd] in N. intro Z. apply N. now rewrite Z.
  - destruct A as [Dd [_ [cs [Du Or]]]].
    apply (raw_live_answers s c _ Dd Du). rewrite call_fast_same.
    destruct Or as [[_ [T [ABt [Tk En]]]] | [_ Fl]].
    + assert (Bt : all_bytes (T ++ InflateStream.given c))
        by (apply Forall_app; split; assumption).
      destruct (done_call cs T (InflateStream.given c) (InflateStream.room c)
                  Tk En Bt) as [c1 [rm1 [E1 _]]].
      unfold WholeMeets.slow in E1. rewrite E1. discriminate.
    + pose proof (failed_call cs (InflateStream.given c)
                    (InflateStream.room c) Fl) as E1.
      unfold WholeMeets.slow in E1. rewrite E1. discriminate.
  - cbn [ragrees] in A. destruct (dead_for_good s c A) as [a [Hc _]].
    exists a, s. exact Hc.
  - exfalso. apply NF. reflexivity.
Qed.
