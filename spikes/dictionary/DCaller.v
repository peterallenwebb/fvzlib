(** * The caller's loop with a dictionary, as a program over the function

    Written in the night of 2026-12-28, while the owner was away.  Seen
    by no review.

    [DLoop.v] says what the calls of such a loop are, if they are
    made.  Here the loop is a program over the function of [DWhole.v]:
    [dcaller] for a zlib stream, and [rcaller] for a raw one.  Its
    answer tells apart a stop, a count of calls that ran out, and a
    call that answered nothing, as [caller] of [WholeLoop.v] does
    without a dictionary.

    - [dcaller_never_fails], [rcaller_never_fails]: no call answers
      nothing.
    - [dcaller_stops], [rcaller_stops]: for any input of [n] bytes and
      any dictionary, each loop allowed more than [1033 * n]
      calls, the caller stops.  Before a dictionary is taken this rests
      on the bound of 1,032; after one, on [DExpands.v].
    - [dcaller_of_stream], [rcaller_of_stream]: for input that begins
      with a stream of [N] bytes which with the dictionary stands for
      [M] bytes of data, allowed more than [N + M + 1] calls, the
      caller stops with [Z_STREAM_END], exactly the data written, and
      exactly the stream used, in at most [N + M + 1] calls of
      [inflate].
    - [same_end_with_dictionary], [raw_same_end_with_dictionary]: so
      two callers that cut differently end the same.

    What these are not.  Proofs about zlib's C: the function is tested
    against zlib call by call, and not proven of it.  Proofs against
    texts the owner has read: the drafts are drafts.  And they are of
    one caller: it has the dictionary in hand, gives it when it is
    asked for, or at the start of a raw stream, and is granted the
    window. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 ZlibStream.
Require InflateStream InflateLoop WholeLoop.
Require Import DWhole DWholeSame DStream DObligations DRawObligations DMeets DLoop.
Require DExpands DRawObligations DRawMeets.
Import ListNotations.
Import InflateStream.
Module WL := WholeLoop.

(** One more thing done, after a run. *)
Lemma druns_snoc s t s1 d s2 :
  druns s t s1 -> does s1 d s2 -> druns s (t ++ [d]) s2.
Proof.
  induction 1 as [s|s d0 sa t s' D R IH]; intro X.
  - cbn. exact (druns_cons _ _ _ _ _ X (druns_nil _)).
  - cbn. exact (druns_cons _ _ _ _ _ D (IH X)).
Qed.

(** ** A loop of calls of [inflate] *)
Inductive lout : Type :=
| LStopped (es : list event) (s : dwhole)
| LRan_out (es : list event)
| LFailed (es : list event).

Fixpoint dloop (next : list event -> call) (allowed : nat)
    (s : dwhole) (acc : list event) : lout :=
  match allowed with
  | 0 => LRan_out acc
  | Datatypes.S f =>
      let c := next acc in
      match dwhole_call s c with
      | None => LFailed acc
      | Some (a, s') =>
          if (ret a =? Z_OK)%Z
          then dloop next f s' (acc ++ [(c, a)])
          else LStopped (acc ++ [(c, a)]) s'
      end
  end.

Definition zstart : dwhole := dstart Zlib_wrapped.

Lemma inflated_bytes next acc :
  (forall a, all_bytes (given (next a))) -> WL.looped next acc ->
  forall d, In d (inflated acc) -> given_bytes d.
Proof.
  intros B F d I. apply in_map_iff in I. destruct I as (e & <- & I). cbn.
  apply in_split in I. destruct I as (h & rest & E).
  destruct (F h e rest E) as [-> _]. apply B.
Qed.

(** From [s0], after [t0]: if the function answers every call the loop
    makes, the loop goes on from where the function stands, and no call
    answers nothing. *)
Lemma dloop_goes s0 t0 next :
  (forall acc s, druns s0 (t0 ++ inflated acc) s -> WL.looped next acc ->
     (forall e, In e acc -> ret (snd e) = Z_OK) ->
     exists a s1, does s (Inflated (next acc) a) s1) ->
  forall allowed s acc,
  druns s0 (t0 ++ inflated acc) s -> WL.looped next acc ->
  (forall e, In e acc -> ret (snd e) = Z_OK) ->
  match dloop next allowed s acc with
  | LStopped es s' =>
      exists h e, es = h ++ [e] /\ druns s0 (t0 ++ inflated es) s' /\
                  WL.looped next es /\ ret (snd e) <> Z_OK
  | LRan_out es =>
      exists s', druns s0 (t0 ++ inflated es) s' /\ WL.looped next es /\
                 length es = length acc + allowed /\
                 (forall e, In e es -> ret (snd e) = Z_OK)
  | LFailed _ => False
  end.
Proof.
  intros Ans. induction allowed as [|f IH]; intros s acc R F Ok; cbn [dloop].
  - exists s. split; [exact R|]. split; [exact F|]. split; [lia | exact Ok].
  - cbv zeta.
    destruct (Ans acc s R F Ok) as [a [s' D]].
    assert (W : dwhole_call s (next acc) = Some (a, s')) by (now inversion D).
    rewrite W.
    assert (R' : druns s0 (t0 ++ inflated (acc ++ [(next acc, a)])) s').
    { rewrite inflated_app, app_assoc. exact (druns_snoc _ _ _ _ _ R D). }
    pose proof (WL.looped_snoc next acc a F Ok) as F'.
    destruct (ret a =? Z_OK)%Z eqn:Eq.
    + apply Z.eqb_eq in Eq.
      assert (Ok' : forall e, In e (acc ++ [(next acc, a)]) ->
                              ret (snd e) = Z_OK).
      { intros e In. apply in_app_or in In. destruct In as [In|[<-|[]]];
          [exact (Ok _ In) | exact Eq]. }
      specialize (IH s' _ R' F' Ok').
      destruct (dloop next f s' (acc ++ [(next acc, a)])) as [es s2|es|es];
        try exact IH.
      destruct IH as [s2 [R2 [F2 [L2 O2]]]]. exists s2.
      split; [exact R2|]. split; [exact F2|]. split; [|exact O2].
      rewrite L2, length_app. cbn [length]. lia.
    + apply Z.eqb_neq in Eq. exists acc, (next acc, a).
      split; [reflexivity|]. split; [exact R'|]. split; [exact F'|exact Eq].
Qed.

(** A zlib stream, after [t0], which was given bytes. *)
Lemma zloop_goes t0 next :
  (forall d, In d t0 -> given_bytes d) ->
  (forall a, all_bytes (given (next a))) ->
  forall allowed s acc,
  druns zstart (t0 ++ inflated acc) s -> WL.looped next acc ->
  (forall e, In e acc -> ret (snd e) = Z_OK) ->
  match dloop next allowed s acc with
  | LStopped es s' =>
      exists h e, es = h ++ [e] /\ druns zstart (t0 ++ inflated es) s' /\
                  WL.looped next es /\ ret (snd e) <> Z_OK
  | LRan_out es =>
      exists s', druns zstart (t0 ++ inflated es) s' /\ WL.looped next es /\
                 length es = length acc + allowed /\
                 (forall e, In e es -> ret (snd e) = Z_OK)
  | LFailed _ => False
  end.
Proof.
  intros B0 Bn. apply dloop_goes. intros acc s R F Ok.
  apply (every_call_answers _ s (next acc) R).
  intros d I. apply in_app_or in I. destruct I as [I | I];
    [exact (B0 d I) | exact (inflated_bytes next acc Bn F d I)].
Qed.

(** ** The caller

    It calls [inflate] on the input until a call returns other than
    [Z_OK].  If that call asked for a dictionary, it gives [dict], and
    is granted the window; and if that is taken it calls [inflate] on
    what is left of the input until a call returns other than [Z_OK].
    Each loop makes no more than [allowed] calls. *)
Inductive result : Type :=
| Ended (es1 : list event) (gave : option (Z * bool * list event))
| Out_of_calls
| No_answer.

Definition last_ret (es : list event) : Z :=
  match rev es with e :: _ => ret (snd e) | [] => Z_OK end.

Lemma last_ret_snoc h e : last_ret (h ++ [e]) = ret (snd e).
Proof. unfold last_ret. now rewrite rev_app_distr. Qed.

Definition dcaller (cuts cuts2 : nat -> WL.cut) (inp dict : list Z)
    (allowed : nat) : result :=
  match dloop (WL.next_call cuts inp) allowed zstart [] with
  | LFailed _ => No_answer
  | LRan_out _ => Out_of_calls
  | LStopped es1 s1 =>
      if (last_ret es1 =? Z_NEED_DICT)%Z then
        match set_dictionary s1 dict true with
        | None => No_answer
        | Some (r, asked, s2) =>
            if (r =? Z_OK)%Z then
              match dloop (WL.next_call cuts2
                             (skipn (length (all_used es1)) inp))
                      allowed s2 [] with
              | LFailed _ => No_answer
              | LRan_out _ => Out_of_calls
              | LStopped es2 _ => Ended es1 (Some (r, asked, es2))
              end
            else Ended es1 (Some (r, asked, []))
        end
      else Ended es1 None
  end.

Lemma next_bytes cuts inp :
  all_bytes inp -> forall a, all_bytes (given (WL.next_call cuts inp a)).
Proof.
  intros B a. cbn [WL.next_call given].
  now apply L.all_bytes_firstn, L.all_bytes_skipn.
Qed.

(** **No call answers nothing.** *)
Theorem dcaller_never_fails cuts cuts2 inp dict allowed :
  all_bytes inp -> all_bytes dict ->
  dcaller cuts cuts2 inp dict allowed <> No_answer.
Proof.
  intros Bi Bd. unfold dcaller.
  pose proof (zloop_goes [] (WL.next_call cuts inp)
                (fun d (I : In d []) => match I with end) (next_bytes cuts inp Bi)
                allowed zstart [] (druns_nil _) (WL.looped_nil _)
                (fun e (I : In e []) => match I with end)) as G.
  destruct (dloop (WL.next_call cuts inp) allowed zstart []) as [es1 s1|es|es];
    [|discriminate|destruct G].
  destruct G as (h1 & e1 & -> & R1 & F1 & _). cbn [app] in R1.
  destruct (last_ret (h1 ++ [e1]) =? Z_NEED_DICT)%Z; [|discriminate].
  destruct (every_dictionary_is_answered _ s1 dict true R1) as (r & asked & s2 & D).
  assert (W : set_dictionary s1 dict true = Some (r, asked, s2)) by (now inversion D).
  rewrite W. destruct (r =? Z_OK)%Z; [|discriminate].
  set (inp2 := skipn (length (all_used (h1 ++ [e1]))) inp).
  assert (B0 : forall d, In d (inflated (h1 ++ [e1]) ++ [Gave dict true r asked]) ->
                         given_bytes d).
  { intros d I. apply in_app_or in I. destruct I as [I | [<- | []]];
      [exact (inflated_bytes _ _ (next_bytes cuts inp Bi) F1 d I) | exact Bd]. }
  pose proof (zloop_goes _ (WL.next_call cuts2 inp2) B0
                (next_bytes cuts2 inp2 (L.all_bytes_skipn _ _ Bi))
                allowed s2 []) as G2.
  cbn [inflated map] in G2. rewrite app_nil_r in G2.
  specialize (G2 (druns_snoc _ _ _ _ _ R1 D) (WL.looped_nil _)
                (fun e (I : In e []) => match I with end)).
  destruct (dloop (WL.next_call cuts2 inp2) allowed s2 []) as [es2 s3|es|es];
    [discriminate|discriminate|destruct G2].
Qed.

(** **For input that begins with a stream that names the dictionary,**
    of [N] bytes with the data [data]: allowed more than
    [N + length data + 1] calls, the caller is asked for the dictionary
    with the six bytes of the header used, the dictionary is taken, and
    the second loop stops with [Z_STREAM_END], having written exactly
    the data and used exactly the rest of the stream. *)
Theorem dcaller_of_stream cuts cuts2 inp dict N data allowed :
  all_bytes inp -> all_bytes dict -> N <= length inp ->
  zlib_stream_after dict (firstn N inp) data ->
  N + length data + 1 < allowed ->
  exists h1 e1 h2 e2,
    dcaller cuts cuts2 inp dict allowed
    = Ended (h1 ++ [e1]) (Some (Z_OK, true, h2 ++ [e2])) /\
    ret (snd e1) = Z_NEED_DICT /\ all_written (h1 ++ [e1]) = [] /\
    ret (snd e2) = Z_STREAM_END /\ all_written (h2 ++ [e2]) = data /\
    all_used (h1 ++ [e1]) ++ all_used (h2 ++ [e2]) = firstn N inp /\
    length (h1 ++ [e1]) + length (h2 ++ [e2]) <= N + length data + 1.
Proof.
  intros Bi Bd HN St Al.
  assert (N6 : 6 <= N).
  { destruct St as (cmf & flg & dictid & rest & E & _ & _ & Ld & _).
    apply (f_equal (@length Z)) in E.
    rewrite length_firstn, !length_app in E. cbn [length] in E. lia. }
  unfold dcaller.
  pose proof (zloop_goes [] (WL.next_call cuts inp)
                (fun d (I : In d []) => match I with end) (next_bytes cuts inp Bi)
                allowed zstart [] (druns_nil _) (WL.looped_nil _)
                (fun e (I : In e []) => match I with end)) as G.
  destruct (dloop (WL.next_call cuts inp) allowed zstart []) as [es1 s1|es|es];
    [| |destruct G].
  2:{ (* the first loop cannot run out *)
    exfalso. destruct G as (s' & R & F & Len & Ok). cbn [app length] in R, Len.
    pose proof (the_function_meets_the_draft _ _ R) as M.
    pose proof (WL.looped_follows cuts inp es F) as Fo.
    assert (S1 : none_taken (stands (inflated es)))
      by (rewrite (stands_open es Ok); exact I).
    pose proof (proj2 M (inflated es) [] (eq_sym (app_nil_r _)) S1) as M1.
    rewrite calls_of_all_inflated in M1.
    pose proof (L.meets_steps _ _ _ Bi Fo M1) as Hs.
    assert (Hnames : names_dictionary (firstn 6 inp) (adler32 dict)).
    { destruct (stream_after_names _ _ _ St)
        as (cmf & flg & dictid & rest & E & Hh & Bdi & Ld & Md).
      exists cmf, flg, dictid, []. split; [|exact (conj Hh (conj Bdi (conj Ld Md)))].
      rewrite app_nil_r.
      assert (E6 : firstn 6 inp = firstn 6 (firstn N inp))
        by (rewrite firstn_firstn; f_equal; lia).
      rewrite E6, E.
      change (firstn 6 ([cmf; flg] ++ dictid ++ rest))
        with (cmf :: flg :: firstn 4 (dictid ++ rest)).
      change ([cmf; flg] ++ dictid) with (cmf :: flg :: dictid).
      do 2 f_equal.
      rewrite firstn_app, firstn_all2 by lia.
      replace (4 - length dictid) with 0 by lia. now rewrite firstn_O, app_nil_r. }
    destruct (before_six inp (adler32 dict) Hnames es Hs Fo es []
                (eq_sym (app_nil_r _)) Ok) as (L6 & _ & C6).
    lia. }
  destruct G as (h1 & e1 & -> & R1 & F1 & Stop1). cbn [app] in R1.
  pose proof (WL.looped_follows cuts inp _ F1) as Fo1.
  destruct (every_dictionary_is_answered _ s1 dict true R1) as (r & asked & s2 & D).
  assert (W : set_dictionary s1 dict true = Some (r, asked, s2)) by (now inversion D).
  pose proof (druns_snoc _ _ _ _ _ R1 D) as R2.
  (* what the draft gives of the request and the dictionary *)
  pose proof (the_function_meets_the_draft _ _ R2) as M2.
  destruct (loop_with_dictionary inp N dict data h1 e1 r asked []
              Bi Bd HN St Fo1 Stop1) as (Rq & Aq & Uq & Wq & Cq & -> & -> & _).
  { intros h e rest E. now destruct h. }
  { exact M2. }
  rewrite last_ret_snoc, Rq. cbn [Z.eqb Z_NEED_DICT Pos.eqb]. rewrite W.
  cbn [Z.eqb Z_OK].
  assert (L6 : length (all_used (h1 ++ [e1])) = 6)
    by (rewrite Uq, length_firstn; lia).
  rewrite L6.
  assert (B0 : forall d, In d (inflated (h1 ++ [e1]) ++ [Gave dict true Z_OK true]) ->
                         given_bytes d).
  { intros d I. apply in_app_or in I. destruct I as [I | [<- | []]];
      [exact (inflated_bytes _ _ (next_bytes cuts inp Bi) F1 d I) | exact Bd]. }
  pose proof (zloop_goes _ (WL.next_call cuts2 (skipn 6 inp)) B0
                (next_bytes cuts2 _ (L.all_bytes_skipn _ _ Bi))
                allowed s2 []) as G2.
  cbn [inflated map] in G2. rewrite app_nil_r in G2.
  specialize (G2 R2 (WL.looped_nil _) (fun e (I : In e []) => match I with end)).
  destruct (dloop (WL.next_call cuts2 (skipn 6 inp)) allowed s2 [])
    as [es2 s3|es|es]; [| |destruct G2].
  - destruct G2 as (h2 & e2 & -> & R3 & F2 & Stop2).
    pose proof (WL.looped_follows cuts2 _ _ F2) as Fo2.
    pose proof (the_function_meets_the_draft _ _ R3) as M3.
    rewrite <- app_assoc in M3. cbn [app] in M3.
    destruct (loop_with_dictionary inp N dict data h1 e1 Z_OK true (h2 ++ [e2])
                Bi Bd HN St Fo1 Stop1 Fo2 M3)
      as (_ & _ & _ & _ & _ & _ & _ & C2 & E2).
    destruct (E2 h2 e2 eq_refl Stop2) as (R & Wd & Ud).
    exists h1, e1, h2, e2. split; [reflexivity|]. split; [exact Rq|].
    split; [exact Wq|]. split; [exact R|]. split; [exact Wd|].
    split; [exact Ud | lia].
  - exfalso. destruct G2 as (s' & R3 & F2 & Len & Ok). cbn [length] in Len.
    pose proof (WL.looped_follows cuts2 _ _ F2) as Fo2.
    pose proof (the_function_meets_the_draft _ _ R3) as M3.
    rewrite <- app_assoc in M3. cbn [app] in M3.
    destruct (loop_with_dictionary inp N dict data h1 e1 Z_OK true es
                Bi Bd HN St Fo1 Stop1 Fo2 M3)
      as (_ & _ & _ & _ & _ & _ & _ & C2 & _).
    lia.
Qed.

(** **The same end however it is cut.**  Two callers of the same input,
    which begins with a stream that names the dictionary, each allowed
    enough calls: both are asked for the dictionary, and both end with
    [Z_STREAM_END], the same data, and the same bytes used. *)
Theorem same_end_with_dictionary cuts cuts2 cuts' cuts2' inp dict N data
    allowed allowed' :
  all_bytes inp -> all_bytes dict -> N <= length inp ->
  zlib_stream_after dict (firstn N inp) data ->
  N + length data + 1 < allowed -> N + length data + 1 < allowed' ->
  exists h1 e1 h2 e2 h1' e1' h2' e2',
    dcaller cuts cuts2 inp dict allowed
    = Ended (h1 ++ [e1]) (Some (Z_OK, true, h2 ++ [e2])) /\
    dcaller cuts' cuts2' inp dict allowed'
    = Ended (h1' ++ [e1']) (Some (Z_OK, true, h2' ++ [e2'])) /\
    ret (snd e1) = ret (snd e1') /\ ret (snd e2) = ret (snd e2') /\
    all_written (h1 ++ [e1]) ++ all_written (h2 ++ [e2])
    = all_written (h1' ++ [e1']) ++ all_written (h2' ++ [e2']) /\
    all_used (h1 ++ [e1]) ++ all_used (h2 ++ [e2])
    = all_used (h1' ++ [e1']) ++ all_used (h2' ++ [e2']).
Proof.
  intros Bi Bd HN St Al Al'.
  destruct (dcaller_of_stream cuts cuts2 inp dict N data allowed Bi Bd HN St Al)
    as (h1 & e1 & h2 & e2 & E & R1 & W1 & R2 & W2 & U & _).
  destruct (dcaller_of_stream cuts' cuts2' inp dict N data allowed' Bi Bd HN St Al')
    as (h1' & e1' & h2' & e2' & E' & R1' & W1' & R2' & W2' & U' & _).
  exists h1, e1, h2, e2, h1', e1', h2', e2'.
  split; [exact E|]. split; [exact E'|].
  split; [now rewrite R1, R1'|]. split; [now rewrite R2, R2'|].
  split; [now rewrite W1, W2, W1', W2' | now rewrite U, U'].
Qed.

(** Calls that all returned [Z_OK] each did something, and so are no
    more than 1,033 for each byte of the input: with no call more for
    an answer that is not [Z_OK], which [loop_calls_any] of
    [InflateLoop.v] allows for.  A loop that used up its allowance
    returned only [Z_OK].  The collaborator's, of 2026-12-29. *)
Lemma calls_that_went_on (k : kind) inp t :
  all_bytes inp -> meets k t -> L.follows inp t -> expands_within t ->
  (forall e, In e t -> ret (snd e) = Z_OK) ->
  length t <= 1033 * length inp.
Proof.
  intros Hb Hm Hf Hx HOK.
  pose proof (L.ok_calls_work k inp t (L.meets_steps k inp t Hb Hf Hm) Hf HOK)
    as Hw.
  destruct t as [|e t] using rev_ind; [simpl; lia|]. clear IHt.
  destruct (L.used_is_beginning _ _ Hf) as (r & Hr).
  specialize (Hx t e [] eq_refl).
  apply (f_equal (@length Z)) in Hr. rewrite length_app in Hr. lia.
Qed.

(** **For any finite input, and any dictionary, the caller stops,**
    each loop allowed more than [1033 * n] calls of [inflate] for [n]
    bytes.  The calls of [inflateSetDictionary] are not counted.

    Before a dictionary is taken this rests on the bound of 1,032.
    After one it rests on [DExpands.going_within]: no more than
    1,032 bytes written for each byte used.  Until 2026-12-29 the
    allowance was [1033 * n + 1031]. *)
Theorem dcaller_stops cuts cuts2 inp dict allowed :
  all_bytes inp -> all_bytes dict ->
  1033 * length inp < allowed ->
  exists es1 g, dcaller cuts cuts2 inp dict allowed = Ended es1 g.
Proof.
  intros Bi Bd Al. unfold dcaller.
  pose proof (zloop_goes [] (WL.next_call cuts inp)
                (fun d (I : In d []) => match I with end) (next_bytes cuts inp Bi)
                allowed zstart [] (druns_nil _) (WL.looped_nil _)
                (fun e (I : In e []) => match I with end)) as G.
  destruct (dloop (WL.next_call cuts inp) allowed zstart []) as [es1 s1|es|es];
    [| |destruct G].
  2:{ exfalso. destruct G as (s' & R & F & Len & Ok). cbn [app length] in R, Len.
      pose proof (WL.looped_follows cuts inp es F) as Fo.
      assert (N : none_taken (fold_left next (inflated es) Open)).
      { change (none_taken (stands (inflated es))).
        rewrite (stands_open es Ok). exact I. }
      pose proof (quiet_run _ _ _ _ start_agrees R N) as Q.
      destruct (no_dictionary_set_meets Zlib_wrapped
                  (map fst (calls_of (inflated es)))) as (es' & Q' & M' & X').
      unfold zstart in Q. rewrite Q in Q'. injection Q' as <-.
      rewrite calls_of_all_inflated in M', X'.
      pose proof (calls_that_went_on _ inp es Bi M' Fo X' Ok). lia. }
  destruct G as (h1 & e1 & -> & R1 & F1 & Stop1). cbn [app] in R1.
  rewrite last_ret_snoc.
  destruct (ret (snd e1) =? Z_NEED_DICT)%Z eqn:Rq;
    [|eexists; eexists; reflexivity].
  apply Z.eqb_eq in Rq.
  destruct (every_dictionary_is_answered _ s1 dict true R1) as (r & asked & s2 & D).
  assert (W : set_dictionary s1 dict true = Some (r, asked, s2)) by (now inversion D).
  rewrite W.
  destruct (r =? Z_OK)%Z eqn:Er; [|eexists; eexists; reflexivity].
  apply Z.eqb_eq in Er. subst r.
  pose proof (druns_snoc _ _ _ _ _ R1 D) as R2.
  pose proof (WL.looped_follows cuts inp _ F1) as Fo1.
  assert (Ok1 : forall e, In e h1 -> ret (snd e) = Z_OK)
    by (destruct (Fo1 h1 e1 [] eq_refl) as (_ & _ & _ & _ & _ & X); exact X).
  set (id := adler (snd e1)).
  assert (P1 : stands (inflated (h1 ++ [e1])) = Asked id None).
  { rewrite inflated_app. cbn [inflated map]. rewrite stands_snoc.
    change (map (fun e0 => Inflated (fst e0) (snd e0)) h1) with (inflated h1).
    rewrite (stands_open h1 Ok1). cbn [next]. rewrite Rq. reflexivity. }
  assert (B1 : forall d, In d (inflated (h1 ++ [e1])) -> given_bytes d)
    by exact (inflated_bytes _ _ (next_bytes cuts inp Bi) F1).
  set (t0 := inflated (h1 ++ [e1]) ++ [Gave dict true Z_OK asked]) in *.
  assert (B0 : forall d, In d t0 -> given_bytes d).
  { intros d I. apply in_app_or in I. destruct I as [I | [<- | []]];
      [now apply B1 | exact Bd]. }
  (* the dictionary was taken, since it was not refused *)
  assert (Ppre : stands t0 = Asked id (Some dict)).
  { pose proof (the_function_meets_the_draft _ _ R2) as M2.
    pose proof (proj1 M2 (inflated (h1 ++ [e1])) (Gave dict true Z_OK asked) []
                  eq_refl B0) as G.
    rewrite P1 in G. cbn [rule] in G.
    unfold t0. rewrite stands_snoc, P1. cbn [next].
    destruct (adler32 dict =? id)%Z; [reflexivity|].
    destruct G as [G _]. discriminate G. }
  set (inp2 := skipn (length (all_used (h1 ++ [e1]))) inp).
  assert (Bi2 : all_bytes inp2) by (now apply L.all_bytes_skipn).
  pose proof (zloop_goes t0 (WL.next_call cuts2 inp2) B0
                (next_bytes cuts2 inp2 Bi2) allowed s2 []) as G2.
  cbn [inflated map] in G2. rewrite app_nil_r in G2.
  specialize (G2 R2 (WL.looped_nil _) (fun e (I : In e []) => match I with end)).
  destruct (dloop (WL.next_call cuts2 inp2) allowed s2 [])
    as [es2 s3|es|es]; [eexists; eexists; reflexivity| |destruct G2].
  exfalso. destruct G2 as (s' & R3 & F2 & Len & Ok2). cbn [length] in Len.
  pose proof (WL.looped_follows cuts2 _ _ F2) as Fo2.
  pose proof (the_function_meets_the_draft _ _ R3) as M3.
  pose proof (ok_calls_work (body_after dict) inp2 es
                (zlib_common t0 _ dict Ppre B0 es
                   (L.follows_bytes inp2 es Bi2 Fo2) M3)
                Fo2 es [] (eq_sym (app_nil_r _)) Ok2) as Cw.
  destruct (L.used_is_beginning _ _ Fo2) as (rr & Hr).
  assert (BU : all_bytes (all_used es)).
  { pose proof Bi2 as X. rewrite Hr in X. apply Forall_app in X. exact (proj1 X). }
  assert (LU : length (all_used es) <= length inp).
  { apply (f_equal (@length Z)) in Hr. unfold inp2 in Hr.
    rewrite length_skipn, length_app in Hr. lia. }
  destruct es as [|e0 es0]; [cbn [length] in Len; lia|].
  pose proof (stands_after t0 _ _ Ppre (e0 :: es0) Ok2) as St.
  pose proof (DExpands.going_within _ _ _ _ _ R3 St Bd BU) as Wb.
  lia.
Qed.

(** ** The caller of a raw stream

    It gives [dict] before the first call, and is granted the window;
    and if that is taken it calls [inflate] on the input until a call
    returns other than [Z_OK], making no more than [allowed] calls. *)
Definition rstart : dwhole := dstart Raw.

Inductive rresult : Type :=
| REnded (r : Z) (asked : bool) (es : list event)
| ROut_of_calls
| RNo_answer.

Definition rcaller (cuts : nat -> WL.cut) (inp dict : list Z)
    (allowed : nat) : rresult :=
  match set_dictionary rstart dict true with
  | None => RNo_answer
  | Some (r, asked, s1) =>
      if (r =? Z_OK)%Z then
        match dloop (WL.next_call cuts inp) allowed s1 [] with
        | LFailed _ => RNo_answer
        | LRan_out _ => ROut_of_calls
        | LStopped es _ => REnded r asked es
        end
      else REnded r asked []
  end.

(** A raw stream, after the dictionary given at the start. *)
Lemma rloop_goes dict r asked next :
  all_bytes dict -> (forall a, all_bytes (given (next a))) ->
  forall allowed s acc,
  druns rstart ([Gave dict true r asked] ++ inflated acc) s ->
  WL.looped next acc ->
  (forall e, In e acc -> ret (snd e) = Z_OK) ->
  match dloop next allowed s acc with
  | LStopped es s' =>
      exists h e, es = h ++ [e] /\
                  druns rstart ([Gave dict true r asked] ++ inflated es) s' /\
                  WL.looped next es /\ ret (snd e) <> Z_OK
  | LRan_out es =>
      exists s', druns rstart ([Gave dict true r asked] ++ inflated es) s' /\
                 WL.looped next es /\
                 length es = length acc + allowed /\
                 (forall e, In e es -> ret (snd e) = Z_OK)
  | LFailed _ => False
  end.
Proof.
  intros Bd Bn. apply dloop_goes. intros acc s R F Ok.
  apply (DRawMeets.every_raw_call_answers _ s (next acc) R).
  - intros d [<- | I]; [exact Bd | exact (inflated_bytes next acc Bn F d I)].
  - apply Bn.
  - intros n m. cbn [app]. rewrite (rstands_after dict r asked acc Ok).
    discriminate.
Qed.

(** The dictionary given at the start is taken. *)
Lemma first_dictionary_taken dict :
  all_bytes dict ->
  exists s1, set_dictionary rstart dict true = Some (Z_OK, true, s1) /\
             druns rstart [Gave dict true Z_OK true] s1.
Proof.
  intro Bd.
  destruct (DRawMeets.the_first_dictionary_is_answered dict true)
    as (r & asked & s1 & D).
  assert (W : set_dictionary rstart dict true = Some (r, asked, s1))
    by (now inversion D).
  pose proof (druns_cons _ _ _ _ _ D (druns_nil _)) as R.
  pose proof (DRawMeets.the_function_meets_the_raw_draft _ _ R) as M.
  destruct (proj1 M [] (Gave dict true r asked) [] eq_refl) as [Ea Er].
  { intros d' [<- | []]. exact Bd. }
  subst r asked. exists s1. split; [exact W | exact R].
Qed.

(** **No call answers nothing.** *)
Theorem rcaller_never_fails cuts inp dict allowed :
  all_bytes inp -> all_bytes dict ->
  rcaller cuts inp dict allowed <> RNo_answer.
Proof.
  intros Bi Bd. unfold rcaller.
  destruct (first_dictionary_taken dict Bd) as (s1 & W & R). rewrite W.
  cbn [Z.eqb Z_OK].
  pose proof (rloop_goes dict Z_OK true (WL.next_call cuts inp) Bd
                (next_bytes cuts inp Bi) allowed s1 [] R (WL.looped_nil _)
                (fun e (I : In e []) => match I with end)) as G.
  destruct (dloop (WL.next_call cuts inp) allowed s1 []) as [es s2|es|es];
    [discriminate|discriminate|destruct G].
Qed.

(** **For input that begins with a raw stream,** of [N] bytes, which
    with the dictionary before it stands for [data]: allowed more than
    [N + length data + 1] calls, the loop stops with [Z_STREAM_END],
    having written exactly the data and used exactly the stream. *)
Theorem rcaller_of_stream cuts inp dict N data allowed :
  all_bytes inp -> all_bytes dict -> N <= length inp ->
  raw_after_dict dict (firstn N inp) data ->
  N + length data + 1 < allowed ->
  exists hs e,
    rcaller cuts inp dict allowed = REnded Z_OK true (hs ++ [e]) /\
    ret (snd e) = Z_STREAM_END /\ all_written (hs ++ [e]) = data /\
    all_used (hs ++ [e]) = firstn N inp /\
    length (hs ++ [e]) <= N + length data + 1.
Proof.
  intros Bi Bd HN St Al. unfold rcaller.
  destruct (first_dictionary_taken dict Bd) as (s1 & W & R). rewrite W.
  cbn [Z.eqb Z_OK].
  pose proof (rloop_goes dict Z_OK true (WL.next_call cuts inp) Bd
                (next_bytes cuts inp Bi) allowed s1 [] R (WL.looped_nil _)
                (fun e (I : In e []) => match I with end)) as G.
  destruct (dloop (WL.next_call cuts inp) allowed s1 []) as [es s2|es|es];
    [| |destruct G].
  - destruct G as (hs & e & -> & R2 & F & Stop).
    pose proof (WL.looped_follows cuts inp _ F) as Fo.
    pose proof (DRawMeets.the_function_meets_the_raw_draft _ _ R2) as M.
    destruct (raw_loop_with_dictionary dict Z_OK true inp N data (hs ++ [e])
                Bi Bd HN St Fo M) as (_ & _ & C & E).
    destruct (E hs e eq_refl Stop) as (Re & We & Ue).
    exists hs, e. split; [reflexivity|]. split; [exact Re|].
    split; [exact We|]. split; [exact Ue | exact C].
  - exfalso. destruct G as (s' & R2 & F & Len & Ok). cbn [length] in Len.
    pose proof (WL.looped_follows cuts inp _ F) as Fo.
    pose proof (DRawMeets.the_function_meets_the_raw_draft _ _ R2) as M.
    destruct (raw_loop_with_dictionary dict Z_OK true inp N data es
                Bi Bd HN St Fo M) as (_ & _ & C & _).
    lia.
Qed.

(** **For any finite input, and any dictionary, the caller stops,**
    allowed more than [1033 * n] calls of [inflate] for [n] bytes. *)
Theorem rcaller_stops cuts inp dict allowed :
  all_bytes inp -> all_bytes dict ->
  1033 * length inp < allowed ->
  exists r asked es, rcaller cuts inp dict allowed = REnded r asked es.
Proof.
  intros Bi Bd Al. unfold rcaller.
  destruct (first_dictionary_taken dict Bd) as (s1 & W & R). rewrite W.
  cbn [Z.eqb Z_OK].
  pose proof (rloop_goes dict Z_OK true (WL.next_call cuts inp) Bd
                (next_bytes cuts inp Bi) allowed s1 [] R (WL.looped_nil _)
                (fun e (I : In e []) => match I with end)) as G.
  destruct (dloop (WL.next_call cuts inp) allowed s1 []) as [es s2|es|es];
    [eexists; eexists; eexists; reflexivity| |destruct G].
  exfalso. destruct G as (s' & R2 & F & Len & Ok). cbn [length] in Len.
  pose proof (WL.looped_follows cuts inp _ F) as Fo.
  pose proof (DRawMeets.the_function_meets_the_raw_draft _ _ R2) as M.
  pose proof (ok_calls_work (raw_after_dict dict) inp es
                (raw_common dict Z_OK true es Bd (L.follows_bytes inp es Bi Fo) M)
                Fo es [] (eq_sym (app_nil_r _)) Ok) as Cw.
  destruct (L.used_is_beginning _ _ Fo) as (rr & Hr).
  assert (LU : length (all_used es) <= length inp).
  { apply (f_equal (@length Z)) in Hr. rewrite length_app in Hr. lia. }
  assert (B2 : forall d, In d ([Gave dict true Z_OK true] ++ inflated es) ->
                         given_bytes d).
  { intros d [<- | I]; [exact Bd|].
    exact (inflated_bytes _ es (next_bytes cuts inp Bi) F d I). }
  pose proof (DExpands.raw_going_within _ _ _ _ _ R2 B2
                (rstands_after dict Z_OK true es Ok)) as Wb.
  lia.
Qed.

(** **The same end however it is cut,** of a raw stream. *)
Theorem raw_same_end_with_dictionary cuts cuts' inp dict N data
    allowed allowed' :
  all_bytes inp -> all_bytes dict -> N <= length inp ->
  raw_after_dict dict (firstn N inp) data ->
  N + length data + 1 < allowed -> N + length data + 1 < allowed' ->
  exists hs e hs' e',
    rcaller cuts inp dict allowed = REnded Z_OK true (hs ++ [e]) /\
    rcaller cuts' inp dict allowed' = REnded Z_OK true (hs' ++ [e']) /\
    ret (snd e) = ret (snd e') /\
    all_written (hs ++ [e]) = all_written (hs' ++ [e']) /\
    all_used (hs ++ [e]) = all_used (hs' ++ [e']).
Proof.
  intros Bi Bd HN St Al Al'.
  destruct (rcaller_of_stream cuts inp dict N data allowed Bi Bd HN St Al)
    as (hs & e & E & R & W & U & _).
  destruct (rcaller_of_stream cuts' inp dict N data allowed' Bi Bd HN St Al')
    as (hs' & e' & E' & R' & W' & U' & _).
  exists hs, e, hs', e'. split; [exact E|]. split; [exact E'|].
  split; [now rewrite R, R'|]. split; [now rewrite W, W' | now rewrite U, U'].
Qed.
