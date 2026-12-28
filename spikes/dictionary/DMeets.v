(** * The function meets the draft of the obligations for a dictionary

    For step 7 of the design of Milestone 4.  No review has seen it.

    [DObligations.v] is a draft of what a caller may rely on with a
    dictionary, for a zlib stream.  This file proves that the function
    of [DWhole.v] meets it: [the_function_meets_the_draft].  Whatever
    is done to a zlib stream, calls of [inflate] and calls of
    [inflateSetDictionary] in any order, with any bytes, any room, any
    flush value and any answers of the allocator, what the function
    answers is a run that the draft permits.

    How.  [agrees] ties where the draft says a stream stands, its five
    phases, to the function's state.  It holds at the start, and each
    thing done keeps it: [step_agrees].  Where it holds, what is done
    next is as the draft's rule for the phase says: [step_rule].  While
    no dictionary is taken the calls of [inflate] are a run of the
    function with no dictionary, which [DWholeSame.v] proves to meet
    the obligations of [InflateStream.v].

    What was not stated before and is proven here:

    - [asked_stop]: the function comes to the place where a dictionary
      is asked for only by a call that returns "needs a dictionary";
    - [open_call]: at a request the window is not made, the stream is
      not dead, and [adler] is the identifier;
    - [data_rule], with [DBounds.v]: the bounds of a call after a
      dictionary, and that it asks for no dictionary again;
    - [over_call]: once a call after the dictionary has returned
      [Z_STREAM_END] or [Z_DATA_ERROR], each call returns the same and
      does nothing.

    The draft was made stronger after this file was first written:
    what is over, no byte past the end, the return value by flush
    value, the data whatever the check, where a call stops, and a
    stream with other bytes after it.  [data_rule] has those from
    [DExact.v] and [DBounds.v].

    So that the theorem is not empty: [every_call_answers] and
    [every_dictionary_is_answered].  The function answers whatever is
    done next.

    What this does not show.  That the draft says enough: it is a
    draft, the owner has not read it, and what it leaves unsaid is
    listed at its end.  Nor anything of zlib's C: the function is
    tested against zlib, script by script, and not proven of it. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode Adler32 Adler32Facts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne CallAny.
Require Import Whole WholeFacts WholeBytes.
Require Import DWhole DWholeSame DRules DHistory DData DStream DAnswers.
Require InflateStream.
Require Import DStored DAsBlocks DOfRuns DOfZlib DBounds DExact DObligations.
Require CallSettles.
Import ListNotations.

(** ** What is done, by the function *)
Inductive does : dwhole -> did -> dwhole -> Prop :=
| does_inflate s c a s' :
    dwhole_call s c = Some (a, s') -> does s (Inflated c a) s'
| does_give s dict granted r asked s' :
    set_dictionary s dict granted = Some (r, asked, s') ->
    does s (Gave dict granted r asked) s'.

Inductive druns : dwhole -> list did -> dwhole -> Prop :=
| druns_nil s : druns s [] s
| druns_cons s d s1 t s' :
    does s d s1 -> druns s1 t s' -> druns s (d :: t) s'.

(** ** Where the text says a stream stands, and the function's state *)
Definition zc0 : dshaped := (shaped_start_f, 0).

Definition agrees (p : phase) (s : dwhole) : Prop :=
  match p with
  | Open =>
      exists w, dunder s = DWrapped w None /\
                (forall id, fst w <> ZAsked id) /\
                (exists T, hplace zc0 w T) /\
                (~ past_header w -> ddead s = false /\ dmade s = false)
  | Asked id have =>
      dunder s = DWrapped (ZAsked id, zc0) have /\ ddead s = false /\
      dmade s = match have with None => false | Some _ => true end
  | Going h U W =>
      ddead s = false /\ dmade s = true /\
      (exists w, dunder s = DWrapped w None /\ past_header w) /\
      (all_bytes h -> all_bytes U -> after_dict h s U W)
  | Over r _ _ _ =>
      ddead s = false /\ dmade s = true /\
      exists w, dunder s = DWrapped w None /\
                ((r = InflateStream.Z_STREAM_END /\ fst w = ZEnd) \/
                 (r = InflateStream.Z_DATA_ERROR /\ fst w = ZBad))
  | Dead id => ddead s = true /\ dunder s = DWrapped (ZAsked id, zc0) None
  end.

Definition phase_bytes (p : phase) : Prop :=
  match p with
  | Asked _ (Some h) => all_bytes h
  | Going h U _ => all_bytes h /\ all_bytes U
  | _ => True
  end.

(** ** Small facts *)
Lemma skipn_exact {A : Type} (a b : list A) : skipn (length a) (a ++ b) = b.
Proof. induction a as [|x a IH]; [reflexivity | exact IH]. Qed.

Lemma firstn_its_length {A : Type} n (l : list A) :
  firstn (length (firstn n l)) l = firstn n l.
Proof.
  revert n. induction l as [|x l IH]; intros [|n]; cbn; try reflexivity.
  f_equal. apply IH.
Qed.

Lemma some2 {A B : Type} (a a' : A) (b b' : B) :
  Some (a, b) = Some (a', b') -> a = a' /\ b = b'.
Proof. intro H. inversion H. split; reflexivity. Qed.

Lemma bytes_firstn n (l : list Z) : all_bytes l -> all_bytes (firstn n l).
Proof. intro B. rewrite <- (firstn_skipn n l) in B. apply Forall_app in B. exact (proj1 B). Qed.

(** A request for a dictionary is the only way to the place where one
    is asked for. *)
Lemma asked_stop (w : dwrapped) given room stop w' taken room' id :
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  fst w' = ZAsked id -> stop = ZDict.
Proof.
  assert (Past : forall w1 : dwrapped,
            past_header w1 -> fst w1 = ZAsked id -> stop = ZDict).
  { intros w1 P E. unfold past_header in P. rewrite E in P. contradiction. }
  assert (Idp : forall (c : dshaped) got gv rm before st (w1 : dwrapped) t rm',
            id_part c got gv rm before = Some (st, w1, t, rm') ->
            fst w1 = ZAsked id -> st = ZDict).
  { intros c got gv rm before st w1 t rm'. unfold id_part.
    destruct (fill 4 got gv) as [got' n].
    destruct (length got' <? 4); intro H; inversion H; subst; cbn;
      intro X; [discriminate X | reflexivity]. }
  destruct w as [p c]. unfold dwrapped_call, wrapped_call.
  destruct p as [got|got|id0| |got| |]; intro H.
  - unfold head_part in H. destruct (fill 2 got given) as [got' n].
    destruct got' as [|cmf [|flg [|z l]]];
      try (inversion H; subst; cbn; intro X; discriminate X).
    destruct (header_ok cmf flg);
      [|inversion H; subst; cbn; intro X; discriminate X].
    destruct (fdict_set flg).
    + exact (Idp _ _ _ _ _ _ _ _ _ H).
    + exact (Past _ (data_part_past _ _ _ _ _ _ _ _ H)).
  - exact (Idp _ _ _ _ _ _ _ _ _ H).
  - inversion H; subst. reflexivity.
  - exact (Past _ (data_part_past _ _ _ _ _ _ _ _ H)).
  - exact (Past _ (check_part_past _ _ _ _ _ _ _ _ _ H)).
  - inversion H; subst; cbn; intro X; discriminate X.
  - inversion H; subst; cbn; intro X; discriminate X.
Qed.

(** In the header nothing is held but the start. *)
Lemma header_start (w : dwrapped) T :
  hplace zc0 w T -> ~ past_header w -> snd w = zc0.
Proof.
  unfold hplace, past_header. destruct (fst w); intros H N;
    try (exfalso; apply N; exact I); tauto.
Qed.

Lemma start_holds_nothing : data_f shaped_start_f = [].
Proof. reflexivity. Qed.

(** A call that leaves the stream in its header has written nothing. *)
Lemma header_writes_nothing (w w' : dwrapped) T T' given room stop taken room' :
  hplace zc0 w T -> hplace zc0 w' T' -> ~ past_header w' ->
  dwrapped_call w given room = Some (stop, w', taken, room') ->
  skipn (length (dall (DWrapped w None))) (dall (DWrapped w' None)) = [] /\
  ~ past_header w.
Proof.
  intros P P' N H.
  assert (Nw : ~ past_header w).
  { intro Pw. apply N. exact (past_header_stays _ _ _ _ _ _ _ Pw H). }
  split; [|exact Nw]. rewrite !dall_wrapped.
  rewrite (header_start _ _ P Nw), (header_start _ _ P' N). reflexivity.
Qed.

Lemma dwants_nothing u stop how : dwants_window u stop how [] = false.
Proof. reflexivity. Qed.

Lemma dwants_no_dict u how wrote : dwants_window u ZDict how wrote = false.
Proof. destruct wrote; reflexivity. Qed.

(** ** One call of [inflate] on a live stream, taken apart *)
Lemma live_call s w c a s1 :
  ddead s = false -> enter (dunder s) = DWrapped w None ->
  dwhole_call s c = Some (a, s1) ->
  exists stop w' tk rm,
    dwrapped_call w (InflateStream.given c) (InflateStream.room c)
    = Some (stop, w', tk, rm) /\
    let wrote := skipn (length (data_f (fst (snd w)))) (data_f (fst (snd w'))) in
    let ask := if dmade s then false
               else dwants_window (DWrapped w' None) stop (InflateStream.how c)
                      wrote in
    dunder s1 = DWrapped w' None /\
    InflateStream.used a = tk /\ InflateStream.written a = wrote /\
    InflateStream.asked a = ask /\
    ((ask && negb (InflateStream.granted c) = true /\
      InflateStream.ret a = InflateStream.Z_MEM_ERROR /\
      ddead s1 = true /\ dmade s1 = false)
     \/
     (ask && negb (InflateStream.granted c) = false /\
      InflateStream.ret a = ret_of (InflateStream.how c) stop tk wrote /\
      ddead s1 = false /\ dmade s1 = dmade s || ask /\
      InflateStream.adler a
      = dadler_of (DWrapped w' None) (dout s + length wrote))).
Proof.
  intros Dd En. unfold dwhole_call. cbv zeta. rewrite Dd, En. unfold dstep.
  destruct (dwrapped_call w (InflateStream.given c) (InflateStream.room c))
    as [[[[stop w'] tk] rm]|] eqn:E; [|discriminate].
  rewrite !dall_wrapped.
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b eqn:A end;
    intro H; apply some2 in H; destruct H as [<- <-];
    exists stop, w', tk, rm; (split; [reflexivity|]); cbn;
    (split; [reflexivity|]); (split; [reflexivity|]);
    (split; [reflexivity|]).
  - split; [symmetry; apply andb_true_iff in A; exact (proj1 A)|].
    left. split; [exact A|]. repeat split.
  - split; [reflexivity|]. right. split; [exact A|]. repeat split.
Qed.

(** A call when the window is made: no memory is asked for. *)
Lemma made_call s w c a s1 :
  ddead s = false -> dmade s = true -> enter (dunder s) = DWrapped w None ->
  dwhole_call s c = Some (a, s1) ->
  exists stop w' tk rm,
    dwrapped_call w (InflateStream.given c) (InflateStream.room c)
    = Some (stop, w', tk, rm) /\
    dunder s1 = DWrapped w' None /\
    InflateStream.used a = tk /\
    InflateStream.written a
    = skipn (length (data_f (fst (snd w)))) (data_f (fst (snd w'))) /\
    InflateStream.asked a = false /\
    InflateStream.ret a
    = ret_of (InflateStream.how c) stop tk (InflateStream.written a) /\
    ddead s1 = false /\ dmade s1 = true.
Proof.
  intros Dd Dm En H.
  destruct (live_call s w c a s1 Dd En H) as [st [w' [tk [rm [E X]]]]].
  cbv zeta in X. rewrite Dm in X. cbn [andb orb] in X.
  destruct X as [Du1 [Hu [Hw [As Br]]]].
  exists st, w', tk, rm. split; [exact E|]. split; [exact Du1|].
  split; [exact Hu|]. split; [exact Hw|]. split; [exact As|].
  destruct Br as [[Bad _]|[_ [Hr [D1 [M1 _]]]]]; [discriminate Bad|].
  split; [rewrite Hw; exact Hr|]. split; [exact D1 | exact M1].
Qed.

(** The return value, by flush value. *)
Lemma ret_by_flush how stop taken wrote :
  match how with
  | InflateStream.Finish => ret_of how stop taken wrote <> InflateStream.Z_OK
  | _ =>
      (ret_of how stop taken wrote = InflateStream.Z_OK ->
       0 < taken \/ wrote <> []) /\
      (ret_of how stop taken wrote = InflateStream.Z_BUF_ERROR ->
       taken = 0 /\ wrote = [])
  end.
Proof.
  assert (N1 : nothing taken wrote = true -> taken = 0 /\ wrote = []).
  { unfold nothing. intro N. apply andb_prop in N. destruct N as [A B].
    apply Nat.eqb_eq in A. destruct wrote; [auto | discriminate B]. }
  assert (N0 : nothing taken wrote = false -> 0 < taken \/ wrote <> []).
  { unfold nothing. intro N. apply andb_false_iff in N. destruct N as [A|B].
    - apply Nat.eqb_neq in A. left. lia.
    - right. destruct wrote; [discriminate B | discriminate]. }
  unfold ret_of. destruct how; cbn [is_finish orb].
  1, 2: destruct stop;
    try (split; intro X; vm_compute in X; discriminate X);
    (destruct (nothing taken wrote) eqn:N; split; intro X;
     try (vm_compute in X; discriminate X); auto).
  destruct stop; intro X; vm_compute in X; discriminate X.
Qed.

(** [Z_OK] and [Z_BUF_ERROR] come only of a call that stopped for
    input or for room. *)
Lemma ret_goes_on how stop taken wrote :
  ret_of how stop taken wrote = InflateStream.Z_OK \/
  ret_of how stop taken wrote = InflateStream.Z_BUF_ERROR ->
  stop = ZWants \/ stop = ZFull.
Proof.
  destruct stop; auto; unfold ret_of; intros [X|X]; vm_compute in X;
    discriminate X.
Qed.

Lemma the_body_is_past c0 (w : dwrapped) U : body_of c0 w U -> past_header w.
Proof.
  intros [Tb [more [_ [_ F]]]]. unfold past_header.
  destruct (fst w); try exact I; exact F.
Qed.

Lemma the_body_starts dict : body_of (zc dict) (ZBody, zc dict) [].
Proof. exists [], []. split; [apply d_none|]. split; reflexivity. Qed.

Lemma past_not_asked (w : dwrapped) : past_header w -> forall id, fst w <> ZAsked id.
Proof. unfold past_header. intros P id E. rewrite E in P. exact P. Qed.

(** ** A call of [inflate] before any request *)
Lemma open_call s c a s1 :
  agrees Open s -> dwhole_call s c = Some (a, s1) ->
  agrees (next Open (Inflated c a)) s1.
Proof.
  intros [w [Du [NA [[T P] Hd]]]] H. cbn [next].
  destruct (ddead s) eqn:Dd.
  { destruct (dead_for_good s c Dd) as [a' [Ha [Hr _]]].
    rewrite Ha in H. apply some2 in H. destruct H as [<- <-]. rewrite Hr.
    change (InflateStream.Z_MEM_ERROR =? InflateStream.Z_NEED_DICT)%Z with false.
    exists w. split; [exact Du|]. split; [exact NA|].
    split; [exists T; exact P|]. intro N. destruct (Hd N) as [X _].
    discriminate X. }
  assert (En : enter (dunder s) = DWrapped w None)
    by (rewrite Du; apply enter_none).
  destruct (live_call s w c a s1 Dd En H) as [stop [w' [tk [rm [E X]]]]].
  cbv zeta in X. destruct X as [Du1 [Hu [Hw [Ha Br]]]].
  pose proof (hstep_place _ _ _ _ _ _ _ _ _ E P) as P'.
  assert (Quiet : ~ past_header w' ->
            skipn (length (data_f (fst (snd w)))) (data_f (fst (snd w'))) = [] /\
            dmade s = false).
  { intro N. destruct (header_writes_nothing _ _ _ _ _ _ _ _ _ P P' N E)
      as [Wn Nw].
    rewrite !dall_wrapped in Wn. split; [exact Wn|]. exact (proj2 (Hd Nw)). }
  destruct Br as [[A [Hr [D1 M1]]] | [A [Hr [D1 [M1 Ad]]]]].
  - rewrite Hr.
    change (InflateStream.Z_MEM_ERROR =? InflateStream.Z_NEED_DICT)%Z with false.
    exists w'. split; [exact Du1|]. split; [|split; [eexists; exact P'|]].
    + intros id Ea. pose proof (asked_stop _ _ _ _ _ _ _ _ E Ea) as S.
      subst stop. rewrite dwants_no_dict in A. destruct (dmade s); discriminate A.
    + intro N. exfalso. destruct (Quiet N) as [Wn Dm]. rewrite Wn, Dm in A.
      discriminate A.
  - destruct (Z.eqb_spec (InflateStream.ret a) InflateStream.Z_NEED_DICT)
      as [Rd|Rn].
    + rewrite Hr in Rd. apply ret_dict in Rd. subst stop.
      destruct (dwrapped_leaves _ _ _ _ _ _ _ E) as [id Ea].
      assert (N : ~ past_header w')
        by (unfold past_header; rewrite Ea; intro F; exact F).
      destruct (Quiet N) as [Wn Dm].
      pose proof (header_start _ _ P' N) as Sn.
      destruct w' as [p' c']. cbn [fst snd] in Ea, Sn. subst p' c'.
      cbn [dadler_of] in Ad. rewrite Ad.
      split; [exact Du1|]. split; [exact D1|].
      rewrite M1, Dm, dwants_no_dict. reflexivity.
    + exists w'. split; [exact Du1|]. split; [|split; [eexists; exact P'|]].
      * intros id Ea. pose proof (asked_stop _ _ _ _ _ _ _ _ E Ea) as S.
        subst stop. apply Rn. rewrite Hr. reflexivity.
      * intro N. destruct (Quiet N) as [Wn Dm]. split; [exact D1|].
        rewrite M1, Dm, Wn. reflexivity.
Qed.

(** ** After a dictionary is taken *)
Lemma asked_after id h s :
  agrees (Asked id (Some h)) s ->
  after_dict h s [] [] /\ dmade s = true /\
  enter (dunder s) = DWrapped (ZBody, zc h) None.
Proof.
  intros [Du [Dd Dm]].
  assert (En : enter (dunder s) = DWrapped (ZBody, zc h) None)
    by (rewrite Du; reflexivity).
  split; [|split; [exact Dm | exact En]]. split; [exact Dd|].
  exists (ZBody, zc h). split; [exact En|]. split; [apply w_none|].
  split; [|reflexivity]. cbn [snd fst zc].
  rewrite seed_data, start_holds_nothing, app_nil_r. reflexivity.
Qed.

(** A call past the header, with the window made: no memory is asked
    for, and the stream stays past the header. *)
Lemma past_call s w c a s1 :
  ddead s = false -> dmade s = true ->
  enter (dunder s) = DWrapped w None -> past_header w ->
  dwhole_call s c = Some (a, s1) ->
  InflateStream.asked a = false /\ dmade s1 = true /\ ddead s1 = false /\
  exists w1, dunder s1 = DWrapped w1 None /\ past_header w1.
Proof.
  intros Dd Dm En Pw H.
  destruct (call_keeps_window s c a s1 Dm Dd H) as [M1 [D1 As]].
  destruct (live_call s w c a s1 Dd En H) as [stop [w' [tk [rm [E X]]]]].
  cbv zeta in X. destruct X as [Du1 _].
  split; [exact As|]. split; [exact M1|]. split; [exact D1|].
  exists w'. split; [exact Du1|].
  exact (past_header_stays _ _ _ _ _ _ _ Pw E).
Qed.

(** ** What a call of [inflate] promises once a dictionary is taken *)
(** ** What the decoder settles, the drafts' relations settle

    For obligation 24 after a dictionary.  The function settles the
    next byte as the decoder of Milestone 2 decodes the dictionary's
    blocks and then the bytes used; so it is settled in every stream
    after the dictionary, by the draft relations. *)
Lemma nth_after {A : Type} (d data O : list A) b :
  nth_error (d ++ data) (length (d ++ O)) = b -> nth_error data (length O) = b.
Proof.
  intros <-. rewrite length_app.
  rewrite nth_error_app2; [|apply Nat.le_add_r].
  f_equal. lia.
Qed.

Lemma settled_raw d U W :
  all_bytes d ->
  CallSettles.settled zlib_checks (as_blocks d ++ U) (d ++ W) ->
  next_settled_by (deflate_after zlib_1_4 d) U W.
Proof.
  intros AB [[b S]|S]; [left; exists b|right]; intros more data A;
    pose proof (after_decoded d (U ++ more) data AB A) as Dc;
    rewrite app_assoc in Dc.
  - exact (nth_after _ _ _ _ (S _ _ _ Dc)).
  - destruct (S _ _ _ Dc) as [b [Hd N]]. exists b.
    split; [exact Hd | exact (nth_after _ _ _ _ N)].
Qed.

Lemma settled_body d U W :
  all_bytes d ->
  CallSettles.settled zlib_checks (as_blocks d ++ U) (d ++ W) ->
  next_settled_by (body_after d) U W.
Proof.
  intros AB S.
  assert (D : forall more data, body_after d (U ++ more) data ->
            exists u, inflate_as zlib_checks ((as_blocks d ++ U) ++ more)
                      = Decoded (d ++ data) u).
  { intros more data [compressed [trailer [E [A [Bt _]]]]].
    pose proof (after_decoded_more d compressed data trailer AB Bt A) as Dc.
    rewrite <- !app_assoc in *. rewrite <- E in Dc. eexists. exact Dc. }
  destruct S as [[b S]|S]; [left; exists b|right]; intros more data B;
    destruct (D more data B) as [u Dc].
  - exact (nth_after _ _ _ _ (S _ _ _ Dc)).
  - destruct (S _ _ _ Dc) as [b [Hd N]]. exists b.
    split; [exact Hd | exact (nth_after _ _ _ _ N)].
Qed.

Theorem data_rule h s U0 W0 c a s1 :
  all_bytes h -> all_bytes U0 -> all_bytes (InflateStream.given c) ->
  after_dict h s U0 W0 -> dmade s = true ->
  dwhole_call s c = Some (a, s1) ->
  in_the_data h U0 W0 c a.
Proof.
  intros Bh BU Bg Af Dm H.
  pose proof Af as [Dd [w [En [Wc [Dat Sn]]]]].
  destruct (call_keeps_window s c a s1 Dm Dd H) as [M1 [D1 As]].
  assert (Mem : had_its_memory c a) by (left; exact As).
  assert (BU' : all_bytes (U0 ++ firstn (InflateStream.used a)
                                    (InflateStream.given c))).
  { apply Forall_app. split; [exact BU | apply bytes_firstn; exact Bg]. }
  destruct (after_step h s U0 W0 c a s1 Af BU' Mem H)
    as [Af1 [stop [w1 [En1 [Lv Hr]]]]].
  pose proof Af1 as [_ [w1' [En1' [Wc1 [Dat1 Sn1]]]]].
  rewrite En1 in En1'. injection En1' as <-.
  pose proof (body_calls _ _ _ _ _ Wc (the_body_starts h)) as Bo.
  pose proof (body_calls _ _ _ _ _ Wc1 (the_body_starts h)) as Bo1.
  destruct (made_call s w c a s1 Dd Dm En H)
    as [st [w' [tk [rm [E [Du1 [Hu [Hw [_ [Hr' _]]]]]]]]]].
  assert (Ew : w' = w1).
  { pose proof (past_header_stays _ _ _ _ _ _ _ (the_body_is_past _ _ _ Bo) E) as P'.
    assert (X : enter (dunder s1) = DWrapped w' None)
      by (rewrite Du1; apply enter_none).
    rewrite En1 in X. injection X as <-. reflexivity. }
  subst w'.
  destruct (dwrapped_room _ _ _ _ _ _ _ _ _ Bo E) as [more [Em Lm]].
  assert (Wr : InflateStream.written a = more).
  { rewrite Hw, Em. apply skipn_exact. }
  assert (Wp : well_placed (fst w)).
  { pose proof (the_body_is_past _ _ _ Bo) as P. unfold past_header in P.
    unfold well_placed. destruct (fst w); try exact I. contradiction. }
  destruct (after_place h s U0 W0 Bh Af BU) as [wx [Enx [Px Edx]]].
  rewrite En in Enx. injection Enx as Ewx. subst wx.
  assert (Dd1 : ddata (snd w1) = W0 ++ InflateStream.written a)
    by (unfold ddata; rewrite Sn1, Dat1; apply skipn_exact).
  unfold in_the_data. cbv zeta.
  change (InflateStream.taken (c, a))
    with (firstn (InflateStream.used a) (InflateStream.given c)).
  split; [exact As|]. repeat apply conj.
  - (* the return value *)
    assert (Nd : stop <> ZDict).
    { intro Sd. subst stop. destruct Lv as [id Ea].
      pose proof (the_body_is_past _ _ _ Bo1) as P1. unfold past_header in P1.
      rewrite Ea in P1. exact P1. }
    rewrite Hr. destruct stop; cbn [ret_of]; try tauto.
    + destruct (is_finish (InflateStream.how c)
                || nothing (InflateStream.used a) (InflateStream.written a));
        tauto.
    + destruct (is_finish (InflateStream.how c)
                || nothing (InflateStream.used a) (InflateStream.written a));
        tauto.
  - (* no more is used than was given *)
    rewrite Hu. exact (dwrapped_takes _ _ _ _ _ _ _ Wp E).
  - (* no more is written than there is room *)
    rewrite Wr. exact Lm.
  - (* what is written is bytes *)
    rewrite Wr. pose proof (dwrapped_bytes _ _ _ Bh Bo1) as B.
    rewrite Em in B. apply Forall_app in B. exact (proj2 B).
  - (* nothing wrong is written *)
    intros more0 data Ba.
    exact (zlib_written_is_right h s1 _ _ more0 data Bh Af1 Ba).
  - (* the end is an end *)
    intro Re. rewrite Hr in Re. apply ret_end in Re. subst stop.
    cbn [stop_leaves] in Lv. destruct w1 as [p1 c1]. cbn [fst] in Lv. subst p1.
    pose proof (the_body_after_a_dictionary h c1 _ Wc1 BU') as Ba.
    cbn [fst snd] in Dat1, Sn1. unfold ddata in Ba.
    rewrite Sn1, Dat1, skipn_exact in Ba. exact Ba.
  - (* a refusal is only of a wrong stream *)
    intros Rr more0 data.
    exact (zlib_refusal_is_sound h s U0 W0 c a s1 more0 data Bh Af BU' Mem H Rr).
  - (* never past the end *)
    intros n data Ln B.
    exact (zlib_never_past h s1 _ _ n data Bh Af1 BU' Ln B).
  - (* the return value, by flush value *)
    rewrite Hu, Hr'. exact (ret_by_flush _ _ _ _).
  - (* the data, whatever the check *)
    intros more0 data after Da.
    exact (zlib_data_whatever_the_check h s1 _ _ more0 data after Bh Af1 BU' Da).
  - (* the check comes last *)
    intros data after Da.
    exact (zlib_check_comes_last h s1 _ _ data after Bh Af1 BU' Da).
  - (* where a call stops *)
    intro G. rewrite Hr' in G. apply ret_goes_on in G. destruct G as [-> | ->].
    + left. rewrite Hu. exact (dwrapped_wants _ _ _ _ _ _ Wp E).
    + right. destruct (dwrapped_full _ _ _ _ _ _ _ _ Bo E) as [m2 [Em2 Lm2]].
      rewrite Wr. rewrite Em in Em2. apply app_inv_head in Em2.
      rewrite Em2. exact Lm2.
  - (* a whole stream comes to its end, whatever follows it *)
    intros rest extra data Eg Ba Ld.
    assert (Bx : all_bytes extra)
      by (rewrite Eg in Bg; apply Forall_app in Bg; exact (proj2 Bg)).
    destruct (zlib_comes_to_end_more h s U0 W0 c rest extra data Bh Af BU Dm
                Eg Bx Ba Ld) as [a' [s1' [H' [R' [Us' [Wd' _]]]]]].
    rewrite H in H'. apply some2 in H'. destruct H' as [<- _].
    split; [exact R'|]. split; [exact Us' | exact Wd'].
  - (* a wrong check is refused when it can be *)
    intros n data after Da L4 Wrong Ld.
    assert (Bx : all_bytes (skipn n (InflateStream.given c))).
    { rewrite <- (firstn_skipn n (InflateStream.given c)) in Bg.
      apply Forall_app in Bg. exact (proj2 Bg). }
    destruct (wrapped_wrong_check h w U0 (firstn n (InflateStream.given c))
                (skipn n (InflateStream.given c)) (InflateStream.room c)
                data after Bh Bx Px Da L4 Wrong
                ltac:(rewrite Edx; exact Ld)) as [w2 [rm2 [E2 Ed2]]].
    rewrite firstn_skipn, E in E2. injection E2 as Est Ew2 Etk _.
    subst st. subst w2.
    split; [rewrite Hr'; reflexivity|]. split.
    + rewrite <- Dd1. exact Ed2.
    + rewrite Hu, Etk, firstn_its_length. reflexivity.
  - (* a check that is cut short is waited for *)
    intros data after Da L4 Ld.
    destruct (wrapped_short_check h w U0 (InflateStream.given c)
                (InflateStream.room c) data after Bh Px Da L4
                ltac:(rewrite Edx; exact Ld)) as [w2 [rm2 [E2 Ed2]]].
    rewrite E in E2. injection E2 as Est Ew2 Etk _.
    subst st. subst w2.
    split; [|split].
    + rewrite Hu, Etk, firstn_all. reflexivity.
    + rewrite <- Dd1. exact Ed2.
    + rewrite Hr'. cbn [ret_of].
      destruct (is_finish (InflateStream.how c) || nothing _ _); tauto.
  - (* output that waits is written *)
    assert (Dr : forall data after, data_after h U0 data after ->
              W0 <> data -> 0 < InflateStream.room c ->
              InflateStream.written a <> []).
    { intros data after Da Nw Pos Mt.
      apply (wrapped_writes_on h w U0 (InflateStream.given c)
               (InflateStream.room c) data after st w1 tk rm Bh Bg Px Da
               ltac:(rewrite Edx; exact Nw) Pos E).
      rewrite Dd1, Edx, Mt. apply app_nil_r. }
    exact Dr.
  - (* what a call leaves unread *)
    intros G Lt. rewrite Hr' in G. apply ret_goes_on in G.
    destruct G as [-> | ->].
    + exfalso. pose proof (dwrapped_wants _ _ _ _ _ _ Wp E) as X.
      rewrite Hu in Lt. lia.
    + apply settled_body; [exact Bh|].
      rewrite Hu, <- Dd1, app_assoc.
      exact (wrapped_settles h w U0 _ _ w1 tk rm Bh Px E).
Qed.

(** ** Over: after the end, or after a refusal *)
Lemma over_call r n m ad s c a s1 :
  agrees (Over r n m ad) s -> dwhole_call s c = Some (a, s1) ->
  agrees (Over r n m ad) s1 /\
  (InflateStream.ret a = r /\ InflateStream.used a = 0 /\
   InflateStream.written a = [] /\ InflateStream.asked a = false) /\
  dunder s1 = dunder s.
Proof.
  intros [Dd [Dm [w [Du Pl]]]] H.
  assert (En : enter (dunder s) = DWrapped w None)
    by (rewrite Du; apply enter_none).
  destruct (made_call s w c a s1 Dd Dm En H)
    as [st [w' [tk [rm [E [Du1 [Hu [Hw [As [Hr [D1 M1]]]]]]]]]]].
  destruct w as [pl cw]. cbn [fst] in Pl.
  assert (Q : w' = (pl, cw) /\ tk = 0 /\
              ret_of (InflateStream.how c) st 0 [] = r).
  { unfold dwrapped_call, wrapped_call in E.
    destruct Pl as [[-> ->]|[-> ->]]; inversion E; subst; repeat split. }
  destruct Q as [-> [-> Qr]].
  assert (Wn : InflateStream.written a = []).
  { rewrite Hw. cbn [fst snd]. apply skipn_all. }
  rewrite Wn in Hr.
  split; [|split].
  - split; [exact D1|]. split; [exact M1|]. exists (pl, cw).
    split; [exact Du1 | exact Pl].
  - split; [rewrite Hr; exact Qr|]. split; [exact Hu|].
    split; [exact Wn | exact As].
  - rewrite Du1, Du. reflexivity.
Qed.

(** Where the text says a call in the data leaves the stream, the
    function is. *)
Lemma goes_agrees h U W s w c a s1 :
  ddead s = false -> dmade s = true ->
  enter (dunder s) = DWrapped w None -> past_header w ->
  (all_bytes h -> all_bytes (U ++ InflateStream.taken (c, a)) ->
   after_dict h s1 (U ++ InflateStream.taken (c, a))
     (W ++ InflateStream.written a)) ->
  dwhole_call s c = Some (a, s1) ->
  agrees (goes h U W c a) s1.
Proof.
  intros Dd Dm En Pw Af H.
  destruct (made_call s w c a s1 Dd Dm En H)
    as [st [w' [tk [rm [E [Du1 [Hu [Hw [As [Hr [D1 M1]]]]]]]]]]].
  pose proof (past_header_stays _ _ _ _ _ _ _ Pw E) as Pw'.
  unfold goes. destruct (is_over (InflateStream.ret a)) eqn:O.
  - split; [exact D1|]. split; [exact M1|]. exists w'. split; [exact Du1|].
    unfold is_over in O. apply orb_prop in O.
    destruct O as [O|O]; apply Z.eqb_eq in O.
    + left. split; [exact O|]. rewrite Hr in O. apply ret_end in O. subst st.
      exact (dwrapped_leaves _ _ _ _ _ _ _ E).
    + right. split; [exact O|]. rewrite Hr in O. apply ret_refused in O.
      subst st. pose proof (refused_leaves _ _ _ _ _ _ E) as B.
      destruct (fst w'); try discriminate B. reflexivity.
  - split; [exact D1|]. split; [exact M1|].
    split; [exists w'; split; assumption | exact Af].
Qed.

(** ** A dictionary given where none is asked for *)
Lemma gave_refused p s dict granted :
  agrees p s -> match p with Asked _ _ => False | _ => True end ->
  set_dictionary s dict granted = Some (DWhole.Z_STREAM_ERROR, false, s).
Proof.
  destruct p as [|id have|h U W|r0 n0 m0 ad0|id0]; intros A N; try contradiction.
  - destruct A as [w [Du [NA _]]]. destruct w as [pl c0]. cbn [fst] in NA.
    exact (not_at_a_request s pl c0 None dict granted Du NA).
  - destruct A as [_ [_ [[w [Du Pw]] _]]]. destruct w as [pl c0].
    exact (not_at_a_request s pl c0 None dict granted Du
             (past_not_asked _ Pw)).
  - destruct A as [_ [_ [w [Du Pl]]]]. destruct w as [pl c0]. cbn [fst] in Pl.
    apply (not_at_a_request s pl c0 None dict granted Du).
    intros id E. destruct Pl as [[_ X]|[_ X]]; rewrite X in E; discriminate E.
  - destruct A as [Dd Du].
    exact (dead_takes_none s _ _ dict granted Du Dd).
Qed.

(** ** A dictionary given at a request *)
Lemma asked_gave id have s dict granted r asked s1 :
  agrees (Asked id have) s ->
  set_dictionary s dict granted = Some (r, asked, s1) ->
  agrees (next (Asked id have) (Gave dict granted r asked)) s1 /\
  rule (Asked id have) (Gave dict granted r asked).
Proof.
  intros [Du [Dd Dm]] H. cbn [next rule]. rewrite <- (update_1 dict).
  destruct (Z.eqb_spec (update 1 dict) id) as [Eq|Ne].
  - destruct have as [h|].
    + destruct (the_right_dictionary s id zc0 (Some h) dict granted Du Dd Eq
                  (or_introl Dm)) as [s' [Hs [Du' [Dm' [Dd' _]]]]].
      rewrite Hs in H. inversion H; subst r asked s1. rewrite Dm. cbn.
      split; [|split; reflexivity]. split; [exact Du'|]. split; assumption.
    + destruct granted.
      * destruct (the_right_dictionary s id zc0 None dict true Du Dd Eq
                    (or_intror eq_refl)) as [s' [Hs [Du' [Dm' [Dd' _]]]]].
        rewrite Hs in H. inversion H; subst r asked s1. rewrite Dm. cbn.
        split; [|split; reflexivity]. split; [exact Du'|]. split; assumption.
      * destruct (memory_refused_at_a_dictionary s id zc0 None dict Du Dd Eq Dm)
          as [s' [Hs [Dd' Du']]].
        rewrite Hs in H. inversion H; subst r asked s1. cbn.
        split; [|split; reflexivity]. split; [exact Dd'|].
        rewrite Du'. exact Du.
  - rewrite (a_wrong_dictionary s id zc0 have dict granted Du Dd Ne) in H.
    inversion H; subst r asked s1.
    destruct have as [h|]; cbv beta iota;
      (split; [|split; reflexivity]); (split; [exact Du|]); split; assumption.
Qed.

(** ** One thing done: the text and the function stay together *)
Theorem step_agrees p s d s1 :
  agrees p s -> does s d s1 -> agrees (next p d) s1.
Proof.
  intros A D. destruct D as [s c a s1 H | s dict granted r asked s1 H].
  - destruct p as [|id have|h U W|r0 n0 m0 ad0|id0].
    + exact (open_call s c a s1 A H).
    + destruct have as [h|].
      * destruct (asked_after id h s A) as [Af [Dm En]].
        pose proof Af as [Dd _].
        destruct (past_call s _ c a s1 Dd Dm En I H) as [As [M1 [D1 Pw]]].
        cbn [next]. apply (goes_agrees h [] [] s _ c a s1 Dd Dm En I); [|exact H].
        intros Bh BU.
        assert (Mem : had_its_memory c a) by (left; exact As).
        exact (proj1 (after_step h s [] [] c a s1 Af BU Mem H)).
      * destruct A as [Du [Dd Dm]].
        destruct (asks_again s id zc0 c Du Dd)
          as [a' [s' [Hc [_ [_ [_ [_ [_ [Du' [Dm' [Dd' _]]]]]]]]]]].
        rewrite Hc in H. apply some2 in H. destruct H as [<- <-]. cbn [next].
        split; [rewrite Du'; exact Du|]. split; [exact Dd'|].
        rewrite Dm'. exact Dm.
    + destruct A as [Dd [Dm [[w [Du Pw]] Af]]].
      assert (En : enter (dunder s) = DWrapped w None)
        by (rewrite Du; apply enter_none).
      destruct (past_call s w c a s1 Dd Dm En Pw H) as [As [M1 [D1 Pw1]]].
      cbn [next]. apply (goes_agrees h U W s w c a s1 Dd Dm En Pw); [|exact H].
      intros Bh BU'.
      assert (BU : all_bytes U) by (apply Forall_app in BU'; exact (proj1 BU')).
      assert (Mem : had_its_memory c a) by (left; exact As).
      exact (proj1 (after_step h s U W c a s1 (Af Bh BU) BU' Mem H)).
    + exact (proj1 (over_call r0 n0 m0 ad0 s c a s1 A H)).
    + destruct A as [Dd X]. destruct (dead_for_good s c Dd) as [a' [Hc _]].
      rewrite Hc in H. apply some2 in H. destruct H as [<- <-]. cbn [next].
      split; [exact Dd | exact X].
  - destruct p as [|id have|h U W|r0 n0 m0 ad0|id0];
      try (rewrite (gave_refused _ s dict granted A I) in H;
           inversion H; subst r asked s1; exact A).
    exact (proj1 (asked_gave id have s dict granted r asked s1 A H)).
Qed.

(** ** The counters

    What the function reports, and what it keeps. *)
Lemma call_totals s c a s1 :
  dwhole_call s c = Some (a, s1) ->
  InflateStream.total_in a = din s1 /\ InflateStream.total_out a = dout s1.
Proof.
  unfold dwhole_call. cbv zeta. destruct (ddead s).
  - intro H. apply some2 in H. destruct H as [<- <-]. split; reflexivity.
  - destruct (dstep _ _ _) as [[[stop u'] tk]|]; [|discriminate].
    match goal with |- (if ?b then _ else _) = _ -> _ => destruct b end;
      intro H; apply some2 in H; destruct H as [<- <-]; split; reflexivity.
Qed.

(** A call of a live stream either was refused its memory, and the
    counters stay; or it counts what it used and wrote. *)
Lemma call_counts s c a s1 :
  ddead s = false -> dwhole_call s c = Some (a, s1) ->
  (InflateStream.asked a = true /\ din s1 = din s /\ dout s1 = dout s) \/
  (din s1 = din s + InflateStream.used a /\
   dout s1 = dout s + length (InflateStream.written a) /\
   InflateStream.adler a = dadler s1).
Proof.
  intro Dd. unfold dwhole_call. cbv zeta. rewrite Dd.
  destruct (dstep _ _ _) as [[[stop u'] tk]|]; [|discriminate].
  match goal with |- (if ?b then _ else _) = _ -> _ => destruct b end;
    intro H; apply some2 in H; destruct H as [<- <-]; cbn.
  - left. repeat split.
  - right. repeat split.
Qed.

Lemma dead_counts s c a s1 :
  ddead s = true -> dwhole_call s c = Some (a, s1) ->
  s1 = s /\ InflateStream.total_in a = din s /\
  InflateStream.total_out a = dout s /\ InflateStream.adler a = dadler s.
Proof.
  intro Dd. unfold dwhole_call. rewrite Dd. intro H. apply some2 in H.
  destruct H as [<- <-]. repeat split.
Qed.

(** A call of [inflateSetDictionary] counts nothing. *)
Lemma gave_keeps_counts s dict granted r asked s1 :
  set_dictionary s dict granted = Some (r, asked, s1) ->
  din s1 = din s /\ dout s1 = dout s.
Proof.
  unfold set_dictionary, with_window.
  destruct (dunder s) as [[pl c0] have|c0]; [destruct pl|];
    repeat match goal with
           | |- context [if ?b then _ else _] => destruct b
           end;
    intro H; inversion H; subst; split; reflexivity.
Qed.

(** And it leaves [adler] as it was, whether it is taken or refused.
    The collaborator's review of 2026-12-28 proved this, after a reader
    found that the drafts do not say it: what is recorded of a call of
    [inflateSetDictionary] is its return value and whether it asked for
    memory, and not the stream's fields before and after it.  So it is
    said here of the function, and is owed to the contract of the C
    function, which can say it.  On test zlib does the same: the
    trials read [adler] after each such call. *)
Theorem setter_keeps_what_is_seen s dict granted r asked s1 :
  set_dictionary s dict granted = Some (r, asked, s1) ->
  din s1 = din s /\ dout s1 = dout s /\ dadler s1 = dadler s.
Proof.
  intro E. destruct (gave_keeps_counts _ _ _ _ _ _ E) as [A B].
  split; [exact A|]. split; [exact B|].
  unfold dadler. rewrite B. unfold set_dictionary, with_window in E.
  destruct (dunder s) as [[p c] have | c] eqn:U; [destruct p|];
    repeat match type of E with
           | context [if ?b then _ else _] => destruct b
           end; inversion E; subst; simpl; try rewrite U; reflexivity.
Qed.

(** A dictionary that is refused, where none is asked for or as not the
    one asked for, changes nothing: the stream after it is the stream
    before it, and no memory is asked for.  The collaborator's review
    of 2026-12-28 asked that this be kept as a fact of the function:
    that a draft's phase stays where it was does not by itself say
    that what follows is the same. *)
Theorem a_refused_dictionary_changes_nothing s dict granted r asked s1 :
  set_dictionary s dict granted = Some (r, asked, s1) ->
  r = DWhole.Z_STREAM_ERROR \/ r = InflateStream.Z_DATA_ERROR ->
  s1 = s /\ asked = false.
Proof.
  intros E R. unfold set_dictionary, with_window in E.
  destruct (dunder s) as [[p c] have | c] eqn:U; [destruct p|];
    repeat match type of E with
           | context [if ?b then _ else _] => destruct b
           end; inversion E; subst;
    solve [ split; reflexivity
          | destruct R as [R|R]; vm_compute in R; discriminate R ].
Qed.

Lemma placed_well (w : dwrapped) T : hplace zc0 w T -> well_placed (fst w).
Proof. unfold hplace, well_placed. destruct (fst w); try tauto. Qed.

Lemma past_well (w : dwrapped) : past_header w -> well_placed (fst w).
Proof. unfold past_header, well_placed. destruct (fst w); try tauto. Qed.

Lemma taken_length c a :
  InflateStream.used a <= length (InflateStream.given c) ->
  length (InflateStream.taken (c, a)) = InflateStream.used a.
Proof.
  intro L. unfold InflateStream.taken. cbn [fst snd].
  rewrite length_firstn. lia.
Qed.

(** What the function has counted, where the text says a stream
    stands.  In the header it is what the header's bytes come to. *)
Definition counts (p : phase) (s : dwhole) : Prop :=
  match p with
  | Open =>
      forall w, dunder s = DWrapped w None -> ~ past_header w ->
        exists T, hplace zc0 w T /\ din s = length T /\ dout s = 0
  | Asked _ _ => din s = 6 /\ dout s = 0
  | Going _ U W => din s = 6 + length U /\ dout s = length W
  | Over _ n m ad => din s = n /\ dout s = m /\ dadler s = ad
  | Dead id => din s = 6 /\ dout s = 0 /\ dadler s = id
  end.

Lemma start_counts : counts Open (dstart InflateStream.Zlib_wrapped).
Proof.
  intros w Du _.
  change (dunder (dstart InflateStream.Zlib_wrapped))
    with (DWrapped (ZHead [], zc0) None) in Du.
  injection Du as E. subst w. exists [].
  split; [cbn; repeat split; lia|]. split; reflexivity.
Qed.

Lemma open_counts s c a s1 :
  agrees Open s -> counts Open s -> dwhole_call s c = Some (a, s1) ->
  counts (next Open (Inflated c a)) s1.
Proof.
  intros [w [Du [NA [[T P] Hd]]]] Ct H. cbn [next].
  destruct (ddead s) eqn:Dd.
  { destruct (dead_for_good s c Dd) as [a' [Ha [Hr _]]].
    rewrite Ha in H. apply some2 in H. destruct H as [<- <-]. rewrite Hr.
    change (InflateStream.Z_MEM_ERROR =? InflateStream.Z_NEED_DICT)%Z with false.
    exact Ct. }
  assert (En : enter (dunder s) = DWrapped w None)
    by (rewrite Du; apply enter_none).
  destruct (live_call s w c a s1 Dd En H) as [stop [w' [tk [rm [E X]]]]].
  cbv zeta in X. destruct X as [Du1 [Hu [Hw [Ha Br]]]].
  assert (Head : ~ past_header w' ->
            exists T', hplace zc0 w' T' /\ din s1 = length T' /\ dout s1 = 0).
  { intro N.
    assert (Nw : ~ past_header w).
    { intro Pw. apply N. exact (past_header_stays _ _ _ _ _ _ _ Pw E). }
    destruct (Ct w Du Nw) as [T0 [P0 [Di Do]]].
    pose proof (hstep_place _ _ _ _ _ _ _ _ _ E P0) as P'.
    destruct (header_writes_nothing _ _ _ _ _ _ _ _ _ P0 P' N E) as [Wn _].
    rewrite !dall_wrapped in Wn.
    pose proof (dwrapped_takes _ _ _ _ _ _ _ (placed_well _ _ P0) E) as Lt.
    assert (Af : InflateStream.asked a = false).
    { rewrite Ha, Wn. destruct (dmade s); [reflexivity | apply dwants_nothing]. }
    destruct (call_counts s c a s1 Dd H) as [[As _]|[Di1 [Do1 _]]].
    { rewrite Af in As. discriminate As. }
    exists (T0 ++ firstn tk (InflateStream.given c)). split; [exact P'|].
    rewrite Di1, Do1, Hu, Hw, Wn, Di, Do, length_app, length_firstn.
    cbn [length]. split; lia. }
  destruct (Z.eqb_spec (InflateStream.ret a) InflateStream.Z_NEED_DICT)
    as [Rd|Rn].
  - assert (Ea : exists id, fst w' = ZAsked id).
    { destruct Br as [[_ [Hr _]]|[_ [Hr _]]].
      - rewrite Hr in Rd. discriminate Rd.
      - rewrite Hr in Rd. apply ret_dict in Rd. subst stop.
        exact (dwrapped_leaves _ _ _ _ _ _ _ E). }
    destruct Ea as [id Ea].
    assert (N : ~ past_header w')
      by (unfold past_header; rewrite Ea; intro F; exact F).
    destruct (Head N) as [T' [P' [Di Do]]].
    unfold hplace in P'. rewrite Ea in P'.
    destruct P' as [_ [cmf [flg [dictid [ET [_ [_ [Ld _]]]]]]]].
    split; [|exact Do]. rewrite Di, ET, length_app, Ld. reflexivity.
  - intros w1 Du1' N1. rewrite Du1 in Du1'. injection Du1' as E1. subst w1.
    exact (Head N1).
Qed.

(** A call in the data counts what it used and wrote. *)
Lemma data_counts s w c a s1 U W :
  ddead s = false -> dmade s = true ->
  enter (dunder s) = DWrapped w None -> past_header w ->
  din s = 6 + length U -> dout s = length W ->
  dwhole_call s c = Some (a, s1) ->
  din s1 = 6 + length (U ++ InflateStream.taken (c, a)) /\
  dout s1 = length (W ++ InflateStream.written a) /\
  InflateStream.adler a = dadler s1.
Proof.
  intros Dd Dm En Pw Di Do H.
  destruct (made_call s w c a s1 Dd Dm En H)
    as [st [w' [tk [rm [E [Du1 [Hu [Hw [As _]]]]]]]]].
  pose proof (dwrapped_takes _ _ _ _ _ _ _ (past_well _ Pw) E) as Lt.
  destruct (call_counts s c a s1 Dd H) as [[As' _]|[Di1 [Do1 Ad]]].
  { rewrite As in As'. discriminate As'. }
  rewrite !length_app, taken_length by (rewrite Hu; exact Lt).
  split; [lia|]. split; [lia | exact Ad].
Qed.

Lemma goes_counts h U W s w c a s1 :
  ddead s = false -> dmade s = true ->
  enter (dunder s) = DWrapped w None -> past_header w ->
  din s = 6 + length U -> dout s = length W ->
  dwhole_call s c = Some (a, s1) ->
  counts (goes h U W c a) s1.
Proof.
  intros Dd Dm En Pw Di Do H.
  destruct (data_counts s w c a s1 U W Dd Dm En Pw Di Do H) as [Di1 [Do1 Ad]].
  destruct (call_totals s c a s1 H) as [Ti To].
  unfold goes. destruct (is_over _).
  - split; [symmetry; exact Ti|]. split; symmetry; assumption.
  - split; [exact Di1 | exact Do1].
Qed.

(** One thing done: the counters stay with the text. *)
Theorem step_counts p s d s1 :
  agrees p s -> counts p s -> does s d s1 -> counts (next p d) s1.
Proof.
  intros A Ct D. destruct D as [s c a s1 H | s dict granted r asked s1 H].
  - destruct p as [|id have|h U W|r0 n0 m0 ad0|id0].
    + exact (open_counts s c a s1 A Ct H).
    + destruct have as [h|].
      * destruct (asked_after id h s A) as [Af [Dm En]].
        pose proof Af as [Dd _]. destruct Ct as [Di Do]. cbn [next].
        exact (goes_counts h [] [] s _ c a s1 Dd Dm En I Di Do H).
      * destruct A as [Du [Dd Dm]].
        destruct (asks_again s id zc0 c Du Dd)
          as [a' [s' [Hc [_ [_ [_ [_ [_ [_ [_ [_ [Di' Do']]]]]]]]]]]].
        rewrite Hc in H. apply some2 in H. destruct H as [<- <-]. cbn [next].
        destruct Ct as [Di Do].
        split; [rewrite Di'; exact Di | rewrite Do'; exact Do].
    + destruct A as [Dd [Dm [[w [Du Pw]] _]]]. destruct Ct as [Di Do].
      assert (En : enter (dunder s) = DWrapped w None)
        by (rewrite Du; apply enter_none).
      cbn [next]. exact (goes_counts h U W s w c a s1 Dd Dm En Pw Di Do H).
    + destruct (over_call r0 n0 m0 ad0 s c a s1 A H)
        as [_ [[_ [Us [Wr As]]] Du1]].
      destruct A as [Dd _]. destruct Ct as [Di [Do Ad]]. cbn [next].
      destruct (call_counts s c a s1 Dd H) as [[As' _]|[Di1 [Do1 _]]].
      { rewrite As in As'. discriminate As'. }
      rewrite Us in Di1. rewrite Wr in Do1. cbn [length] in Do1.
      split; [lia|]. split; [lia|].
      unfold dadler. rewrite Du1. replace (dout s1) with (dout s) by lia.
      exact Ad.
    + destruct A as [Dd _]. destruct (dead_counts s c a s1 Dd H) as [-> _].
      cbn [next]. exact Ct.
  - destruct (gave_keeps_counts s dict granted r asked s1 H) as [Kd Ko].
    pose proof (step_agrees _ _ _ _ A (does_give _ _ _ _ _ _ H)) as A1.
    destruct p as [|id have|h U W|r0 n0 m0 ad0|id0];
      try (rewrite (gave_refused _ s dict granted A I) in H;
           inversion H; subst r asked s1; exact Ct).
    destruct Ct as [Di Do].
    assert (K : din s1 = 6 /\ dout s1 = 0)
      by (split; [rewrite Kd; exact Di | rewrite Ko; exact Do]).
    destruct have as [h|]; cbn [next] in A1 |- *; revert A1;
      destruct (adler32 dict =? id)%Z; try destruct granted; intro A1;
      try exact K.
    destruct A1 as [_ Du1]. destruct K as [K1 K2]. split; [exact K1|].
    split; [exact K2|]. unfold dadler. rewrite Du1. reflexivity.
Qed.

(** The counters of a call in the data are what the text says. *)
Lemma counters_rule h s w c a s1 U W :
  ddead s = false -> dmade s = true ->
  enter (dunder s) = DWrapped w None -> past_header w ->
  din s = 6 + length U -> dout s = length W ->
  after_dict h s1 (U ++ InflateStream.taken (c, a))
    (W ++ InflateStream.written a) ->
  dwhole_call s c = Some (a, s1) ->
  the_counters U W c a.
Proof.
  intros Dd Dm En Pw Di Do Af1 H.
  destruct (data_counts s w c a s1 U W Dd Dm En Pw Di Do H) as [Di1 [Do1 Ad]].
  destruct (call_totals s c a s1 H) as [Ti To].
  unfold the_counters. split; [rewrite Ti; exact Di1|].
  split; [rewrite To; exact Do1|].
  rewrite Ad. destruct Af1 as [_ [w1 [En1 [_ [Dat Sn]]]]].
  destruct (past_call s w c a s1 Dd Dm En Pw H)
    as [_ [_ [_ [w1' [Du1 Pw1]]]]].
  rewrite Du1, enter_none in En1. injection En1 as E1. subst w1'.
  unfold dadler. rewrite Du1, Do1.
  destruct w1 as [pl c1]. cbn [fst snd] in Dat, Sn.
  unfold past_header in Pw1. cbn [fst] in Pw1.
  destruct pl; try (exfalso; exact Pw1); cbn [dadler_of]; unfold ddata;
    rewrite Sn, Dat, skipn_exact, firstn_all; apply update_1.
Qed.

Theorem step_rule p s d s1 :
  agrees p s -> counts p s -> phase_bytes p -> given_bytes d ->
  does s d s1 -> rule p d.
Proof.
  intros A Ct Bp Bd D.
  destruct D as [s c a s1 H | s dict granted r asked s1 H].
  - cbn [given_bytes] in Bd. destruct p as [|id have|h U W|r0 n0 m0 ad0|id0].
    + exact I.
    + destruct have as [h|].
      * destruct (asked_after id h s A) as [Af [Dm En]]. cbn [rule].
        split; [exact (data_rule h s [] [] c a s1 Bp (Forall_nil _) Bd Af Dm H)|].
        pose proof Af as [Dd _]. destruct Ct as [Di Do].
        assert (BU' : all_bytes ([] ++ firstn (InflateStream.used a)
                                         (InflateStream.given c)))
          by (apply bytes_firstn; exact Bd).
        destruct (call_keeps_window s c a s1 Dm Dd H) as [_ [_ As]].
        assert (Mem : had_its_memory c a) by (left; exact As).
        exact (counters_rule h s _ c a s1 [] [] Dd Dm En I Di Do
                 (proj1 (after_step h s [] [] c a s1 Af BU' Mem H)) H).
      * destruct A as [Du [Dd Dm]].
        destruct (asks_again s id zc0 c Du Dd)
          as [a' [s' [Hc [R [Us [Wr [As [Ad [_ [_ [_ [Di' Do']]]]]]]]]]]].
        destruct (call_totals s c a' s' Hc) as [Ti To].
        rewrite Hc in H. apply some2 in H. destruct H as [<- <-]. cbn [rule].
        destruct Ct as [Di Do].
        repeat apply conj; try assumption;
          [rewrite Ti, Di'; exact Di | rewrite To, Do'; exact Do].
    + destruct A as [Dd [Dm [[w [Du Pw]] Af]]]. destruct Bp as [Bh BU].
      destruct Ct as [Di Do]. cbn [rule].
      split; [exact (data_rule h s U W c a s1 Bh BU Bd (Af Bh BU) Dm H)|].
      assert (En : enter (dunder s) = DWrapped w None)
        by (rewrite Du; apply enter_none).
      assert (BU' : all_bytes (U ++ firstn (InflateStream.used a)
                                      (InflateStream.given c)))
        by (apply Forall_app; split; [exact BU | apply bytes_firstn; exact Bd]).
      destruct (call_keeps_window s c a s1 Dm Dd H) as [_ [_ As]].
      assert (Mem : had_its_memory c a) by (left; exact As).
      exact (counters_rule h s w c a s1 U W Dd Dm En Pw Di Do
               (proj1 (after_step h s U W c a s1 (Af Bh BU) BU' Mem H)) H).
    + destruct (over_call r0 n0 m0 ad0 s c a s1 A H) as [_ [Four Du1]].
      destruct Four as [R [Us [Wr As]]].
      destruct A as [Dd _]. destruct Ct as [Di [Do Ad]].
      destruct (call_totals s c a s1 H) as [Ti To].
      destruct (call_counts s c a s1 Dd H) as [[As' _]|[Di1 [Do1 Ad1]]].
      { rewrite As in As'. discriminate As'. }
      rewrite Us in Di1. rewrite Wr in Do1. cbn [length] in Do1. cbn [rule].
      repeat apply conj; try assumption; [lia | lia |].
      rewrite Ad1. unfold dadler. rewrite Du1.
      replace (dout s1) with (dout s) by lia. exact Ad.
    + destruct A as [Dd Du]. destruct Ct as [Di [Do Ad]].
      destruct (dead_for_good s c Dd) as [a' [Hc [R [Us [Wr As]]]]].
      destruct (dead_counts s c a' s Dd Hc) as [_ [Ti [To Ta]]].
      rewrite Hc in H. apply some2 in H. destruct H as [<- <-]. cbn [rule].
      repeat apply conj; try assumption;
        [rewrite Ti; exact Di | rewrite To; exact Do | rewrite Ta; exact Ad].
  - destruct p as [|id have|h U W|r0 n0 m0 ad0|id0].
    + rewrite (gave_refused _ s dict granted A I) in H.
      inversion H; subst r asked s1. cbn [rule]. split; reflexivity.
    + exact (proj2 (asked_gave id have s dict granted r asked s1 A H)).
    + rewrite (gave_refused _ s dict granted A I) in H.
      inversion H; subst r asked s1. cbn [rule]. split; reflexivity.
    + rewrite (gave_refused _ s dict granted A I) in H.
      inversion H; subst r asked s1. cbn [rule]. split; reflexivity.
    + rewrite (gave_refused _ s dict granted A I) in H.
      inversion H; subst r asked s1. cbn [rule]. split; reflexivity.
Qed.

(** ** Over a run *)
Lemma bytes_next p d : phase_bytes p -> given_bytes d -> phase_bytes (next p d).
Proof.
  destruct d as [c a|dict granted r asked]; cbn [given_bytes]; intros Bp Bd.
  - assert (Bt : all_bytes (InflateStream.taken (c, a)))
      by (apply bytes_firstn; exact Bd).
    destruct p as [|id [h|]|h U W|r0 n0 m0 ad0|id0]; cbn [next phase_bytes] in *.
    + destruct (_ =? _)%Z; exact I.
    + unfold goes. destruct (is_over _); [exact I | split; [exact Bp | exact Bt]].
    + exact I.
    + unfold goes. destruct Bp as [Bh BU]. destruct (is_over _); [exact I|].
      split; [exact Bh|]. apply Forall_app. split; assumption.
    + exact I.
    + exact I.
  - destruct p as [|id [h|]|h U W|r0 n0 m0 ad0|id0]; cbn [next phase_bytes] in *;
      try exact Bp.
    + destruct (_ =? _)%Z; [apply Forall_app; split; assumption | exact Bp].
    + destruct (_ =? _)%Z; [destruct granted; [exact Bd | exact I] | exact I].
Qed.

Lemma runs_agree t : forall p s s',
  agrees p s -> druns s t s' -> agrees (fold_left next t p) s'.
Proof.
  induction t as [|d t IH]; intros p s s' A R;
    inversion R as [|s0 d0 s1 t0 s0' D R' E1 E2]; subst.
  - exact A.
  - cbn [fold_left]. exact (IH _ _ _ (step_agrees _ _ _ _ A D) R').
Qed.

Lemma runs_count t : forall p s s',
  agrees p s -> counts p s -> druns s t s' -> counts (fold_left next t p) s'.
Proof.
  induction t as [|d t IH]; intros p s s' A Ct R;
    inversion R as [|s0 d0 s1 t0 s0' D R' E1 E2]; subst.
  - exact Ct.
  - cbn [fold_left].
    exact (IH _ _ _ (step_agrees _ _ _ _ A D) (step_counts _ _ _ _ A Ct D) R').
Qed.

Lemma runs_bytes t : forall p,
  phase_bytes p -> (forall d, In d t -> given_bytes d) ->
  phase_bytes (fold_left next t p).
Proof.
  induction t as [|d t IH]; intros p Bp B; [exact Bp|].
  cbn [fold_left]. apply IH.
  - apply bytes_next; [exact Bp | apply B; left; reflexivity].
  - intros d' I'. apply B. right. exact I'.
Qed.

Lemma druns_app h : forall s rest s',
  druns s (h ++ rest) s' -> exists s1, druns s h s1 /\ druns s1 rest s'.
Proof.
  induction h as [|d h IH]; intros s rest s' R.
  - exists s. split; [apply druns_nil | exact R].
  - cbn [app] in R. inversion R as [|s0 d0 s1 t0 s0' D R' E1 E2]; subst.
    destruct (IH _ _ _ R') as [s2 [R1 R2]]. exists s2.
    split; [exact (druns_cons _ _ _ _ _ D R1) | exact R2].
Qed.

Lemma start_agrees : agrees Open (dstart InflateStream.Zlib_wrapped).
Proof.
  exists (ZHead [], zc0). split; [reflexivity|].
  split; [intros id E; discriminate E|].
  split; [exists []; cbn; repeat split; lia | intros _; split; reflexivity].
Qed.

(** ** While no dictionary is taken *)
Lemma none_taken_back p d : none_taken (next p d) -> none_taken p.
Proof.
  destruct p as [|id [h|]|h U W|r0 n0 m0 ad0|id0], d as [c a|dict granted r asked];
    cbn [next none_taken]; unfold goes; try tauto;
    try (destruct (is_over _); cbn [none_taken]; tauto).
  destruct (_ =? _)%Z; tauto.
Qed.

Lemma none_taken_fold t : forall p,
  none_taken (fold_left next t p) -> none_taken p.
Proof.
  induction t as [|d t IH]; intros p N; [exact N|].
  apply (none_taken_back p d). apply IH. exact N.
Qed.

(** A dictionary that is given and not taken leaves the function where
    it was. *)
Lemma gave_quiet p s dict granted r asked s1 :
  agrees p s -> none_taken (next p (Gave dict granted r asked)) ->
  set_dictionary s dict granted = Some (r, asked, s1) -> s1 = s.
Proof.
  intros A N H. destruct p as [|id [h|]|h U W|r0 n0 m0 ad0|id0].
  - rewrite (gave_refused _ s dict granted A I) in H. inversion H. reflexivity.
  - exfalso. cbn [next] in N. destruct (_ =? _)%Z; exact N.
  - cbn [next] in N. rewrite <- (update_1 dict) in N.
    destruct (Z.eqb_spec (update 1 dict) id) as [Eq|Ne].
    + exfalso. destruct granted; exact N.
    + destruct A as [Du [Dd _]].
      rewrite (a_wrong_dictionary s id zc0 None dict granted Du Dd Ne) in H.
      inversion H. reflexivity.
  - exfalso. exact N.
  - exfalso. exact N.
  - exfalso. exact N.
Qed.

Lemma calls_of_inflated c a h : calls_of (Inflated c a :: h) = (c, a) :: calls_of h.
Proof. reflexivity. Qed.

Lemma calls_of_gave dict granted r asked h :
  calls_of (Gave dict granted r asked :: h) = calls_of h.
Proof. reflexivity. Qed.

Lemma quiet_run h : forall p s s',
  agrees p s -> druns s h s' -> none_taken (fold_left next h p) ->
  drun s (map fst (calls_of h)) = Some (calls_of h).
Proof.
  induction h as [|d h IH]; intros p s s' A R N; [reflexivity|].
  inversion R as [|s0 d0 s1 t0 s0' D R' E1 E2]; subst. cbn [fold_left] in N.
  pose proof (step_agrees _ _ _ _ A D) as A1.
  destruct D as [s c a s1 H | s dict granted r asked s1 H].
  - rewrite calls_of_inflated. cbn [map fst drun].
    rewrite H, (IH _ _ _ A1 R' N). reflexivity.
  - pose proof (gave_quiet _ _ _ _ _ _ _ A (none_taken_fold _ _ N) H) as E.
    subst s1. rewrite calls_of_gave. exact (IH _ _ _ A1 R' N).
Qed.

(** ** The theorem

    Whatever is done to a zlib stream, calls of [inflate] and calls of
    [inflateSetDictionary] in any order, with any bytes, any room and
    any answers of the allocator: what the function answers is a run
    that meets the draft. *)
Theorem the_function_meets_the_draft t s :
  druns (dstart InflateStream.Zlib_wrapped) t s -> dmeets t.
Proof.
  intro R. split.
  - intros h d rest -> B.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 R2]].
    inversion R2 as [|s0 d0 s2 t0 s0' D R' E1 E2]; subst.
    pose proof (runs_agree _ _ _ _ start_agrees R1) as A.
    assert (Bh : forall d', In d' h -> given_bytes d')
      by (intros d' I'; apply B; apply in_or_app; left; exact I').
    assert (Bd : given_bytes d)
      by (apply B; apply in_or_app; right; left; reflexivity).
    pose proof (runs_count _ _ _ _ start_agrees start_counts R1) as Ct.
    exact (step_rule _ _ _ _ A Ct (runs_bytes h Open I Bh) Bd D).
  - intros h rest -> N. unfold stands in N.
    destruct (druns_app _ _ _ _ R) as [s1 [R1 _]].
    pose proof (quiet_run _ _ _ _ start_agrees R1 N) as Q.
    destruct (no_dictionary_set_meets InflateStream.Zlib_wrapped
                (map fst (calls_of h))) as [es [Q' [M _]]].
    rewrite Q in Q'. injection Q' as <-. exact M.
Qed.

(** ** The function always answers

    The theorem above is of the runs the function makes.  So that it
    is not empty: whatever was done to a zlib stream, with bytes, the
    function answers the next call of [inflate], and the next call of
    [inflateSetDictionary]. *)
Lemma check_part_answers (c : dshaped) got given room before :
  check_part ddata c got given room before <> None.
Proof.
  unfold check_part. destruct (fill 4 got given) as [got' n].
  destruct (length got' <? 4); [discriminate|].
  destruct (_ =? _)%Z; discriminate.
Qed.

Lemma dwrapped_answers h (w : dwrapped) U given room :
  all_bytes h -> body_of (zc h) w U -> dwrapped_call w given room <> None.
Proof.
  intros Bh [Tb [more [Dc [_ F]]]]. destruct w as [p c]. cbn [fst snd] in *.
  unfold dwrapped_call, wrapped_call.
  destruct p as [got|got|id| |got| |]; try contradiction.
  - unfold data_part. pose proof (always_answers h Bh c Tb given room Dc) as N.
    destruct (dcall c given room) as [[[[st c'] tk] rm]|];
      [|exfalso; apply N; reflexivity].
    destruct st; try discriminate. apply check_part_answers.
  - apply check_part_answers.
  - discriminate.
  - discriminate.
Qed.

Lemma live_answers s w c :
  ddead s = false -> enter (dunder s) = DWrapped w None ->
  dwrapped_call w (InflateStream.given c) (InflateStream.room c) <> None ->
  exists a s1, dwhole_call s c = Some (a, s1).
Proof.
  intros Dd En N. unfold dwhole_call. cbv zeta. rewrite Dd, En. unfold dstep.
  destruct (dwrapped_call w (InflateStream.given c) (InflateStream.room c))
    as [[[[stop w'] tk] rm]|]; [|exfalso; apply N; reflexivity].
  match goal with |- exists a s1, (if ?b then _ else _) = _ => destruct b end;
    eexists; eexists; reflexivity.
Qed.

(** Where calls of [inflate] alone leave the function. *)
Fixpoint dend (s : dwhole) (cs : list InflateStream.call) : option dwhole :=
  match cs with
  | [] => Some s
  | c :: rest =>
      match dwhole_call s c with
      | None => None
      | Some (_, s') => dend s' rest
      end
  end.

Lemma quiet_end h : forall p s s',
  agrees p s -> druns s h s' -> none_taken (fold_left next h p) ->
  dend s (map fst (calls_of h)) = Some s'.
Proof.
  induction h as [|d h IH]; intros p s s' A R N.
  { inversion R; subst. reflexivity. }
  inversion R as [|s0 d0 s1 t0 s0' D R' E1 E2]; subst. cbn [fold_left] in N.
  pose proof (step_agrees _ _ _ _ A D) as A1.
  destruct D as [s c a s1 H | s dict granted r asked s1 H].
  - rewrite calls_of_inflated. cbn [map fst dend]. rewrite H.
    exact (IH _ _ _ A1 R' N).
  - pose proof (gave_quiet _ _ _ _ _ _ _ A (none_taken_fold _ _ N) H) as E.
    subst s1. rewrite calls_of_gave. exact (IH _ _ _ A1 R' N).
Qed.

Lemma drun_last cs : forall s s' c,
  dend s cs = Some s' -> drun s (cs ++ [c]) <> None -> dwhole_call s' c <> None.
Proof.
  induction cs as [|c0 cs IH]; intros s s' c E N.
  - cbn [dend] in E. injection E as <-. intro Z. apply N.
    cbn [app drun]. rewrite Z. reflexivity.
  - cbn [dend] in E. cbn [app drun] in N.
    destruct (dwhole_call s c0) as [[a0 s0]|]; [|discriminate E].
    apply (IH s0 s' c E). intro Z. apply N. rewrite Z. reflexivity.
Qed.

Theorem every_call_answers t s c :
  druns (dstart InflateStream.Zlib_wrapped) t s ->
  (forall d, In d t -> given_bytes d) ->
  exists a s1, does s (Inflated c a) s1.
Proof.
  intros R B.
  enough (X : exists a s1, dwhole_call s c = Some (a, s1)).
  { destruct X as [a [s1 X]]. exists a, s1. apply does_inflate. exact X. }
  pose proof (runs_agree _ _ _ _ start_agrees R) as A.
  pose proof (runs_bytes t Open I B) as Bp.
  remember (fold_left next t Open) as p eqn:Ph.
  destruct p as [|id [h|]|h U W|r0 n0 m0 ad0|id0].
  - assert (N : none_taken (fold_left next t Open)) by (rewrite <- Ph; exact I).
    pose proof (quiet_end _ _ _ _ start_agrees R N) as E.
    destruct (no_dictionary_set_meets InflateStream.Zlib_wrapped
                (map fst (calls_of t) ++ [c])) as [es [Q _]].
    assert (X : dwhole_call s c <> None)
      by (apply (drun_last _ _ _ _ E); rewrite Q; discriminate).
    destruct (dwhole_call s c) as [[a s1]|];
      [eexists; eexists; reflexivity | contradiction].
  - destruct (asked_after id h s A) as [Af [_ En]]. destruct Af as [Dd _].
    apply (live_answers s _ c Dd En).
    exact (dwrapped_answers h _ [] _ _ Bp (the_body_starts h)).
  - destruct A as [Du [Dd _]].
    destruct (asks_again s id zc0 c Du Dd) as [a [s1 [Hc _]]].
    exists a, s1. exact Hc.
  - destruct A as [Dd [_ [_ Af]]]. destruct Bp as [Bh BU].
    destruct (Af Bh BU) as [_ [w [En [Wc _]]]].
    apply (live_answers s w c Dd En). apply (dwrapped_answers h w U _ _ Bh).
    exact (body_calls _ _ _ _ _ Wc (the_body_starts h)).
  - destruct A as [Dd [_ [w [Du Pl]]]].
    assert (En : enter (dunder s) = DWrapped w None)
      by (rewrite Du; apply enter_none).
    apply (live_answers s w c Dd En). destruct w as [pl cw]. cbn [fst] in Pl.
    unfold dwrapped_call, wrapped_call.
    destruct Pl as [[_ ->]|[_ ->]]; discriminate.
  - destruct A as [Dd _]. destruct (dead_for_good s c Dd) as [a [Hc _]].
    exists a, s. exact Hc.
Qed.

Lemma wrapped_takes_or_refuses s w have dict granted :
  dunder s = DWrapped w have ->
  exists r asked s1, set_dictionary s dict granted = Some (r, asked, s1).
Proof.
  intro Du. unfold set_dictionary. rewrite Du. destruct w as [p c].
  destruct p as [got|got|id| |got| |];
    try (eexists; eexists; eexists; reflexivity).
  destruct (ddead s); [eexists; eexists; eexists; reflexivity|].
  destruct (update 1 dict =? id)%Z; [|eexists; eexists; eexists; reflexivity].
  match goal with |- exists r asked s1, Some ?x = _ =>
    destruct x as [[r asked] s1] end.
  eexists; eexists; eexists; reflexivity.
Qed.

Theorem every_dictionary_is_answered t s dict granted :
  druns (dstart InflateStream.Zlib_wrapped) t s ->
  exists r asked s1, does s (Gave dict granted r asked) s1.
Proof.
  intro R. pose proof (runs_agree _ _ _ _ start_agrees R) as A.
  assert (X : exists w have, dunder s = DWrapped w have).
  { destruct (fold_left next t Open) as [|id have|h U W|r0 n0 m0 ad0|id0].
    - destruct A as [w [Du _]]. eexists; eexists; exact Du.
    - destruct A as [Du _]. eexists; eexists; exact Du.
    - destruct A as [_ [_ [[w [Du _]] _]]]. eexists; eexists; exact Du.
    - destruct A as [_ [_ [w [Du _]]]]. eexists; eexists; exact Du.
    - destruct A as [_ Du]. eexists; eexists; exact Du. }
  destruct X as [w [have Du]].
  destruct (wrapped_takes_or_refuses s w have dict granted Du)
    as [r [asked [s1 H]]].
  exists r, asked, s1. apply does_give. exact H.
Qed.
