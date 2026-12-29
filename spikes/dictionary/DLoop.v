(** * A caller's loop with a dictionary, from the drafts alone

    Written in the night of 2026-12-28, while the owner was away.  Seen
    by no review.

    The two drafts for a dictionary, [DObligations.v] and
    [DRawObligations.v], each list "that a caller's loop ends" under
    what they do not say.  This file asks whether what they do say is
    enough for it, as [InflateLoop.v] asked of the text without a
    dictionary.  For a stream it is.  There is no decoder here: only
    the two drafts, the text without a dictionary for the calls before
    a request, and the loop of [InflateLoop.v].

    The caller.  For a zlib stream it calls [inflate] until a call
    returns other than [Z_OK]; gives the dictionary, and is granted the
    window; and calls [inflate] on the rest of the input until a call
    returns other than [Z_OK].  For a raw stream it gives the
    dictionary before the first call.  Each loop is that of
    [InflateLoop.follows]: input from where the calls left off, some
    while any is left, room for a byte, and no [Z_FINISH].

    What is proven, of input that begins with a stream of [N] bytes
    which with the dictionary stands for [M] bytes of data.
    - [asks_at_the_sixth]: the first loop stops within six calls, at a
      call that asks for the dictionary, with the six bytes of the
      header used and nothing written.
    - [loop_with_dictionary]: the dictionary is taken; the second loop
      makes at most [N - 6 + M + 1] calls; and when it stops it has
      returned [Z_STREAM_END], written exactly the data, and used
      exactly the rest of the stream.  So [N + M + 1] calls of
      [inflate] in all, as without a dictionary.
    - [raw_loop_with_dictionary]: the same of a raw stream, in at most
      [N + M + 1] calls.

    One argument serves both.  [common] is what both drafts say of a
    call after a dictionary, as far as the loop needs it, and
    [loop_calls] and [loop_ends] are proven from it.

    What this does not show.
    - Anything of other input.  The drafts bound nothing that is
      written, so they give no bound on the calls.  [DCaller.v] has one
      of the function.
    - That a next call can always be made.  That too is of the
      function.
    - Anything of a dictionary given at another time, of a caller that
      waits for more input to arrive, or of [Z_FINISH].
    - That the drafts are right.  They are drafts, and the owner has
      not read them. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Adler32 Deflate DeflateDecode
  DeflateZlib ZlibStream.
Require InflateStream InflateLoop Headers CaseFacts.
Require Import DHistory DStream DAsBlocks DObligations DRawObligations.
Import ListNotations.
Import InflateStream.
Module L := InflateLoop.
Module Hd := Headers.

(** The calls of [inflate] of a loop, as things done to a stream. *)
Definition inflated (t : list event) : list did :=
  map (fun e => Inflated (fst e) (snd e)) t.

Lemma inflated_app a b : inflated (a ++ b) = inflated a ++ inflated b.
Proof. apply map_app. Qed.

(** ** A stream after a dictionary is one stream at most *)
Lemma body_at_start_unique d bytes n n' data data' :
  all_bytes d -> all_bytes bytes -> n <= length bytes -> n' <= length bytes ->
  body_after d (firstn n bytes) data -> body_after d (firstn n' bytes) data' ->
  n = n' /\ data = data'.
Proof.
  intros Ad Ab Hn Hn' (c & tr & E & A & At & Lt & _) (c' & tr' & E' & A' & At' & Lt' & _).
  assert (S : bytes = c ++ (tr ++ skipn n bytes)).
  { rewrite app_assoc, <- E. symmetry. apply firstn_skipn. }
  assert (S' : bytes = c' ++ (tr' ++ skipn n' bytes)).
  { rewrite app_assoc, <- E'. symmetry. apply firstn_skipn. }
  assert (Am : all_bytes (tr ++ skipn n bytes)).
  { apply Forall_app. split; [exact At | now apply L.all_bytes_skipn]. }
  assert (Am' : all_bytes (tr' ++ skipn n' bytes)).
  { apply Forall_app. split; [exact At' | now apply L.all_bytes_skipn]. }
  pose proof (after_decoded_more d c data _ Ad Am A) as D.
  pose proof (after_decoded_more d c' data' _ Ad Am' A') as D'.
  rewrite <- app_assoc, <- S in D. rewrite <- app_assoc, <- S' in D'.
  rewrite D in D'. injection D' as Ed El.
  apply app_inv_head in Ed. rewrite !length_app in El.
  apply (f_equal (@length Z)) in E, E'.
  rewrite length_firstn, length_app in E, E'. split; [lia | exact Ed].
Qed.

(** A stream after a dictionary holds all its Deflate data. *)
Lemma body_is_data d bytes data :
  body_after d bytes data -> exists after, data_after d bytes data after.
Proof.
  intros (c & tr & E & A & At & _). exists tr, c. split; [exact E | split; [exact A | exact At]].
Qed.

(** ** What the loop needs of a call

    [stream bytes data]: the bytes after the dictionary are a whole
    stream that stands for the data.  [common stream U0 W0 c a] is what
    both drafts say of a call of [inflate] after a dictionary, where
    the calls since have used [U0] and written [W0]. *)
Section Loop.

Variable stream : list Z -> list Z -> Prop.

Definition common (U0 W0 : list Z) (c : call) (a : answer) : Prop :=
  let U := U0 ++ taken (c, a) in
  let W := W0 ++ written a in
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR \/
   ret a = Z_STREAM_END \/ ret a = Z_DATA_ERROR) /\
  used a <= length (given c) /\
  (forall more data, stream (U ++ more) data -> exists rest, data = W ++ rest) /\
  (ret a = Z_STREAM_END -> stream U W) /\
  (ret a = Z_DATA_ERROR -> forall more data, ~ stream (U ++ more) data) /\
  (forall n data, n <= length U -> stream (firstn n U) data -> n = length U) /\
  match how c with
  | Finish => ret a <> Z_OK
  | No_flush | Sync_flush =>
      (ret a = Z_OK -> 0 < used a \/ written a <> []) /\
      (ret a = Z_BUF_ERROR -> used a = 0 /\ written a = [])
  end /\
  (ret a = Z_OK \/ ret a = Z_BUF_ERROR ->
     used a = length (given c) \/ length (written a) = room c) /\
  (forall rest extra data, given c = rest ++ extra ->
     stream (U0 ++ rest) data ->
     length data <= length W0 + room c ->
     ret a = Z_STREAM_END /\ used a = length rest /\ W = data) /\
  (forall data, stream U0 data -> W0 <> data -> 0 < room c -> written a <> []).

(** Every call of [t] that follows calls which each returned [Z_OK] is
    such a call. *)
Definition all_common (t : list event) : Prop :=
  forall hs e rest, t = hs ++ e :: rest ->
    (forall e', In e' hs -> ret (snd e') = Z_OK) ->
    common (all_used hs) (all_written hs) (fst e) (snd e).

Ltac common_rule H :=
  unfold common in H; cbv zeta in H;
  destruct H as (D2 & D3 & D6 & D7 & D8 & D9 & D10 & D13 & D14 & D17).

Variable inp : list Z.

(** Each call of the loop is such a call. *)
Lemma in_common t hs e rest :
  all_common t -> L.follows inp t -> t = hs ++ e :: rest ->
  common (all_used hs) (all_written hs) (fst e) (snd e).
Proof.
  intros M F E. apply (M hs e rest E). subst t.
  destruct (F hs e rest eq_refl) as (_ & _ & _ & _ & _ & Ok). exact Ok.
Qed.

(** Calls that each returned [Z_OK] each used or wrote a byte. *)
Lemma ok_calls_work t :
  all_common t -> L.follows inp t ->
  forall hs rest, t = hs ++ rest ->
    (forall e, In e hs -> ret (snd e) = Z_OK) ->
    length hs <= length (all_used hs) + length (all_written hs).
Proof.
  intros M F hs. induction hs as [|e hs IH] using rev_ind; intros rest E Ok;
    [cbn; lia|].
  assert (E' : t = hs ++ e :: rest) by (now rewrite E, <- app_assoc).
  specialize (IH (e :: rest) E'
                (fun e' I => Ok e' (in_or_app _ _ _ (or_introl I)))).
  pose proof (in_common t hs e rest M F E') as R.
  destruct (F hs e rest E') as (_ & _ & _ & Hf & _).
  assert (Oe : ret (snd e) = Z_OK) by (apply Ok, in_or_app; right; now left).
  rewrite L.all_used_snoc, L.all_written_snoc, !length_app. cbn [length].
  destruct e as [c a]. cbn [fst snd] in *. common_rule R.
  unfold taken. cbn [fst snd]. rewrite length_firstn.
  destruct (how c); [| |contradiction];
    destruct D10 as [W _]; destruct (W Oe) as [U | U];
    try lia; destruct (written a); try contradiction; cbn [length]; lia.
Qed.

(** ** The input begins with a stream

    Of [N] bytes, which stands for [data]; and a stream at the start of
    some bytes is the only one there. *)
Section TheStream.

Variables (N : nat) (data : list Z).
Hypothesis Hbytes : all_bytes inp.
Hypothesis HN : N <= length inp.
Hypothesis Hstream : stream (firstn N inp) data.
Hypothesis Hunique : forall bytes n n' d d',
  all_bytes bytes -> n <= length bytes -> n' <= length bytes ->
  stream (firstn n bytes) d -> stream (firstn n' bytes) d' ->
  n = n' /\ d = d'.

(** After any call of the loop, no more than the stream has been used,
    and what is written is the beginning of its data. *)
Lemma within_the_stream t hs e rest :
  all_common t -> L.follows inp t -> t = hs ++ e :: rest ->
  exists more rest',
    firstn N inp = all_used (hs ++ [e]) ++ more /\
    data = all_written (hs ++ [e]) ++ rest'.
Proof.
  intros M F E. pose proof (in_common t hs e rest M F E) as R. subst t.
  assert (F' : L.follows inp (hs ++ [e])).
  { apply (L.follows_front _ _ rest). now rewrite <- app_assoc. }
  destruct (L.used_is_beginning _ _ F') as (r & Hr).
  rewrite L.all_used_snoc, L.all_written_snoc in *.
  destruct e as [c a]. cbn [fst snd] in *. common_rule R.
  set (I := all_used hs ++ taken (c, a)) in *.
  assert (Hle : length I <= N).
  { destruct (Nat.le_gt_cases (length I) N) as [H | H]; [exact H|].
    exfalso. assert (N = length I); [|lia].
    apply (D9 N data); [lia|].
    replace (firstn N I) with (firstn N inp); [exact Hstream|].
    rewrite Hr, firstn_app.
    replace (N - length I) with 0 by lia. simpl. now rewrite app_nil_r. }
  assert (Hfirst : firstn N inp = I ++ firstn (N - length I) r).
  { rewrite Hr at 1. rewrite firstn_app. f_equal. now apply firstn_all2. }
  exists (firstn (N - length I) r).
  pose proof Hstream as S. rewrite Hfirst in S.
  destruct (D6 _ _ S) as (rest' & Hrest). now exists rest'.
Qed.

(** *** The loop makes at most N + M + 1 calls *)
Theorem loop_calls t :
  all_common t -> L.follows inp t ->
  length t <= N + length data + 1.
Proof.
  intros M F. destruct t as [|e t] using rev_ind; [cbn; lia|]. clear IHt.
  rewrite length_app. cbn [length].
  assert (Ok : forall e', In e' t -> ret (snd e') = Z_OK)
    by (destruct (F t e [] eq_refl) as (_ & _ & _ & _ & _ & H); exact H).
  pose proof (ok_calls_work _ M F t [e] eq_refl Ok) as W.
  destruct t as [|e' t] using rev_ind; [cbn; lia|]. clear IHt.
  destruct (within_the_stream _ t e' [e] M F) as (more & rest & HI & HO);
    [now rewrite <- app_assoc|].
  apply (f_equal (@length Z)) in HI, HO.
  rewrite length_app in HI, HO. rewrite firstn_length_le in HI by exact HN.
  lia.
Qed.

(** *** And when it stops, it has the stream's data and no more *)
Theorem loop_ends hs e :
  all_common (hs ++ [e]) -> L.follows inp (hs ++ [e]) ->
  ret (snd e) <> Z_OK ->
  ret (snd e) = Z_STREAM_END /\
  all_written (hs ++ [e]) = data /\
  all_used (hs ++ [e]) = firstn N inp.
Proof.
  intros M F Stop.
  destruct (within_the_stream _ hs e [] M F eq_refl) as (more & rest & HI & HO).
  destruct (L.used_is_beginning _ _ F) as (r & Hr).
  pose proof (in_common _ hs e [] M F eq_refl) as R.
  destruct (F hs e [] eq_refl) as (_ & Hsome & Hroom & Hflush & _ & Ok).
  rewrite L.all_used_snoc, L.all_written_snoc in *.
  destruct e as [c a]. cbn [fst snd] in *. common_rule R.
  set (U := all_used hs ++ taken (c, a)) in *.
  set (W := all_written hs ++ written a) in *.
  assert (End : ret a = Z_STREAM_END).
  { destruct D2 as [H | [H | [H | H]]]; [contradiction | | exact H |].
    - (* Z_BUF_ERROR *)
      exfalso.
      assert (Nothing : used a = 0 /\ written a = []).
      { destruct (how c); [| |contradiction]; destruct D10 as [_ B]; exact (B H). }
      destruct Nothing as [U0 W0].
      assert (Hg : given c = []).
      { destruct (D13 (or_intror H)) as [X | X].
        - rewrite U0 in X. now destruct (given c).
        - rewrite W0 in X. cbn in X. lia. }
      specialize (Hsome Hg).
      assert (EU : U = all_used hs).
      { unfold U, taken. cbn [fst snd]. rewrite U0. cbn. apply app_nil_r. }
      assert (EW : W = all_written hs) by (unfold W; rewrite W0; apply app_nil_r).
      assert (Lr : r = []).
      { apply (f_equal (@length Z)) in Hr. rewrite length_app, EU in Hr.
        destruct r; [reflexivity | cbn in Hr; lia]. }
      subst r. rewrite app_nil_r in Hr.
      assert (LU : length U <= N).
      { apply (f_equal (@length Z)) in HI.
        rewrite length_app, firstn_length_le in HI by exact HN. lia. }
      assert (EN : firstn N inp = U).
      { rewrite Hr. apply firstn_all2. rewrite <- Hr, EU in *. lia. }
      pose proof Hstream as S. rewrite EN, EU in S.
      destruct (list_eq_dec Z.eq_dec (all_written hs) data) as [Ed | Nd].
      + destruct (D14 [] [] data) as (X & _).
        * now rewrite Hg.
        * now rewrite app_nil_r.
        * rewrite Ed. lia.
        * rewrite H in X. discriminate.
      + now apply (D17 data S Nd Hroom).
    - (* Z_DATA_ERROR *)
      exfalso. apply (D8 H more data). rewrite <- HI. exact Hstream. }
  split; [exact End|].
  pose proof (D7 End) as Wh.
  assert (LU : length U <= length inp) by (rewrite Hr, length_app; lia).
  assert (FU : firstn (length U) inp = U).
  { rewrite Hr. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn.
    apply app_nil_r. }
  rewrite <- FU in Wh.
  destruct (Hunique inp N (length U) data W Hbytes HN LU Hstream Wh)
    as (EN & Ed).
  split; [now symmetry|]. now rewrite EN.
Qed.

End TheStream.

End Loop.

(** ** A zlib stream, after its dictionary is taken *)
Section AfterDictionary.

Variables (pre : list did) (id : Z) (h : list Z).
Hypothesis Hpre : stands pre = Asked id (Some h).
Hypothesis Hprebytes : forall d, In d pre -> given_bytes d.

(** Where the stream stands after calls that each returned [Z_OK]. *)
Lemma stands_after t :
  (forall e, In e t -> ret (snd e) = Z_OK) ->
  stands (pre ++ inflated t)
  = match t with
    | [] => Asked id (Some h)
    | _ => Going h (all_used t) (all_written t)
    end.
Proof.
  induction t as [|e t IH] using rev_ind; intro Ok.
  - cbn. now rewrite app_nil_r.
  - assert (Ok' : forall e', In e' t -> ret (snd e') = Z_OK)
      by (intros e' I; apply Ok, in_or_app; now left).
    specialize (IH Ok').
    assert (Oe : ret (snd e) = Z_OK) by (apply Ok, in_or_app; right; now left).
    rewrite inflated_app, app_assoc. unfold stands in *.
    rewrite fold_left_app. rewrite IH. cbn [inflated map fold_left].
    rewrite L.all_used_snoc, L.all_written_snoc.
    destruct e as [c a]. cbn [fst snd] in *.
    assert (No : is_over (ret a) = false) by (rewrite Oe; reflexivity).
    destruct t as [|e0 t0].
    + cbn [next app]. unfold goes. rewrite No. reflexivity.
    + destruct (e0 :: t0 ++ [(c, a)]) eqn:Z;
        [destruct t0; discriminate|].
      cbn [next]. unfold goes. rewrite No. reflexivity.
Qed.

(** The calls of [inflate] after the dictionary, given bytes, are such
    as the loop needs. *)
Lemma zlib_common t :
  (forall e, In e t -> all_bytes (given (fst e))) ->
  dmeets (pre ++ inflated t) -> all_common (body_after h) t.
Proof.
  intros Bt [M _] hs e rest -> Ok.
  specialize (M (pre ++ inflated hs) (Inflated (fst e) (snd e)) (inflated rest)).
  rewrite inflated_app, <- app_assoc in M. specialize (M eq_refl).
  assert (G : forall d', In d' ((pre ++ inflated hs) ++ [Inflated (fst e) (snd e)]) ->
                         given_bytes d').
  { intros d' I. apply in_app_or in I. destruct I as [I | [<- | []]].
    - apply in_app_or in I. destruct I as [I | I]; [now apply Hprebytes|].
      apply in_map_iff in I. destruct I as (e' & <- & I). cbn.
      apply Bt. apply in_or_app. now left.
    - cbn. apply Bt. apply in_or_app. right. now left. }
  specialize (M G). rewrite (stands_after hs Ok) in M.
  assert (R : in_the_data h (all_used hs) (all_written hs) (fst e) (snd e))
    by (destruct hs as [|e0 hs0]; cbn [rule] in M; exact (proj1 M)).
  unfold in_the_data in R. cbv zeta in R.
  destruct R as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 &
                 D12 & D13 & D14 & D15 & D16 & D17 & D18).
  unfold common. cbv zeta.
  split; [exact D2|]. split; [exact D3|]. split; [exact D6|].
  split; [exact D7|]. split; [exact D8|]. split; [exact D9|].
  split; [exact D10|]. split; [exact D13|]. split; [exact D14|].
  intros data S Nd Hroom. destruct (body_is_data _ _ _ S) as (after & Da).
  exact (D17 data after Da Nd Hroom).
Qed.

Variables (inp : list Z) (N : nat) (data : list Z).
Hypothesis Hh : all_bytes h.
Hypothesis Hbytes : all_bytes inp.
Hypothesis HN : N <= length inp.
Hypothesis Hstream : body_after h (firstn N inp) data.

(** **The loop makes at most N + M + 1 calls.** *)
Theorem loop_calls_after t :
  dmeets (pre ++ inflated t) -> L.follows inp t ->
  length t <= N + length data + 1.
Proof.
  intros M F.
  exact (loop_calls (body_after h) inp N data HN Hstream t
           (zlib_common t (L.follows_bytes inp t Hbytes F) M) F).
Qed.

(** **And when it stops, it has the stream's data and no more.** *)
Theorem loop_ends_after hs e :
  dmeets (pre ++ inflated (hs ++ [e])) -> L.follows inp (hs ++ [e]) ->
  ret (snd e) <> Z_OK ->
  ret (snd e) = Z_STREAM_END /\
  all_written (hs ++ [e]) = data /\
  all_used (hs ++ [e]) = firstn N inp.
Proof.
  intros M F Stop.
  exact (loop_ends (body_after h) inp N data Hbytes HN Hstream
           (fun bytes n n' d d' => body_at_start_unique h bytes n n' d d' Hh)
           hs e (zlib_common _ (L.follows_bytes inp _ Hbytes F) M) F Stop).
Qed.

End AfterDictionary.

(** ** From the first byte: the loop as far as the request *)

(** The calls of [inflate] of such things done are the calls. *)
Lemma calls_of_all_inflated t : calls_of (inflated t) = t.
Proof.
  induction t as [|[c a] t IH]; [reflexivity|].
  unfold calls_of, inflated in *. cbn [map flat_map app fst snd].
  now rewrite IH.
Qed.

Lemma stands_snoc t d : stands (t ++ [d]) = next (stands t) d.
Proof. unfold stands. now rewrite fold_left_app. Qed.

(** While every call has returned [Z_OK], no dictionary is asked for. *)
Lemma stands_open t :
  (forall e, In e t -> ret (snd e) = Z_OK) -> stands (inflated t) = Open.
Proof.
  induction t as [|e t IH] using rev_ind; intro Ok; [reflexivity|].
  rewrite inflated_app. cbn [inflated map]. rewrite stands_snoc.
  change (map (fun e0 => Inflated (fst e0) (snd e0)) t) with (inflated t).
  rewrite IH by (intros e' I; apply Ok, in_or_app; now left).
  cbn [next]. rewrite (Ok e) by (apply in_or_app; right; now left).
  reflexivity.
Qed.

Section FromTheStart.

Variables (inp : list Z) (id : Z).
Hypothesis Hbytes : all_bytes inp.
Hypothesis Hnames : names_dictionary (firstn 6 inp) id.

(** The input has the six bytes of the header. *)
Lemma six : 6 <= length inp.
Proof. exact (CaseFacts.dictionary_needs_six _ _ Hnames). Qed.

(** While every call has returned [Z_OK], fewer than six bytes have
    been given, all of them used, and each call was given one at
    least. *)
Lemma before_six t :
  L.steps Zlib_wrapped t -> L.follows inp t ->
  forall h rest, t = h ++ rest ->
    (forall e, In e h -> ret (snd e) = Z_OK) ->
    length (Hd.all_given h) < 6 /\ all_used h = Hd.all_given h /\
    length h <= length (Hd.all_given h).
Proof.
  intros Hs Hf. induction h as [|x h IH] using rev_ind; intros rest Ht Ok.
  - cbn. split; [lia|]. split; [reflexivity | lia].
  - assert (Ht' : t = h ++ x :: rest) by (now rewrite Ht, <- app_assoc).
    destruct (IH (x :: rest) Ht'
                (fun e' I => Ok e' (in_or_app _ _ _ (or_introl I))))
      as (Lh & Uh & Ch).
    destruct (Hf h x rest Ht') as ((n & Hg) & Hsome & _).
    assert (Fh : L.follows inp h)
      by (apply (L.follows_front _ _ (x :: rest)); now rewrite <- Ht').
    destruct (L.used_is_beginning _ _ Fh) as (r & Hr).
    rewrite Hr in Hg. rewrite skipn_app, skipn_all, Nat.sub_diag in Hg.
    cbn [skipn app] in Hg.
    assert (Einp : inp = Hd.all_given (h ++ [x]) ++ skipn n r).
    { rewrite Hd.all_given_snoc, Hg, <- app_assoc, firstn_skipn, <- Uh.
      exact Hr. }
    assert (Hlen : length (Hd.all_given (h ++ [x])) < 6).
    { destruct (Nat.lt_ge_cases (length (Hd.all_given (h ++ [x]))) 6)
        as [L6 | G6]; [exact L6 | exfalso].
      assert (Hd' : names_dictionary (firstn 6 (Hd.all_given (h ++ [x]))) id).
      { replace (firstn 6 (Hd.all_given (h ++ [x]))) with (firstn 6 inp);
          [exact Hnames|].
        rewrite Einp at 1. rewrite firstn_app.
        replace (6 - length (Hd.all_given (h ++ [x]))) with 0 by lia.
        now rewrite firstn_O, app_nil_r. }
      destruct (Hd.dictionary_in_pieces t h x rest id Hs Ht' Hd' Lh) as (R & _).
      rewrite (Ok x) in R by (apply in_or_app; right; now left).
      discriminate. }
    split; [exact Hlen|].
    destruct (Hd.part_of_header_calls t inp id Hs Hnames (h ++ [x]) rest
                (skipn n r) Ht Einp Hlen) as (Hu & _).
    split; [exact Hu|].
    rewrite Hd.all_given_snoc, !length_app. cbn [length].
    destruct (given (fst x)) as [|g gs] eqn:Eg; [|cbn [length]; lia].
    exfalso. specialize (Hsome eq_refl). pose proof six. rewrite Uh in Hsome. lia.
Qed.

(** **The loop stops at the request,** within six calls, with the six
    bytes of the header used and nothing written. *)
Theorem asks_at_the_sixth h e :
  meets Zlib_wrapped (h ++ [e]) -> L.follows inp (h ++ [e]) ->
  ret (snd e) <> Z_OK ->
  ret (snd e) = Z_NEED_DICT /\ adler (snd e) = id /\
  all_used (h ++ [e]) = firstn 6 inp /\ all_written (h ++ [e]) = [] /\
  asked (snd e) = false /\ length (h ++ [e]) <= 6.
Proof.
  intros Hm Hf Stop. pose proof (L.meets_steps _ _ _ Hbytes Hf Hm) as Hs.
  destruct (Hf h e [] eq_refl) as ((n & Hg) & Hsome & _ & Hflush & _ & Ok).
  destruct (before_six _ Hs Hf h [e] eq_refl Ok) as (Lh & Uh & Ch).
  assert (Fh : L.follows inp h) by (exact (L.follows_front _ _ _ Hf)).
  destruct (L.used_is_beginning _ _ Fh) as (r & Hr).
  rewrite Hr in Hg. rewrite skipn_app, skipn_all, Nat.sub_diag in Hg.
  cbn [skipn app] in Hg.
  assert (Einp : inp = Hd.all_given (h ++ [e]) ++ skipn n r).
  { rewrite Hd.all_given_snoc, Hg, <- app_assoc, firstn_skipn, <- Uh.
    exact Hr. }
  destruct (Nat.lt_ge_cases (length (Hd.all_given (h ++ [e]))) 6)
    as [L6 | G6].
  - (* still part of the header: it could only have gone on *)
    exfalso. destruct (Hs h e [] eq_refl) as (Hn & Ha).
    assert (Hnf : forall e', In e' h -> ~ final (ret (snd e'))).
    { intros e' I. rewrite (Ok e' I).
      unfold final, Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_MEM_ERROR, Z_NEED_DICT.
      lia. }
    destruct (Ha Hnf) as (_ & _ & H20 & _).
    destruct (proj1 (H20 eq_refl)) as (_ & _ & _ & Hret).
    { rewrite Uh, <- Hd.all_given_snoc.
      exact (Hd.front_is_part inp _ _ id Hnames Einp L6). }
    destruct Hret as [R | R]; [contradiction|].
    destruct (L.buf_error_nothing_to_do _ h e Hn Hflush R) as (_ & [Eg | Ez]).
    + specialize (Hsome Eg). pose proof six. rewrite Uh in Hsome. lia.
    + destruct (Hf h e [] eq_refl) as (_ & _ & Hroom & _). lia.
  - assert (Hd' : names_dictionary (firstn 6 (Hd.all_given (h ++ [e]))) id).
    { replace (firstn 6 (Hd.all_given (h ++ [e]))) with (firstn 6 inp);
        [exact Hnames|].
      rewrite Einp at 1. rewrite firstn_app.
      replace (6 - length (Hd.all_given (h ++ [e]))) with 0 by lia.
      now rewrite firstn_O, app_nil_r. }
    destruct (Hd.dictionary_in_pieces _ h e [] id Hs eq_refl Hd' Lh)
      as (R & A & HI & HO & Hask).
    split; [exact R|]. split; [exact A|].
    split; [|split; [exact HO|split; [exact Hask|]]].
    + destruct (L.used_is_beginning _ _ Hf) as (r2 & Hr2).
      rewrite Hr2. rewrite firstn_app, HI, Nat.sub_diag, firstn_O, app_nil_r.
      symmetry. apply firstn_all2. lia.
    + rewrite length_app. cbn [length]. lia.
Qed.

End FromTheStart.

(** ** The whole loop of a caller with the dictionary in hand

    The caller calls [inflate] on the input until a call returns other
    than [Z_OK]; gives the dictionary, and is granted the window; and
    calls [inflate] on what is left of the input until a call returns
    other than [Z_OK].

    The input begins with a zlib stream of [N] bytes that names the
    dictionary and with it stands for [data]. *)
Theorem loop_with_dictionary inp N dict data h1 e1 r asked t2 :
  all_bytes inp -> all_bytes dict -> N <= length inp ->
  zlib_stream_after dict (firstn N inp) data ->
  L.follows inp (h1 ++ [e1]) -> ret (snd e1) <> Z_OK ->
  L.follows (skipn 6 inp) t2 ->
  dmeets (inflated (h1 ++ [e1]) ++ Gave dict true r asked :: inflated t2) ->
  (** the request, within six calls *)
  ret (snd e1) = Z_NEED_DICT /\ adler (snd e1) = adler32 dict /\
  all_used (h1 ++ [e1]) = firstn 6 inp /\ all_written (h1 ++ [e1]) = [] /\
  length (h1 ++ [e1]) <= 6 /\
  (** the dictionary is taken *)
  r = Z_OK /\ asked = true /\
  (** the calls after it *)
  length t2 <= (N - 6) + length data + 1 /\
  (forall h2 e2, t2 = h2 ++ [e2] -> ret (snd e2) <> Z_OK ->
     ret (snd e2) = Z_STREAM_END /\ all_written t2 = data /\
     all_used (h1 ++ [e1]) ++ all_used t2 = firstn N inp).
Proof.
  intros Hbytes Hdict HN St F1 Stop F2 M.
  pose proof (stream_after_names _ _ _ St) as Nm.
  assert (N6 : 6 <= N).
  { destruct St as (cmf & flg & dictid & rest & E & _ & _ & Ld & _).
    apply (f_equal (@length Z)) in E.
    rewrite length_firstn, !length_app in E. cbn [length] in E. lia. }
  assert (Hnames : names_dictionary (firstn 6 inp) (adler32 dict)).
  { destruct Nm as (cmf & flg & dictid & rest & E & Hh & Bd & Ld & Md).
    exists cmf, flg, dictid, []. split; [|exact (conj Hh (conj Bd (conj Ld Md)))].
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
  assert (Ok1 : forall e, In e h1 -> ret (snd e) = Z_OK)
    by (destruct (F1 h1 e1 [] eq_refl) as (_ & _ & _ & _ & _ & X); exact X).
  (* the calls before the request meet the obligations with no dictionary *)
  assert (S1 : none_taken (stands (inflated (h1 ++ [e1])))).
  { rewrite inflated_app. cbn [inflated map]. rewrite stands_snoc.
    change (map (fun e0 => Inflated (fst e0) (snd e0)) h1) with (inflated h1).
    rewrite (stands_open h1 Ok1). cbn [next].
    now destruct (ret (snd e1) =? Z_NEED_DICT)%Z. }
  pose proof (proj2 M (inflated (h1 ++ [e1])) _ eq_refl S1) as M1.
  rewrite calls_of_all_inflated in M1.
  destruct (asks_at_the_sixth inp (adler32 dict) Hbytes Hnames h1 e1 M1 F1 Stop)
    as (R1 & A1 & U1 & W1 & _ & C1).
  split; [exact R1|]. split; [exact A1|]. split; [exact U1|].
  split; [exact W1|]. split; [exact C1|].
  assert (P1 : stands (inflated (h1 ++ [e1])) = Asked (adler32 dict) None).
  { rewrite inflated_app. cbn [inflated map]. rewrite stands_snoc.
    change (map (fun e0 => Inflated (fst e0) (snd e0)) h1) with (inflated h1).
    rewrite (stands_open h1 Ok1). cbn [next]. rewrite R1, A1. reflexivity. }
  assert (B1 : forall d, In d (inflated (h1 ++ [e1])) -> given_bytes d).
  { intros d I. apply in_map_iff in I. destruct I as (e' & <- & I). cbn.
    exact (L.follows_bytes inp _ Hbytes F1 e' I). }
  (* the dictionary *)
  pose proof (proj1 M (inflated (h1 ++ [e1])) (Gave dict true r asked)
                (inflated t2) eq_refl) as G.
  rewrite P1 in G. cbn [rule] in G. rewrite Z.eqb_refl in G.
  destruct G as (Ga & Gr).
  { intros d I. apply in_app_or in I. destruct I as [I | [<- | []]];
      [now apply B1 | exact Hdict]. }
  subst asked. cbn in Gr. subst r.
  split; [reflexivity|]. split; [reflexivity|].
  (* the calls after *)
  set (pre := inflated (h1 ++ [e1]) ++ [Gave dict true Z_OK true]).
  assert (Ppre : stands pre = Asked (adler32 dict) (Some dict)).
  { unfold pre. rewrite stands_snoc, P1. cbn [next]. now rewrite Z.eqb_refl. }
  assert (Bpre : forall d, In d pre -> given_bytes d).
  { intros d I. apply in_app_or in I. destruct I as [I | [<- | []]];
      [now apply B1 | exact Hdict]. }
  assert (Mpre : dmeets (pre ++ inflated t2))
    by (unfold pre; rewrite <- app_assoc; exact M).
  assert (Hb6 : all_bytes (skipn 6 inp)) by (now apply L.all_bytes_skipn).
  assert (HN6 : N - 6 <= length (skipn 6 inp)) by (rewrite length_skipn; lia).
  assert (Body : body_after dict (firstn (N - 6) (skipn 6 inp)) data).
  { destruct St as (cmf & flg & dictid & rest & E & _ & _ & Ld & _ & Bo).
    replace (firstn (N - 6) (skipn 6 inp)) with rest; [exact Bo|].
    rewrite <- skipn_firstn_comm.
    rewrite E.
    change (skipn 6 ([cmf; flg] ++ dictid ++ rest))
      with (skipn 4 (dictid ++ rest)).
    rewrite skipn_app, skipn_all2 by lia.
    replace (4 - length dictid) with 0 by lia. reflexivity. }
  split.
  - exact (loop_calls_after pre _ dict Ppre Bpre (skipn 6 inp) (N - 6) data
             Hb6 HN6 Body t2 Mpre F2).
  - intros h2 e2 -> Stop2.
    destruct (loop_ends_after pre _ dict Ppre Bpre (skipn 6 inp) (N - 6) data
                Hdict Hb6 HN6 Body h2 e2 Mpre F2 Stop2) as (R2 & W2 & U2).
    split; [exact R2|]. split; [exact W2|].
    rewrite U1, U2, <- skipn_firstn_comm.
    rewrite <- (firstn_skipn 6 (firstn N inp)) at 2.
    f_equal. rewrite firstn_firstn. f_equal. lia.
Qed.

(** ** A raw stream, given its dictionary before the first call *)

(** A raw stream after a dictionary is one stream at most. *)
Lemma raw_at_start_unique d bytes n n' data data' :
  all_bytes d -> all_bytes bytes -> n <= length bytes -> n' <= length bytes ->
  raw_after_dict d (firstn n bytes) data ->
  raw_after_dict d (firstn n' bytes) data' ->
  n = n' /\ data = data'.
Proof.
  intros Ad Ab Hn Hn' A A'. unfold raw_after_dict in *.
  pose proof (after_decoded_more d _ data (skipn n bytes) Ad
                (L.all_bytes_skipn _ _ Ab) A) as D.
  pose proof (after_decoded_more d _ data' (skipn n' bytes) Ad
                (L.all_bytes_skipn _ _ Ab) A') as D'.
  rewrite <- app_assoc, firstn_skipn in D, D'. rewrite D in D'.
  injection D' as Ed El. apply app_inv_head in Ed.
  rewrite !length_app, !length_firstn in El. split; [lia | exact Ed].
Qed.

Section RawAfter.

Variables (h : list Z) (r : Z) (asked : bool).

(** Where the stream stands after the dictionary and calls that each
    returned [Z_OK]. *)
Lemma rstands_after t :
  (forall e, In e t -> ret (snd e) = Z_OK) ->
  rstands (Gave h true r asked :: inflated t)
  = RGoing h (all_used t) (all_written t).
Proof.
  induction t as [|e t IH] using rev_ind; intro Ok; [reflexivity|].
  assert (Ok' : forall e', In e' t -> ret (snd e') = Z_OK)
    by (intros e' I; apply Ok, in_or_app; now left).
  specialize (IH Ok').
  assert (Oe : ret (snd e) = Z_OK) by (apply Ok, in_or_app; right; now left).
  rewrite inflated_app, app_comm_cons. unfold rstands in *.
  rewrite fold_left_app, IH. cbn [inflated map fold_left rnext].
  rewrite L.all_used_snoc, L.all_written_snoc.
  destruct e as [c a]. cbn [fst snd] in *. unfold rgoes.
  assert (No : is_over (ret a) = false) by (rewrite Oe; reflexivity).
  now rewrite No.
Qed.

(** The calls of [inflate] after the dictionary, given bytes, are such
    as the loop needs. *)
Lemma raw_common t :
  all_bytes h -> (forall e, In e t -> all_bytes (given (fst e))) ->
  rmeets (Gave h true r asked :: inflated t) ->
  all_common (raw_after_dict h) t.
Proof.
  intros Bh Bt [M _] hs e rest -> Ok.
  specialize (M (Gave h true r asked :: inflated hs)
                (Inflated (fst e) (snd e)) (inflated rest)).
  rewrite inflated_app in M. specialize (M eq_refl).
  assert (G : forall d', In d' ((Gave h true r asked :: inflated hs)
                                ++ [Inflated (fst e) (snd e)]) ->
                         given_bytes d').
  { intros d' I. apply in_app_or in I. destruct I as [[<- | I] | [<- | []]].
    - exact Bh.
    - apply in_map_iff in I. destruct I as (e' & <- & I). cbn.
      apply Bt. apply in_or_app. now left.
    - cbn. apply Bt. apply in_or_app. right. now left. }
  specialize (M G). rewrite (rstands_after hs Ok) in M. cbn [rrule] in M.
  destruct M as [R _]. unfold in_raw_data in R. cbv zeta in R.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R13 &
                 R14 & R17 & R18).
  unfold common. cbv zeta.
  split; [exact R2|]. split; [exact R3|]. split; [exact R6|].
  split; [exact R7|]. split; [exact R8|]. split; [exact R9|].
  split; [exact R10|]. split; [exact R13|]. split; [exact R14 | exact R17].
Qed.

(** **The whole loop of a caller of a raw stream with the dictionary in
    hand.**  The caller gives the dictionary, and is granted the
    window; and calls [inflate] on the input until a call returns other
    than [Z_OK].  The input begins with a raw stream of [N] bytes that
    with the dictionary before it stands for [data]. *)
Theorem raw_loop_with_dictionary inp N data t :
  all_bytes inp -> all_bytes h -> N <= length inp ->
  raw_after_dict h (firstn N inp) data ->
  L.follows inp t -> rmeets (Gave h true r asked :: inflated t) ->
  r = Z_OK /\ asked = true /\
  length t <= N + length data + 1 /\
  (forall hs e, t = hs ++ [e] -> ret (snd e) <> Z_OK ->
     ret (snd e) = Z_STREAM_END /\ all_written t = data /\
     all_used t = firstn N inp).
Proof.
  intros Bi Bh HN St F M.
  assert (G : asked = true /\ r = Z_OK).
  { pose proof (proj1 M [] (Gave h true r asked) (inflated t) eq_refl) as X.
    apply X. intros d' [<- | []]. exact Bh. }
  destruct G as [Ea Er]. split; [exact Er|]. split; [exact Ea|].
  pose proof (raw_common t Bh (L.follows_bytes inp t Bi F) M) as C.
  split.
  - exact (loop_calls (raw_after_dict h) inp N data HN St t C F).
  - intros hs e -> Stop.
    exact (loop_ends (raw_after_dict h) inp N data Bi HN St
             (fun bytes n n' d d' => raw_at_start_unique h bytes n n' d d' Bh)
             hs e C F Stop).
Qed.

End RawAfter.

