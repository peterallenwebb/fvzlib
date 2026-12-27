(** * The whole call meets the draft obligations, for a zlib stream

    The last theorem of this file, [every_run_meets]: whatever calls
    are made of a zlib stream, the function of [Whole.v] answers each,
    and the events are such as [InflateStream.meets] asks.  That is all
    of "what is never done" and all of "what is always done", of every
    call that was given bytes, as were the calls before it.

    How it goes:

    - [tracks] ties the events so far to what the function keeps, and
      [call_tracks_at] shows that one more call keeps it.
    - The clauses are proven in three copies: [proven_never],
      [proven_exact] and [proven_always].  [proven_is_never_done] and
      [proven_is_always_done] show that the copies say what the
      obligations' own text says, no more and no less.
    - [whole_call_answers]: a call always answers, so the theorem is
      said of every list of calls.

    Nothing here is of a raw Deflate stream.  The obligations are a
    draft, and nothing here is about zlib's C. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete ZlibStream
  ZlibDecode ZlibDecodeFacts Adler32 Adler32Facts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne CallTook CallRefuse CallAny CallSettles TotalCalls Whole WholeFacts
  WholeWritten WholeHeader WholeEnd WholeExact WholeBytes WholeExpands.
Require InflateStream CaseFacts.
Import ListNotations.

Module S := InflateStream.

(** ** The histories, a call at a time *)

Lemma all_used_snoc h e : S.all_used (h ++ [e]) = S.all_used h ++ S.taken e.
Proof. unfold S.all_used. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.

Lemma all_written_snoc h e :
  S.all_written (h ++ [e]) = S.all_written h ++ S.written (snd e).
Proof. unfold S.all_written. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.

Lemma counted_snoc h e :
  S.counted (h ++ [e])
  = S.counted h ++ (if (S.ret (snd e) =? S.Z_MEM_ERROR)%Z then [] else [e]).
Proof.
  unfold S.counted. rewrite filter_app. cbn [filter].
  now destruct (S.ret (snd e) =? S.Z_MEM_ERROR)%Z.
Qed.

(** ** The calls of a stream, as a relation: the events so far, and what
    is kept after them *)
Inductive ran (k : S.kind) : list S.event -> whole -> Prop :=
| ran_start : ran k [] (start k)
| ran_call h s c a s' :
    ran k h s -> whole_call s c = Some (a, s') -> ran k (h ++ [(c, a)]) s'.

Lemma run_from k : forall cs s es h0,
  run s cs = Some es -> ran k h0 s ->
  forall h e rest, es = h ++ e :: rest ->
    exists s1 s2, ran k (h0 ++ h) s1 /\
                  whole_call s1 (fst e) = Some (snd e, s2).
Proof.
  induction cs as [|c cs IH]; intros s es h0 R Rn h e rest E; cbn [run] in R.
  - injection R as R2. rewrite <- R2 in E. now destruct h.
  - destruct (whole_call s c) as [[a s']|] eqn:W; [|discriminate].
    destruct (run s' cs) as [es'|] eqn:R'; [|discriminate].
    injection R as R2. rewrite <- R2 in E. clear R2. destruct h as [|e0 h].
    + cbn [app] in E. inversion E; subst. exists s, s'.
      rewrite app_nil_r. split; [exact Rn | exact W].
    + cbn [app] in E. inversion E; subst.
      destruct (IH s' _ (h0 ++ [(c, a)]) R' (ran_call k _ _ _ _ _ Rn W)
                  h e rest eq_refl) as [s1 [s2 [A B]]].
      exists s1, s2. rewrite <- app_assoc in A. split; [exact A | exact B].
Qed.

(** Every event of a run from the start is a call made after the events
    before it. *)
Theorem run_is_ran k cs es :
  run (start k) cs = Some es ->
  forall h e rest, es = h ++ e :: rest ->
    exists s1 s2, ran k h s1 /\ whole_call s1 (fst e) = Some (snd e, s2).
Proof.
  intros R h e rest E.
  exact (run_from k cs _ _ [] R (ran_start k) h e rest E).
Qed.

(** ** A zlib stream: the fast function is the slow one *)

Definition slow := call_slow zlib_checks as_zlib true.
Local Abbreviation Ws := (wrapped (C := shaped (K := kept_state))).

Definition to_fast (w : Ws) : wrapped (C := shaped (K := fkept)) :=
  (fst w, shaped_fast (snd w)).

Lemma fast_is_slow p c given room :
  zlib_wrapped_call_f true (p, shaped_fast c) given room
  = option_map (fun '(s, w', t, rm) => (s, to_fast w', t, rm))
      (wrapped_call slow data_s (p, c) given room).
Proof.
  unfold zlib_wrapped_call_f.
  rewrite (same_wrapped slow (call_fast zlib_checks as_zlib true) data_s
             data_f shaped_fast (call_fast_same zlib_checks as_zlib true)
             data_f_same).
  unfold slow.
  now destruct (wrapped_call (call_slow zlib_checks as_zlib true) data_s
                  (p, c) given room) as [[[[s [p' c']] t] rm]|].
Qed.

Lemma data_so_far_fast (w : Ws) :
  data_so_far (Wrapped (to_fast w)) = data_s (snd w).
Proof. destruct w as [p c]. cbn. apply data_f_same. Qed.

(** ** One whole call of a zlib stream, taken apart *)

Definition asks_now (s : whole) (u' : inner) (stop : zstop) (how : S.flush)
    (more : list Z) : bool :=
  match win s with
  | Unasked => wants_window u' stop how more
  | _ => false
  end.

Lemma whole_call_z s c a s' (w : Ws) :
  under s = Wrapped (to_fast w) ->
  whole_call s c = Some (a, s') ->
  (win s = No_memory /\ s' = s /\
   a = {| S.ret := S.Z_MEM_ERROR; S.used := 0; S.written := [];
          S.asked := false; S.total_in := counted_in s;
          S.total_out := counted_out s;
          S.adler := adler_of (under s) (counted_out s) |})
  \/
  (win s <> No_memory /\
   exists stop (w' : Ws) taken room' more,
     wrapped_call slow data_s w (S.given c) (S.room c)
     = Some (stop, w', taken, room') /\
     data_s (snd w') = data_s (snd w) ++ more /\
     under s' = Wrapped (to_fast w') /\
     S.used a = taken /\ S.written a = more /\
     S.asked a = asks_now s (Wrapped (to_fast w')) stop (S.how c) more /\
     ((S.asked a = true /\ S.granted c = false /\
       S.ret a = S.Z_MEM_ERROR /\ win s' = No_memory /\
       counted_in s' = counted_in s /\ counted_out s' = counted_out s /\
       S.total_in a = counted_in s /\ S.total_out a = counted_out s /\
       S.adler a = adler_of (under s) (counted_out s))
      \/
      ((S.asked a = false \/ S.granted c = true) /\
       S.ret a = ret_of (S.how c) stop taken more /\
       win s' = (if S.asked a then Made else win s) /\
       counted_in s' = counted_in s + taken /\
       counted_out s' = counted_out s + length more /\
       S.total_in a = counted_in s' /\ S.total_out a = counted_out s' /\
       S.adler a = adler_of (under s') (counted_out s')))).
Proof.
  intros U H. unfold whole_call in H.
  destruct (win s) eqn:Wn.
  1,2: right; split; [discriminate|].
  3: { left. inversion H; subst. repeat split. }
  all: rewrite U in H; destruct w as [p c0]; unfold to_fast in H;
    cbn [fst snd step] in H; rewrite fast_is_slow in H;
    destruct (wrapped_call slow data_s (p, c0) (S.given c) (S.room c))
      as [[[[stop w'] taken] room']|] eqn:E; [|discriminate];
    cbn [option_map] in H;
    destruct (wrapped_adds _ _ _ _ _ _ _ _ _ _ _ E) as [more [Em _]];
    exists stop, w', taken, room', more;
    (split; [reflexivity|]); (split; [exact Em|]);
    change (data_so_far (Wrapped (p, shaped_fast c0)))
      with (data_so_far (Wrapped (to_fast (p, c0)))) in H;
    rewrite !data_so_far_fast in H; cbn [snd] in H;
    rewrite Em, skipn_app, skipn_all, Nat.sub_diag in H; cbn [skipn app] in H;
    unfold asks_now; rewrite Wn.
  - destruct (wants_window (Wrapped (to_fast w')) stop (S.how c) more
              && negb (S.granted c)) eqn:Ask; inversion H; subst;
      rewrite ?U; cbn.
    + apply andb_prop in Ask. destruct Ask as [A G].
      apply negb_true_iff in G.
      repeat split; try reflexivity; try (symmetry; exact A).
      left. repeat split; try reflexivity; exact G.
    + repeat split; try reflexivity.
      right. apply andb_false_iff in Ask.
      split; [destruct Ask as [A|G]; [now left | right; now apply negb_false_iff in G]|].
      repeat split; reflexivity.
  - inversion H; subst; rewrite ?U; cbn. repeat split; try reflexivity.
    right. split; [now left|]. repeat split; reflexivity.
Qed.

(** ** What holds of the events of a zlib stream and of what is kept *)

(** Take apart every test in the goal, whatever it tests. *)
Ltac ifs :=
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         end.

(** The return value that goes with a settled place. *)
Definition code_of (stop : zstop) : Z :=
  match stop with
  | ZDone => S.Z_STREAM_END
  | ZRefused => S.Z_DATA_ERROR
  | ZDict => S.Z_NEED_DICT
  | _ => S.Z_OK
  end.

Record tracks (h : list S.event) (s : whole) (w : Ws) : Prop :=
  { t_under : under s = Wrapped (to_fast w);
    t_placed : well_placed (fst w);
    t_calls : calls_take slow data_s (ZHead [], shaped_start) [] w
                (S.all_used h);
    t_written : S.all_written h = data_s (snd w);
    t_in : counted_in s = length (S.all_used (S.counted h));
    t_out : counted_out s = length (S.all_written (S.counted h));
    t_all_counted : win s <> No_memory -> S.counted h = h;
    t_unasked : win s = Unasked ->
                forall e, In e h -> S.asked (snd e) = false;
    t_made : win s = Made ->
             exists e, In e h /\ S.asked (snd e) = true;
    t_refused : win s = No_memory ->
                exists e, In e h /\ S.ret (snd e) = S.Z_MEM_ERROR;
    t_memory : forall e, In e h -> S.ret (snd e) = S.Z_MEM_ERROR ->
               win s = No_memory;
    t_final : forall e, In e h -> S.final (S.ret (snd e)) ->
              S.ret (snd e) <> S.Z_MEM_ERROR ->
              exists stop, ZCall.settled (fst w) = Some stop /\
                           S.ret (snd e) = code_of stop;
    t_calls_f : calls_take (call_fast zlib_checks as_zlib true) data_f
                  wrapped_start_f [] (to_fast w) (S.all_used h);
    t_prefix : S.all_written (S.counted h)
               = firstn (counted_out s) (S.all_written h);
    t_unsettled : win s = No_memory -> ZCall.settled (fst w) = None }.

Lemma ret_of_final how stop taken more :
  S.final (ret_of how stop taken more) ->
  ret_of how stop taken more = code_of stop /\
  (stop = ZDone \/ stop = ZRefused \/ stop = ZDict).
Proof.
  unfold S.final, ret_of.
  destruct stop; cbn [code_of];
    try (intros _; split; [reflexivity | tauto]);
    ifs;
    unfold S.Z_BUF_ERROR, S.Z_OK, S.Z_STREAM_END, S.Z_DATA_ERROR,
      S.Z_MEM_ERROR, S.Z_NEED_DICT;
    intros [H|[H|[H|H]]]; discriminate.
Qed.

Lemma ret_of_not_memory how stop taken more :
  ret_of how stop taken more <> S.Z_MEM_ERROR.
Proof. unfold ret_of. destruct stop; ifs; discriminate. Qed.

(** A settled place asks for no window: nothing more is written. *)
Lemma settled_same (w : Ws) stop given room st w' taken room' :
  ZCall.settled (fst w) = Some stop ->
  wrapped_call slow data_s w given room = Some (st, w', taken, room') ->
  st = stop /\ w' = w /\ taken = 0.
Proof.
  destruct w as [p c]. cbn [fst]. intros Se H.
  rewrite (for_good slow data_s p c stop given room Se) in H.
  inversion H; subst. repeat split.
Qed.

Theorem start_tracks : tracks [] (start S.Zlib_wrapped) (ZHead [], shaped_start).
Proof.
  split; cbn; try reflexivity; try lia; try constructor;
    try (intros; contradiction); try discriminate.
Qed.

(** The slow call's answer, as the fast function gives it. *)
Lemma fast_call_of_slow (w : Ws) given room stop (w' : Ws) taken room' :
  wrapped_call slow data_s w given room = Some (stop, w', taken, room') ->
  zlib_wrapped_call_f true (to_fast w) given room
  = Some (stop, to_fast w', taken, room').
Proof.
  destruct w as [p c]. intro E. unfold to_fast at 1. cbn [fst snd].
  now rewrite fast_is_slow, E.
Qed.

(** A window is asked for only by a call that goes on, of a zlib
    stream. *)
Lemma wants_window_goes_on (w' : Ws) stop how more :
  wants_window (Wrapped (to_fast w')) stop how more = true ->
  (stop = ZWants \/ stop = ZFull) /\ more <> [].
Proof.
  unfold wants_window. destruct more; [discriminate|].
  destruct stop; try discriminate; intros _; (split; [tauto | discriminate]).
Qed.

Lemma slow_takes p c given room stop (w' : Ws) taken room' :
  well_placed p ->
  wrapped_call slow data_s (p, c) given room = Some (stop, w', taken, room') ->
  taken <= length given /\ (stop = ZWants -> taken = length given).
Proof.
  intros Wp H. split.
  - revert H. apply wrapped_takes; [| |exact Wp]; unfold slow, call_slow; intros.
    + eapply takes_what_it_was_given; eassumption.
    + eapply wants_takes_all; eassumption.
  - intros ->. revert H.
    apply wrapped_wants_takes_all; [| |exact Wp]; unfold slow, call_slow; intros.
    + eapply takes_what_it_was_given; eassumption.
    + eapply wants_takes_all; eassumption.
Qed.

Lemma memory_is_memory : (S.Z_MEM_ERROR =? S.Z_MEM_ERROR)%Z = true.
Proof. reflexivity. Qed.

(** **One more call keeps it.**  After a refusal of memory, of the same
    place.  Otherwise of the place the call of the function under it
    leaves. *)
Theorem call_tracks_at h s w c a s' :
  tracks h s w -> whole_call s c = Some (a, s') ->
  (win s = No_memory -> tracks (h ++ [(c, a)]) s' w) /\
  (forall stop (w' : Ws) taken room',
     wrapped_call slow data_s w (S.given c) (S.room c)
     = Some (stop, w', taken, room') ->
     win s <> No_memory -> tracks (h ++ [(c, a)]) s' w').
Proof.
  intros T H.
  destruct (whole_call_z _ _ _ _ _ (t_under _ _ _ T) H)
    as [[Wn [-> ->]]
       |[Wn [stop [w' [taken [room' [more [E [Em [U' [Eu [Ew [Ea Cases]]]]]]]]]]]]].
  - (* after a refusal of memory *)
    split; [intros _ | intros ? ? ? ? ? X; now contradiction X].
    destruct T. split;
      rewrite ?all_used_snoc, ?all_written_snoc, ?counted_snoc;
      cbn [fst snd S.taken S.used S.written S.ret firstn];
      rewrite ?memory_is_memory, ?app_nil_r; try assumption;
      try (intro X; congruence).
    + exists (c, {| S.ret := S.Z_MEM_ERROR; S.used := 0; S.written := [];
                    S.asked := false; S.total_in := counted_in s;
                    S.total_out := counted_out s;
                    S.adler := adler_of (under s) (counted_out s) |}).
      split; [apply in_or_app; right; now left | reflexivity].
    + intros e Ie F N. apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]].
      * exact (t_final0 e Ie F N).
      * now contradiction N.
  - split; [intro X; now contradiction Wn|].
    intros stop1 w1 taken1 room1 E1 _. rewrite E in E1.
    injection E1 as <- <- <- <-.
    destruct w as [p c0].
    destruct (slow_takes _ _ _ _ _ _ _ _ (t_placed _ _ _ T) E) as [Tk _].
    destruct (wrapped_place _ _ _ _ _ _ _ _ _ _ _ (t_placed _ _ _ T) E)
      as [Wp' St].
    assert (Calls' : calls_take slow data_s (ZHead [], shaped_start) [] w'
                       (S.all_used (h ++ [(c, a)]))).
    { rewrite all_used_snoc. unfold S.taken. cbn [fst snd]. rewrite Eu.
      exact (calls_take_snoc _ _ _ _ _ _ _ _ _ _ _ _ (t_calls _ _ _ T) E). }
    assert (Wr' : S.all_written (h ++ [(c, a)]) = data_s (snd w')).
    { rewrite all_written_snoc. cbn [snd]. rewrite Ew, Em.
      now rewrite (t_written _ _ _ T). }
    assert (Old : forall e, In e h -> S.final (S.ret (snd e)) ->
                    S.ret (snd e) <> S.Z_MEM_ERROR ->
                    exists stop0, ZCall.settled (fst w') = Some stop0 /\
                                  S.ret (snd e) = code_of stop0).
    { intros e Ie F N. destruct (t_final _ _ _ T e Ie F N) as [stop0 [Se Ec]].
      destruct (settled_same _ _ _ _ _ _ _ _ Se E) as [_ [-> _]].
      exists stop0. split; [exact Se | exact Ec]. }
    assert (Fast' : calls_take (call_fast zlib_checks as_zlib true) data_f
                      wrapped_start_f [] (to_fast w')
                      (S.all_used (h ++ [(c, a)]))).
    { rewrite all_used_snoc. unfold S.taken. cbn [fst snd]. rewrite Eu.
      exact (calls_take_snoc _ _ _ _ _ _ _ _ _ _ _ _ (t_calls_f _ _ _ T)
               (fast_call_of_slow _ _ _ _ _ _ _ E)). }
    assert (All : S.counted h = h) by exact (t_all_counted _ _ _ T Wn).
    destruct Cases as [[A [G [R [Wn' [Ci [Co _]]]]]]
                      |[AG [R [Wn' [Ci [Co _]]]]]].
    + (* the window refused *)
      assert (Pre' : S.all_written (S.counted (h ++ [(c, a)]))
                     = firstn (counted_out s') (S.all_written (h ++ [(c, a)]))).
      { rewrite counted_snoc. cbn [snd]. rewrite R, memory_is_memory,
          app_nil_r, Co, (t_out _ _ _ T), All, all_written_snoc.
        now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r. }
      assert (Uns' : win s' = No_memory -> ZCall.settled (fst w') = None).
      { intros _. rewrite Ea in A. unfold asks_now in A.
        destruct (win s); try discriminate.
        destruct (wants_window_goes_on _ _ _ _ A) as [[->| ->] _]; exact St. }
      split; try assumption;
        rewrite ?counted_snoc; cbn [fst snd]; rewrite ?R, ?memory_is_memory,
          ?app_nil_r, ?Ci, ?Co;
        try (exact (t_in _ _ _ T)); try (exact (t_out _ _ _ T));
        try (intro X; congruence).
      * exists (c, a). split; [apply in_or_app; right; now left | exact R].
      * intros e Ie F N. apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]].
        -- exact (Old e Ie F N).
        -- now contradiction N.
    + (* the call counted *)
      assert (NM : (S.ret a =? S.Z_MEM_ERROR)%Z = false).
      { rewrite R. apply Z.eqb_neq. apply ret_of_not_memory. }
      assert (Wn'' : win s' <> No_memory).
      { rewrite Wn'. destruct (S.asked a); [discriminate | exact Wn]. }
      assert (Pre' : S.all_written (S.counted (h ++ [(c, a)]))
                     = firstn (counted_out s') (S.all_written (h ++ [(c, a)]))).
      { rewrite counted_snoc. cbn [snd]. rewrite NM, All, Co, (t_out _ _ _ T),
          All, !all_written_snoc. cbn [snd]. rewrite Ew.
        rewrite <- length_app. now rewrite firstn_all. }
      split; try assumption.
      * rewrite counted_snoc. cbn [snd]. rewrite NM, all_used_snoc.
        rewrite length_app, <- (t_in _ _ _ T), Ci. unfold S.taken.
        cbn [fst snd]. rewrite Eu, length_firstn. lia.
      * rewrite counted_snoc. cbn [snd]. rewrite NM, all_written_snoc.
        rewrite length_app, <- (t_out _ _ _ T), Co. cbn [snd]. now rewrite Ew.
      * intros _. rewrite counted_snoc. cbn [snd]. rewrite NM.
        now rewrite (t_all_counted _ _ _ T Wn).
      * intros Un e Ie. rewrite Wn' in Un.
        destruct (S.asked a) eqn:As; [discriminate|].
        apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]].
        -- exact (t_unasked _ _ _ T Un e Ie).
        -- exact As.
      * intros Md. rewrite Wn' in Md. destruct (S.asked a) eqn:As.
        -- exists (c, a). split; [apply in_or_app; right; now left | exact As].
        -- destruct (t_made _ _ _ T Md) as [e [Ie Ae]].
           exists e. split; [apply in_or_app; now left | exact Ae].
      * intro X. now contradiction Wn''.
      * intros e Ie Me. apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]].
        -- now contradiction Wn; exact (t_memory _ _ _ T e Ie Me).
        -- cbn [snd] in Me. rewrite R in Me.
           now contradiction (ret_of_not_memory _ _ _ _ Me).
      * intros e Ie F N. apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]].
        -- exact (Old e Ie F N).
        -- cbn [snd] in F |- *. rewrite R in F |- *.
           destruct (ret_of_final _ _ _ _ F) as [Ec Which].
           exists stop. split; [|exact Ec].
           unfold stop_settles in St.
           destruct Which as [->|[->| ->]]; exact St.
      * intro X. now contradiction Wn''.
Qed.

(** **One call, taken apart, with what holds before and after.** *)
Theorem apart h s w c a s' :
  tracks h s w -> whole_call s c = Some (a, s') ->
  (win s = No_memory /\ tracks (h ++ [(c, a)]) s' w /\
   S.ret a = S.Z_MEM_ERROR /\ S.used a = 0 /\ S.written a = [] /\
   S.asked a = false /\ S.total_in a = counted_in s' /\
   S.total_out a = counted_out s' /\
   S.adler a = adler_of (under s) (counted_out s))
  \/
  (win s <> No_memory /\
   exists stop (w' : Ws) taken room' more,
     wrapped_call slow data_s w (S.given c) (S.room c)
     = Some (stop, w', taken, room') /\
     data_s (snd w') = data_s (snd w) ++ more /\
     tracks (h ++ [(c, a)]) s' w' /\
     S.used a = taken /\ S.written a = more /\
     S.asked a = asks_now s (Wrapped (to_fast w')) stop (S.how c) more /\
     S.total_in a = counted_in s' /\ S.total_out a = counted_out s' /\
     ((S.asked a = true /\ S.granted c = false /\
       S.ret a = S.Z_MEM_ERROR /\ win s' = No_memory /\
       S.adler a = adler_of (under s) (counted_out s))
      \/
      ((S.asked a = false \/ S.granted c = true) /\
       S.ret a = ret_of (S.how c) stop taken more /\
       win s' = (if S.asked a then Made else win s) /\
       S.adler a = adler_of (under s') (counted_out s')))).
Proof.
  intros T H. destruct (call_tracks_at _ _ _ _ _ _ T H) as [Mem Go].
  destruct (whole_call_z _ _ _ _ _ (t_under _ _ _ T) H)
    as [[Wn [Es Ea]]
       |[Wn [stop [w' [taken [room' [more [E [Em [U' [Eu [Ew [Ea Cases]]]]]]]]]]]]].
  - left. split; [exact Wn|]. split; [exact (Mem Wn)|].
    subst s' a. cbn. repeat split; reflexivity.
  - right. split; [exact Wn|]. exists stop, w', taken, room', more.
    split; [exact E|]. split; [exact Em|].
    split; [exact (Go _ _ _ _ E Wn)|].
    split; [exact Eu|]. split; [exact Ew|]. split; [exact Ea|].
    destruct Cases as [[A [G [R [Wn' [Ci [Co [Ti [To Ad]]]]]]]]
                      |[AG [R [Wn' [Ci [Co [Ti [To Ad]]]]]]]].
    + split; [congruence|]. split; [congruence|]. left. tauto.
    + split; [exact Ti|]. split; [exact To|]. right. tauto.
Qed.

(** So it holds of every run of a zlib stream. *)
Theorem ran_tracks h s : ran S.Zlib_wrapped h s -> exists w, tracks h s w.
Proof.
  induction 1 as [|h s c a s' _ [w T] H].
  - exists (ZHead [], shaped_start). exact start_tracks.
  - destruct (apart _ _ _ _ _ _ T H)
      as [[_ [T' _]]|[_ [stop [w' [tk [rm [more [_ [_ [T' _]]]]]]]]]];
      [exists w | exists w']; exact T'.
Qed.

(** ** The clauses of "never done" that are proven here

    Each is a clause of [InflateStream.never_done], word for word
    ([never_done_gives_proven] below shows that).  They are 0; 1, less
    that what is written is bytes; 2; 3; 5 to 10; 17; and 24.  Left
    out: of 1, that what is written is bytes; 4; and 15. *)
Definition proven_never (k : S.kind) (h : list S.event) (e : S.event) : Prop :=
  let c := fst e in
  let a := snd e in
  let I := S.all_used (h ++ [e]) in
  let O := S.all_written (h ++ [e]) in
  (S.ret a = S.Z_OK \/ S.ret a = S.Z_BUF_ERROR \/ S.final (S.ret a)) /\
  S.used a <= length (S.given c) /\
  length (S.written a) <= S.room c /\
  (forall more data, S.whole k (I ++ more) data ->
     exists rest, data = O ++ rest) /\
  (S.ret a = S.Z_STREAM_END -> S.whole k I O) /\
  (S.ret a = S.Z_DATA_ERROR -> ~ S.begins k I) /\
  (S.ret a = S.Z_NEED_DICT ->
     k = S.Zlib_wrapped /\ length I = 6 /\ names_dictionary I (S.adler a)) /\
  (S.ret a = S.Z_MEM_ERROR ->
     (S.asked a = true /\ S.granted c = false) \/
     exists e', In e' h /\ S.ret (snd e') = S.Z_MEM_ERROR) /\
  (S.asked a = true -> S.granted c = false -> S.ret a = S.Z_MEM_ERROR) /\
  (S.asked a = true -> forall e', In e' h -> S.asked (snd e') = false) /\
  (S.asked a = true -> S.written a <> []) /\
  (forall e', In e' h -> S.final (S.ret (snd e')) ->
     S.ret a = S.ret (snd e') /\ S.used a = 0 /\ S.written a = [] /\
     S.asked a = false) /\
  match S.how c with
  | S.Finish => S.ret a <> S.Z_OK
  | S.No_flush | S.Sync_flush =>
      (S.ret a = S.Z_OK -> 0 < S.used a \/ S.written a <> []) /\
      (S.ret a = S.Z_BUF_ERROR -> S.used a = 0 /\ S.written a = [])
  end /\
  S.total_in a = length (S.all_used (S.counted (h ++ [e]))) /\
  S.total_out a = length (S.all_written (S.counted (h ++ [e]))) /\
  (k = S.Zlib_wrapped -> S.ret a <> S.Z_NEED_DICT ->
     S.adler a = adler32 (S.all_written (S.counted (h ++ [e])))) /\
  (S.ret a = S.Z_OK \/ S.ret a = S.Z_BUF_ERROR ->
     S.used a = length (S.given c) \/ length (S.written a) = S.room c) /\
  (S.ret a = S.Z_OK \/ S.ret a = S.Z_BUF_ERROR ->
     S.used a < length (S.given c) -> S.next_settled k I O).

Lemma never_done_gives_proven k h e : S.never_done k h e -> proven_never k h e.
Proof. unfold S.never_done, proven_never. cbv zeta. tauto. Qed.

(** ** Small facts for the clauses *)

Lemma ret_of_codes how stop taken more :
  ret_of how stop taken more = S.Z_OK \/
  ret_of how stop taken more = S.Z_BUF_ERROR \/
  S.final (ret_of how stop taken more).
Proof. unfold ret_of, S.final. destruct stop; ifs; auto 7. Qed.

Lemma ret_of_goes_on how stop taken more :
  ret_of how stop taken more = S.Z_OK \/
  ret_of how stop taken more = S.Z_BUF_ERROR ->
  stop = ZWants \/ stop = ZFull.
Proof. unfold ret_of. destruct stop; auto; intros [X|X]; discriminate X. Qed.

Lemma ret_of_which how stop taken more st :
  st = ZDone \/ st = ZRefused \/ st = ZDict ->
  ret_of how stop taken more = code_of st -> stop = st.
Proof.
  intros [->|[->| ->]]; unfold ret_of; destruct stop; cbn [code_of];
    try reflexivity; ifs; intro X; discriminate X.
Qed.

Lemma settled_end p : ZCall.settled p = Some ZDone -> p = ZEnd.
Proof. destruct p; cbn; intro X; first [reflexivity | discriminate X]. Qed.

Lemma settled_bad p : ZCall.settled p = Some ZRefused -> p = ZBad.
Proof. destruct p; cbn; intro X; first [reflexivity | discriminate X]. Qed.

Lemma settled_asked p : ZCall.settled p = Some ZDict -> exists id, p = ZAsked id.
Proof.
  destruct p as [g|g|id| |g| |]; cbn; intro X; try discriminate X.
  now exists id.
Qed.

Lemma used_bytes h :
  (forall e', In e' h -> all_bytes (S.given (fst e'))) ->
  all_bytes (S.all_used h).
Proof.
  induction h as [|e h IH]; intro B; cbn; [constructor|].
  apply Forall_app. split.
  - unfold S.taken. pose proof (B e (or_introl eq_refl)) as Be.
    unfold all_bytes in Be.
    rewrite <- (firstn_skipn (S.used (snd e)) (S.given (fst e))) in Be.
    apply Forall_app in Be. exact (proj1 Be).
  - apply IH. intros e' Ie. apply B. now right.
Qed.

(** The checksum the function gives is that of what the counters count. *)
Lemma adler_tracks h s (w : Ws) :
  tracks h s w -> (forall id, fst w <> ZAsked id) ->
  adler_of (under s) (counted_out s)
  = adler32 (S.all_written (S.counted h)).
Proof.
  intros T N. rewrite (t_under _ _ _ T), (t_prefix _ _ _ T), (t_written _ _ _ T).
  destruct w as [p c0]. unfold to_fast, adler_of. cbn [fst snd] in *.
  rewrite data_f_same, update_1.
  destruct p; try reflexivity; now contradiction (N id).
Qed.

(** What the calls have written begins the data of every zlib stream
    that begins with what they have taken ([calls_begun] of
    [WholeWritten.v]). *)
Lemma tracks_begun h s (w : Ws) :
  tracks h s w ->
  forall more data, S.whole S.Zlib_wrapped (S.all_used h ++ more) data ->
    exists rest, data = S.all_written h ++ rest.
Proof.
  intros T more data W. cbn [S.whole] in W.
  pose proof (decode_zlib_as_complete zlib_checks zlib_1_4
                (S.all_used h ++ more) data [] zlib_checks_cover
                zlib_unambiguous W ltac:(constructor)) as D.
  rewrite app_nil_r in D. rewrite (t_written _ _ _ T).
  destruct w as [p c].
  assert (NB : p = ZBad \/ p <> ZBad)
    by (destruct p; first [now left | right; discriminate]).
  destruct NB as [->|NB].
  - exfalso. pose proof (t_calls_f _ _ _ T) as Calls.
    unfold to_fast in Calls. cbn [fst snd] in Calls.
    exact (refused_bytes_start_no_zlib_stream _ _ Calls more data W).
  - exact (calls_begun (p, c) _ (t_calls _ _ _ T) NB more data _ D).
Qed.

(** ** A call after memory was refused *)
Lemma memory_case h s (w : Ws) c a s' :
  tracks h s w -> win s = No_memory -> tracks (h ++ [(c, a)]) s' w ->
  S.ret a = S.Z_MEM_ERROR -> S.used a = 0 -> S.written a = [] ->
  S.asked a = false ->
  S.total_in a = counted_in s' -> S.total_out a = counted_out s' ->
  S.adler a = adler_of (under s) (counted_out s) ->
  proven_never S.Zlib_wrapped h (c, a).
Proof.
  intros T Wn T' R U Wr As Ti To Ad.
  unfold proven_never. cbn [fst snd]. rewrite R, U, Wr, As.
  split. { right. right. unfold S.final. auto. }
  split. { lia. }
  split. { cbn. lia. }
  split. { exact (tracks_begun _ _ _ T'). }
  split. { intro X; discriminate X. }
  split. { intro X; discriminate X. }
  split. { intro X; discriminate X. }
  split. { intros _. right. exact (t_refused _ _ _ T Wn). }
  split. { intro X; discriminate X. }
  split. { intro X; discriminate X. }
  split. { intro X; discriminate X. }
  split.
  { intros e' Ie F.
    destruct (Z.eq_dec (S.ret (snd e')) S.Z_MEM_ERROR) as [M|M].
    - rewrite M. repeat split; reflexivity.
    - destruct (t_final _ _ _ T e' Ie F M) as [st [Se _]].
      rewrite (t_unsettled _ _ _ T Wn) in Se. discriminate Se. }
  split.
  { destruct (S.how c); try (split; intro X; discriminate X).
    intro X; discriminate X. }
  split. { rewrite Ti. exact (t_in _ _ _ T'). }
  split. { rewrite To. exact (t_out _ _ _ T'). }
  split.
  { intros _ _. rewrite Ad, counted_snoc. cbn [snd].
    rewrite R, memory_is_memory, app_nil_r.
    apply (adler_tracks _ _ _ T). intros id X.
    pose proof (t_unsettled _ _ _ T Wn) as Un. rewrite X in Un.
    discriminate Un. }
  split. { intros [X|X]; discriminate X. }
  intros [X|X]; discriminate X.
Qed.

(** ** A call that the function under it answers *)
Lemma going_case h s (w : Ws) c a s' stop (w' : Ws) taken room' more :
  tracks h s w -> win s <> No_memory ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  wrapped_call slow data_s w (S.given c) (S.room c)
  = Some (stop, w', taken, room') ->
  data_s (snd w') = data_s (snd w) ++ more ->
  tracks (h ++ [(c, a)]) s' w' ->
  S.used a = taken -> S.written a = more ->
  S.asked a = asks_now s (Wrapped (to_fast w')) stop (S.how c) more ->
  S.total_in a = counted_in s' -> S.total_out a = counted_out s' ->
  ((S.asked a = true /\ S.granted c = false /\
    S.ret a = S.Z_MEM_ERROR /\ win s' = No_memory /\
    S.adler a = adler_of (under s) (counted_out s))
   \/
   ((S.asked a = false \/ S.granted c = true) /\
    S.ret a = ret_of (S.how c) stop taken more /\
    win s' = (if S.asked a then Made else win s) /\
    S.adler a = adler_of (under s') (counted_out s'))) ->
  proven_never S.Zlib_wrapped h (c, a).
Proof.
  intros T Wn By E Em T' U Wr As Ti To Cases.
  destruct w as [p c0]. cbn [snd] in Em.
  destruct (slow_takes _ _ _ _ _ _ _ _ (t_placed _ _ _ T) E) as [Tk TkW].
  destruct (wrapped_place _ _ _ _ _ _ _ _ _ _ _ (t_placed _ _ _ T) E)
    as [Wp' St].
  destruct (wrapped_adds _ _ _ _ _ _ _ _ _ _ _ E) as [more' [Em' [Lm Fm]]].
  assert (more' = more).
  { rewrite Em in Em'. exact (eq_sym (app_inv_head _ _ _ Em')). }
  subst more'.
  assert (Bytes : forallb is_byteb (S.all_used (h ++ [(c, a)])) = true)
    by exact (bytes_checked _ (used_bytes _ By)).
  (* a settled place: nothing happens *)
  assert (Settled : forall st, ZCall.settled p = Some st ->
            stop = st /\ taken = 0 /\ more = [] /\ S.asked a = false).
  { intros st Se.
    destruct (settled_same (p, c0) st _ _ _ _ _ _ Se E) as [X1 [X2 X3]].
    subst w'. cbn [snd] in Em.
    rewrite <- (app_nil_r (data_s c0)) in Em at 1.
    apply app_inv_head in Em. subst more.
    repeat split; try assumption.
    rewrite As. unfold asks_now, wants_window.
    destruct (win s); reflexivity. }
  assert (F2 : S.ret a = S.Z_MEM_ERROR ->
               S.asked a = true /\ S.granted c = false).
  { destruct Cases as [[A [G _]]|[_ [R _]]]; intro X; [now split|].
    rewrite R in X. now contradiction (ret_of_not_memory _ _ _ _ X). }
  assert (F3 : S.asked a = true -> S.granted c = false ->
               S.ret a = S.Z_MEM_ERROR).
  { destruct Cases as [[_ [_ [R _]]]|[[A|G] _]]; intros X Y;
      [exact R | congruence | congruence]. }
  assert (F4 : forall z, z <> S.Z_MEM_ERROR -> S.ret a = z ->
               ret_of (S.how c) stop taken more = z).
  { destruct Cases as [[_ [_ [R _]]]|[_ [R _]]]; intros z N X.
    - rewrite R in X. now contradiction N.
    - now rewrite <- R. }
  assert (Going : S.ret a = S.Z_OK \/ S.ret a = S.Z_BUF_ERROR ->
                  stop = ZWants \/ stop = ZFull).
  { intros [X|X]; apply (ret_of_goes_on (S.how c) stop taken more);
      [left | right]; apply F4; try exact X; discriminate. }
  assert (F5 : S.ret a <> S.Z_NEED_DICT ->
               S.adler a
               = adler32 (S.all_written (S.counted (h ++ [(c, a)])))).
  { intro ND. destruct Cases as [[A [_ [R [_ Ad]]]]|[_ [R [_ Ad]]]].
    - rewrite Ad, counted_snoc. cbn [snd].
      rewrite R, memory_is_memory, app_nil_r.
      apply (adler_tracks _ _ _ T). intros id X. cbn [fst] in X. subst p.
      destruct (Settled ZDict eq_refl) as [_ [_ [_ As0]]]. congruence.
    - rewrite Ad. apply (adler_tracks _ _ _ T'). intros id X.
      unfold stop_settles in St. rewrite X in St. cbn in St.
      destruct stop; try discriminate St.
      apply ND. now rewrite R. }
  unfold proven_never. cbn [fst snd]. unfold S.event in *.
  split.
  { destruct Cases as [[_ [_ [R _]]]|[_ [R _]]]; rewrite R.
    - right. right. unfold S.final. auto.
    - apply ret_of_codes. }
  split. { now rewrite U. }
  split. { now rewrite Wr. }
  split. { exact (tracks_begun _ _ _ T'). }
  split.
  { (* 3 *) intro X. cbn [S.whole].
    assert (stop = ZDone).
    { apply (ret_of_which (S.how c) stop taken more ZDone); [now left|].
      apply F4; [discriminate | exact X]. }
    subst stop. unfold stop_settles in St. apply settled_end in St.
    pose proof (t_calls_f _ _ _ T') as Calls.
    rewrite (t_written _ _ _ T').
    destruct w' as [p' c']. cbn [fst snd] in *. subst p'.
    unfold to_fast in Calls. cbn [fst snd] in Calls.
    rewrite <- (data_f_same c').
    exact (calls_took_a_zlib_stream true _ _ Calls Bytes). }
  split.
  { (* 5 *) intros X [mo [d Wh]].
    assert (stop = ZRefused).
    { apply (ret_of_which (S.how c) stop taken more ZRefused);
        [right; now left|].
      apply F4; [discriminate | exact X]. }
    subst stop. unfold stop_settles in St. apply settled_bad in St.
    pose proof (t_calls_f _ _ _ T') as Calls.
    destruct w' as [p' c']. cbn [fst snd] in *. subst p'.
    unfold to_fast in Calls. cbn [fst snd] in Calls.
    exact (refused_bytes_start_no_zlib_stream _ _ Calls mo d Wh). }
  split.
  { (* 6 *) intro X.
    assert (stop = ZDict).
    { apply (ret_of_which (S.how c) stop taken more ZDict);
        [right; now right|].
      apply F4; [discriminate | exact X]. }
    subst stop. unfold stop_settles in St. apply settled_asked in St.
    destruct St as [id Ep].
    pose proof (t_calls_f _ _ _ T') as Calls.
    pose proof (calls_count _ _ _ _ _ _ _ (t_calls _ _ _ T') eq_refl) as Six.
    assert (Ad : S.adler a = id).
    { destruct Cases as [[_ [_ [R _]]]|[_ [_ [_ Ad]]]].
      - rewrite R in X. discriminate X.
      - rewrite Ad, (t_under _ _ _ T').
        destruct w' as [p' c']. cbn [fst] in Ep. subst p'. reflexivity. }
    destruct w' as [p' c']. cbn [fst snd] in *. subst p'.
    unfold to_fast in Calls. cbn [fst snd] in Calls.
    split; [reflexivity|]. split; [exact Six|]. rewrite Ad.
    exact (request_names_a_dictionary_f true _ _ _ Calls Bytes). }
  split. { intro X. left. exact (F2 X). }
  split. { exact F3. }
  split.
  { intros X. rewrite As in X. unfold asks_now in X.
    destruct (win s) eqn:W; try discriminate X.
    exact (t_unasked _ _ _ T W). }
  split.
  { intros X. rewrite Wr. rewrite As in X. unfold asks_now in X.
    destruct (win s); try discriminate X.
    exact (proj2 (wants_window_goes_on _ _ _ _ X)). }
  split.
  { (* 8 *) intros e' Ie F.
    destruct (Z.eq_dec (S.ret (snd e')) S.Z_MEM_ERROR) as [M|M].
    - now contradiction Wn; exact (t_memory _ _ _ T e' Ie M).
    - destruct (t_final _ _ _ T e' Ie F M) as [st [Se Ec]].
      cbn [fst] in Se.
      destruct (Settled st Se) as [X1 [X2 [X3 X4]]].
      rewrite U, Wr, X2, X3. repeat split; try assumption.
      destruct Cases as [[A _]|[_ [R _]]]; [congruence|].
      rewrite R, Ec, X1, X2, X3.
      destruct p; try discriminate Se; injection Se as <-; reflexivity. }
  split.
  { (* 9 *) destruct (S.how c) eqn:Hw.
    - split.
      + intro X. apply F4 in X; [|discriminate]. rewrite ?Hw in X.
        rewrite U, Wr. unfold ret_of in X.
        destruct stop; try discriminate X; cbn [is_finish orb] in X;
          destruct (nothing taken more) eqn:N; try discriminate X;
          unfold nothing in N;
          (destruct taken; [right | left; lia]);
          (destruct more; [discriminate N | discriminate]).
      + intro X. apply F4 in X; [|discriminate]. rewrite ?Hw in X.
        rewrite U, Wr. unfold ret_of in X.
        destruct stop; try discriminate X; cbn [is_finish orb] in X;
          destruct (nothing taken more) eqn:N; try discriminate X;
          unfold nothing in N; apply andb_prop in N; destruct N as [N1 N2];
          apply Nat.eqb_eq in N1;
          (split; [exact N1 | destruct more; [reflexivity | discriminate N2]]).
    - split.
      + intro X. apply F4 in X; [|discriminate]. rewrite ?Hw in X.
        rewrite U, Wr. unfold ret_of in X.
        destruct stop; try discriminate X; cbn [is_finish orb] in X;
          destruct (nothing taken more) eqn:N; try discriminate X;
          unfold nothing in N;
          (destruct taken; [right | left; lia]);
          (destruct more; [discriminate N | discriminate]).
      + intro X. apply F4 in X; [|discriminate]. rewrite ?Hw in X.
        rewrite U, Wr. unfold ret_of in X.
        destruct stop; try discriminate X; cbn [is_finish orb] in X;
          destruct (nothing taken more) eqn:N; try discriminate X;
          unfold nothing in N; apply andb_prop in N; destruct N as [N1 N2];
          apply Nat.eqb_eq in N1;
          (split; [exact N1 | destruct more; [reflexivity | discriminate N2]]).
    - intro X. apply F4 in X; [|discriminate]. rewrite ?Hw in X.
      unfold ret_of in X. destruct stop; discriminate X. }
  split. { rewrite Ti. exact (t_in _ _ _ T'). }
  split. { rewrite To. exact (t_out _ _ _ T'). }
  split. { intros _. exact F5. }
  split.
  { (* 17 *) intro X. destruct (Going X) as [->| ->].
    - left. rewrite U. now apply TkW.
    - right. rewrite Wr. now apply Fm. }
  (* 24 *)
  intros X L. rewrite U in L.
  assert (G : stop = ZFull \/ stop = ZWants) by (destruct (Going X); auto).
  pose proof (going_on_with_input_left_settles_next true (to_fast (p, c0))
                (S.all_used h) (S.given c) (S.room c) stop (to_fast w') taken
                room' (t_calls_f _ _ _ T) (t_placed _ _ _ T)
                (fast_call_of_slow _ _ _ _ _ _ _ E) G L) as N.
  rewrite all_used_snoc. unfold S.taken. cbn [fst snd]. rewrite U.
  unfold S.next_settled in *. rewrite (t_written _ _ _ T').
  destruct w' as [p' c']. unfold to_fast in N. cbn [fst snd] in N |- *.
  rewrite data_f_same in N. exact N.
Qed.

(** ** Every call of a zlib stream

    Whatever calls came before, a call of the whole function on bytes
    does none of the things that the proven clauses forbid. *)
Theorem whole_call_proven h s c a s' :
  ran S.Zlib_wrapped h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  proven_never S.Zlib_wrapped h (c, a).
Proof.
  intros R H By. destruct (ran_tracks _ _ R) as [w T].
  destruct (apart _ _ _ _ _ _ T H)
    as [[Wn [T' [Re [U [Wr [As [Ti [To Ad]]]]]]]]
       |[Wn [stop [w' [tk [rm [more [E [Em [T' [U [Wr [As [Ti [To Cases]]]]]]]]]]]]]]].
  - exact (memory_case _ _ _ _ _ _ T Wn T' Re U Wr As Ti To Ad).
  - exact (going_case _ _ _ _ _ _ _ _ _ _ _ T Wn By E Em T' U Wr As Ti To Cases).
Qed.

(** And of a whole run from the start. *)
Theorem run_proven cs es :
  run (start S.Zlib_wrapped) cs = Some es ->
  forall h e rest, es = h ++ e :: rest ->
    (forall e', In e' (h ++ [e]) -> all_bytes (S.given (fst e'))) ->
    proven_never S.Zlib_wrapped h e.
Proof.
  intros R h e rest E By.
  destruct (run_is_ran _ _ _ R h e rest E) as [s1 [s2 [Rn W]]].
  destruct e as [c a]. exact (whole_call_proven _ _ _ _ _ Rn W By).
Qed.

(** ** The clauses of "always done"

    Obligations 18, 19, 20 and 23, about a header, and 16, 21, 22 and
    13, about a call that has the rest of the data in hand: word for
    word from [InflateStream.always_done], with its premise that no
    call before was final. *)
Definition proven_always (k : S.kind) (h : list S.event) (e : S.event) : Prop :=
  let c := fst e in
  let a := snd e in
  let I := S.all_used (h ++ [e]) in
  let O := S.all_written (h ++ [e]) in
  (forall e', In e' h -> ~ S.final (S.ret (snd e'))) ->
  (k = S.Zlib_wrapped ->
   forall id, names_dictionary (firstn 6 (S.all_used h ++ S.given c)) id ->
     S.ret a = S.Z_NEED_DICT /\ length I = 6 /\ O = [] /\ S.asked a = false /\
     S.adler a = id) /\
  (k = S.Zlib_wrapped ->
   forall cmf flg rest, S.all_used h ++ S.given c = cmf :: flg :: rest ->
     (forall fdict, ~ zlib_header cmf flg fdict) ->
     S.ret a = S.Z_DATA_ERROR /\ length I = 2 /\ O = [] /\ S.asked a = false) /\
  (k = S.Zlib_wrapped ->
     (S.part_of_header (S.all_used h ++ S.given c) ->
        S.used a = length (S.given c) /\ O = [] /\ S.asked a = false /\
        (S.ret a = S.Z_OK \/ S.ret a = S.Z_BUF_ERROR)) /\
     (2 <= length (S.all_used h ++ S.given c) -> 2 <= length I)) /\
  ((S.asked a = true -> S.granted c = true) ->
   (forall n data,
      S.whole k (S.all_used h ++ firstn n (S.given c)) data ->
      length data <= length (S.all_written h) + S.room c ->
      S.ret a = S.Z_STREAM_END) /\
   (k = S.Zlib_wrapped ->
    (forall n data after,
       S.data_in (S.all_used h ++ firstn n (S.given c)) data after ->
       length after = 4 -> msb_first after <> adler32 data ->
       length data <= length (S.all_written h) + S.room c ->
       S.ret a = S.Z_DATA_ERROR /\ O = data /\
       I = S.all_used h ++ firstn n (S.given c)) /\
    (forall data after,
       S.data_in (S.all_used h ++ S.given c) data after -> length after < 4 ->
       length data <= length (S.all_written h) + S.room c ->
       I = S.all_used h ++ S.given c /\ O = data /\
       (S.ret a = S.Z_OK \/ S.ret a = S.Z_BUF_ERROR))) /\
   match S.how c with
   | S.No_flush | S.Sync_flush =>
       (forall data, S.all_data k (S.all_used h) data ->
          S.all_written h <> data -> 0 < S.room c -> S.written a <> [])
   | S.Finish => True
   end).

Lemma always_done_gives_proven k h e :
  S.always_done k h e -> proven_always k h e.
Proof. unfold S.always_done, proven_always. cbv zeta. tauto. Qed.

(** While no call was final, the stream stands where a call can go
    on. *)
Theorem ran_unsettled h s :
  ran S.Zlib_wrapped h s ->
  exists w, tracks h s w /\
    ((forall e', In e' h -> ~ S.final (S.ret (snd e'))) ->
     ZCall.settled (fst w) = None).
Proof.
  induction 1 as [|h s c a s' _ [w [T Un]] H].
  - exists (ZHead [], shaped_start). split; [exact start_tracks | reflexivity].
  - destruct (apart _ _ _ _ _ _ T H)
      as [[_ [T' [Rm _]]]
         |[_ [stop [w' [tk [rm [more [E [_ [T' [_ [_ [_ [_ [_ Cases]]]]]]]]]]]]]]].
    + exists w. split; [exact T'|]. intro NF. exfalso.
      apply (NF (c, a)); [apply in_or_app; right; now left|].
      unfold S.final. cbn [snd]. rewrite Rm. auto.
    + exists w'. split; [exact T'|]. intro NF.
      assert (NFa : ~ S.final (S.ret a)).
      { apply (NF (c, a)). apply in_or_app. right. now left. }
      destruct w as [p c0].
      destruct (wrapped_place _ _ _ _ _ _ _ _ _ _ _ (t_placed _ _ _ T) E)
        as [_ Ss].
      destruct Cases as [[_ [_ [Rm _]]]|[_ [R0 _]]].
      * exfalso. apply NFa. unfold S.final. rewrite Rm. auto.
      * destruct stop; cbn [stop_settles] in Ss; try exact Ss;
          exfalso; apply NFa; rewrite R0; unfold ret_of, S.final; auto.
Qed.

Theorem whole_call_always h s c a s' :
  ran S.Zlib_wrapped h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  proven_always S.Zlib_wrapped h (c, a).
Proof.
  intros R H B NF. destruct (ran_unsettled _ _ R) as [w [T Un]].
  specialize (Un NF).
  destruct (apart _ _ _ _ _ _ T H)
    as [[Wn _]
       |[Wn [stop [w' [tk [rm [more [E [Em [T' [U [Wr [As [Ti [To Cases]]]]]]]]]]]]]]].
  { exfalso. destruct (t_refused _ _ _ T Wn) as [e' [Ie Me]].
    apply (NF e' Ie). unfold S.final. rewrite Me. auto. }
  destruct w as [p c0]. cbn [fst snd] in Em, Un.
  assert (Hd : header p (S.all_used h)).
  { apply (calls_header zlib_checks as_zlib true _ _ _ _ (t_calls _ _ _ T)).
    cbn. split; [reflexivity | lia]. }
  pose proof (calls_quiet zlib_checks as_zlib true _ _ _ _
                (t_calls _ _ _ T) eq_refl) as Q.
  pose proof (calls_quiet zlib_checks as_zlib true _ _ _ _
                (t_calls _ _ _ T') eq_refl) as Q'.
  unfold quiet in Q, Q'. cbn [fst snd] in Q.
  assert (Bu : all_bytes (S.all_used h ++ S.given c)).
  { apply Forall_app. split.
    - apply used_bytes. intros e' Ie. apply B. apply in_or_app. now left.
    - apply (B (c, a)). apply in_or_app. right. now left. }
  cbn [fst snd]. unfold S.event in *.
  assert (Kept : snd w' = c0 -> more = []).
  { intro Ec. rewrite Ec in Em. rewrite <- (app_nil_r (data_s c0)) in Em at 1.
    apply app_inv_head in Em. now symmetry. }
  assert (NoAsk : more = [] -> S.asked a = false).
  { intro Hm. rewrite As, Hm. unfold asks_now, wants_window.
    destruct (win s); reflexivity. }
  assert (Ret : S.asked a = false ->
                S.ret a = ret_of (S.how c) stop tk more).
  { intro A0. destruct Cases as [[A1 _]|[_ [R0 _]]]; [congruence | exact R0]. }
  assert (Iw : S.all_used (h ++ [(c, a)])
               = S.all_used h ++ firstn tk (S.given c)).
  { rewrite all_used_snoc. unfold S.taken. cbn [fst snd]. now rewrite U. }
  split; [|split; [|split]].
  - (* 18 *)
    intros _ id [cmf [flg [dictid [rest [F6 [Zh [_ [Ld Eid]]]]]]]].
    cbn [app] in F6.
    assert (rest = []).
    { pose proof (f_equal (@length Z) F6) as L. rewrite length_firstn in L.
      cbn [length] in L. rewrite !length_app in L.
      destruct rest; [reflexivity | cbn [length] in L; lia]. }
    subst rest. rewrite app_nil_r in F6.
    destruct (proj1 (header_ok_iff cmf flg true (proj1 Zh)
                       (proj1 (proj2 Zh))) Zh) as [Ho Fd].
    destruct (dictionary_asked zlib_checks as_zlib true
                _ _ _ _ _ _ _ _ _ _ _ _ Hd Un F6 Ld Ho Fd E)
      as [Es [Et [Ec Ep]]].
    pose proof (Kept Ec) as Hm. pose proof (NoAsk Hm) as A0.
    split; [rewrite (Ret A0), Es; reflexivity|].
    split; [rewrite Iw, Et; cbn [length]; lia|].
    split; [rewrite (t_written _ _ _ T'); rewrite Ep in Q'; exact Q'|].
    split; [exact A0|].
    destruct Cases as [[A1 _]|[_ [_ [_ Ad]]]]; [congruence|].
    rewrite Ad, (t_under _ _ _ T'). unfold to_fast. rewrite Ep.
    cbn [adler_of]. exact Eid.
  - (* 19 *)
    intros _ cmf flg rest Eb Nh.
    assert (Ho : header_ok cmf flg = false).
    { destruct (header_ok cmf flg) eqn:Ho; [|reflexivity]. exfalso.
      rewrite Eb in Bu. inversion Bu as [|x l Bc Bl]; subst.
      inversion Bl as [|y l2 Bf _]; subst.
      apply (Nh (fdict_set flg)).
      apply header_ok_iff; [exact Bc | exact Bf | now split]. }
    destruct (no_header_refused zlib_checks as_zlib true
                _ _ _ _ _ _ _ _ _ _ _ _ Hd Un Eb Ho E)
      as [Es [Et [Ec [got Ep]]]].
    pose proof (Kept Ec) as Hm. pose proof (NoAsk Hm) as A0.
    split; [rewrite (Ret A0), Es; reflexivity|].
    split; [rewrite Iw, Et; reflexivity|].
    split; [|exact A0].
    rewrite all_written_snoc. cbn [snd].
    rewrite Wr, Hm, (t_written _ _ _ T), app_nil_r. cbn [snd].
    rewrite Ep in Q. exact Q.
  - (* 20 and 23 *)
    intros _. split.
    + intro Part.
      destruct (part_waits _ _ _ _ _ _ _ _ _ _ _ _ Hd Part E)
        as [Es [Etk [Ec Pl]]].
      pose proof (Kept Ec) as Hm. pose proof (NoAsk Hm) as A0.
      split; [rewrite U; exact Etk|].
      split.
      { rewrite (t_written _ _ _ T').
        destruct Pl as [[g Ep]|[g Ep]]; rewrite Ep in Q'; exact Q'. }
      split; [exact A0|].
      rewrite (Ret A0), Es. unfold ret_of. ifs; auto.
    + intro L2. rewrite Iw.
      exact (two_taken _ _ _ _ _ _ _ _ _ _ _ _ Hd L2 E).
  - (* 16, 21 and 22 *)
    intro Gr. pose proof E as E0. unfold slow in E0.
    assert (Ret2 : S.ret a = ret_of (S.how c) stop tk more).
    { destruct Cases as [[A1 [G0 _]]|[_ [R0 _]]]; [|exact R0].
      rewrite (Gr A1) in G0. discriminate G0. }
    assert (P : at_place data_s zlib_checks (took2 zlib_checks) (p, c0)
                  (S.all_used h)).
    { assert (P0 : at_place data_s zlib_checks (took2 zlib_checks)
                     (ZHead [], shaped_start) [])
        by (unfold at_place; cbn [fst snd]; split; [reflexivity|];
            split; [cbn; lia | exact (took2_start zlib_checks)]).
      exact (calls_keep_place slow data_s zlib_checks (took2 zlib_checks)
               (took2_kept zlib_checks zlib_1_4 zlib_checks_follow
                  zlib_checks_cover zlib_unambiguous as_zlib true)
               (took2_end zlib_checks zlib_1_4 zlib_checks_follow
                  zlib_checks_cover zlib_unambiguous as_zlib true)
               _ _ _ _ (t_calls _ _ _ T) P0). }
    pose proof (check_in_hand zlib_checks zlib_1_4 zlib_checks_follow
                  zlib_checks_cover zlib_unambiguous true p c0 (S.given c)
                  (S.room c) (S.all_used h)) as Chk.
    assert (NIdOf : forall cmf flg rest, fdict_set flg = false ->
              S.all_used h ++ S.given c = cmf :: flg :: rest ->
              forall got, p <> ZId got).
    { intros cmf flg rest Fd Eb got ->. cbn [header] in Hd.
      destruct Hd as [cmf0 [flg0 [Et [_ [Fd0 _]]]]].
      rewrite Et in Eb. cbn [app] in Eb.
      destruct (two_then _ _ _ _ _ _ Eb) as [_ [Ef _]]. congruence. }
    assert (InHand : forall cmf flg compressed rest data,
              S.all_used h ++ S.given c = cmf :: flg :: compressed ++ rest ->
              zlib_header cmf flg false -> zlib_deflate compressed data ->
              length data <= length (S.all_written h) + S.room c ->
              in_hand_outcome zlib_checks true p c0 (S.given c) (S.room c)
                (S.all_used h) cmf flg compressed rest data).
    { intros cmf flg compressed rest data Eb Zh Df Rmm.
      destruct (proj1 (header_ok_iff cmf flg false (proj1 Zh)
                         (proj1 (proj2 Zh))) Zh) as [Ho Fd].
      pose proof (NIdOf _ _ _ Fd Eb) as NId.
      assert (Br : all_bytes rest).
      { rewrite Eb in Bu. inversion Bu as [|x l _ Bl]; subst.
        inversion Bl as [|y l2 _ Bl2]; subst.
        apply Forall_app in Bl2. exact (proj2 Bl2). }
      rewrite (t_written _ _ _ T) in Rmm. cbn [snd] in Rmm.
      exact (Chk cmf flg compressed rest data P Un NId Eb Ho Fd Df Br Rmm). }
    split; [|split].
    + (* 16 *)
      intros n data W Rmm. cbn [S.whole] in W.
      destruct W as [cmf [flg [compressed [trailer [Es [Zh [Df [_ [Lt Ck]]]]]]]]].
      assert (Eb : S.all_used h ++ S.given c
                   = cmf :: flg :: compressed ++ trailer ++ skipn n (S.given c)).
      { rewrite <- (firstn_skipn n (S.given c)) at 1.
        rewrite app_assoc, Es. cbn [app]. now rewrite <- !app_assoc. }
      destruct (InHand _ _ _ _ _ Eb Zh Df Rmm)
        as [[L _]|[[_ [_ [c' [tk' [rm' [E' _]]]]]]|[_ [Qc _]]]].
      * rewrite length_app in L. lia.
      * rewrite E0 in E'. injection E' as Es' _ _ _.
        rewrite Ret2, Es'. reflexivity.
      * exfalso. apply Qc. rewrite (firstn_4_app _ _ Lt), update_1. exact Ck.
    + intros _. split.
      * (* 21 *)
        intros n data after [cmf [flg [compressed [Es [Zh Df]]]]] L4a Wrong
          Rmm.
        assert (Eb : S.all_used h ++ S.given c
                     = cmf :: flg :: compressed ++ after
                         ++ skipn n (S.given c)).
        { rewrite <- (firstn_skipn n (S.given c)) at 1.
          rewrite app_assoc, Es. cbn [app]. now rewrite <- !app_assoc. }
        destruct (InHand _ _ _ _ _ Eb Zh Df Rmm)
          as [[L _]|[[_ [Qc _]]|[_ [_ [c' [tk' [rm' [E' [Ed Et]]]]]]]]].
        -- rewrite length_app in L. lia.
        -- exfalso. apply Wrong.
           rewrite (firstn_4_app _ _ L4a), update_1 in Qc. exact Qc.
        -- rewrite E0 in E'. injection E' as Es' Ew Etk _.
           split; [rewrite Ret2, Es'; reflexivity|].
           split.
           ++ rewrite (t_written _ _ _ T'), Ew. cbn [snd]. exact Ed.
           ++ rewrite Iw, Etk, Et, (firstn_4_app _ _ L4a), Es. reflexivity.
      * (* 22 *)
        intros data after [cmf [flg [compressed [Es [Zh Df]]]]] L3 Rmm.
        cbn [app] in Es.
        destruct (InHand _ _ _ _ _ Es Zh Df Rmm)
          as [[_ [c' [rm' [E' Ed]]]]|[[L4 _]|[L4 _]]]; [|lia|lia].
        rewrite E0 in E'. injection E' as Es' Ew Etk _.
        split; [rewrite Iw, Etk, firstn_all; reflexivity|].
        split; [rewrite (t_written _ _ _ T'), Ew; cbn [snd]; exact Ed|].
        rewrite Ret2, Es'. unfold ret_of. ifs; auto.
    + (* 13 *)
      assert (Drain : forall data,
                S.all_data S.Zlib_wrapped (S.all_used h) data ->
                S.all_written h <> data -> 0 < S.room c ->
                S.written a <> []).
      { intros data [after [cmf [flg [compressed [Es [Zh Df]]]]]] Nw Pos Wn0.
        destruct (proj1 (header_ok_iff cmf flg false (proj1 Zh)
                           (proj1 (proj2 Zh))) Zh) as [_ Fd].
        cbn [app] in Es.
        assert (Eb : S.all_used h ++ S.given c
                     = cmf :: flg :: (compressed ++ after) ++ S.given c)
          by (rewrite Es; reflexivity).
        pose proof (NIdOf _ _ _ Fd Eb) as NId.
        assert (Ba : all_bytes (after ++ S.given c)).
        { rewrite Eb in Bu. inversion Bu as [|x l _ Bl]; subst.
          inversion Bl as [|y l2 _ Bl2]; subst.
          rewrite <- app_assoc in Bl2. apply Forall_app in Bl2.
          exact (proj2 Bl2). }
        rewrite (t_written _ _ _ T) in Nw. cbn [snd] in Nw.
        apply (drains zlib_checks zlib_1_4 zlib_checks_follow
                 zlib_checks_cover zlib_unambiguous true p c0 (S.given c)
                 (S.room c) (S.all_used h) cmf flg compressed after data
                 stop w' tk rm P Un NId Es Df Ba Nw Pos E0).
        rewrite Em, <- Wr, Wn0, app_nil_r. reflexivity. }
      destruct (S.how c); [exact Drain | exact Drain | exact I].
Qed.

(** And of a whole run from the start. *)
Theorem run_always cs es :
  run (start S.Zlib_wrapped) cs = Some es ->
  forall h e rest, es = h ++ e :: rest ->
    (forall e', In e' (h ++ [e]) -> all_bytes (S.given (fst e'))) ->
    proven_always S.Zlib_wrapped h e.
Proof.
  intros R h e rest E B.
  destruct (run_is_ran _ _ _ R h e rest E) as [s1 [s2 [Rn W]]].
  destruct e as [c a]. exact (whole_call_always _ _ _ _ _ Rn W B).
Qed.

(** ** All of "what is always done"

    With obligations 13, 16, 21 and 22 the statement proven is the
    obligations' own, word for word: the two say the same. *)
Lemma proven_is_always_done k h e :
  proven_always k h e <-> S.always_done k h e.
Proof. unfold S.always_done, proven_always. cbv zeta. tauto. Qed.

(** **Every call of a zlib stream meets all of "what is always
    done".** *)
Theorem whole_call_always_done h s c a s' :
  ran S.Zlib_wrapped h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  S.always_done S.Zlib_wrapped h (c, a).
Proof.
  intros R H B. apply proven_is_always_done.
  exact (whole_call_always h s c a s' R H B).
Qed.

(** **And so does every call of a run from the start.** *)
Theorem run_always_done cs es :
  run (start S.Zlib_wrapped) cs = Some es ->
  forall h e rest, es = h ++ e :: rest ->
    (forall e', In e' (h ++ [e]) -> all_bytes (S.given (fst e'))) ->
    S.always_done S.Zlib_wrapped h e.
Proof.
  intros R h e rest E B. apply proven_is_always_done.
  exact (run_always cs es R h e rest E B).
Qed.

(** ** Obligations 4 and 15

    Word for word from [InflateStream.never_done]. *)
Definition proven_exact (k : S.kind) (h : list S.event) (e : S.event) : Prop :=
  let I := S.all_used (h ++ [e]) in
  let O := S.all_written (h ++ [e]) in
  (forall n data, n <= length I -> S.whole k (firstn n I) data ->
     n = length I) /\
  (k = S.Zlib_wrapped ->
     (forall more data after, S.data_in (I ++ more) data after ->
        exists rest, data = O ++ rest) /\
     (forall data after, S.data_in I data after ->
        (after <> [] -> O = data) /\ length after <= 4)).

(** What the calls have taken and written, at any state of a run
    ([place_begun] of [WholeExact.v]). *)
Lemma tracks_exact h s (w : Ws) :
  tracks h s w -> all_bytes (S.all_used h) ->
  data_begun zlib_1_4 (S.all_used h) (S.all_written h) /\
  no_more zlib_1_4 (S.all_used h) (S.all_written h).
Proof.
  intros T Bu. pose proof (t_calls _ _ _ T) as Calls.
  assert (P0 : at_place data_s zlib_checks (took2 zlib_checks)
                 (ZHead [], shaped_start) [])
    by (unfold at_place; cbn [fst snd]; split; [reflexivity|];
        split; [cbn; lia | exact (took2_start zlib_checks)]).
  assert (B0 : bad_at zlib_checks (ZHead [], shaped_start) [])
    by (intro X; discriminate X).
  destruct (calls_keep_bad_at zlib_checks zlib_1_4 zlib_checks_follow
              zlib_checks_cover zlib_unambiguous _ _ _ _ Calls P0 B0)
    as [P Bd].
  assert (Hd : header (fst w) (S.all_used h)).
  { apply (calls_header zlib_checks as_zlib true _ _ _ _ Calls).
    cbn [fst header]. split; [reflexivity | cbn; lia]. }
  pose proof (calls_quiet zlib_checks as_zlib true _ _ _ _ Calls eq_refl)
    as Q.
  rewrite (t_written _ _ _ T).
  exact (place_begun zlib_checks zlib_1_4 zlib_checks_follow
           zlib_checks_cover zlib_unambiguous w _ P Hd Bd Q Bu).
Qed.

(** **Every call of a zlib stream meets obligations 4 and 15.** *)
Theorem whole_call_exact h s c a s' :
  ran S.Zlib_wrapped h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  proven_exact S.Zlib_wrapped h (c, a).
Proof.
  intros R H By.
  destruct (ran_tracks _ _ (ran_call _ _ _ _ _ _ R H)) as [w' T'].
  destruct (tracks_exact _ _ _ T' (used_bytes _ By)) as [Bg Nm].
  unfold proven_exact. cbv zeta. unfold S.event in *.
  remember (S.all_used (h ++ [(c, a)])) as I eqn:EI.
  remember (S.all_written (h ++ [(c, a)])) as O eqn:EO.
  clear EI EO.
  assert (Hdr : forall cmf flg, zlib_header cmf flg false ->
            header_ok cmf flg = true /\ fdict_set flg = false).
  { intros cmf flg Zh.
    exact (proj1 (header_ok_iff cmf flg false (proj1 Zh) (proj1 (proj2 Zh)))
             Zh). }
  split; [|intros _; split].
  - intros n data Ln W. cbn [S.whole] in W.
    destruct W as [cmf [flg [compressed [trailer [Es [Zh [Df [_ [Lt _]]]]]]]]].
    destruct (Hdr _ _ Zh) as [Ho Fd].
    assert (Eb : I = cmf :: flg :: compressed ++ trailer ++ skipn n I).
    { rewrite <- (firstn_skipn n I) at 1. rewrite Es. cbn [app].
      now rewrite <- !app_assoc. }
    destruct (Nm _ _ _ _ _ Eb Ho Fd Df) as [L4 _].
    rewrite length_app, length_skipn in L4. lia.
  - intros more data after [cmf [flg [compressed [Es [Zh Df]]]]].
    destruct (Hdr _ _ Zh) as [Ho Fd]. cbn [app] in Es.
    exact (Bg _ _ _ _ _ _ Es Ho Fd Df).
  - intros data after [cmf [flg [compressed [Es [Zh Df]]]]].
    destruct (Hdr _ _ Zh) as [Ho Fd]. cbn [app] in Es.
    destruct (Nm _ _ _ _ _ Es Ho Fd Df) as [L4 Ed]. split; assumption.
Qed.

(** ** What is written is bytes

    The clause of obligation 1 that says so ([calls_bytes] of
    [WholeBytes.v]).  It needs nothing of what the calls were given. *)
Theorem whole_call_bytes h s c a s' :
  ran S.Zlib_wrapped h s -> whole_call s c = Some (a, s') ->
  all_bytes (S.written a).
Proof.
  intros R H.
  destruct (ran_tracks _ _ (ran_call _ _ _ _ _ _ R H)) as [w' T'].
  assert (B0 : kept_bytes shaped_start) by constructor.
  pose proof (kept_bytes_written _
                (calls_bytes zlib_checks as_zlib true _ _ _ _
                   (t_calls _ _ _ T') B0)) as B.
  rewrite <- (t_written _ _ _ T'), all_written_snoc in B. cbn [snd] in B.
  apply Forall_app in B. exact (proj2 B).
Qed.

(** ** All of "what is never done", and the obligations whole

    The three statements proven above are together the obligations' own
    [never_done], word for word. *)
Lemma proven_is_never_done k h e :
  proven_never k h e /\ all_bytes (S.written (snd e)) /\ proven_exact k h e
  <-> S.never_done k h e.
Proof.
  unfold S.never_done, proven_never, proven_exact. cbv zeta. tauto.
Qed.

(** **Every call of a zlib stream meets all of "what is never
    done".** *)
Theorem whole_call_never_done h s c a s' :
  ran S.Zlib_wrapped h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  S.never_done S.Zlib_wrapped h (c, a).
Proof.
  intros R H By. apply proven_is_never_done.
  split; [exact (whole_call_proven h s c a s' R H By)|].
  split; [exact (whole_call_bytes h s c a s' R H)|].
  exact (whole_call_exact h s c a s' R H By).
Qed.

(** **Every run of the function on a zlib stream meets the draft
    obligations:** [InflateStream.meets], which is all of "what is
    never done" and all of "what is always done", of every call that
    was given bytes, as were the calls before it. *)
Theorem run_meets cs es :
  run (start S.Zlib_wrapped) cs = Some es -> S.meets S.Zlib_wrapped es.
Proof.
  intros R h e rest E By.
  destruct (run_is_ran _ _ _ R h e rest E) as [s1 [s2 [Rn W]]].
  destruct e as [c a]. split.
  - exact (whole_call_never_done _ _ _ _ _ Rn W By).
  - exact (whole_call_always_done _ _ _ _ _ Rn W By).
Qed.

(** ** Every call answers

    The function counts down as it reads, and answers nothing if the
    count runs out.  It never does, at any state that calls reach from
    the start ([reachable_calls_always_answer] of [TotalCalls.v]).  So
    "meets" above is said of every list of calls, and of none
    vacuously. *)
Theorem whole_call_answers h s c :
  ran S.Zlib_wrapped h s -> exists a s', whole_call s c = Some (a, s').
Proof.
  intro R. destruct (ran_tracks _ _ R) as [w T]. unfold whole_call.
  destruct (TotalCalls.reachable_calls_always_answer _ _ (S.given c)
              (S.room c) (t_calls_f _ _ _ T)) as [stop [w' [n [rm E]]]].
  rewrite (t_under _ _ _ T). cbn [step]. rewrite E. cbv zeta.
  destruct (win s); try (eexists; eexists; reflexivity);
    match goal with
    | |- context [if ?b then _ else _] =>
        destruct b; eexists; eexists; reflexivity
    end.
Qed.

Lemma run_answers_from cs : forall h s,
  ran S.Zlib_wrapped h s -> exists es, run s cs = Some es.
Proof.
  induction cs as [|c cs IH]; intros h s R; cbn [run]; [now exists []|].
  destruct (whole_call_answers h s c R) as [a [s' E]]. rewrite E.
  destruct (IH _ _ (ran_call _ _ _ _ _ _ R E)) as [es Es]. rewrite Es.
  now eexists.
Qed.

(** **Whatever calls are made of a zlib stream, the function answers
    each, and the run meets the draft obligations.** *)
Theorem every_run_meets cs :
  exists es, run (start S.Zlib_wrapped) cs = Some es /\
             S.meets S.Zlib_wrapped es.
Proof.
  destruct (run_answers_from cs [] _ (ran_start _)) as [es E].
  exists es. split; [exact E | exact (run_meets cs es E)].
Qed.

(** ** How much is written: obligation 11

    The draft obligations keep the bound of 1,032 apart from [meets],
    as [expands_within], and mark it "to be established".  It holds of
    every run of the function on a zlib stream ([written_within] of
    [WholeExpands.v]), whatever the calls are given, bytes or not. *)
Theorem ran_expands h s :
  ran S.Zlib_wrapped h s ->
  length (S.all_written h) <= 1032 * length (S.all_used h).
Proof.
  intro R. destruct (ran_tracks _ _ R) as [w T].
  rewrite (t_written _ _ _ T).
  exact (written_within zlib_checks zlib_1_4 zlib_checks_follow
           zlib_unambiguous zlib_rows_within as_zlib true _ _
           (t_calls _ _ _ T)).
Qed.

Theorem run_expands cs es :
  run (start S.Zlib_wrapped) cs = Some es -> S.expands_within es.
Proof.
  intros R h e rest E.
  destruct (run_is_ran _ _ _ R h e rest E) as [s1 [s2 [Rn W]]].
  destruct e as [c a].
  exact (ran_expands _ _ (ran_call _ _ _ _ _ _ Rn W)).
Qed.

(** **Whatever calls are made of a zlib stream, the function answers
    each; the run meets the draft obligations; and no more than 1,032
    bytes are written for each byte used.** *)
Theorem every_run_meets_and_expands cs :
  exists es, run (start S.Zlib_wrapped) cs = Some es /\
             S.meets S.Zlib_wrapped es /\ S.expands_within es.
Proof.
  destruct (every_run_meets cs) as [es [E M]].
  exists es. split; [exact E|]. split; [exact M | exact (run_expands cs es E)].
Qed.
