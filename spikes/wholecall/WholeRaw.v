(** * The whole call of a raw Deflate stream meets the draft obligations

    [WholeMeets.v] shows that every run of the whole call on a zlib
    stream meets the draft obligations of [spikes/streamobligations].
    This file shows the same of a raw Deflate stream, at the window of
    32,768 bytes: [every_raw_run_meets_and_expands].

    The way is the one of [WholeMeets.v], and shorter, for a raw
    stream has no header, no check value and no dictionary.  What is
    kept after the calls so far is a state of step 4's function for
    the data, and of that state one of two things holds: its bytes are
    the bytes taken ([took2] of [CallRefuse.v]), or it has refused,
    and then no stream begins with the bytes taken.

    The obligations are a draft, and nothing here is about zlib's C. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts DeflateDecodeComplete ZlibStream
  ZlibDecode ZlibDecodeFacts Adler32 Adler32Facts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne CallTook CallRefuse CallAny CallEnds CallSettles TotalCalls Whole
  WholeFacts WholeWritten WholeHeader WholeEnd WholeExact WholeBytes
  WholeExpands WholeMeets.
Require InflateStream CaseFacts.
Import ListNotations.

Local Abbreviation Cs := (shaped (K := kept_state)).
Local Abbreviation zc := zlib_checks.

(** How the function for the data stopped, as the whole call names it. *)
Definition zs (stop : rstop) : zstop :=
  match stop with
  | RDone => ZDone
  | RWants => ZWants
  | RFull => ZFull
  | RRefused => ZRefused
  end.

(** ** The function for the data, after it has refused, and after the end *)

(** A state that has refused refuses again, and takes nothing. *)
Lemma failed_call (c : Cs) given room :
  snd c = true -> slow c given room = Some (RRefused, c, 0, room).
Proof. destruct c as [[k held] f]. cbn [snd]. intros ->. reflexivity. Qed.

(** A call that refuses leaves such a state. *)
Lemma refused_fails (c : Cs) given room (c' : Cs) taken room' :
  slow c given room = Some (RRefused, c', taken, room') -> snd c' = true.
Proof.
  destruct c as [[k held] f]. unfold slow, call_slow, shaped_call.
  destruct f; [intro H; inversion H; reflexivity|].
  destruct (room_call zlib_checks as_zlib k held given room)
    as [[[[st k'] rest] rm]|]; [|discriminate].
  cbv zeta. destruct st; intro H; inversion H; reflexivity.
Qed.

Lemma took_not_failed (c : Cs) T : took2 zc c T -> snd c = false.
Proof. destruct c as [[k held] f]. intros [[F _] _]. exact F. Qed.

(** What holds of a state and the bytes taken. *)
Definition at_raw (c : Cs) (T : list Z) : Prop :=
  took2 zc c T \/ (snd c = true /\ doomed zc T).

Lemma at_raw_call (c : Cs) T given room stop (c' : Cs) taken room' :
  at_raw c T -> slow c given room = Some (stop, c', taken, room') ->
  at_raw c' (T ++ firstn taken given) /\
  (stop = RRefused ->
   snd c' = true /\ doomed zc (T ++ firstn taken given)) /\
  (stop <> RRefused ->
   took2 zc c T /\ took2 zc c' (T ++ firstn taken given)) /\
  (snd c = true -> stop = RRefused /\ c' = c /\ taken = 0).
Proof.
  intros [Tk|[F D]] E.
  - assert (R : stop = RRefused \/ stop <> RRefused)
      by (destruct stop; first [now left | right; discriminate]).
    destruct R as [->|N].
    + pose proof (took2_refused zc zlib_1_4 zlib_checks_follow
                    zlib_checks_cover zlib_unambiguous as_zlib _ _ _ _ _ _ _
                    Tk E) as D.
      pose proof (refused_fails _ _ _ _ _ _ E) as F.
      split; [right; now split|]. split; [intros _; now split|].
      split; [intro X; now contradiction X|].
      intro X. rewrite (took_not_failed _ _ Tk) in X. discriminate X.
    + pose proof (took2_kept zc zlib_1_4 zlib_checks_follow
                    zlib_checks_cover zlib_unambiguous as_zlib true _ _ _ _ _
                    _ _ _ Tk E N) as Tk'.
      split; [now left|]. split; [intro X; now contradiction N|].
      split; [intros _; now split|].
      intro X. rewrite (took_not_failed _ _ Tk) in X. discriminate X.
  - rewrite (failed_call _ _ _ F) in E. injection E as <- <- <- <-.
    cbn [firstn]. rewrite app_nil_r.
    split; [right; now split|]. split; [intros _; now split|].
    split; [intro X; now contradiction X|].
    intros _. repeat split.
Qed.

(** After the end of the stream, a call given bytes ends it again: it
    takes nothing and writes nothing ([shaped_to_end] of
    [WholeEnd.v]). *)
Lemma done_call (c : Cs) T given room :
  took2 zc c T -> data_ended data_s zc c T ->
  all_bytes (T ++ given) ->
  exists (c' : Cs) room',
    slow c given room = Some (RDone, c', 0, room') /\ data_s c' = data_s c.
Proof.
  intros Tk En B.
  pose proof (En given (bytes_checked _ B)) as D.
  destruct (shaped_to_end zc zlib_1_4 zlib_checks_follow zlib_checks_cover
              zlib_unambiguous true c T given room _ _ Tk D
              ltac:(lia))
    as [c' [taken [room' [E [Ed [Eu _]]]]]].
  assert (taken = 0) by lia. subst taken.
  exists c', room'. split; [exact E | exact Ed].
Qed.

(** ** One whole call of a raw stream, taken apart *)

Lemma whole_call_r s c a s' (c0 : Cs) :
  under s = Bare (shaped_fast c0) ->
  whole_call s c = Some (a, s') ->
  (win s = No_memory /\ s' = s /\
   a = {| S.ret := S.Z_MEM_ERROR; S.used := 0; S.written := [];
          S.asked := false; S.total_in := counted_in s;
          S.total_out := counted_out s;
          S.adler := adler_of (under s) (counted_out s) |})
  \/
  (win s <> No_memory /\
   exists stop (c' : Cs) taken room' more,
     slow c0 (S.given c) (S.room c) = Some (stop, c', taken, room') /\
     data_s c' = data_s c0 ++ more /\
     under s' = Bare (shaped_fast c') /\
     S.used a = taken /\ S.written a = more /\
     S.asked a = asks_now s (Bare (shaped_fast c')) (zs stop) (S.how c) more /\
     ((S.asked a = true /\ S.granted c = false /\
       S.ret a = S.Z_MEM_ERROR /\ win s' = No_memory /\
       counted_in s' = counted_in s /\ counted_out s' = counted_out s /\
       S.total_in a = counted_in s /\ S.total_out a = counted_out s)
      \/
      ((S.asked a = false \/ S.granted c = true) /\
       S.ret a = ret_of (S.how c) (zs stop) taken more /\
       win s' = (if S.asked a then Made else win s) /\
       counted_in s' = counted_in s + taken /\
       counted_out s' = counted_out s + length more /\
       S.total_in a = counted_in s' /\ S.total_out a = counted_out s'))).
Proof.
  intros U H. unfold whole_call in H.
  destruct (win s) eqn:Wn.
  1,2: right; split; [discriminate|].
  3: { left. inversion H; subst. repeat split. }
  all: rewrite U in H; cbn [step] in H; rewrite call_fast_same in H;
    fold slow in H;
    destruct (slow c0 (S.given c) (S.room c))
      as [[[[stop c'] taken] room']|] eqn:E; [|discriminate];
    cbn [option_map answer_shaped_fast] in H;
    change (match stop with
            | RDone => ZDone
            | RWants => ZWants
            | RFull => ZFull
            | RRefused => ZRefused
            end) with (zs stop) in H;
    destruct (call_extends _ _ _ _ _ _ _ _ _ _ E) as [more Em];
    exists stop, c', taken, room', more;
    (split; [reflexivity|]); (split; [exact Em|]);
    cbn [data_so_far] in H; rewrite !data_f_same in H;
    rewrite Em, skipn_app, skipn_all, Nat.sub_diag in H; cbn [skipn app] in H;
    unfold asks_now; rewrite Wn.
  - destruct (wants_window (Bare (shaped_fast c')) (zs stop) (S.how c) more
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

(** ** What holds of the events of a raw stream and of what is kept

    Whatever the calls are given, bytes or not. *)

Record rbase (h : list S.event) (s : whole) (c : Cs) : Prop :=
  { b_under : under s = Bare (shaped_fast c);
    b_at : at_raw c (S.all_used h);
    b_failed : snd c = true ->
               exists e, In e h /\ S.ret (snd e) = S.Z_DATA_ERROR;
    b_bytes : kept_bytes c;
    b_fine : fine_c c;
    b_within : within c (length (S.all_used h));
    b_written : S.all_written h = data_s c;
    b_in : counted_in s = length (S.all_used (S.counted h));
    b_out : counted_out s = length (S.all_written (S.counted h));
    b_all_counted : win s <> No_memory -> S.counted h = h;
    b_unasked : win s = Unasked ->
                forall e, In e h -> S.asked (snd e) = false;
    b_made : win s = Made ->
             exists e, In e h /\ S.asked (snd e) = true;
    b_refused : win s = No_memory ->
                exists e, In e h /\ S.ret (snd e) = S.Z_MEM_ERROR;
    b_memory : forall e, In e h -> S.ret (snd e) = S.Z_MEM_ERROR ->
               win s = No_memory }.

Theorem start_base : rbase [] (start S.Raw) shaped_start.
Proof.
  split; cbn; try reflexivity; try lia; try (intros; contradiction);
    try discriminate.
  - left. exact (took2_start zc).
  - constructor.
Qed.

(** A refusal asks for no window. *)
Lemma asks_refused s u how more : asks_now s u ZRefused how more = false.
Proof. unfold asks_now, wants_window. destruct (win s), more; reflexivity. Qed.

(** A call that writes nothing asks for no window. *)
Lemma asks_nothing s u stop how : asks_now s u stop how [] = false.
Proof. unfold asks_now, wants_window. destruct (win s); reflexivity. Qed.

(** **One more call keeps it.** *)
Theorem call_base h s c0 c a s' :
  rbase h s c0 -> whole_call s c = Some (a, s') ->
  (win s = No_memory /\ rbase (h ++ [(c, a)]) s' c0 /\
   S.ret a = S.Z_MEM_ERROR /\ S.used a = 0 /\ S.written a = [] /\
   S.asked a = false /\ S.total_in a = counted_in s' /\
   S.total_out a = counted_out s')
  \/
  (win s <> No_memory /\
   exists stop (c' : Cs) taken room' more,
     slow c0 (S.given c) (S.room c) = Some (stop, c', taken, room') /\
     data_s c' = data_s c0 ++ more /\
     rbase (h ++ [(c, a)]) s' c' /\
     S.used a = taken /\ S.written a = more /\
     S.asked a = asks_now s (Bare (shaped_fast c')) (zs stop) (S.how c) more /\
     S.total_in a = counted_in s' /\ S.total_out a = counted_out s' /\
     ((S.asked a = true /\ S.granted c = false /\
       S.ret a = S.Z_MEM_ERROR /\ win s' = No_memory)
      \/
      ((S.asked a = false \/ S.granted c = true) /\
       S.ret a = ret_of (S.how c) (zs stop) taken more /\
       win s' = (if S.asked a then Made else win s)))).
Proof.
  intros T H.
  destruct (whole_call_r _ _ _ _ _ (b_under _ _ _ T) H)
    as [[Wn [-> ->]]
       |[Wn [stop [c' [taken [room' [more [E [Em [U' [Eu [Ew [Ea Cases]]]]]]]]]]]]].
  - (* after a refusal of memory *)
    left. split; [exact Wn|]. split; [|cbn; repeat split].
    split;
      rewrite ?all_used_snoc, ?all_written_snoc, ?counted_snoc;
      cbn [fst snd S.taken S.used S.written S.ret firstn];
      rewrite ?memory_is_memory, ?app_nil_r.
    + exact (b_under _ _ _ T).
    + exact (b_at _ _ _ T).
    + intro F. destruct (b_failed _ _ _ T F) as [e [Ie Re]].
      exists e. split; [apply in_or_app; now left | exact Re].
    + exact (b_bytes _ _ _ T).
    + exact (b_fine _ _ _ T).
    + exact (b_within _ _ _ T).
    + exact (b_written _ _ _ T).
    + exact (b_in _ _ _ T).
    + exact (b_out _ _ _ T).
    + intro X. now contradiction X.
    + intro X. congruence.
    + intro X. congruence.
    + intros _. destruct (b_refused _ _ _ T Wn) as [e [Ie Re]].
      exists e. split; [apply in_or_app; now left | exact Re].
    + intros; exact Wn.
  - right. split; [exact Wn|]. exists stop, c', taken, room', more.
    split; [exact E|]. split; [exact Em|].
    destruct (at_raw_call _ _ _ _ _ _ _ _ (b_at _ _ _ T) E)
      as [At' [Ref [Kept Fail]]].
    assert (Tk : taken <= length (S.given c))
      by (unfold slow, call_slow in E; eapply takes_what_it_was_given;
          exact E).
    assert (Used' : S.all_used (h ++ [(c, a)])
                    = S.all_used h ++ firstn taken (S.given c)).
    { rewrite all_used_snoc. unfold S.taken. cbn [fst snd]. now rewrite Eu. }
    assert (Wr' : S.all_written (h ++ [(c, a)]) = data_s c').
    { rewrite all_written_snoc. cbn [snd].
      now rewrite Ew, Em, (b_written _ _ _ T). }
    assert (Failed' : snd c' = true ->
              exists e, In e (h ++ [(c, a)]) /\
                        S.ret (snd e) = S.Z_DATA_ERROR).
    { intro F.
      assert (R : stop = RRefused).
      { destruct stop; try reflexivity;
          destruct Kept as [_ K]; try discriminate;
          rewrite (took_not_failed _ _ K) in F; discriminate F. }
      subst stop. exists (c, a).
      split; [apply in_or_app; right; now left|]. cbn [snd zs] in *.
      rewrite asks_refused in Ea.
      destruct Cases as [[A _]|[_ [R _]]]; [congruence | exact R]. }
    assert (Within' : within c' (length (S.all_used (h ++ [(c, a)])))).
    { rewrite Used', length_app, length_firstn.
      exact (call_expands zc zlib_1_4 zlib_checks_follow zlib_unambiguous
               zlib_rows_within as_zlib true _ _ _ _ _ _ _ _ E
               (b_within _ _ _ T)). }
    assert (All : S.counted h = h) by exact (b_all_counted _ _ _ T Wn).
    assert (Base : rbase (h ++ [(c, a)]) s' c').
    { destruct Cases as [[A [G [R [Wn' [Ci [Co _]]]]]]
                        |[AG [R [Wn' [Ci [Co _]]]]]].
      + (* the window refused *)
        split.
        * exact U'.
        * now rewrite Used'.
        * exact Failed'.
        * exact (call_bytes _ _ _ _ _ _ _ _ _ _ E (b_bytes _ _ _ T)).
        * exact (raw_fine _ _ _ _ _ _ _ (b_fine _ _ _ T) E).
        * exact Within'.
        * exact Wr'.
        * rewrite counted_snoc. cbn [snd].
          rewrite R, memory_is_memory, app_nil_r, Ci. exact (b_in _ _ _ T).
        * rewrite counted_snoc. cbn [snd].
          rewrite R, memory_is_memory, app_nil_r, Co. exact (b_out _ _ _ T).
        * intro X. now contradiction X.
        * intro X. congruence.
        * intro X. congruence.
        * intros _. exists (c, a).
          split; [apply in_or_app; right; now left | exact R].
        * intros; exact Wn'.
      + (* the call counted *)
        assert (NM : (S.ret a =? S.Z_MEM_ERROR)%Z = false).
        { rewrite R. apply Z.eqb_neq. apply ret_of_not_memory. }
        assert (Wn'' : win s' <> No_memory).
        { rewrite Wn'. destruct (S.asked a); [discriminate | exact Wn]. }
        split.
        * exact U'.
        * now rewrite Used'.
        * exact Failed'.
        * exact (call_bytes _ _ _ _ _ _ _ _ _ _ E (b_bytes _ _ _ T)).
        * exact (raw_fine _ _ _ _ _ _ _ (b_fine _ _ _ T) E).
        * exact Within'.
        * exact Wr'.
        * rewrite counted_snoc. cbn [snd]. rewrite NM, all_used_snoc.
          rewrite length_app, <- (b_in _ _ _ T), Ci. unfold S.taken.
          cbn [fst snd]. rewrite Eu, length_firstn. lia.
        * rewrite counted_snoc. cbn [snd]. rewrite NM, all_written_snoc.
          rewrite length_app, <- (b_out _ _ _ T), Co. cbn [snd].
          now rewrite Ew.
        * intros _. rewrite counted_snoc. cbn [snd]. rewrite NM.
          now rewrite All.
        * intros Un e Ie. rewrite Wn' in Un.
          destruct (S.asked a) eqn:As; [discriminate|].
          apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]].
          -- exact (b_unasked _ _ _ T Un e Ie).
          -- exact As.
        * intros Md. rewrite Wn' in Md. destruct (S.asked a) eqn:As.
          -- exists (c, a).
             split; [apply in_or_app; right; now left | exact As].
          -- destruct (b_made _ _ _ T Md) as [e [Ie Ae]].
             exists e. split; [apply in_or_app; now left | exact Ae].
        * intro X. now contradiction Wn''.
        * intros e Ie Me. apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]].
          -- now contradiction Wn; exact (b_memory _ _ _ T e Ie Me).
          -- cbn [snd] in Me. rewrite R in Me.
             now contradiction (ret_of_not_memory _ _ _ _ Me). }
    split; [exact Base|]. split; [exact Eu|]. split; [exact Ew|].
    split; [exact Ea|].
    destruct Cases as [[A [G [R [Wn' [Ci [Co [Ti To]]]]]]]
                      |[AG [R [Wn' [Ci [Co [Ti To]]]]]]].
    + split; [congruence|]. split; [congruence|]. left. tauto.
    + split; [exact Ti|]. split; [exact To|]. right. tauto.
Qed.

(** So it holds of every run of a raw stream. *)
Theorem ran_base h s : ran S.Raw h s -> exists c, rbase h s c.
Proof.
  induction 1 as [|h s c a s' _ [c0 T] H].
  - exists shaped_start. exact start_base.
  - destruct (call_base _ _ _ _ _ _ T H)
      as [[_ [T' _]]|[_ [stop [c' [tk [rm [more [_ [_ [T' _]]]]]]]]]];
      [exists c0 | exists c']; exact T'.
Qed.

(** ** Every call answers *)
Theorem raw_call_answers h s c :
  ran S.Raw h s -> exists a s', whole_call s c = Some (a, s').
Proof.
  intro R. destruct (ran_base _ _ R) as [c0 T]. unfold whole_call.
  pose proof (raw_total c0 (S.given c) (S.room c) (b_fine _ _ _ T)) as N.
  rewrite (b_under _ _ _ T). cbn [step]. rewrite call_fast_same.
  destruct (call_slow zlib_checks as_zlib true c0 (S.given c) (S.room c))
    as [[[[stop c'] taken] room']|]; [|now contradiction N].
  cbn [option_map answer_shaped_fast]. cbv zeta.
  destruct (win s); try (eexists; eexists; reflexivity);
    match goal with
    | |- context [if ?b then _ else _] =>
        destruct b; eexists; eexists; reflexivity
    end.
Qed.

Lemma raw_run_answers_from cs : forall h s,
  ran S.Raw h s -> exists es, run s cs = Some es.
Proof.
  induction cs as [|c cs IH]; intros h s R; cbn [run]; [now exists []|].
  destruct (raw_call_answers h s c R) as [a [s' E]]. rewrite E.
  destruct (IH _ _ (ran_call _ _ _ _ _ _ R E)) as [es Es]. rewrite Es.
  now eexists.
Qed.

(** ** How much is written: obligation 11 *)
Theorem ran_raw_expands h s :
  ran S.Raw h s ->
  length (S.all_written h) <= 1032 * length (S.all_used h).
Proof.
  intro R. destruct (ran_base _ _ R) as [c0 T].
  rewrite (b_written _ _ _ T). pose proof (b_within _ _ _ T) as W.
  destruct c0 as [[k held] f]. destruct W as [_ W].
  unfold all_data in W. rewrite length_app in W.
  change (data_s (k, held, f)) with (written k). lia.
Qed.

(** ** After a call that was final

    Of calls that were given bytes.  A return value after which nothing
    more happens was "the stream has ended", and then the state is at
    the end of a stream; or it was "bad data", and then the state has
    refused; or memory was refused. *)

Record rfin (h : list S.event) (s : whole) (c : Cs) : Prop :=
  { f_final : forall e, In e h -> S.final (S.ret (snd e)) ->
              S.ret (snd e) <> S.Z_MEM_ERROR ->
              (S.ret (snd e) = S.Z_STREAM_END /\
               took2 zc c (S.all_used h) /\
               data_ended data_s zc c (S.all_used h)) \/
              (S.ret (snd e) = S.Z_DATA_ERROR /\ snd c = true);
    f_nofinal : win s = No_memory -> forall e, In e h ->
                S.final (S.ret (snd e)) -> S.ret (snd e) = S.Z_MEM_ERROR }.

(** After such a call, a call given bytes does nothing, and stops the
    same way. *)
Lemma settled_raw h s (c0 : Cs) e given room stop (c' : Cs) taken room' more :
  rfin h s c0 -> In e h -> S.final (S.ret (snd e)) ->
  S.ret (snd e) <> S.Z_MEM_ERROR ->
  all_bytes (S.all_used h ++ given) ->
  slow c0 given room = Some (stop, c', taken, room') ->
  data_s c' = data_s c0 ++ more ->
  taken = 0 /\ more = [] /\ code_of (zs stop) = S.ret (snd e) /\
  ((stop = RDone /\ took2 zc c' (S.all_used h) /\
    data_ended data_s zc c' (S.all_used h)) \/
   (stop = RRefused /\ c' = c0 /\ snd c0 = true)).
Proof.
  intros Fn Ie F M B E Em.
  destruct (f_final _ _ _ Fn e Ie F M) as [[Re [Tk En]]|[Re Fl]].
  - destruct (done_call c0 _ given room Tk En B) as [c1 [rm1 [E1 Ed]]].
    pose proof (took2_kept zc zlib_1_4 zlib_checks_follow zlib_checks_cover
                  zlib_unambiguous as_zlib true _ _ _ _ _ _ _ _ Tk E1
                  ltac:(discriminate)) as Tk1.
    pose proof (took2_end zc zlib_1_4 zlib_checks_follow zlib_checks_cover
                  zlib_unambiguous as_zlib true _ _ _ _ _ _ _ Tk E1) as En1.
    cbn [firstn] in Tk1, En1. rewrite app_nil_r in Tk1, En1.
    rewrite E1 in E. injection E as <- <- <- <-.
    rewrite Ed in Em. rewrite <- (app_nil_r (data_s c0)) in Em at 1.
    apply app_inv_head in Em. subst more.
    split; [reflexivity|]. split; [reflexivity|].
    split; [now rewrite Re|]. left. now split.
  - rewrite (failed_call _ _ _ Fl) in E. injection E as <- <- <- <-.
    rewrite <- (app_nil_r (data_s c0)) in Em at 1.
    apply app_inv_head in Em. subst more.
    split; [reflexivity|]. split; [reflexivity|].
    split; [now rewrite Re|]. right. now split.
Qed.

(** **One more call, given bytes, keeps both.** *)
Theorem apart_r h s c0 c a s' :
  rbase h s c0 -> rfin h s c0 -> whole_call s c = Some (a, s') ->
  all_bytes (S.all_used h ++ S.given c) ->
  (win s = No_memory /\ rbase (h ++ [(c, a)]) s' c0 /\
   rfin (h ++ [(c, a)]) s' c0 /\
   S.ret a = S.Z_MEM_ERROR /\ S.used a = 0 /\ S.written a = [] /\
   S.asked a = false /\ S.total_in a = counted_in s' /\
   S.total_out a = counted_out s')
  \/
  (win s <> No_memory /\
   exists stop (c' : Cs) taken room' more,
     slow c0 (S.given c) (S.room c) = Some (stop, c', taken, room') /\
     data_s c' = data_s c0 ++ more /\
     rbase (h ++ [(c, a)]) s' c' /\ rfin (h ++ [(c, a)]) s' c' /\
     S.used a = taken /\ S.written a = more /\
     S.asked a = asks_now s (Bare (shaped_fast c')) (zs stop) (S.how c) more /\
     S.total_in a = counted_in s' /\ S.total_out a = counted_out s' /\
     ((S.asked a = true /\ S.granted c = false /\
       S.ret a = S.Z_MEM_ERROR /\ win s' = No_memory)
      \/
      ((S.asked a = false \/ S.granted c = true) /\
       S.ret a = ret_of (S.how c) (zs stop) taken more /\
       win s' = (if S.asked a then Made else win s)))).
Proof.
  intros T Fn H B.
  destruct (call_base _ _ _ _ _ _ T H)
    as [[Wn [T' [R [U [Wr [As [Ti To]]]]]]]
       |[Wn [stop [c' [taken [room' [more
          [E [Em [T' [Eu [Ew [Ea [Ti [To Cases]]]]]]]]]]]]]]].
  - left. split; [exact Wn|]. split; [exact T'|].
    split; [|tauto]. split.
    + intros e Ie F M. exfalso. apply in_app_or in Ie.
      destruct Ie as [Ie|[<-|[]]].
      * exact (M (f_nofinal _ _ _ Fn Wn e Ie F)).
      * exact (M R).
    + intros _ e Ie F. apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]].
      * exact (f_nofinal _ _ _ Fn Wn e Ie F).
      * exact R.
  - right. split; [exact Wn|]. exists stop, c', taken, room', more.
    split; [exact E|]. split; [exact Em|]. split; [exact T'|].
    split; [|tauto].
    destruct (at_raw_call _ _ _ _ _ _ _ _ (b_at _ _ _ T) E)
      as [At' [Ref [Kept Fail]]].
    assert (Used' : S.all_used (h ++ [(c, a)])
                    = S.all_used h ++ firstn taken (S.given c)).
    { rewrite all_used_snoc. unfold S.taken. cbn [fst snd]. now rewrite Eu. }
    split.
    + intros e Ie F M. apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]].
      * destruct (settled_raw _ _ _ _ _ _ _ _ _ _ _ Fn Ie F M B E Em)
          as [T0 [M0 [Cd [[Sd [Tk' En']]|[Sr [Ec Fl]]]]]].
        -- left. subst stop. cbn [zs code_of] in Cd.
           rewrite Used', T0, firstn_O, app_nil_r. now split.
        -- right. subst stop c'. cbn [zs code_of] in Cd. now split.
      * cbn [snd] in F, M |- *.
        destruct Cases as [[_ [_ [R _]]]|[_ [R _]]]; [now contradiction M|].
        rewrite R in F. destruct (ret_of_final _ _ _ _ F) as [_ Which].
        destruct stop; cbn [zs] in *.
        -- left. split; [exact R|]. rewrite Used'.
           destruct (Kept ltac:(discriminate)) as [Tk0 Tk1].
           split; [exact Tk1|].
           exact (took2_end zc zlib_1_4 zlib_checks_follow zlib_checks_cover
                    zlib_unambiguous as_zlib true _ _ _ _ _ _ _ Tk0 E).
        -- exfalso. destruct Which as [X|[X|X]]; discriminate X.
        -- right. split; [exact R | exact (proj1 (Ref eq_refl))].
        -- exfalso. destruct Which as [X|[X|X]]; discriminate X.
    + intros Wn' e Ie F.
      destruct Cases as [[A [_ [R _]]]|[_ [_ Wn'']]].
      * apply in_app_or in Ie. destruct Ie as [Ie|[<-|[]]]; [|exact R].
        destruct (Z.eq_dec (S.ret (snd e)) S.Z_MEM_ERROR) as [M|M]; [exact M|].
        destruct (settled_raw _ _ _ _ _ _ _ _ _ _ _ Fn Ie F M B E Em)
          as [_ [M0 _]].
        rewrite M0, asks_nothing in Ea. congruence.
      * exfalso. rewrite Wn'' in Wn'.
        destruct (S.asked a); [discriminate Wn' | exact (Wn Wn')].
Qed.

(** So both hold of every run of a raw stream that was given bytes. *)
Theorem ran_fin h s :
  ran S.Raw h s -> (forall e, In e h -> all_bytes (S.given (fst e))) ->
  exists c, rbase h s c /\ rfin h s c.
Proof.
  induction 1 as [|h s c a s' R IH H]; intro B.
  - exists shaped_start. split; [exact start_base|].
    split; [intros e [] | intros _ e []].
  - destruct IH as [c0 [T Fn]];
      [intros e Ie; apply B; apply in_or_app; now left|].
    assert (Bg : all_bytes (S.all_used h ++ S.given c)).
    { apply Forall_app. split.
      - apply used_bytes. intros e Ie. apply B. apply in_or_app. now left.
      - exact (B (c, a) ltac:(apply in_or_app; right; now left)). }
    destruct (apart_r _ _ _ _ _ _ T Fn H Bg)
      as [[_ [T' [Fn' _]]]
         |[_ [stop [c' [tk [rm [more [_ [_ [T' [Fn' _]]]]]]]]]]];
      [exists c0 | exists c']; now split.
Qed.

(** ** A raw stream, decoded *)

Lemma whole_raw_decodes bytes data more :
  S.whole S.Raw bytes data -> all_bytes more ->
  inflate_as zc (bytes ++ more) = Decoded data (length bytes).
Proof.
  intros W B.
  exact (inflate_as_complete zc zlib_1_4 bytes data more zlib_checks_cover
           zlib_unambiguous W B).
Qed.

(** What the calls have written begins the data of every raw stream
    that begins with what they have taken ([took_begun] of
    [WholeWritten.v]). *)
Lemma base_begun h s (c0 : Cs) :
  rbase h s c0 ->
  forall more data, S.whole S.Raw (S.all_used h ++ more) data ->
    exists rest, data = S.all_written h ++ rest.
Proof.
  intros T more data W.
  pose proof (whole_raw_decodes _ _ [] W ltac:(constructor)) as D.
  rewrite app_nil_r in D. rewrite (b_written _ _ _ T).
  destruct (b_at _ _ _ T) as [Tk|[_ Dm]].
  - exact (took_begun zc zlib_1_4 zlib_checks_follow zlib_unambiguous c0 _ Tk
             more data _ D).
  - exfalso. exact (Dm more data _ D).
Qed.

(** No stream ends before the end of what the calls have taken
    ([took_no_more] of [WholeExact.v]). *)
Lemma base_exact h s (c0 : Cs) :
  rbase h s c0 -> all_bytes (S.all_used h) ->
  forall n data, n <= length (S.all_used h) ->
    S.whole S.Raw (firstn n (S.all_used h)) data ->
    n = length (S.all_used h).
Proof.
  intros T B n data Ln W.
  assert (Bs : all_bytes (skipn n (S.all_used h))).
  { unfold all_bytes in *.
    rewrite <- (firstn_skipn n (S.all_used h)) in B.
    apply Forall_app in B. exact (proj2 B). }
  pose proof (whole_raw_decodes _ _ _ W Bs) as D.
  rewrite firstn_skipn, length_firstn in D.
  destruct (b_at _ _ _ T) as [Tk|[_ Dm]].
  - pose proof (took_no_more zc zlib_1_4 zlib_checks_follow zlib_checks_cover
                  zlib_unambiguous c0 (S.all_used h) [] data
                  (Nat.min n (length (S.all_used h))) Tk) as L.
    rewrite app_nil_r in L. specialize (L D). lia.
  - exfalso. apply (Dm [] data (Nat.min n (length (S.all_used h)))).
    now rewrite app_nil_r.
Qed.

(** The return value of a call that goes on, by how the caller flushes. *)
Lemma ret_of_flush how stop taken more :
  match how with
  | S.Finish => ret_of how stop taken more <> S.Z_OK
  | S.No_flush | S.Sync_flush =>
      (ret_of how stop taken more = S.Z_OK -> 0 < taken \/ more <> []) /\
      (ret_of how stop taken more = S.Z_BUF_ERROR -> taken = 0 /\ more = [])
  end.
Proof.
  unfold ret_of, nothing.
  destruct how, stop, taken, more; cbn; repeat (split || intro);
    first [discriminate | reflexivity | lia | (right; discriminate)
          | (left; lia)].
Qed.

(** ** What is never done *)

(** **Every call of a raw stream meets all of "what is never
    done".** *)
Theorem raw_call_never_done h s c a s' :
  ran S.Raw h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  S.never_done S.Raw h (c, a).
Proof.
  intros Rn H By.
  destruct (ran_fin _ _ Rn) as [c0 [T Fn]];
    [intros e Ie; apply By; apply in_or_app; now left|].
  assert (Bytes : all_bytes (S.all_used (h ++ [(c, a)])))
    by exact (used_bytes _ By).
  assert (Bg : all_bytes (S.all_used h ++ S.given c)).
  { apply Forall_app. split.
    - apply used_bytes. intros e Ie. apply By. apply in_or_app. now left.
    - exact (By (c, a) ltac:(apply in_or_app; right; now left)). }
  destruct (apart_r _ _ _ _ _ _ T Fn H Bg)
    as [[Wn [T' [Fn' [R [U [Wr [As [Ti To]]]]]]]]
       |[Wn [stop [c' [taken [room' [more
          [E [Em [T' [Fn' [Eu [Ew [Ea [Ti [To Cases]]]]]]]]]]]]]]]].
  - (* after a refusal of memory *)
    unfold S.never_done. cbn [fst snd]. rewrite R, U, Wr, As.
    split. { right. right. unfold S.final. auto. }
    split. { lia. }
    split. { cbn. lia. }
    split. { constructor. }
    split. { exact (base_begun _ _ _ T'). }
    split. { intro X; discriminate X. }
    split. { exact (base_exact _ _ _ T' Bytes). }
    split. { intro X; discriminate X. }
    split. { intro X; discriminate X. }
    split. { intros _. right. exact (b_refused _ _ _ T Wn). }
    split. { intro X; discriminate X. }
    split. { intro X; discriminate X. }
    split. { intro X; discriminate X. }
    split.
    { intros e' Ie F. rewrite (f_nofinal _ _ _ Fn Wn e' Ie F).
      repeat split; reflexivity. }
    split.
    { destruct (S.how c); try (split; intro X; discriminate X).
      intro X; discriminate X. }
    split. { rewrite Ti. exact (b_in _ _ _ T'). }
    split. { rewrite To. exact (b_out _ _ _ T'). }
    split. { intro X; discriminate X. }
    split. { intro X; discriminate X. }
    split. { intros [X|X]; discriminate X. }
    intros [X|X]; discriminate X.
  - (* a call that the function for the data answers *)
    destruct (at_raw_call _ _ _ _ _ _ _ _ (b_at _ _ _ T) E)
      as [At' [Ref [Kept Fail]]].
    assert (Tk : taken <= length (S.given c))
      by (unfold slow, call_slow in E; eapply takes_what_it_was_given;
          exact E).
    destruct (call_room _ _ _ _ _ _ _ _ _ _ E) as [Rm1 [Rm2 Rm3]].
    assert (Lm : length more <= S.room c /\
                 (stop = RFull -> length more = S.room c)).
    { rewrite Em, length_app in Rm1.
      split; [lia | intro X; specialize (Rm3 X); lia]. }
    assert (Used' : S.all_used (h ++ [(c, a)])
                    = S.all_used h ++ firstn taken (S.given c)).
    { rewrite all_used_snoc. unfold S.taken. cbn [fst snd]. now rewrite Eu. }
    assert (Settled : forall e', In e' h -> S.final (S.ret (snd e')) ->
              S.ret (snd e') <> S.Z_MEM_ERROR ->
              taken = 0 /\ more = [] /\ code_of (zs stop) = S.ret (snd e') /\
              (stop = RDone \/ stop = RRefused) /\ S.asked a = false).
    { intros e' Ie F M.
      destruct (settled_raw _ _ _ _ _ _ _ _ _ _ _ Fn Ie F M Bg E Em)
        as [T0 [M0 [Cd Which]]].
      split; [exact T0|]. split; [exact M0|]. split; [exact Cd|].
      split; [destruct Which as [[X _]|[X _]]; [now left | now right]|].
      now rewrite Ea, M0, asks_nothing. }
    assert (F2 : S.ret a = S.Z_MEM_ERROR ->
                 S.asked a = true /\ S.granted c = false).
    { destruct Cases as [[A [G _]]|[_ [R _]]]; intro X; [now split|].
      rewrite R in X. now contradiction (ret_of_not_memory _ _ _ _ X). }
    assert (F3 : S.asked a = true -> S.granted c = false ->
                 S.ret a = S.Z_MEM_ERROR).
    { destruct Cases as [[_ [_ [R _]]]|[[A|G] _]]; intros X Y;
        [exact R | congruence | congruence]. }
    assert (F4 : forall z, z <> S.Z_MEM_ERROR -> S.ret a = z ->
                 ret_of (S.how c) (zs stop) taken more = z).
    { destruct Cases as [[_ [_ [R _]]]|[_ [R _]]]; intros z N X.
      - rewrite R in X. now contradiction N.
      - now rewrite <- R. }
    assert (Going : S.ret a = S.Z_OK \/ S.ret a = S.Z_BUF_ERROR ->
                    stop = RWants \/ stop = RFull).
    { intro X.
      assert (G : zs stop = ZWants \/ zs stop = ZFull).
      { destruct X as [X|X];
          apply (ret_of_goes_on (S.how c) (zs stop) taken more);
          [left | right]; apply F4; try exact X; discriminate. }
      destruct stop; cbn [zs] in G; destruct G as [G|G];
        first [discriminate G | now left | now right]. }
    unfold S.never_done. cbn [fst snd]. unfold S.event in *.
    split.
    { destruct Cases as [[_ [_ [R _]]]|[_ [R _]]]; rewrite R.
      - right. right. unfold S.final. auto.
      - apply ret_of_codes. }
    split. { now rewrite Eu. }
    split. { rewrite Ew. exact (proj1 Lm). }
    split.
    { rewrite Ew.
      pose proof (kept_bytes_written _ (b_bytes _ _ _ T')) as Bw.
      rewrite Em in Bw. apply Forall_app in Bw. exact (proj2 Bw). }
    split. { exact (base_begun _ _ _ T'). }
    split.
    { (* the stream has ended *) intro X.
      assert (Z : zs stop = ZDone).
      { apply (ret_of_which (S.how c) (zs stop) taken more ZDone);
          [now left|]. apply F4; [discriminate | exact X]. }
      destruct stop; try discriminate Z.
      destruct (Kept ltac:(discriminate)) as [Tk0 _].
      pose proof (took2_end zc zlib_1_4 zlib_checks_follow zlib_checks_cover
                    zlib_unambiguous as_zlib true _ _ _ _ _ _ _ Tk0 E) as En.
      rewrite <- Used' in En.
      pose proof (En [] ltac:(rewrite app_nil_r; exact (bytes_checked _ Bytes)))
        as D.
      rewrite app_nil_r in D.
      apply CaseFacts.decoded_is_whole; [exact Bytes|].
      cbn [CaseFacts.decode]. unfold zlib_inflate.
      rewrite D. now rewrite (b_written _ _ _ T'). }
    split. { exact (base_exact _ _ _ T' Bytes). }
    split.
    { (* bad data *) intros X [mo [d Wh]].
      assert (Z : zs stop = ZRefused).
      { apply (ret_of_which (S.how c) (zs stop) taken more ZRefused);
          [right; now left|]. apply F4; [discriminate | exact X]. }
      destruct stop; try discriminate Z.
      destruct (Ref eq_refl) as [_ Dm].
      pose proof (whole_raw_decodes _ _ [] Wh ltac:(constructor)) as D.
      rewrite app_nil_r, Used' in D. exact (Dm mo d _ D). }
    split.
    { (* no dictionary is asked for *) intro X. exfalso.
      apply F4 in X; [|discriminate]. unfold ret_of in X.
      destruct stop; cbn [zs] in X; try discriminate X;
        destruct (is_finish (S.how c) || nothing taken more);
        discriminate X. }
    split. { intro X. left. exact (F2 X). }
    split. { exact F3. }
    split.
    { intros X. rewrite Ea in X. unfold asks_now in X.
      destruct (win s) eqn:W; try discriminate X.
      exact (b_unasked _ _ _ T W). }
    split.
    { intros X. rewrite Ew. intro Mt. rewrite Ea, Mt, asks_nothing in X.
      discriminate X. }
    split.
    { (* after a final call *) intros e' Ie F.
      destruct (Z.eq_dec (S.ret (snd e')) S.Z_MEM_ERROR) as [M|M].
      - now contradiction Wn; exact (b_memory _ _ _ T e' Ie M).
      - destruct (Settled e' Ie F M) as [X2 [X3 [Cd [Sd X4]]]].
        rewrite Eu, Ew, X2, X3. repeat split; try assumption.
        destruct Cases as [[A _]|[_ [R _]]]; [congruence|].
        rewrite R, <- Cd. destruct Sd as [->| ->]; reflexivity. }
    split.
    { revert F4. generalize (ret_of_flush (S.how c) (zs stop) taken more).
      destruct (S.how c); intros Fl F4;
        first [ destruct Fl as [Fa Fb]; split; intro X; rewrite Eu, Ew;
                [apply Fa | apply Fb]; (apply F4; [discriminate | exact X])
              | intro X; apply Fl; apply F4; [discriminate | exact X] ]. }
    split. { rewrite Ti. exact (b_in _ _ _ T'). }
    split. { rewrite To. exact (b_out _ _ _ T'). }
    split. { intro X; discriminate X. }
    split. { intro X; discriminate X. }
    split.
    { intro X. destruct (Going X) as [->| ->].
      - left. rewrite Eu. unfold slow, call_slow in E.
        eapply wants_takes_all. exact E.
      - right. rewrite Ew. exact (proj2 Lm eq_refl). }
    (* the next byte is settled *)
    intros X L. rewrite Eu in L.
    destruct (Going X) as [->| ->].
    { exfalso. unfold slow, call_slow in E.
      pose proof (wants_takes_all _ _ _ _ _ _ _ _ _ E) as Wt. lia. }
    destruct (Kept ltac:(discriminate)) as [Tk0 _].
    assert (Ef : call_fast zc as_zlib true (shaped_fast c0) (S.given c)
                   (S.room c)
                 = Some (RFull, shaped_fast c', taken, room')).
    { rewrite call_fast_same. fold slow. now rewrite E. }
    pose proof (raw_full_call_settles_next true c0 _ _ _ _ _ _ Tk0 Ef) as N.
    rewrite Used', (b_written _ _ _ T'), <- (data_f_same c'). exact N.
Qed.

(** ** What is always done *)

(** **Every call of a raw stream meets all of "what is always
    done".**  The three clauses of a zlib stream's header say nothing
    of a raw stream.  What is left: a call that has the rest of the
    stream, and room for the data, ends the stream ([shaped_to_end] of
    [WholeEnd.v]); and a call with room writes, when all the stream is
    used and not all its data is written ([shaped_on_way] of
    [CallEnds.v]). *)
Theorem raw_call_always_done h s c a s' :
  ran S.Raw h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  S.always_done S.Raw h (c, a).
Proof.
  intros Rn H By. destruct (ran_base _ _ Rn) as [c0 T].
  unfold S.always_done. cbn [fst snd]. intro NoF.
  split; [intro X; discriminate X|].
  split; [intro X; discriminate X|].
  split; [intro X; discriminate X|].
  intro AG.
  assert (Bg : all_bytes (S.given c))
    by exact (By (c, a) ltac:(apply in_or_app; right; now left)).
  assert (Bu : all_bytes (S.all_used h)).
  { apply used_bytes. intros e Ie. apply By. apply in_or_app. now left. }
  destruct (call_base _ _ _ _ _ _ T H)
    as [[Wn _]
       |[Wn [stop [c' [taken [room' [more
          [E [Em [T' [Eu [Ew [Ea [Ti [To Cases]]]]]]]]]]]]]]].
  { exfalso. destruct (b_refused _ _ _ T Wn) as [e [Ie Re]].
    apply (NoF e Ie). unfold S.final. rewrite Re. auto. }
  assert (Tk0 : took2 zc c0 (S.all_used h)).
  { destruct (b_at _ _ _ T) as [Tk0|[Fl _]]; [exact Tk0|].
    exfalso. destruct (b_failed _ _ _ T Fl) as [e [Ie Re]].
    apply (NoF e Ie). unfold S.final. rewrite Re. auto. }
  assert (RetOf : S.ret a = ret_of (S.how c) (zs stop) taken more).
  { destruct Cases as [[A [G _]]|[_ [R _]]]; [|exact R].
    specialize (AG A). congruence. }
  split; [|split].
  - (* the rest of the stream, and room for the data *)
    intros n data W Le. rewrite RetOf.
    assert (Bs : all_bytes (skipn n (S.given c))).
    { unfold all_bytes in *. rewrite <- (firstn_skipn n (S.given c)) in Bg.
      apply Forall_app in Bg. exact (proj2 Bg). }
    pose proof (whole_raw_decodes _ _ _ W Bs) as D.
    rewrite <- app_assoc, firstn_skipn in D.
    destruct (shaped_to_end zc zlib_1_4 zlib_checks_follow zlib_checks_cover
                zlib_unambiguous true c0 _ (S.given c) (S.room c) data _ Tk0 D
                ltac:(rewrite <- (b_written _ _ _ T); exact Le))
      as [c1 [tk1 [rm1 [E1 _]]]].
    unfold slow in E. rewrite E1 in E. injection E as <- <- <- <-.
    reflexivity.
  - intro X; discriminate X.
  - (* all the stream used, and not all its data written *)
    assert (Dr : forall data, S.all_data S.Raw (S.all_used h) data ->
              S.all_written h <> data -> 0 < S.room c -> S.written a <> []).
    { intros data Ad Nw Pos.
      pose proof (whole_raw_decodes _ _ (S.given c) Ad Bg) as D.
      assert (Far : not_far c0).
      { pose proof (proj2 Tk0) as Dm. clear - Dm D.
        destruct c0 as [[k held] failed]. cbn [not_far].
        destruct (passed_far k) eqn:F; [|reflexivity].
        exfalso. exact (Dm eq_refl (S.given c) data _ D). }
      destruct (shaped_on_way zc zlib_1_4 zlib_checks_follow zlib_unambiguous
                  as_zlib true c0 _ (S.given c) (S.room c) data _
                  (proj1 Tk0) Far D Pos)
        as [st [c1 [tk [rm [Ec [St [_ [Gr Le]]]]]]]].
      assert (Hb : forallb is_byteb (S.all_used h ++ S.given c) = true).
      { apply bytes_checked. apply Forall_app. now split. }
      rewrite Ew. intro Mt. rewrite Mt, app_nil_r in Em.
      unfold slow in E. rewrite Ec in E. injection E as <- <- <- <-.
      destruct St as [->| ->].
      - pose proof (took2_end zc zlib_1_4 zlib_checks_follow
                      zlib_checks_cover zlib_unambiguous as_zlib true _ _ _ _
                      _ _ _ Tk0 Ec) as En.
        specialize (En (skipn tk (S.given c))).
        rewrite <- app_assoc, firstn_skipn in En. specialize (En Hb).
        rewrite D in En. injection En as Ed _.
        apply Nw. rewrite (b_written _ _ _ T), <- Em. now symmetry.
      - specialize (Gr eq_refl). rewrite Em in Gr. lia. }
    destruct (S.how c); first [exact Dr | exact I].
Qed.

(** ** The obligations whole *)

(** **Every run of the function on a raw Deflate stream meets the draft
    obligations:** [InflateStream.meets], which is all of "what is
    never done" and all of "what is always done", of every call that
    was given bytes, as were the calls before it. *)
Theorem raw_run_meets cs es :
  run (start S.Raw) cs = Some es -> S.meets S.Raw es.
Proof.
  intros R h e rest E By.
  destruct (run_is_ran _ _ _ R h e rest E) as [s1 [s2 [Rn W]]].
  destruct e as [c a]. split.
  - exact (raw_call_never_done _ _ _ _ _ Rn W By).
  - exact (raw_call_always_done _ _ _ _ _ Rn W By).
Qed.

(** **Whatever calls are made of a raw stream, the function answers
    each, and the run meets the draft obligations.** *)
Theorem every_raw_run_meets cs :
  exists es, run (start S.Raw) cs = Some es /\ S.meets S.Raw es.
Proof.
  destruct (raw_run_answers_from cs [] _ (ran_start _)) as [es E].
  exists es. split; [exact E | exact (raw_run_meets cs es E)].
Qed.

Theorem raw_run_expands cs es :
  run (start S.Raw) cs = Some es -> S.expands_within es.
Proof.
  intros R h e rest E.
  destruct (run_is_ran _ _ _ R h e rest E) as [s1 [s2 [Rn W]]].
  destruct e as [c a].
  exact (ran_raw_expands _ _ (ran_call _ _ _ _ _ _ Rn W)).
Qed.

(** **Whatever calls are made of a raw Deflate stream, the function
    answers each; the run meets the draft obligations; and no more than
    1,032 bytes are written for each byte used.** *)
Theorem every_raw_run_meets_and_expands cs :
  exists es, run (start S.Raw) cs = Some es /\
             S.meets S.Raw es /\ S.expands_within es.
Proof.
  destruct (every_raw_run_meets cs) as [es [E M]].
  exists es. split; [exact E|].
  split; [exact M | exact (raw_run_expands cs es E)].
Qed.

(** **And so of both kinds of stream.** *)
Theorem every_run_of_either_kind k cs :
  exists es, run (start k) cs = Some es /\
             S.meets k es /\ S.expands_within es.
Proof.
  destruct k.
  - exact (every_run_meets_and_expands cs).
  - exact (every_raw_run_meets_and_expands cs).
Qed.

(** ** One call, of either kind

    The statements of [WholeMeets.v] and of this file, said of a kind
    of stream that is not named.  [WholeLoop.v] stands on these. *)

Theorem any_call_answers k h s c :
  ran k h s -> exists a s', whole_call s c = Some (a, s').
Proof.
  destruct k; [apply whole_call_answers | apply raw_call_answers].
Qed.

Theorem any_call_never_done k h s c a s' :
  ran k h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  S.never_done k h (c, a).
Proof.
  destruct k; [apply whole_call_never_done | apply raw_call_never_done].
Qed.

Theorem any_call_always_done k h s c a s' :
  ran k h s -> whole_call s c = Some (a, s') ->
  (forall e', In e' (h ++ [(c, a)]) -> all_bytes (S.given (fst e'))) ->
  S.always_done k h (c, a).
Proof.
  destruct k; [apply whole_call_always_done | apply raw_call_always_done].
Qed.

Theorem any_ran_expands k h s :
  ran k h s -> length (S.all_written h) <= 1032 * length (S.all_used h).
Proof. destruct k; [apply ran_expands | apply ran_raw_expands]. Qed.
