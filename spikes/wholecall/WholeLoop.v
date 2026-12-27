(** * The caller's loop, as a program over the function

    The design of Milestone 4 asks, for step 6, that the caller's loop
    be a program over the function, proven to reach a stop within its
    bound, "for a stream and for any other finite input", and that
    "its answer tells apart a real stop, a list of calls that ran out,
    and a failure inside".

    [caller] is that program, for a zlib stream or for a raw Deflate
    stream, as its first argument says.  It is the loop of
    [InflateLoop.follows]: at each call it gives input while any is
    left, at least a byte of it, and room for at least a byte; it uses
    [Z_NO_FLUSH] or [Z_SYNC_FLUSH]; every request for memory is
    granted; and it stops at any return but [Z_OK].  How much it gives,
    how much room, and which of the two flush values, is its [cuts]:
    any function of the number of the call.

    Its answer is one of three: it stopped, at a call that returned
    other than [Z_OK]; the count of calls it was allowed ran out; or a
    call answered nothing.

    - [caller_never_fails]: the third never happens.
    - [caller_stops]: for any input of [n] bytes, allowed more than
      [1033 * n + 1] calls, it stops.  This rests on the bound of
      1,032, proven in [WholeExpands.v].
    - [caller_of_stream]: for input that begins with a stream of [N]
      bytes with [M] of data, allowed more than [N + M + 1] calls, it
      stops with [Z_STREAM_END], exactly the data written, and exactly
      the stream used.
    - [same_end_however_cut]: so two callers that cut differently end
      the same.

    The obligations are a draft, and nothing here is about zlib's C. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream Adler32.
Require Import Whole WholeMeets WholeRaw.
Require InflateStream InflateLoop.
Import ListNotations.

Module L := InflateLoop.

(** ** The events of calls made one after another *)

Lemma snoc_split {A} (acc : list A) (x : A) h e rest :
  acc ++ [x] = h ++ e :: rest ->
  (rest = [] /\ h = acc /\ e = x) \/
  (exists rest', rest = rest' ++ [x] /\ acc = h ++ e :: rest').
Proof.
  destruct rest as [|y front] using rev_ind; intro E.
  - left. apply app_inj_tail in E. destruct E as [-> ->]. auto.
  - right. exists front.
    change (h ++ e :: front ++ [y]) with (h ++ (e :: front) ++ [y]) in E.
    rewrite app_assoc in E. apply app_inj_tail in E. destruct E as [-> ->].
    auto.
Qed.

Lemma ran_split k es s :
  ran k es s ->
  forall h e rest, es = h ++ e :: rest ->
    exists s1 s2, ran k h s1 /\ whole_call s1 (fst e) = Some (snd e, s2).
Proof.
  induction 1 as [|h0 s c a s' R IH W]; intros h e rest E.
  - now destruct h.
  - destruct (snoc_split _ _ _ _ _ E) as [[_ [-> ->]]|[rest' [_ E']]].
    + exists s, s'. split; [exact R | exact W].
    + exact (IH _ _ _ E').
Qed.

(** ** Of a kind of stream

    What follows, to the end of the section, is said of a zlib stream
    and of a raw Deflate stream alike. *)

Section Kind.
Variable k : S.kind.

(** The calls made so far of a stream of the kind meet the draft
    obligations, and are within the bound of 1,032. *)
Theorem ran_meets es s : ran k es s -> S.meets k es.
Proof.
  intros R h e rest E By.
  destruct (ran_split _ _ _ R h e rest E) as [s1 [s2 [Rn W]]].
  destruct e as [c a]. split.
  - exact (any_call_never_done _ _ _ _ _ _ Rn W By).
  - exact (any_call_always_done _ _ _ _ _ _ Rn W By).
Qed.

Theorem ran_expands_within es s :
  ran k es s -> S.expands_within es.
Proof.
  intros R h e rest E.
  destruct (ran_split _ _ _ R h e rest E) as [s1 [s2 [Rn W]]].
  destruct e as [c a].
  exact (any_ran_expands _ _ _ (ran_call _ _ _ _ _ _ Rn W)).
Qed.

(** ** A loop of calls

    [loop next allowed s acc] calls the function again and again.  The
    call made after the events [acc] is [next acc].  It stops at the
    first call that returns other than [Z_OK], and says what the
    function then keeps.  It makes no more than [allowed] calls. *)
Inductive outcome : Type :=
| Stopped (es : list S.event) (s : whole)
| Ran_out (es : list S.event)
| Failed (es : list S.event).

Fixpoint loop (next : list S.event -> S.call) (allowed : nat)
    (s : whole) (acc : list S.event) : outcome :=
  match allowed with
  | 0 => Ran_out acc
  | Datatypes.S f =>
      let c := next acc in
      match whole_call s c with
      | None => Failed acc
      | Some (a, s') =>
          if (S.ret a =? S.Z_OK)%Z
          then loop next f s' (acc ++ [(c, a)])
          else Stopped (acc ++ [(c, a)]) s'
      end
  end.

(** The events are those of such a loop: each call is the one [next]
    makes after the events before it, and each of those returned
    [Z_OK]. *)
Definition looped (next : list S.event -> S.call) (es : list S.event)
  : Prop :=
  forall h e rest, es = h ++ e :: rest ->
    fst e = next h /\ (forall e', In e' h -> S.ret (snd e') = S.Z_OK).

Lemma looped_nil next : looped next [].
Proof. intros h e rest E. now destruct h. Qed.

Lemma looped_snoc next acc a :
  looped next acc ->
  (forall e, In e acc -> S.ret (snd e) = S.Z_OK) ->
  looped next (acc ++ [(next acc, a)]).
Proof.
  intros F Ok h e rest E.
  destruct (snoc_split _ _ _ _ _ E) as [[_ [-> ->]]|[rest' [_ E']]].
  - split; [reflexivity | exact Ok].
  - exact (F _ _ _ E').
Qed.

Lemma loop_goes next : forall allowed s acc,
  ran k acc s -> looped next acc ->
  (forall e, In e acc -> S.ret (snd e) = S.Z_OK) ->
  match loop next allowed s acc with
  | Stopped es s' =>
      exists h e, es = h ++ [e] /\ ran k es s' /\
                  looped next es /\ S.ret (snd e) <> S.Z_OK
  | Ran_out es =>
      exists s', ran k es s' /\ looped next es /\
                 length es = length acc + allowed
  | Failed _ => False
  end.
Proof.
  induction allowed as [|f IH]; intros s acc R F Ok; cbn [loop].
  - exists s. split; [exact R|]. split; [exact F | lia].
  - cbv zeta.
    destruct (any_call_answers k acc s (next acc) R) as [a [s' W]].
    rewrite W.
    pose proof (ran_call _ _ _ _ _ _ R W) as R'.
    pose proof (looped_snoc next acc a F Ok) as F'.
    destruct (S.ret a =? S.Z_OK)%Z eqn:Eq.
    + apply Z.eqb_eq in Eq.
      assert (Ok' : forall e, In e (acc ++ [(next acc, a)]) ->
                              S.ret (snd e) = S.Z_OK).
      { intros e In. apply in_app_or in In. destruct In as [In|[<-|[]]];
          [exact (Ok _ In) | exact Eq]. }
      specialize (IH s' _ R' F' Ok').
      destruct (loop next f s' (acc ++ [(next acc, a)])) as [es s2|es|es];
        try exact IH.
      destruct IH as [s2 [R2 [F2 L2]]]. exists s2.
      split; [exact R2|]. split; [exact F2|].
      rewrite L2, length_app. cbn [length]. lia.
    + apply Z.eqb_neq in Eq. exists acc, (next acc, a).
      split; [reflexivity|]. split; [exact R'|]. split; [exact F'|exact Eq].
Qed.

Lemma loop_from_start next allowed :
  match loop next allowed (start k) [] with
  | Stopped es s' =>
      exists h e, es = h ++ [e] /\ ran k es s' /\
                  looped next es /\ S.ret (snd e) <> S.Z_OK
  | Ran_out es =>
      exists s', ran k es s' /\ looped next es /\
                 length es = allowed
  | Failed _ => False
  end.
Proof.
  exact (loop_goes next allowed _ [] (ran_start _) (looped_nil next)
           (fun e (I : In e []) => match I with end)).
Qed.

(** ** The caller's loop *)

(** How a caller cuts one call: the bytes it gives beyond the first, the
    room beyond the first byte, and whether it uses [Z_SYNC_FLUSH]. *)
Record cut : Type := { bytes_more : nat; room_more : nat; sync : bool }.

(** The call the caller makes after the events [acc]. *)
Definition next_call (cuts : nat -> cut) (inp : list Z)
    (acc : list S.event) : S.call :=
  let ct := cuts (length acc) in
  {| S.given := firstn (Datatypes.S (bytes_more ct))
                  (skipn (length (S.all_used acc)) inp);
     S.room := Datatypes.S (room_more ct);
     S.how := if sync ct then S.Sync_flush else S.No_flush;
     S.granted := true |}.

Definition caller (cuts : nat -> cut) (inp : list Z) (allowed : nat)
  : outcome :=
  loop (next_call cuts inp) allowed (start k) [].

(** Its calls are those of the loop of [InflateLoop.follows]. *)
Lemma looped_follows cuts inp es :
  looped (next_call cuts inp) es -> L.follows inp es.
Proof.
  intros F h e rest E. destruct (F h e rest E) as [-> Ok].
  cbn [fst snd next_call S.given S.room S.how S.granted].
  split; [eexists; reflexivity|]. split.
  - intro Em.
    destruct (skipn (length (S.all_used h)) inp) as [|x l] eqn:Sk;
      [|discriminate].
    apply (f_equal (@length Z)) in Sk. rewrite length_skipn in Sk.
    cbn [length] in Sk. lia.
  - split; [lia|]. split; [destruct (sync _); discriminate|].
    split; [reflexivity | exact Ok].
Qed.

(** ** What is proven of it *)

(** **No call answers nothing.** *)
Theorem caller_never_fails cuts inp allowed es :
  caller cuts inp allowed <> Failed es.
Proof.
  intro E. pose proof (loop_from_start (next_call cuts inp) allowed) as G.
  unfold caller in E. now rewrite E in G.
Qed.

(** **What a stop is:** the events are calls of the function from the
    start, made as the loop makes them; they meet the draft obligations
    and the bound of 1,032; and the last returned other than [Z_OK]. *)
Theorem caller_stopped cuts inp allowed es s' :
  caller cuts inp allowed = Stopped es s' ->
  exists h e, es = h ++ [e] /\ S.meets k es /\
              S.expands_within es /\ L.follows inp es /\
              S.ret (snd e) <> S.Z_OK.
Proof.
  intro E. pose proof (loop_from_start (next_call cuts inp) allowed) as G.
  unfold caller in E. rewrite E in G. destruct G as [h [e [Ees [R [F N]]]]].
  exists h, e. split; [exact Ees|]. split; [exact (ran_meets _ _ R)|].
  split; [exact (ran_expands_within _ _ R)|].
  split; [exact (looped_follows _ _ _ F) | exact N].
Qed.

(** **For any finite input, the loop stops,** allowed more than
    [1033 * n + 1] calls for [n] bytes. *)
Theorem caller_stops cuts inp allowed :
  all_bytes inp -> 1033 * length inp + 1 < allowed ->
  exists es s', caller cuts inp allowed = Stopped es s'.
Proof.
  intros By Al.
  pose proof (loop_from_start (next_call cuts inp) allowed) as G.
  unfold caller.
  destruct (loop (next_call cuts inp) allowed (start k) [])
    as [es s'|es|es]; [now exists es, s' | | destruct G].
  exfalso. destruct G as [s' [R [F Len]]].
  pose proof (L.loop_calls_any k inp es By (ran_meets _ _ R)
                (looped_follows _ _ _ F) (ran_expands_within _ _ R)).
  lia.
Qed.

(** **For input that begins with a stream,** of [N] bytes with the data
    [data]: allowed more than [N + length data + 1] calls, the loop
    stops with [Z_STREAM_END], has written exactly the data, and has
    used exactly the stream. *)
Theorem caller_of_stream cuts inp N data allowed :
  all_bytes inp -> N <= length inp ->
  S.whole k (firstn N inp) data ->
  N + length data + 1 < allowed ->
  exists h e s',
    caller cuts inp allowed = Stopped (h ++ [e]) s' /\
    S.ret (snd e) = S.Z_STREAM_END /\
    S.all_written (h ++ [e]) = data /\
    S.all_used (h ++ [e]) = firstn N inp.
Proof.
  intros By HN Wh Al.
  pose proof (loop_from_start (next_call cuts inp) allowed) as G.
  unfold caller.
  destruct (loop (next_call cuts inp) allowed (start k) [])
    as [es s'|es|es]; [| | destruct G].
  - destruct G as [h [e [-> [R [F N0]]]]]. exists h, e, s'.
    split; [reflexivity|].
    exact (L.loop_ends_stream k inp N data By HN Wh h e
             (ran_meets _ _ R) (looped_follows _ _ _ F) N0).
  - exfalso. destruct G as [s' [R [F Len]]].
    pose proof (L.loop_calls_stream k inp N data By HN Wh es
                  (ran_meets _ _ R) (looped_follows _ _ _ F)).
    lia.
Qed.

(** **The same end however it is cut.**  Two callers of the same input,
    which begins with a stream, each allowed enough calls: both stop,
    with the same return value, the same data and the same bytes
    used. *)
Theorem same_end_however_cut cuts cuts' inp N data allowed allowed' :
  all_bytes inp -> N <= length inp ->
  S.whole k (firstn N inp) data ->
  N + length data + 1 < allowed -> N + length data + 1 < allowed' ->
  exists h e s h' e' s',
    caller cuts inp allowed = Stopped (h ++ [e]) s /\
    caller cuts' inp allowed' = Stopped (h' ++ [e']) s' /\
    S.ret (snd e) = S.ret (snd e') /\
    S.all_written (h ++ [e]) = S.all_written (h' ++ [e']) /\
    S.all_used (h ++ [e]) = S.all_used (h' ++ [e']).
Proof.
  intros By HN Wh Al Al'.
  destruct (caller_of_stream cuts inp N data allowed By HN Wh Al)
    as [h [e [s [E [Rt [Wr Us]]]]]].
  destruct (caller_of_stream cuts' inp N data allowed' By HN Wh Al')
    as [h' [e' [s' [E' [Rt' [Wr' Us']]]]]].
  exists h, e, s, h', e', s'. split; [exact E|]. split; [exact E'|].
  split; [congruence|]. split; congruence.
Qed.

End Kind.

(** ** The program run

    Four runs, computed.  The stream is the ten bytes of a zlib stream
    whose data is [aa]. *)
Definition a_byte_at_a_time (_ : nat) : cut :=
  {| bytes_more := 0; room_more := 0; sync := false |}.
Definition much_at_once (_ : nat) : cut :=
  {| bytes_more := 99; room_more := 99; sync := true |}.
Definition aa_stream : list Z := [120; 156; 75; 76; 4; 0; 1; 37; 0; 195]%Z.

Definition returned (es : list S.event) : list Z :=
  map (fun e => S.ret (snd e)) es.

(** A byte at a time, with a byte of room: ten calls, the last
    [Z_STREAM_END]. *)
Example runs_to_the_end :
  exists es s',
    caller S.Zlib_wrapped a_byte_at_a_time aa_stream 20 = Stopped es s' /\
    returned es = [0; 0; 0; 0; 0; 0; 0; 0; 0; 1]%Z /\
    S.all_written es = [97; 97]%Z.
Proof. do 2 eexists. split; [vm_compute; reflexivity|]. split; reflexivity. Qed.

(** The same stream with two bytes after it, given at once: one call,
    and the two bytes are not used. *)
Example ends_in_one_call :
  exists es s',
    caller S.Zlib_wrapped much_at_once (aa_stream ++ [7; 7]%Z) 20
    = Stopped es s' /\
    returned es = [1]%Z /\ S.all_written es = [97; 97]%Z /\
    length (S.all_used es) = 10.
Proof. do 2 eexists. split; [vm_compute; reflexivity|]. repeat split; reflexivity. Qed.

(** Allowed five calls where ten are needed: the count ran out, and the
    answer says so. *)
Example count_runs_out :
  exists es,
    caller S.Zlib_wrapped a_byte_at_a_time aa_stream 5 = Ran_out es /\
    returned es = [0; 0; 0; 0; 0]%Z.
Proof. eexists. split; [vm_compute; reflexivity|]. reflexivity. Qed.

(** Input that is no stream: a stop at [Z_DATA_ERROR]. *)
Example stops_at_bad_data :
  exists es s',
    caller S.Zlib_wrapped a_byte_at_a_time [120; 156; 7]%Z 20
    = Stopped es s' /\
    returned es = [0; 0; -3]%Z.
Proof. do 2 eexists. split; [vm_compute; reflexivity|]. reflexivity. Qed.

(** Input that is the beginning of a stream and no more: when nothing
    is left to give, a call does nothing, and the loop stops at
    [Z_BUF_ERROR]. *)
Example stops_when_input_ends :
  exists es s',
    caller S.Zlib_wrapped a_byte_at_a_time [120; 156; 75]%Z 20
    = Stopped es s' /\
    returned es = [0; 0; 0; -5]%Z.
Proof. do 2 eexists. split; [vm_compute; reflexivity|]. reflexivity. Qed.

(** ** Two runs on a raw Deflate stream

    The stream is the letter A and a copy of twenty more, in four
    bytes: the one of the review of the plan. *)
Definition raw_stream : list Z := [115; 196; 6; 0]%Z.

(** A byte at a time, with a byte of room.  The four bytes are taken in
    four calls.  The calls after them are given nothing and write what
    is still to be copied: twenty-three calls, the last
    [Z_STREAM_END]. *)
Example a_raw_stream_runs_to_the_end :
  exists es s',
    caller S.Raw a_byte_at_a_time raw_stream 40 = Stopped es s' /\
    returned es = repeat 0%Z 22 ++ [1%Z] /\
    S.all_written es = repeat 65%Z 21 /\
    length (S.all_used es) = 4.
Proof. do 2 eexists. split; [vm_compute; reflexivity|]. repeat split; reflexivity. Qed.

(** Much at once, with a byte after the stream: one call, and the byte
    after is not used. *)
Example a_raw_stream_ends_in_one_call :
  exists es s',
    caller S.Raw much_at_once (raw_stream ++ [9]%Z) 40 = Stopped es s' /\
    returned es = [1]%Z /\ S.all_written es = repeat 65%Z 21 /\
    length (S.all_used es) = 4.
Proof. do 2 eexists. split; [vm_compute; reflexivity|]. repeat split; reflexivity. Qed.
