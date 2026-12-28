(** * The life of a stream, and uncompress2 as a program over the function

    Two things the design of Milestone 4 asks of step 6, for a zlib
    stream.

    - **The life of a stream.**  The draft obligations say what a
      caller may rely on from [inflateInit2] to [inflateEnd]: [lives].
      Here [inflateEnd] is [end_of], a function of what the function
      keeps: it gives back the state, and the window if the window was
      made.  [life_lives]: any calls of the function, ended that way,
      are a life that [lives].
    - **[uncompress2].**  [uncompress2_fn] is the function run in the
      pattern of [uncompr.c]: every call is given what is left of the
      source and what is left of the room, with [Z_NO_FLUSH], until a
      call returns other than [Z_OK].  Its result and its two lengths
      are worked out as [uncompr.c] works them out.
      [uncompress2_fn_meets]: whatever the source, the room and the
      allocator's answers, it returns; the stream's life [lives]; the
      call is as the draft's [uncompress2_calls] has it; and so it
      meets the second relation, [uncompress2_strong], and with it
      Milestone 2's relation for [uncompress2].

    For lengths that fit an [unsigned], as the draft text is.  The
    texts met here are drafts, and nothing here is about zlib's C. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream Adler32.
From fvzlib.api Require Uncompress.
Require Import Whole WholeMeets WholeLoop.
Require InflateStream Uncompress2 Uncompress2Calls UncompressPattern.
Import ListNotations.

Module U := Uncompress2Calls.
Module P := UncompressPattern.

(** ** The window is held once or not at all *)

Lemma granted_in_snoc h e :
  S.granted_in (h ++ [e])
  = S.granted_in h + (if S.asked (snd e) && S.granted (fst e) then 1 else 0).
Proof.
  unfold S.granted_in. rewrite filter_app, length_app. cbn [filter].
  now destruct (S.asked (snd e) && S.granted (fst e)).
Qed.

(** The calls were granted the window once if it is made, and not at
    all otherwise.  For either kind of stream. *)
Lemma ran_granted k h s :
  ran k h s ->
  S.granted_in h = match win s with Made => 1 | _ => 0 end.
Proof.
  induction 1 as [|h s c a s' R IH W]; [reflexivity|].
  rewrite granted_in_snoc. cbn [fst snd]. unfold whole_call in W.
  destruct (win s) eqn:Ws.
  - destruct (step (under s) (S.given c) (S.room c)) as [[[stop u'] taken]|];
      [|discriminate].
    cbv zeta in W.
    destruct (wants_window u' stop (S.how c) _) eqn:Ask;
      destruct (S.granted c) eqn:G; cbn [andb negb] in W;
      injection W as <- <-; cbn; rewrite ?Ws; lia.
  - destruct (step (under s) (S.given c) (S.room c)) as [[[stop u'] taken]|];
      [|discriminate].
    cbv zeta in W. cbn [andb] in W.
    injection W as <- <-; cbn; rewrite ?Ws; lia.
  - injection W as <- <-. cbn. rewrite Ws. lia.
Qed.

(** ** The life of a stream *)

(** [inflateEnd], of what the function keeps: it returns [Z_OK], and
    gives back the state, and the window if it was made. *)
Definition end_of (s : whole) : Z * list S.piece :=
  (S.Z_OK,
   match win s with
   | Made => [S.The_window; S.The_state]
   | _ => [S.The_state]
   end).

(** The life of a stream that was set up, called, and ended. *)
Definition life_of (es : list S.event) (s : whole) : S.life :=
  {| S.state_granted := true; S.init_ret := S.Z_OK; S.calls := es;
     S.ended := Some (end_of s) |}.

(** The life of a stream whose state the allocator refused. *)
Definition no_life : S.life :=
  {| S.state_granted := false; S.init_ret := S.Z_MEM_ERROR; S.calls := [];
     S.ended := None |}.

(** **Any calls of the function, ended, are a life a caller may rely
    on.**  Of a zlib stream and of a raw Deflate stream alike. *)
Theorem life_lives k es s :
  ran k es s -> S.lives k (life_of es s).
Proof.
  intro R. unfold S.lives, life_of, end_of.
  cbn [S.state_granted S.init_ret S.calls S.ended].
  split; [reflexivity|]. split; [exact (ran_meets _ _ _ R)|].
  eexists. split; [reflexivity|].
  rewrite (ran_granted _ _ _ R). destruct (win s); split; reflexivity.
Qed.

Theorem no_life_lives k : S.lives k no_life.
Proof. unfold S.lives, no_life. cbn. repeat split. Qed.

(** ** uncompress2 *)

(** The call that the loop of [uncompr.c] makes after the events [acc]:
    what is left of the source, what is left of the room,
    [Z_NO_FLUSH].  [grants] is the allocator: whether it would grant
    the window at each call. *)
Definition pattern_call (source : list Z) (room0 : nat)
    (grants : nat -> bool) (acc : list S.event) : S.call :=
  {| S.given := skipn (length (S.all_used acc)) source;
     S.room := room0 - length (S.all_written acc);
     S.how := S.No_flush;
     S.granted := grants (length acc) |}.

Lemma looped_pattern source room0 grants es :
  looped (pattern_call source room0 grants) es -> U.pattern source room0 es.
Proof.
  intros F h e rest E. destruct (F h e rest E) as [-> Ok].
  cbn [fst pattern_call S.given S.room S.how].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact Ok].
Qed.

(** What the last call returned. *)
Definition last_ret (es : list S.event) : Z :=
  match rev es with
  | e :: _ => S.ret (snd e)
  | [] => S.Z_OK
  end.

Lemma last_ret_snoc h e : last_ret (h ++ [e]) = S.ret (snd e).
Proof. unfold last_ret. now rewrite rev_app_distr. Qed.

(** The calls the loop allows itself: one more than it can need. *)
Definition calls_allowed (source : list Z) (room0 : nat) : nat :=
  length source + room0 + 2.

(** [uncompress2], as the function run in the pattern of [uncompr.c].

    [state_ok]: whether the allocator grants the state that
    [inflateInit] asks for.  [dest0]: the destination as it was.

    It gives the life of the stream, the result, the destination, and
    the two lengths.  It gives nothing if the loop did not stop within
    the calls it allows itself, or a call answered nothing: neither
    happens, as is proven below. *)
Definition uncompress2_fn (source : list Z) (room0 : nat) (state_ok : bool)
    (grants : nat -> bool) (dest0 : list Z)
  : option (S.life * Z * list Z * nat * nat) :=
  if state_ok then
    match loop (pattern_call source room0 grants)
            (calls_allowed source room0) (start S.Zlib_wrapped) [] with
    | Stopped es s' =>
        let wrote := S.all_written es in
        Some (life_of es s', U.result_of source es (last_ret es),
              wrote ++ skipn (length wrote) dest0,
              length wrote, length (S.all_used es))
    | _ => None
    end
  else Some (no_life, Uncompress.Z_MEM_ERROR, dest0, room0, length source).

(** **Whatever the source, the room and the allocator's answers:** the
    program returns; the life of its stream is one that [lives]; the
    call is as [uncompress2_calls] has it; and it meets the second
    relation and Milestone 2's. *)
Theorem uncompress2_fn_meets source room0 state_ok grants dest0 :
  all_bytes source ->
  exists l result dest dl sl,
    uncompress2_fn source room0 state_ok grants dest0
    = Some (l, result, dest, dl, sl) /\
    S.lives S.Zlib_wrapped l /\
    U.uncompress2_calls source room0 l result dest dl sl /\
    Uncompress2.uncompress2_strong source room0 (U.memory_of l) result dest
      dl sl /\
    Uncompress.uncompress2_spec source room0 result dest dl sl.
Proof.
  intro By. unfold uncompress2_fn.
  assert (Rest : forall l result dest dl sl,
            S.lives S.Zlib_wrapped l ->
            U.uncompress2_calls source room0 l result dest dl sl ->
            S.lives S.Zlib_wrapped l /\
            U.uncompress2_calls source room0 l result dest dl sl /\
            Uncompress2.uncompress2_strong source room0 (U.memory_of l)
              result dest dl sl /\
            Uncompress.uncompress2_spec source room0 result dest dl sl).
  { intros l result dest dl sl Lv Cs.
    pose proof (P.calls_strong _ _ _ _ _ _ _ Lv Cs) as St.
    split; [exact Lv|]. split; [exact Cs|]. split; [exact St|].
    exact (P.strong_is_stronger _ _ _ _ _ _ _ St). }
  destruct state_ok.
  - pose proof (loop_from_start S.Zlib_wrapped
                  (pattern_call source room0 grants)
                  (calls_allowed source room0)) as G.
    destruct (loop (pattern_call source room0 grants)
                (calls_allowed source room0) (start S.Zlib_wrapped) [])
      as [es s'|es|es]; [| | destruct G].
    + destruct G as [h [e [Ees [R [F N]]]]]. cbv zeta.
      do 5 eexists. split; [reflexivity|].
      apply Rest; [exact (life_lives _ _ _ R)|].
      unfold U.uncompress2_calls, life_of. cbn [S.state_granted S.calls].
      exists h, e. split; [exact Ees|].
      split; [exact (looped_pattern _ _ _ _ F)|]. split; [exact N|].
      split; [now rewrite Ees, last_ret_snoc|].
      split; [reflexivity|]. split; [reflexivity|].
      rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r.
      apply firstn_all.
    + exfalso. destruct G as [s' [R [F Len]]].
      pose proof (P.pattern_calls S.Zlib_wrapped source room0 es By
                    (ran_meets _ _ _ R) (looped_pattern _ _ _ _ F)).
      unfold calls_allowed in Len. lia.
  - do 5 eexists. split; [reflexivity|].
    apply Rest; [exact (no_life_lives _)|].
    unfold U.uncompress2_calls, no_life. cbn. repeat split.
Qed.

(** ** The program run

    Five runs, computed.  The stream is [aa_stream] of [WholeLoop.v]:
    ten bytes, whose data is [aa]. *)
Definition always (_ : nat) : bool := true.
Definition never (_ : nat) : bool := false.

Definition what_ended (l : S.life) : option (Z * list S.piece) := S.ended l.

(** The whole stream, and room for its data: [Z_OK], the two letters,
    and the lengths 2 and 10.  One call, which did not ask for the
    window, so only the state is given back. *)
Example the_whole_stream :
  exists l,
    uncompress2_fn aa_stream 2 true always [9; 9; 9]%Z
    = Some (l, Uncompress.Z_OK, [97; 97; 9]%Z, 2, 10) /\
    what_ended l = Some (S.Z_OK, [S.The_state]).
Proof. eexists. split; [vm_compute; reflexivity | reflexivity]. Qed.

(** Nine of the ten bytes: [Z_DATA_ERROR], with both letters written
    and nine bytes used.  The window was made, and is given back. *)
Example a_stream_cut_short :
  exists l,
    uncompress2_fn (firstn 9 aa_stream) 2 true always [9; 9]%Z
    = Some (l, Uncompress.Z_DATA_ERROR, [97; 97]%Z, 2, 9) /\
    what_ended l = Some (S.Z_OK, [S.The_window; S.The_state]).
Proof. eexists. split; [vm_compute; reflexivity | reflexivity]. Qed.

(** The same with the window refused: [Z_MEM_ERROR], and the two
    letters were written all the same.  No window is given back. *)
Example the_window_refused :
  exists l,
    uncompress2_fn (firstn 9 aa_stream) 2 true never [9; 9]%Z
    = Some (l, Uncompress.Z_MEM_ERROR, [97; 97]%Z, 2, 9) /\
    what_ended l = Some (S.Z_OK, [S.The_state]).
Proof. eexists. split; [vm_compute; reflexivity | reflexivity]. Qed.

(** The state refused: [Z_MEM_ERROR], nothing called and nothing
    ended, and both lengths as they were. *)
Example the_state_refused :
  uncompress2_fn aa_stream 2 false always [9; 9]%Z
  = Some (no_life, Uncompress.Z_MEM_ERROR, [9; 9]%Z, 2, 10).
Proof. reflexivity. Qed.

(** A header and nothing more, with no room: [Z_DATA_ERROR], two bytes
    used and nothing written. *)
Example a_header_alone :
  exists l,
    uncompress2_fn [120; 156]%Z 0 true always []
    = Some (l, Uncompress.Z_DATA_ERROR, [], 0, 2).
Proof. eexists. vm_compute. reflexivity. Qed.
