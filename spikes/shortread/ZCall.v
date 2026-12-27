(** * One call of a zlib stream, around the function in the decided shape

    [Call.v] is one call for raw Deflate, in the shape the owner decided
    on 2026-12-26: the state keeps only bits of bytes already taken, a
    call answers how many bytes it took, and the caller keeps the rest.
    This file puts the zlib stream of RFC 1950 around it, in the same
    shape: the two bytes of the header, the four of a dictionary's
    identifier where the header asks for one, the Deflate data, and the
    four bytes of the check value.

    **What a call does,** by the place it is at:

    - _In the header._ It takes bytes until it has two.  With fewer it
      wants more, and has taken all it was given.  With two it refuses
      a header that [header_ok] of the Milestone 2 decoder refuses, and
      has taken both.  Otherwise it goes on, in the same call.
    - _In a dictionary's identifier._ It takes bytes until it has four,
      and then asks for the dictionary.  Every call after that asks
      again and takes nothing: setting a dictionary is not in this
      file.
    - _In the data._ The call of [Call.v], on the bytes not yet taken.
      When that says the Deflate stream has ended the call goes on to
      the check value, in the same call.
    - _In the check value._ It takes bytes until it has four.  With
      fewer it wants more.  With four it compares them with the Adler-32
      of the data written: the stream has ended, or it is refused.
    - _After the end,_ every call says the stream has ended and takes
      nothing.  _After a refusal,_ every call refuses and takes
      nothing.

    **What is proven,** in a section over any function for the data
    that answers as [Call.v]'s does:

    - [wrapped_takes]: a call takes no more than it was given.
    - [wrapped_wants_takes_all]: a call that wants input took all it
      was given.
    - [for_good]: after the end, a refusal or a request for a
      dictionary, every call answers the same, takes nothing and
      changes nothing.
    - [end_is_a_stream]: when a call says the stream has ended, the
      bytes taken in all, from the first call on, are a zlib stream of
      the data written, as the Milestone 2 decoder decodes it, whatever
      bytes follow them.  **This one is under three conditions on the
      function for the data,** which say that it is right about the
      bytes of a Deflate stream: [took_start], [took_kept] and
      [took_end] below.  They are proven of the function of [Call.v]
      in [CallTook.v], which gives the end with no condition, for a
      stream in any pieces.  [ZCallOne.v] proves it where the first
      call ends the stream.

    Nothing here is about zlib's C.  That zlib does call by call what
    this function says is on test: the trial of this spike.  Raw
    streams aside, the 32K window and [Z_NO_FLUSH] only, and no
    allocation. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call.
Import ListNotations.

(** Where a zlib stream stands between two calls. *)
Inductive zplace : Type :=
| ZHead (got : list Z)        (* in the header, with fewer than two bytes *)
| ZId (got : list Z)          (* in a dictionary's identifier *)
| ZAsked (id : Z)             (* a dictionary was asked for *)
| ZBody                       (* in the Deflate data *)
| ZCheck (got : list Z)       (* in the check value *)
| ZEnd
| ZBad.

(** How a call stops. *)
Inductive zstop : Type := ZDone | ZWants | ZFull | ZRefused | ZDict.

(** Two small facts about lists. *)
Lemma firstn_plus {A} (a b : nat) (l : list A) :
  firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  revert l. induction a as [|a IH]; intro l; [reflexivity|].
  destruct l as [|x l]; cbn [Nat.add firstn skipn app].
  - now rewrite firstn_nil.
  - now rewrite IH.
Qed.

Lemma firstn_its_length {A} (k : nat) (l : list A) :
  firstn (length (firstn k l)) l = firstn k l.
Proof.
  revert l. induction k as [|k IH]; intro l; [reflexivity|].
  destruct l as [|x l]; [reflexivity|].
  cbn [firstn length]. now rewrite IH.
Qed.

Section Wrapped.
  Context {C : Type}.

  (** The function for the Deflate data, and the data it has written. *)
  Variable call : C -> list Z -> nat -> option (rstop * C * nat * nat).
  Variable data_of : C -> list Z.

  Definition wrapped : Type := (zplace * C)%type.

  (** Bytes until there are [want]: what there is then, and how many
      were taken. *)
  Definition fill (want : nat) (got given : list Z) : list Z * nat :=
    let now := firstn (want - length got) given in (got ++ now, length now).

  Definition check_part (c : C) (got given : list Z) (room before : nat)
    : option (zstop * wrapped * nat * nat) :=
    let '(got', n) := fill 4 got given in
    if length got' <? 4 then Some (ZWants, (ZCheck got', c), before + n, room)
    else if (msb_first got' =? update 1 (data_of c))%Z
         then Some (ZDone, (ZEnd, c), before + n, room)
         else Some (ZRefused, (ZBad, c), before + n, room).

  Definition data_part (c : C) (given : list Z) (room before : nat)
    : option (zstop * wrapped * nat * nat) :=
    match call c given room with
    | None => None
    | Some (stop, c', taken, room') =>
        match stop with
        | RDone => check_part c' [] (skipn taken given) room' (before + taken)
        | RWants => Some (ZWants, (ZBody, c'), before + taken, room')
        | RFull => Some (ZFull, (ZBody, c'), before + taken, room')
        | RRefused => Some (ZRefused, (ZBad, c'), before + taken, room')
        end
    end.

  Definition id_part (c : C) (got given : list Z) (room before : nat)
    : option (zstop * wrapped * nat * nat) :=
    let '(got', n) := fill 4 got given in
    if length got' <? 4 then Some (ZWants, (ZId got', c), before + n, room)
    else Some (ZDict, (ZAsked (msb_first got'), c), before + n, room).

  Definition head_part (c : C) (got given : list Z) (room : nat)
    : option (zstop * wrapped * nat * nat) :=
    let '(got', n) := fill 2 got given in
    match got' with
    | [cmf; flg] =>
        if header_ok cmf flg then
          if fdict_set flg then id_part c [] (skipn n given) room n
          else data_part c (skipn n given) room n
        else Some (ZRefused, (ZBad, c), n, room)
    | _ => Some (ZWants, (ZHead got', c), n, room)
    end.

  (** One call: how it stopped, what is kept, the bytes taken, and the
      room left. *)
  Definition wrapped_call (w : wrapped) (given : list Z) (room : nat)
    : option (zstop * wrapped * nat * nat) :=
    let '(p, c) := w in
    match p with
    | ZHead got => head_part c got given room
    | ZId got => id_part c got given room 0
    | ZAsked _ => Some (ZDict, w, 0, room)
    | ZBody => data_part c given room 0
    | ZCheck got => check_part c got given room 0
    | ZEnd => Some (ZDone, w, 0, room)
    | ZBad => Some (ZRefused, w, 0, room)
    end.

  (** ** After the end, a refusal or a request for a dictionary *)

  Definition settled (p : zplace) : option zstop :=
    match p with
    | ZEnd => Some ZDone
    | ZBad => Some ZRefused
    | ZAsked _ => Some ZDict
    | _ => None
    end.

  Theorem for_good p c stop given room :
    settled p = Some stop ->
    wrapped_call (p, c) given room = Some (stop, (p, c), 0, room).
  Proof. destruct p; cbn; intro H; inversion H; reflexivity. Qed.

  (** ** What a call takes *)

  Hypothesis call_takes : forall c given room stop c' taken room',
    call c given room = Some (stop, c', taken, room') ->
    taken <= length given.
  Hypothesis call_wants_all : forall c given room c' taken room',
    call c given room = Some (RWants, c', taken, room') ->
    taken = length given.

  Lemma fill_takes want got given :
    snd (fill want got given) <= length given.
  Proof. unfold fill. cbn [snd]. rewrite length_firstn. lia. Qed.

  Lemma fill_short want got given :
    length (fst (fill want got given)) < want ->
    snd (fill want got given) = length given.
  Proof.
    unfold fill. cbn [fst snd]. rewrite length_app, length_firstn. lia.
  Qed.

  Lemma check_part_takes c got given room before stop w' taken room' :
    check_part c got given room before = Some (stop, w', taken, room') ->
    taken <= before + length given /\
    (stop = ZWants -> taken = before + length given).
  Proof.
    unfold check_part.
    pose proof (fill_takes 4 got given) as T.
    pose proof (fill_short 4 got given) as S.
    destruct (fill 4 got given) as [got' n]. cbn [fst snd] in T, S.
    destruct (length got' <? 4) eqn:L.
    - intro H. inversion H. subst. apply Nat.ltb_lt in L.
      split; [lia | intros _; rewrite (S L); reflexivity].
    - destruct (_ =? _)%Z;
        intro H; inversion H; subst; (split; [lia | discriminate]).
  Qed.

  Lemma data_part_takes c given room before stop w' taken room' :
    data_part c given room before = Some (stop, w', taken, room') ->
    taken <= before + length given /\
    (stop = ZWants -> taken = before + length given).
  Proof.
    unfold data_part.
    destruct (call c given room) as [[[[s c'] tk] rm]|] eqn:E;
      [|discriminate].
    pose proof (call_takes _ _ _ _ _ _ _ E) as T.
    destruct s.
    - intro H. destruct (check_part_takes _ _ _ _ _ _ _ _ _ H) as [A B].
      rewrite length_skipn in A, B.
      split; [lia | intro W; specialize (B W); lia].
    - intro H. inversion H. subst.
      rewrite (call_wants_all _ _ _ _ _ _ E). split; [lia | reflexivity].
    - intro H. inversion H. subst. split; [lia | discriminate].
    - intro H. inversion H. subst. split; [lia | discriminate].
  Qed.

  Lemma id_part_takes c got given room before stop w' taken room' :
    id_part c got given room before = Some (stop, w', taken, room') ->
    taken <= before + length given /\
    (stop = ZWants -> taken = before + length given).
  Proof.
    unfold id_part.
    pose proof (fill_takes 4 got given) as T.
    pose proof (fill_short 4 got given) as S.
    destruct (fill 4 got given) as [got' n]. cbn [fst snd] in T, S.
    destruct (length got' <? 4) eqn:L; intro H; inversion H; subst.
    - apply Nat.ltb_lt in L.
      split; [lia | intros _; rewrite (S L); reflexivity].
    - split; [lia | discriminate].
  Qed.

  Lemma head_part_takes c got given room stop w' taken room' :
    length got < 2 ->
    head_part c got given room = Some (stop, w', taken, room') ->
    taken <= length given /\ (stop = ZWants -> taken = length given).
  Proof.
    intro G. unfold head_part.
    pose proof (fill_takes 2 got given) as T.
    pose proof (fill_short 2 got given) as S.
    assert (M : length (fst (fill 2 got given)) <= 2)
      by (unfold fill; cbn [fst]; rewrite length_app, length_firstn; lia).
    destruct (fill 2 got given) as [got' n]. cbn [fst snd] in T, S, M.
    destruct got' as [|cmf [|flg [|x l]]].
    - intro H. inversion H. subst. cbn [length] in S.
      split; [lia | intros _; apply S; lia].
    - intro H. inversion H. subst. cbn [length] in S.
      split; [lia | intros _; apply S; lia].
    - destruct (header_ok cmf flg).
      + destruct (fdict_set flg); intro H.
        * destruct (id_part_takes _ _ _ _ _ _ _ _ _ H) as [A B].
          rewrite length_skipn in A, B.
          split; [lia | intro W; specialize (B W); lia].
        * destruct (data_part_takes _ _ _ _ _ _ _ _ H) as [A B].
          rewrite length_skipn in A, B.
          split; [lia | intro W; specialize (B W); lia].
      + intro H. inversion H. subst. split; [lia | discriminate].
    - cbn [length] in M. lia.
  Qed.

  (** A place as a call may be given it: the bytes of a header or of a
      number are fewer than the header or the number has. *)
  Definition well_placed (p : zplace) : Prop :=
    match p with
    | ZHead got => length got < 2
    | _ => True
    end.

  Theorem wrapped_takes p c given room stop w' taken room' :
    well_placed p ->
    wrapped_call (p, c) given room = Some (stop, w', taken, room') ->
    taken <= length given.
  Proof.
    intros W H. destruct p; unfold wrapped_call in H;
      cbv beta iota zeta in H.
    - exact (proj1 (head_part_takes _ _ _ _ _ _ _ _ W H)).
    - exact (proj1 (id_part_takes _ _ _ _ _ _ _ _ _ H)).
    - inversion H. lia.
    - exact (proj1 (data_part_takes _ _ _ _ _ _ _ _ H)).
    - exact (proj1 (check_part_takes _ _ _ _ _ _ _ _ _ H)).
    - inversion H. lia.
    - inversion H. lia.
  Qed.

  Theorem wrapped_wants_takes_all p c given room w' taken room' :
    well_placed p ->
    wrapped_call (p, c) given room = Some (ZWants, w', taken, room') ->
    taken = length given.
  Proof.
    intros W H. destruct p; unfold wrapped_call in H;
      cbv beta iota zeta in H.
    - exact (proj2 (head_part_takes _ _ _ _ _ _ _ _ W H) eq_refl).
    - exact (proj2 (id_part_takes _ _ _ _ _ _ _ _ _ H) eq_refl).
    - discriminate.
    - exact (proj2 (data_part_takes _ _ _ _ _ _ _ _ H) eq_refl).
    - exact (proj2 (check_part_takes _ _ _ _ _ _ _ _ _ H) eq_refl).
    - discriminate.
    - discriminate.
  Qed.

  (** ** The end is right, if the function for the data is *)

  Variable how : checks.

  (** [took c T]: the function for the data, from its start, has taken
      exactly the bytes [T].  It is a parameter: the three conditions
      below are all that is asked of it. *)
  Variable took : C -> list Z -> Prop.

  (** [T] is a whole Deflate stream of the data [c] has written,
      whatever bytes follow it. *)
  Definition data_ended (c : C) (T : list Z) : Prop :=
    forall more, forallb is_byteb (T ++ more) = true ->
      inflate_as how (T ++ more) = Decoded (data_of c) (length T).

  Hypothesis took_kept : forall c T given room stop c' taken room',
    took c T -> call c given room = Some (stop, c', taken, room') ->
    stop <> RRefused -> took c' (T ++ firstn taken given).
  Hypothesis took_end : forall c T given room c' taken room',
    took c T -> call c given room = Some (RDone, c', taken, room') ->
    data_ended c' (T ++ firstn taken given).

  (** What a place says of the bytes taken so far, [T]. *)
  Definition at_place (w : wrapped) (T : list Z) : Prop :=
    match fst w with
    | ZHead got => T = got /\ length got < 2 /\ took (snd w) []
    | ZBody =>
        exists cmf flg Tb, T = cmf :: flg :: Tb /\
          header_ok cmf flg = true /\ fdict_set flg = false /\
          took (snd w) Tb
    | ZCheck got =>
        exists cmf flg Tb, T = cmf :: flg :: Tb ++ got /\
          header_ok cmf flg = true /\ fdict_set flg = false /\
          length got < 4 /\ data_ended (snd w) Tb
    | ZEnd =>
        forall more, forallb is_byteb (T ++ more) = true ->
          decode_zlib_as how (T ++ more)
          = Zlib_decoded (data_of (snd w)) (length T)
    | ZId _ | ZAsked _ | ZBad => True
    end.

  Lemma check_part_place c cmf flg Tb got given room before stop w' taken
      room' :
    header_ok cmf flg = true -> fdict_set flg = false ->
    data_ended c Tb -> length got < 4 ->
    check_part c got given room before = Some (stop, w', taken, room') ->
    exists t, taken = before + t /\
      at_place w' ((cmf :: flg :: Tb ++ got) ++ firstn t given).
  Proof.
    intros Hh Hd En G. unfold check_part, fill.
    set (now := firstn (4 - length got) given).
    assert (N : firstn (length now) given = now)
      by apply firstn_its_length.
    assert (Ln : length now <= 4 - length got)
      by (unfold now; rewrite length_firstn; lia).
    destruct (length (got ++ now) <? 4) eqn:L.
    - intro H. inversion H. subst. exists (length now). split; [reflexivity|].
      rewrite N. unfold at_place. cbn [fst snd].
      exists cmf, flg, Tb. apply Nat.ltb_lt in L.
      repeat split; try assumption.
      cbn [app]. now rewrite <- app_assoc.
    - apply Nat.ltb_ge in L. rewrite length_app in L.
      assert (L4 : length (got ++ now) = 4) by (rewrite length_app; lia).
      destruct (msb_first (got ++ now) =? update 1 (data_of c))%Z eqn:Eq;
        intro H; inversion H; subst; exists (length now);
        (split; [reflexivity|]); rewrite N; unfold at_place; cbn [fst snd];
        [|exact Logic.I].
      intros more B.
      assert (Sh : (cmf :: flg :: Tb ++ got) ++ now ++ more
                   = cmf :: flg :: Tb ++ (got ++ now) ++ more)
        by (cbn [app]; now rewrite <- !app_assoc).
      rewrite <- app_assoc in B |- *. rewrite Sh in B |- *.
      unfold decode_zlib_as. rewrite B. rewrite Hh, Hd.
      cbn [forallb] in B.
      apply andb_prop in B. destruct B as [_ B].
      apply andb_prop in B. destruct B as [_ B].
      rewrite (En _ B).
      rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
      rewrite length_app.
      destruct (length (got ++ now) + length more <? 4) eqn:F;
        [apply Nat.ltb_lt in F; lia|].
      rewrite firstn_app, L4, Nat.sub_diag, firstn_O, app_nil_r.
      rewrite (firstn_all2 (got ++ now)) by lia. rewrite Eq.
      f_equal. cbn [app length]. repeat rewrite length_app.
      rewrite length_app in L4. lia.
  Qed.

  Lemma data_part_place c cmf flg Tb given room before stop w' taken room' :
    header_ok cmf flg = true -> fdict_set flg = false -> took c Tb ->
    data_part c given room before = Some (stop, w', taken, room') ->
    exists t, taken = before + t /\
      at_place w' ((cmf :: flg :: Tb) ++ firstn t given).
  Proof.
    intros Hh Hd Tk. unfold data_part.
    destruct (call c given room) as [[[[s c'] tk] rm]|] eqn:E;
      [|discriminate].
    destruct s.
    - intro H.
      pose proof (took_end _ _ _ _ _ _ _ Tk E) as En.
      destruct (check_part_place _ cmf flg _ [] _ _ _ _ _ _ _ Hh Hd En
                  ltac:(cbn; lia) H) as [t [Et P]].
      exists (tk + t). split; [lia|].
      rewrite firstn_plus. rewrite app_nil_r in P.
      cbn [app] in P |- *. now rewrite <- app_assoc in P.
    - intro H. inversion H. subst. exists tk. split; [reflexivity|].
      unfold at_place. cbn [fst snd]. exists cmf, flg, (Tb ++ firstn tk given).
      repeat split; try assumption.
      apply (took_kept _ _ _ _ _ _ _ _ Tk E). discriminate.
    - intro H. inversion H. subst. exists tk. split; [reflexivity|].
      exact Logic.I.
    - intro H. inversion H. subst. exists tk. split; [reflexivity|].
      unfold at_place. cbn [fst snd]. exists cmf, flg, (Tb ++ firstn tk given).
      repeat split; try assumption.
      apply (took_kept _ _ _ _ _ _ _ _ Tk E). discriminate.
  Qed.

  Lemma id_part_place c got given room before stop w' taken room' T :
    id_part c got given room before = Some (stop, w', taken, room') ->
    at_place w' T.
  Proof.
    unfold id_part. destruct (fill 4 got given) as [got' n].
    destruct (length got' <? 4); intro H; inversion H; exact Logic.I.
  Qed.

  Lemma head_part_place c got given room stop w' taken room' :
    length got < 2 -> took c [] ->
    head_part c got given room = Some (stop, w', taken, room') ->
    at_place w' (got ++ firstn taken given).
  Proof.
    intros G Tk. unfold head_part, fill.
    set (now := firstn (2 - length got) given).
    assert (N : firstn (length now) given = now)
      by apply firstn_its_length.
    assert (Ln : length (got ++ now) <= 2)
      by (unfold now; rewrite length_app, length_firstn; lia).
    destruct (got ++ now) as [|cmf [|flg [|x l]]] eqn:E.
    - intro H. inversion H. subst. rewrite N, E.
      unfold at_place. cbn [fst snd]. repeat split; [cbn; lia | exact Tk].
    - intro H. inversion H. subst. rewrite N, E.
      unfold at_place. cbn [fst snd]. repeat split; [cbn; lia | exact Tk].
    - destruct (header_ok cmf flg) eqn:Hh.
      + destruct (fdict_set flg) eqn:Hd; intro H.
        * exact (id_part_place _ _ _ _ _ _ _ _ _ _ H).
        * destruct (data_part_place _ cmf flg [] _ _ _ _ _ _ _ Hh Hd Tk H)
            as [t [Et P]].
          subst taken. rewrite firstn_plus, N, app_assoc, E. exact P.
      + intro H. inversion H. exact Logic.I.
    - cbn [length] in Ln. lia.
  Qed.

  (** A call keeps what the place says, of the bytes taken so far with
      the bytes this call took after them. *)
  Theorem call_keeps_place w T given room stop w' taken room' :
    at_place w T ->
    wrapped_call w given room = Some (stop, w', taken, room') ->
    at_place w' (T ++ firstn taken given).
  Proof.
    destruct w as [p c]. intros P H. unfold at_place in P. cbn [fst snd] in P.
    destruct p; unfold wrapped_call in H; cbv beta iota zeta in H.
    - destruct P as [-> [G Tk]]. cbn [snd] in Tk.
      exact (head_part_place _ _ _ _ _ _ _ _ G Tk H).
    - exact (id_part_place _ _ _ _ _ _ _ _ _ _ H).
    - inversion H. exact Logic.I.
    - destruct P as [cmf [flg [Tb [-> [Hh [Hd Tk]]]]]]. cbn [snd] in Tk.
      destruct (data_part_place _ cmf flg Tb _ _ _ _ _ _ _ Hh Hd Tk H)
        as [t [Et Q]].
      cbn [Nat.add] in Et. subst t. exact Q.
    - destruct P as [cmf [flg [Tb [-> [Hh [Hd [G En]]]]]]]. cbn [snd] in En.
      destruct (check_part_place _ cmf flg Tb _ _ _ _ _ _ _ _ Hh Hd En G H)
        as [t [Et Q]].
      cbn [Nat.add] in Et. subst t. exact Q.
    - inversion H. subst. cbn [firstn]. now rewrite app_nil_r.
    - inversion H. exact Logic.I.
  Qed.

  (** Calls, one after another.  The caller may give any bytes at any
      call: what counts is the bytes each call took.  [T] is the bytes
      taken before, and [T'] those taken by the end. *)
  Inductive calls_take : wrapped -> list Z -> wrapped -> list Z -> Prop :=
  | take_none w T : calls_take w T w T
  | take_call w T given room stop w1 taken room' w' T' :
      wrapped_call w given room = Some (stop, w1, taken, room') ->
      calls_take w1 (T ++ firstn taken given) w' T' ->
      calls_take w T w' T'.

  Lemma calls_keep_place w T w' T' :
    calls_take w T w' T' -> at_place w T -> at_place w' T'.
  Proof.
    induction 1 as [|w T given room stop w1 taken room' w' T' H _ IH];
      intro P; [exact P|].
    exact (IH (call_keeps_place _ _ _ _ _ _ _ _ P H)).
  Qed.

  (** **When the calls say the stream has ended, the bytes taken in all
      are a zlib stream of the data written,** whatever follows them:
      the Milestone 2 decoder, given them with any bytes after, decodes
      that data and uses exactly them. *)
  Theorem end_is_a_stream c0 c' T more :
    took c0 [] ->
    calls_take (ZHead [], c0) [] (ZEnd, c') T ->
    forallb is_byteb (T ++ more) = true ->
    decode_zlib_as how (T ++ more) = Zlib_decoded (data_of c') (length T).
  Proof.
    intros Tk H B.
    assert (P : at_place (ZHead [], c0) [])
      by (unfold at_place; cbn; repeat split; [lia | exact Tk]).
    exact (calls_keep_place _ _ _ _ H P more B).
  Qed.
End Wrapped.

(** ** Over the function of [Call.v], fast *)

(** The data the fast function with room has written, oldest first.
    [rev_append] and not [rev]: as a program [rev] takes time as the
    square of the length, and the check value is computed of all the
    data.  The collaborator's review found it. *)
Definition data_f (c : shaped (K := fkept)) : list Z :=
  let '(k, _, _) := c in
  let '(_, (newest_first, _), _, _) := k in rev_append newest_first [].

Definition zlib_wrapped_call_f (exact : bool) :=
  wrapped_call (call_fast zlib_checks as_zlib exact) data_f.

Definition wrapped_start_f : wrapped (C := shaped (K := fkept)) :=
  (ZHead [], shaped_start_f).

(** What needs nothing of the function for the data but what [Call.v]
    proves of it holds of this one. *)
Theorem zlib_wrapped_takes exact p c given room stop w' taken room' :
  well_placed p ->
  zlib_wrapped_call_f exact (p, c) given room = Some (stop, w', taken, room') ->
  taken <= length given.
Proof.
  apply wrapped_takes; unfold call_fast; intros.
  - eapply takes_what_it_was_given; eassumption.
  - eapply wants_takes_all; eassumption.
Qed.

Theorem zlib_wrapped_wants_takes_all exact p c given room w' taken room' :
  well_placed p ->
  zlib_wrapped_call_f exact (p, c) given room
  = Some (ZWants, w', taken, room') ->
  taken = length given.
Proof.
  apply wrapped_wants_takes_all; unfold call_fast; intros.
  - eapply takes_what_it_was_given; eassumption.
  - eapply wants_takes_all; eassumption.
Qed.

(** ** Computed *)

Definition answer (a : option (zstop * wrapped (C := shaped (K := fkept))
                               * nat * nat))
  : option (zstop * nat * list Z) :=
  match a with
  | Some (stop, (_, c), taken, _) => Some (stop, taken, data_f c)
  | None => None
  end.

Definition from (bytes : list Z) (room : nat) :=
  zlib_wrapped_call_f true wrapped_start_f bytes room.

(** The stream of the letter "a", [78 9c 4b 04 00 00 62 00 62]. *)
Definition of_a : list Z := [120; 156; 75; 4; 0; 0; 98; 0; 98]%Z.

Example whole_stream :
  answer (from of_a 10) = Some (ZDone, 9, [97]%Z).
Proof. vm_compute. reflexivity. Qed.

(** Bytes after the stream are left with the caller. *)
Example bytes_after_are_left :
  answer (from (of_a ++ [7; 7; 7]%Z) 10) = Some (ZDone, 9, [97]%Z).
Proof. vm_compute. reflexivity. Qed.

(** A wrong check value is refused when all four bytes of it are
    taken, with the data written. *)
Example wrong_check :
  answer (from [120; 156; 75; 4; 0; 0; 98; 0; 99]%Z 10)
  = Some (ZRefused, 9, [97]%Z).
Proof. vm_compute. reflexivity. Qed.

(** A check value cut short: the call wants more, with the data
    written. *)
Example check_cut_short :
  answer (from [120; 156; 75; 4; 0; 0; 98; 0]%Z 10) = Some (ZWants, 8, [97]%Z).
Proof. vm_compute. reflexivity. Qed.

(** A check value cut short whose first byte is already wrong: the call
    still wants more.  zlib compares the check value when it has all
    four bytes.  From the collaborator's review. *)
Example wrong_check_cut_short :
  answer (from [120; 156; 75; 4; 0; 0; 99]%Z 10) = Some (ZWants, 7, [97]%Z).
Proof. vm_compute. reflexivity. Qed.

(** The input of [no_distance_code_on_time] of [Call.v], after a header:
    the call waits on fourteen bytes and refuses on fifteen. *)
Example no_distance_code_in_a_zlib_stream :
  (answer (from ([120; 156]%Z ++ no_distance_code) 1),
   answer (from ([120; 156]%Z ++ no_distance_code ++ [0]%Z) 1))
  = (Some (ZWants, 14, []), Some (ZRefused, 15, [])).
Proof. vm_compute. reflexivity. Qed.

(** One byte of a header, and a header that is refused. *)
Example header_one_byte :
  answer (from [120]%Z 10) = Some (ZWants, 1, []).
Proof. vm_compute. reflexivity. Qed.

Example header_refused :
  answer (from [120; 157; 75; 4]%Z 10) = Some (ZRefused, 2, []).
Proof. vm_compute. reflexivity. Qed.

(** A header that asks for a dictionary: the call takes the four bytes
    of the identifier and asks.  [78 bb] and the identifier 1, 2, 3, 4. *)
Example asks_for_a_dictionary :
  answer (from [120; 187; 1; 2; 3; 4; 75; 4]%Z 10) = Some (ZDict, 6, []).
Proof. vm_compute. reflexivity. Qed.

(** The stream given a byte at a time ends at the ninth call, and each
    call before it takes its byte. *)
Fixpoint byte_by_byte (w : wrapped (C := shaped (K := fkept)))
    (bytes : list Z) : list (zstop * nat) :=
  match bytes with
  | [] => []
  | b :: rest =>
      match zlib_wrapped_call_f true w [b] 10 with
      | Some (stop, w', taken, _) => (stop, taken) :: byte_by_byte w' rest
      | None => []
      end
  end.

Example a_byte_at_a_time :
  byte_by_byte wrapped_start_f of_a
  = [(ZWants, 1); (ZWants, 1); (ZWants, 1); (ZWants, 1); (ZWants, 1);
     (ZWants, 1); (ZWants, 1); (ZWants, 1); (ZDone, 1)].
Proof. vm_compute. reflexivity. Qed.
