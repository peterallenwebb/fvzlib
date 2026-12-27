(** * One call, in the shape decided for the function of step 4

    The function of [Room.v] keeps, between calls, every bit it was
    given and did not use: whole bytes among them.  zlib does not.  A
    byte that a call of [inflate] did not take stays with the caller,
    who gives it again, and may change it first.  The collaborator's
    review of the branch found that, and the owner decided on 2026-12-26
    that the function of step 4 is shaped as zlib is:

    - the state keeps only bits of bytes already taken;
    - a call answers how many bytes it took;
    - the caller keeps the rest.

    This file is that shape, laid over the function of [Room.v] and over
    its fast form.  A call is given the bytes the caller has, and
    answers how many of them it took.  What it keeps is the bits of the
    last bytes taken that no item has used.

    **How many bytes a call takes.**

    - A call that stops for want of input takes all it was given.  The
      bits no item has used are kept: there may be more than a byte of
      them, since an item is read whole or not at all.
    - A call that stops for want of room, or at the end of the stream,
      takes the bytes of which some bit was used.  The whole bytes after
      them are left.  Fewer than eight bits are kept.
    - A call that refuses takes the bytes before the refused item, and
      of the bytes after them the fewest on which the reader of the
      item, [item_z], refuses.  zlib reads a byte only when it needs
      one, so this is what zlib takes **where that reader refuses on
      the same bits as zlib.**  That it does is on test, not proven:
      the collaborator's review found an input where it did not, and
      [Timing.v] has the reader changed for it.  [Room.v] did not say
      what a refusing call takes: the trial did not compare it.  Here
      it is said, and the trial compares it.
    - After a refusal every call refuses, takes nothing and writes
      nothing.

    **What is proven here.**  [nothing_lost]: where a call does not
    refuse, the bits it keeps, with the bits of the bytes it left, are
    the bits the function underneath kept.  So a caller who gives the
    bytes left again, with more after them, goes on exactly as the
    function of [Room.v] goes on with the bits it kept:
    [goes_on_the_same].  What is proven of that function is so brought
    over to this shape, for calls that do not refuse.  Both ask one
    thing of the function underneath, that the bits it leaves are an
    end of the bits it was given: [CallEnd.v] proves that of the
    function of [Room.v].  And the fast form computes what the other
    computes: [call_fast_same].

    How many bytes a refusing call takes is on test only: [trial.py]
    compares it with zlib at every refusing call. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts.
Require Import Resume Items Timing Room Fast FastRoom.
Import ListNotations.

Section Shape.
  (** What the function underneath keeps. *)
  Context {K : Type}.
  (** The function underneath: what is kept, the bits held, the bytes
      given and the room. *)
  Variable under : K -> list bool -> list Z -> nat
                   -> option (rstop * K * list bool * nat).
  (** Whether the item at a place is refused on some bits. *)
  Variable refused_on : K -> list bool -> bool.
  (** What holds of everything the function underneath keeps, from its
      start on. *)
  Variable fine : K -> Prop.

  (** What is kept between calls: what the function underneath keeps;
      the bits of bytes taken that no item has used; and whether the
      input has been refused. *)
  Definition shaped : Type := (K * list bool * bool)%type.

  (** The fewest whole bytes, from [m] on, after the first [pre] bits,
      on which the item is refused.  [fuel] is the bytes there are. *)
  Fixpoint least_refused (k : K) (bits : list bool) (pre m fuel : nat)
    : nat :=
    match fuel with
    | 0 => m
    | S f =>
        if refused_on k (firstn (pre + 8 * m) bits) then m
        else least_refused k bits pre (S m) f
    end.

  (** One call: how it stopped, what is kept, the bytes taken, and the
      room left.  With [exact] off, a refusing call takes only the bytes
      before the refused item: a wrong version, for the trial to tell
      from zlib. *)
  Definition shaped_call (exact : bool) (c : shaped) (given : list Z)
      (room : nat) : option (rstop * shaped * nat * nat) :=
    let '(k, held, failed) := c in
    if failed then Some (RRefused, c, 0, room)
    else
      match under k held given room with
      | None => None
      | Some (stop, k', rest, room') =>
          let untaken := Nat.min (length given) (length rest / 8) in
          let pre := length rest - 8 * untaken in
          match stop with
          | RWants => Some (RWants, (k', rest, false), length given, room')
          | RRefused =>
              let m := if exact then least_refused k' rest pre 0 untaken
                       else 0 in
              Some (RRefused, (k', [], true), length given - untaken + m,
                    room')
          | _ =>
              Some (stop, (k', firstn pre rest, false),
                    length given - untaken, room')
          end
      end.

  (** A call takes no more than it was given. *)
  Lemma least_refused_bound k bits pre : forall fuel m,
    least_refused k bits pre m fuel <= m + fuel.
  Proof.
    induction fuel as [|f IH]; intro m; cbn [least_refused]; [lia|].
    destruct (refused_on k _); [lia|]. specialize (IH (S m)). lia.
  Qed.

  Theorem takes_what_it_was_given exact c given room stop c' taken room' :
    shaped_call exact c given room = Some (stop, c', taken, room') ->
    taken <= length given.
  Proof.
    destruct c as [[k held] failed]. unfold shaped_call.
    destruct failed; [intro H; inversion H; apply Nat.le_0_l|].
    destruct (under k held given room) as [[[[stop0 k'] rest] room0]|];
      [|discriminate].
    cbv zeta.
    pose proof (Nat.le_min_l (length given) (length rest / 8)) as U.
    remember (Nat.min (length given) (length rest / 8)) as untaken eqn:Hu.
    clear Hu.
    remember (length rest - 8 * untaken) as pre eqn:Hp. clear Hp.
    pose proof (least_refused_bound k' rest pre untaken 0) as B.
    destruct stop0, exact; intro H; inversion H; subst taken; lia.
  Qed.

  (** A call that wants input has taken all it was given. *)
  Theorem wants_takes_all exact c given room c' taken room' :
    shaped_call exact c given room = Some (RWants, c', taken, room') ->
    taken = length given.
  Proof.
    destruct c as [[k held] failed]. unfold shaped_call.
    destruct failed; [discriminate|].
    destruct (under k held given room) as [[[[stop0 k'] rest] room0]|];
      [|discriminate].
    destruct stop0; intro H; inversion H; reflexivity.
  Qed.

  (** After a refusal, every call refuses, takes nothing, and leaves the
      state and the room as they were. *)
  Theorem refused_for_good exact k held given room :
    shaped_call exact (k, held, true) given room
    = Some (RRefused, (k, held, true), 0, room).
  Proof. reflexivity. Qed.

  (** ** Nothing is lost

      The function underneath is given the bits held with the bits of
      the bytes after them, and leaves an end of those.  That is its
      part: [leaves_an_end].  Then, where a call does not refuse, the
      bits it keeps, with the bits of the bytes it did not take, are
      the bits the function underneath left. *)
  Definition leaves_an_end : Prop :=
    forall k held given room stop k' rest room',
      fine k ->
      under k held given room = Some (stop, k', rest, room') ->
      fine k' /\ exists front, held ++ bits_of_bytes given = front ++ rest.

  (** What a call keeps is fine, if what it began with was. *)
  Theorem call_keeps_fine :
    leaves_an_end ->
    forall exact k held failed given room stop k' held' failed' taken room',
      fine k ->
      shaped_call exact (k, held, failed) given room
      = Some (stop, (k', held', failed'), taken, room') ->
      fine k'.
  Proof.
    intros Lv exact k held failed given room stop k' held' failed' taken
      room' F C.
    unfold shaped_call in C. destruct failed; [now inversion C; subst|].
    destruct (under k held given room) as [[[[stop0 k0] rest] room0]|] eqn:Un;
      [|discriminate].
    destruct (Lv _ _ _ _ _ _ _ _ F Un) as [F' _].
    destruct stop0; inversion C; subst; exact F'.
  Qed.

  Lemma bits_of_bytes_app (a b : list Z) :
    bits_of_bytes (a ++ b) = bits_of_bytes a ++ bits_of_bytes b.
  Proof. apply flat_map_app. Qed.

  Lemma length_bits_of_bytes (a : list Z) :
    length (bits_of_bytes a) = 8 * length a.
  Proof.
    unfold bits_of_bytes. induction a as [|x a IH]; [reflexivity|].
    cbn [flat_map]. rewrite length_app, IH. unfold bits_of_byte.
    rewrite number_bits_length. cbn [length]. lia.
  Qed.

  (** An end of [held ++ bits_of_bytes given] that is no longer than
      the bits of the last [u] bytes and some more is its own first
      bits and then the bits of those bytes. *)
  Lemma end_of_bytes (held : list bool) (given : list Z) front rest u :
    held ++ bits_of_bytes given = front ++ rest ->
    u <= length given -> 8 * u <= length rest ->
    firstn (length rest - 8 * u) rest
      ++ bits_of_bytes (skipn (length given - u) given) = rest.
  Proof.
    intros E U R.
    assert (L : length held + 8 * length given = length front + length rest).
    { rewrite <- length_bits_of_bytes, <- !length_app. now rewrite E. }
    rewrite <- (firstn_skipn (length given - u) given) in E.
    rewrite bits_of_bytes_app, app_assoc in E.
    set (tail := bits_of_bytes (skipn (length given - u) given)) in *.
    assert (T : length tail = 8 * u).
    { unfold tail. rewrite length_bits_of_bytes, length_skipn. lia. }
    (* [rest] ends with [tail]: both are ends of the same list. *)
    assert (S : skipn (length rest - 8 * u) rest = tail).
    { apply (f_equal (skipn (length front + (length rest - 8 * u)))) in E.
      rewrite skipn_app in E.
      rewrite (skipn_all2 (held ++ _)) in E.
      2:{ rewrite length_app, length_bits_of_bytes, length_firstn. lia. }
      rewrite length_app, length_bits_of_bytes, length_firstn in E.
      replace (length front + (length rest - 8 * u)
               - (length held + 8 * Nat.min (length given - u) (length given)))
        with 0 in E by lia.
      rewrite skipn_O in E. cbn [app] in E.
      rewrite skipn_app in E.
      rewrite (skipn_all2 front) in E by lia. cbn [app] in E.
      replace (length front + (length rest - 8 * u) - length front)
        with (length rest - 8 * u) in E by lia.
      now symmetry. }
    fold tail. rewrite <- S. apply firstn_skipn.
  Qed.

  Theorem nothing_lost :
    leaves_an_end ->
    forall exact k held given room stop k' held' taken room' rest room0,
      fine k ->
      shaped_call exact (k, held, false) given room
      = Some (stop, (k', held', false), taken, room') ->
      under k held given room = Some (stop, k', rest, room0) ->
      held' ++ bits_of_bytes (skipn taken given) = rest.
  Proof.
    intros Lv exact k held given room stop k' held' taken room' rest room0
      F C Un.
    destruct (Lv _ _ _ _ _ _ _ _ F Un) as [_ [front E]].
    unfold shaped_call in C. rewrite Un in C.
    pose proof (Nat.le_min_l (length given) (length rest / 8)) as U.
    pose proof (Nat.le_min_r (length given) (length rest / 8)) as U2.
    remember (Nat.min (length given) (length rest / 8)) as u eqn:Hu.
    assert (R : 8 * u <= length rest).
    { pose proof (Nat.Div0.mul_div_le (length rest) 8). lia. }
    clear Hu U2.
    destruct stop; inversion C; subst.
    - (* done *) exact (end_of_bytes held given front rest u E U R).
    - (* wants *) now rewrite skipn_all, app_nil_r.
    - (* full *) exact (end_of_bytes held given front rest u E U R).
  Qed.

  (** So a caller who gives again the bytes a call left, with more
      after them, goes on as the function underneath goes on from the
      bits it kept. *)
  Hypothesis under_reads_bits : forall k held given held2 given2 room,
    held ++ bits_of_bytes given = held2 ++ bits_of_bytes given2 ->
    under k held given room = under k held2 given2 room.

  Theorem goes_on_the_same :
    leaves_an_end ->
    forall exact k held given room stop k' held' taken room' rest room0
           more room2,
      fine k ->
      shaped_call exact (k, held, false) given room
      = Some (stop, (k', held', false), taken, room') ->
      under k held given room = Some (stop, k', rest, room0) ->
      under k' held' (skipn taken given ++ more) room2
      = under k' rest more room2.
  Proof.
    intros Lv exact k held given room stop k' held' taken room' rest room0
      more room2 F C Un.
    apply under_reads_bits.
    rewrite bits_of_bytes_app, app_assoc.
    now rewrite (nothing_lost Lv _ _ _ _ _ _ _ _ _ _ _ _ F C Un).
  Qed.
End Shape.

(** ** Over the function of [Room.v], and over its fast form *)

Definition refused_slow (how : checks) (k : kept_state) (bits : list bool)
  : bool :=
  let '(p, out, _, far) := k in
  far || match item_z how (p, out) bits with Bad => true | _ => false end.

Definition refused_fast (how : checks) (k : fkept) (bits : list bool)
  : bool :=
  let '(p, rn, _, far) := k in
  far || match item_f how (p, rn) bits with Bad => true | _ => false end.

Definition call_slow (how : checks) (r : rules) :=
  shaped_call (room_call how r) (refused_slow how).

Definition call_fast (how : checks) (r : rules) :=
  shaped_call (room_call_f how r) (refused_fast how).

Definition shaped_start : shaped (K := kept_state) := (room_start, [], false).
Definition shaped_start_f : shaped (K := fkept) := (room_start_f, [], false).

(** The function of [Room.v] reads only the bits it is given: the bits
    held with the bits of the bytes. *)
Lemma room_call_reads_bits how r k held given held2 given2 room :
  held ++ bits_of_bytes given = held2 ++ bits_of_bytes given2 ->
  room_call how r k held given room = room_call how r k held2 given2 room.
Proof.
  intro E. destruct k as [[[p out] pend] far]. unfold room_call.
  now rewrite E.
Qed.

(** ** The fast form computes what the other computes *)

Definition shaped_fast (c : shaped (K := kept_state)) : shaped (K := fkept) :=
  let '(k, held, failed) := c in (kept_fast_room k, held, failed).

Definition answer_shaped_fast
    (a : rstop * shaped (K := kept_state) * nat * nat)
  : rstop * shaped (K := fkept) * nat * nat :=
  let '(stop, c, taken, room) := a in (stop, shaped_fast c, taken, room).

Lemma refused_fast_same how k bits :
  refused_fast how (kept_fast_room k) bits = refused_slow how k bits.
Proof.
  destruct k as [[[p out] pend] far]. cbn [kept_fast_room refused_fast
    refused_slow].
  change (p, (rev out, Z.of_nat (length out))) with (kept_fast (p, out)).
  rewrite item_f_same.
  now destruct (item_z how (p, out) bits) as [[s' bits']| |].
Qed.

Lemma least_refused_same how k bits pre : forall fuel m,
  least_refused (refused_fast how) (kept_fast_room k) bits pre m fuel
  = least_refused (refused_slow how) k bits pre m fuel.
Proof.
  induction fuel as [|f IH]; intro m; cbn [least_refused]; [reflexivity|].
  rewrite refused_fast_same. destruct (refused_slow how k _); [reflexivity|].
  apply IH.
Qed.

Theorem call_fast_same how r exact c given room :
  call_fast how r exact (shaped_fast c) given room
  = option_map answer_shaped_fast (call_slow how r exact c given room).
Proof.
  destruct c as [[k held] failed]. unfold call_fast, call_slow, shaped_call.
  cbn [shaped_fast].
  destruct failed; [reflexivity|].
  rewrite room_call_f_same.
  destruct (room_call how r k held given room)
    as [[[[stop k'] rest] room']|]; [|reflexivity].
  cbn [option_map answer_fast_room].
  destruct stop; cbn [option_map answer_shaped_fast shaped_fast];
    try reflexivity.
  destruct exact; [|reflexivity].
  now rewrite least_refused_same.
Qed.

(** ** What a refusing call takes, computed

    Each input is given whole, with room.

    - A block of a kind there is not: the three bits that begin it are
      in the first byte, and one byte of two is taken.
    - A stored block whose two lengths do not agree: the four bytes of
      the lengths are read, and five bytes of six are taken.
    - A code for the code lengths with no code in it, in a block that
      declares 258 code lengths: zlib reads a bit for each and refuses
      on the 36th byte.  Of 37 bytes given, 36 are taken.
    - The same input a byte short is not refused: the call wants more,
      and takes all 35. *)
Definition taken_of (bytes : list Z) : option (rstop * nat) :=
  option_map (fun a => match a with (stop, _, taken, _) => (stop, taken) end)
    (call_slow zlib_checks as_zlib true shaped_start bytes 10).

Example refusals_take :
  (taken_of [7; 0]%Z,
   taken_of [1; 2; 0; 0; 0; 255]%Z,
   taken_of (5%Z :: repeat 0%Z 36),
   taken_of (5%Z :: repeat 0%Z 34))
  = (Some (RRefused, 1), Some (RRefused, 5), Some (RRefused, 36),
     Some (RWants, 35)).
Proof. vm_compute. reflexivity. Qed.

(** The input of the review of this branch.  A last block with codes of
    its own, in which the end of the block and a length have a code of
    one bit each, and no distance has a code.  The last bit given is
    the length's.  zlib waits for a bit to look for the distance with,
    and refuses when a thirteenth byte comes.  With the last bit the
    other way, the block ends, and the stream. *)
Definition no_distance_code : list Z :=
  [13; 193; 129; 8; 0; 0; 0; 0; 32; 127; 235; 175]%Z.

Example no_distance_code_on_time :
  (taken_of no_distance_code,
   taken_of (no_distance_code ++ [0]%Z),
   taken_of [13; 193; 129; 8; 0; 0; 0; 0; 32; 127; 235; 47]%Z)
  = (Some (RWants, 12), Some (RRefused, 13), Some (RDone, 12)).
Proof. vm_compute. reflexivity. Qed.

(** The stream of the review of the plan, the letter A and a copy of
    twenty more, given whole with room for one byte.  The first call
    takes all four bytes and keeps seven bits.  The second is given
    nothing, takes nothing, and ends the stream. *)
Example pending_copy_shaped :
  match call_slow zlib_checks as_zlib true shaped_start [115; 196; 6; 0]%Z 1
  with
  | Some (stop1, c1, taken1, _) =>
      match call_slow zlib_checks as_zlib true c1 [] 63 with
      | Some (stop2, (k2, _, _), taken2, _) =>
          Some (stop1, taken1, length (snd (fst c1)), stop2, taken2,
                snd (fst (fst k2)))
      | None => None
      end
  | None => None
  end = Some (RFull, 4, 7, RDone, 0, repeat 65%Z 21).
Proof. vm_compute. reflexivity. Qed.

(** A stored block of the letters A and B, given whole with room for
    one byte.  The first call takes six bytes of seven and leaves the
    last with the caller: [Room.v] kept it.  The caller gives it again,
    and the second call takes it and ends the stream. *)
Example stored_leaves_a_byte :
  let bytes := [1; 2; 0; 253; 255; 65; 66]%Z in
  match call_slow zlib_checks as_zlib true shaped_start bytes 1 with
  | Some (stop1, c1, taken1, _) =>
      match call_slow zlib_checks as_zlib true c1 (skipn taken1 bytes) 1 with
      | Some (stop2, (k2, _, _), taken2, _) =>
          Some (stop1, taken1, snd (fst c1), stop2, taken2,
                snd (fst (fst k2)))
      | None => None
      end
  | None => None
  end = Some (RFull, 6, [], RDone, 1, [65; 66]%Z).
Proof. vm_compute. reflexivity. Qed.

(** The same, but the caller gives another byte in place of the one
    that was left: the letter C.  The stream ends with A and C.  The
    byte left was never taken, so it is the caller's to change.  From
    the collaborator's review. *)
Example a_byte_left_is_the_callers :
  match call_slow zlib_checks as_zlib true shaped_start
          [1; 2; 0; 253; 255; 65; 66]%Z 1 with
  | Some (stop1, c1, taken1, _) =>
      match call_slow zlib_checks as_zlib true c1 [67]%Z 1 with
      | Some (stop2, (k2, _, _), taken2, _) =>
          Some (stop1, taken1, stop2, taken2, snd (fst (fst k2)))
      | None => None
      end
  | None => None
  end = Some (RFull, 6, RDone, 1, [65; 67]%Z).
Proof. vm_compute. reflexivity. Qed.
