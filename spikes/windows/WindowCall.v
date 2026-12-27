(** * The function with a window, in the decided shape

    [Call.v]'s shape over the function of [Window.v], slow and
    fast.  With the window of 32K it is the call of [Call.v]. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode
  DeflateDecodeFacts DeflateZlib DeflateZlibFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call
  Window WindowFast.
Import ListNotations.

(** Whether a call that stopped at [k] refuses on the bits: a copy from
    too far back was passed over; or a copy whose data waits reaches
    further than the window; or the item is refused; or the item is a
    copy that reaches further than it could when the call stopped. *)
Definition refused_w (how : checks) (wr : wrules) (W : Z) (k : kept_w)
    (bits : list bool) : bool :=
  let '(p, out, pend, far, dp, reach) := k in
  far
  || match pend with
     | [] => false
     | _ :: _ =>
         waiting_looked_at wr && Z.ltb (Z.min W (Z.of_nat (length out))) dp
     end
  || match item_z how (p, out) bits with
     | Bad => true
     | Short => false
     | Ok _ => match copy_at how (p, out) bits with
               | Some d => Z.ltb reach d
               | None => false
               end
     end.

Definition refused_wf (how : checks) (wr : wrules) (W : Z) (k : fkept_w)
    (bits : list bool) : bool :=
  let '(p, (rout, n), pend, far, dp, reach) := k in
  far
  || match pend with
     | [] => false
     | _ :: _ => waiting_looked_at wr && Z.ltb (Z.min W n) dp
     end
  || match item_f how (p, (rout, n)) bits with
     | Bad => true
     | Short => false
     | Ok _ => match copy_at_f how p bits with
               | Some d => Z.ltb reach d
               | None => false
               end
     end.

Definition call_w (how : checks) (r : rules) (wr : wrules) (W : Z) :=
  shaped_call (room_call_w how r wr W) (refused_w how wr W).

Definition call_wf (how : checks) (r : rules) (wr : wrules) (W : Z) :=
  shaped_call (room_call_wf how r wr W) (refused_wf how wr W).

Definition shaped_start_w : shaped (K := kept_w) := (start_w, [], false).
Definition shaped_start_wf : shaped (K := fkept_w) := (start_wf, [], false).

(** ** The fast form computes what the other computes *)

Definition shaped_fast_w (c : shaped (K := kept_w)) : shaped (K := fkept_w) :=
  let '(k, held, failed) := c in (kept_fast_w k, held, failed).

Definition answer_shaped_fast_w
    (a : rstop * shaped (K := kept_w) * nat * nat)
  : rstop * shaped (K := fkept_w) * nat * nat :=
  let '(stop, c, taken, room) := a in (stop, shaped_fast_w c, taken, room).

Lemma refused_wf_same how wr W k bits :
  refused_wf how wr W (kept_fast_w k) bits = refused_w how wr W k bits.
Proof.
  destruct k as [[[[[p out] pend] far] dp] reach].
  cbn [kept_fast_w refused_wf refused_w].
  change (p, (rev out, Z.of_nat (length out))) with (kept_fast (p, out)).
  rewrite item_f_same, (copy_at_f_same how p out bits).
  now destruct (item_z how (p, out) bits) as [[s' bits']| |].
Qed.

Lemma least_refused_w_same how wr W k bits pre : forall fuel m,
  least_refused (refused_wf how wr W) (kept_fast_w k) bits pre m fuel
  = least_refused (refused_w how wr W) k bits pre m fuel.
Proof.
  induction fuel as [|f IH]; intro m; cbn [least_refused]; [reflexivity|].
  rewrite refused_wf_same. destruct (refused_w how wr W k _); [reflexivity|].
  apply IH.
Qed.

Theorem call_wf_same how r wr W exact c given room :
  call_wf how r wr W exact (shaped_fast_w c) given room
  = option_map answer_shaped_fast_w (call_w how r wr W exact c given room).
Proof.
  destruct c as [[k held] failed]. unfold call_wf, call_w, shaped_call.
  cbn [shaped_fast_w].
  destruct failed; [reflexivity|].
  rewrite room_call_wf_same.
  destruct (room_call_w how r wr W k held given room)
    as [[[[stop k'] rest] room']|]; [|reflexivity].
  cbn [option_map answer_fast_w].
  destruct stop; cbn [option_map answer_shaped_fast_w shaped_fast_w];
    try reflexivity.
  destruct exact; [|reflexivity].
  now rewrite least_refused_w_same.
Qed.

(** ** With the window of 32K it is the call of [Call.v] *)

Definition forget_shaped (c : shaped (K := kept_w)) : shaped (K := kept_state) :=
  let '(k, held, failed) := c in (forget k, held, failed).

Definition fine_shaped (c : shaped (K := kept_w)) : Prop :=
  let '(k, _, _) := c in fine_w k.

Lemma refused_w_32k how wr k bits :
  fine_w k ->
  refused_w how wr 32768 k bits = refused_slow how (forget k) bits.
Proof.
  destruct k as [[[[[p out] pend] far] dp] reach]. intros [D1 [D2 D3]].
  cbn [refused_w refused_slow forget].
  destruct far; [reflexivity|]. cbn [orb].
  assert (E : match pend with
              | [] => false
              | _ :: _ =>
                  waiting_looked_at wr
                  && Z.ltb (Z.min 32768 (Z.of_nat (length out))) dp
              end = false).
  { destruct pend; [reflexivity|]. apply andb_false_iff. right.
    apply Z.ltb_ge. lia. }
  rewrite E. cbn [orb].
  destruct (item_z how (p, out) bits) as [[[p' out'] bits']| |] eqn:I;
    try reflexivity.
  destruct (copy_at how (p, out) bits) as [d|] eqn:C; [|reflexivity].
  destruct (copy_at_bounds _ _ _ _ _ _ _ _ I C) as [B1 B2].
  apply Z.ltb_ge. lia.
Qed.

Lemma least_refused_32k how wr k bits pre :
  fine_w k -> forall fuel m,
  least_refused (refused_w how wr 32768) k bits pre m fuel
  = least_refused (refused_slow how) (forget k) bits pre m fuel.
Proof.
  intro F. induction fuel as [|f IH]; intro m; cbn [least_refused];
    [reflexivity|].
  rewrite (refused_w_32k how wr k _ F).
  destruct (refused_slow how (forget k) _); [reflexivity|]. apply IH.
Qed.

(** **With the window of 32K, a call is a call of [Call.v],** and what
    is kept stays fine. *)
Theorem call_w_32k how r wr exact c given room :
  fine_shaped c ->
  match call_w how r wr 32768 exact c given room with
  | Some (stop, c', taken, room') =>
      call_slow how r exact (forget_shaped c) given room
      = Some (stop, forget_shaped c', taken, room') /\ fine_shaped c'
  | None => call_slow how r exact (forget_shaped c) given room = None
  end.
Proof.
  destruct c as [[k held] failed]. cbn [fine_shaped]. intro F.
  unfold call_w, call_slow, shaped_call. cbn [forget_shaped].
  destruct failed; [split; [reflexivity | exact F]|].
  pose proof (room_call_w_32k how r wr k held given room F) as S.
  destruct (room_call_w how r wr 32768 k held given room)
    as [[[[stop k'] rest] room']|]; cbn [same_32k] in S.
  - destruct S as [-> F']. cbn [forget_shaped fine_shaped].
    destruct stop; (split; [|exact F']); try reflexivity.
    destruct exact; [|reflexivity].
    now rewrite (least_refused_32k how wr k' _ _ F').
  - now rewrite S.
Qed.

(** The data the fast function has written, oldest first. *)
Definition data_wf (c : shaped (K := fkept_w)) : list Z :=
  let '(k, _, _) := c in
  let '(_, (newest_first, _), _, _, _, _) := k in rev_append newest_first [].
