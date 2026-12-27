(** * The function with room, with a window

    zlib keeps a window of the last [W] bytes written before a
    call.  A copy may reach back over what the call itself has written
    and then into the window.  [W] is a power of two from 256 to 32768, as an integer.
    [Room.v] is for 32768 only, where the window never matters. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts DeflateDecodeFacts.
Require Import Resume Items Timing Room RoomEnd.
Import ListNotations.

(** If the item at [s] is a copy that the reader reads: its distance. *)
Definition copy_at (how : checks) (s : state) (bits : list bool) : option Z :=
  match s with
  | (Symbols last litlen dist, out) =>
      match read_symbol litlen bits with
      | Ok (sym, bits1) =>
          if sym <? 257 then None
          else
            match (let* (len, bits2) := read_table (length_rows how) sym bits1 in
                   let* (d, bits3) := distance_z dist bits2 in
                   read_table distance_table d bits3) with
            | Ok (distance, _) => Some distance
            | _ => None
            end
      | _ => None
      end
  | _ => None
  end.

(** What is kept between calls: as [Room.v] keeps, and two numbers.
    [dp] is the distance of the copy whose data waits, or nought.
    [reach] is how far back a copy could reach when the call stopped. *)
Definition kept_w : Type := (place * list Z * list Z * bool * Z * Z)%type.

Definition start_w : kept_w := (Block, [], [], false, 0%Z, 0%Z).

(** How far back a copy can reach: over the [n1 - n0] bytes this call
    has written, and into the window, which holds the last [W] of the
    [n0] bytes written before the call. *)
Definition reach_of (W : Z) (n0 n1 : nat) : Z :=
  (Z.of_nat (n1 - n0) + Z.min W (Z.of_nat n0))%Z.

(** Two switches, as [Room.v] has its rules: each is one thing zlib
    does, and can be turned off to see that the trial against zlib
    tells.  [as_zlib_w] has both on.
    - [next_call_looks]: a copy read with no room left is looked at as
      the next call will see it, against the window alone.  Off: it is
      looked at where it is read, against what can be reached then.
    - [waiting_looked_at]: a copy whose data waits is looked at again
      by a call that has room, against the window alone.  Off: a copy
      once begun is finished. *)
Record wrules : Type := {
  next_call_looks : bool;
  waiting_looked_at : bool
}.

Definition as_zlib_w : wrules :=
  {| next_call_looks := true; waiting_looked_at := true |}.

(** One call.  [go_room] of [Room.v], and where an item is read that is
    a copy, the window is looked at.
    - With room left, the copy must not reach further than [reach_of].
    - With no room left, zlib looks only at the next call, where what
      this call wrote is in the window: the copy must not reach further
      than [W]. *)
Fixpoint go_room_w (how : checks) (r : rules) (wr : wrules) (W : Z) (n0 : nat)
    (fuel : nat)
    (p : place) (out pend : list Z) (dp : Z) (far : bool) (bits : list bool)
    (room : nat) : option (rstop * kept_w * list bool * nat) :=
  let k := Nat.min room (length pend) in
  let out1 := out ++ firstn k pend in
  let pend1 := skipn k pend in
  let room1 := room - k in
  let reach := reach_of W n0 (length out1) in
  match pend1 with
  | _ :: _ => Some (RFull, (p, out1, pend1, far, dp, reach), bits, room1)
  | [] =>
      if far then
        Some (if room1 =? 0 then RFull else RRefused,
              (p, out1, [], true, 0%Z, reach), bits, room1)
      else if ended (p, out1)
      then Some (RDone, (p, out1, [], false, 0%Z, reach), bits, room1)
      else if (negb (reads_on r) || (stored_waits r && is_data p))
              && (room1 =? 0)
      then Some (RFull, (p, out1, [], false, 0%Z, reach), bits, room1)
      else
        match item_z how (p, out1) bits with
        | Short => Some (RWants, (p, out1, [], false, 0%Z, reach), bits, room1)
        | Bad =>
            match (if far_waits r && (room1 =? 0)
                   then far_back how (p, out1) bits else None)
            with
            | Some bits' =>
                Some (RFull, (p, out1, [], true, 0%Z, reach), bits', room1)
            | None =>
                Some (RRefused, (p, out1, [], false, 0%Z, reach), bits, room1)
            end
        | Ok ((p', out'), bits') =>
            let d := match copy_at how (p, out1) bits with
                     | Some d => d
                     | None => 0%Z
                     end in
            if Z.ltb (if next_call_looks wr && (room1 =? 0) then W else reach) d
            then
              if far_waits r && (room1 =? 0)
              then Some (RFull, (p, out1, [], true, 0%Z, reach), bits', room1)
              else Some (RRefused, (p, out1, [], false, 0%Z, reach), bits,
                         room1)
            else
              match fuel with
              | 0 => None
              | S f =>
                  go_room_w how r wr W n0 f p' out1 (skipn (length out1) out')
                    d false bits' room1
              end
        end
  end.

(** A call.  First, of a copy whose data waits: with room, it must not
    reach further than the window, which is all it can reach now. *)
Definition room_call_w (how : checks) (r : rules) (wr : wrules) (W : Z)
    (s : kept_w)
    (held : list bool) (piece : list Z) (room : nat)
  : option (rstop * kept_w * list bool * nat) :=
  let '(p, out, pend, far, dp, reach) := s in
  let bits := held ++ bits_of_bytes piece in
  let n0 := length out in
  match pend with
  | _ :: _ =>
      if waiting_looked_at wr && (0 <? room)
         && Z.ltb (Z.min W (Z.of_nat n0)) dp
      then Some (RRefused, s, bits, room)
      else go_room_w how r wr W n0 (S (length bits)) p out pend dp far bits
             room
  | [] => go_room_w how r wr W n0 (S (length bits)) p out pend dp far bits room
  end.

(** ** With the window of 32K it is the function of [Room.v] *)

Definition forget (s : kept_w) : kept_state :=
  let '(p, out, pend, far, _, _) := s in (p, out, pend, far).

Definition answer_forget (a : rstop * kept_w * list bool * nat)
  : rstop * kept_state * list bool * nat :=
  let '(h, s, rest, room) := a in (h, forget s, rest, room).

(** No distance is more than 32768. *)
Lemma distance_at_most table_d bits distance rest :
  read_table distance_table table_d bits = Ok (distance, rest) ->
  (distance <= 32768)%Z.
Proof.
  intro H. apply read_table_ok in H.
  destruct H as [extra [[width [first [last [x [Hin [_ [_ Hle]]]]]]] _]].
  assert (L : (last <= 32768)%Z).
  { unfold distance_table in Hin. cbn [In] in Hin.
    repeat (destruct Hin as [Hin|Hin];
            [injection Hin as _ _ _ <-; lia|]).
    contradiction. }
  lia.
Qed.

(** The distance of a copy that is read is no more than the data there
    is, and no more than 32768. *)
Lemma copy_at_bounds how p out bits p' out' bits' d :
  item_z how (p, out) bits = Ok ((p', out'), bits') ->
  copy_at how (p, out) bits = Some d ->
  (d <= Z.of_nat (length out))%Z /\ (d <= 32768)%Z.
Proof.
  intros I C.
  destruct p as [|last|last todo|last|last litlen dist|]; try discriminate C.
  cbn [item_z] in I. cbn [copy_at] in C.
  destruct (read_symbol litlen bits) as [[s bits1]| |]; try discriminate C.
  cbn [bind] in I.
  destruct (s <? 257) eqn:S7; [discriminate C|].
  apply Nat.ltb_ge in S7.
  destruct (s <? 256) eqn:S6; [apply Nat.ltb_lt in S6; lia|].
  destruct (s =? 256) eqn:S5; [apply Nat.eqb_eq in S5; lia|].
  destruct (read_table (length_rows how) s bits1) as [[len bits2]| |];
    try discriminate C.
  cbn [bind] in I, C.
  destruct (distance_z dist bits2) as [[dd bits3]| |]; try discriminate C.
  cbn [bind] in I, C.
  destruct (read_table distance_table dd bits3) as [[distance bits4]| |] eqn:T;
    try discriminate C.
  cbn [bind] in I. injection C as <-.
  destruct (distance <=? Z.of_nat (length out))%Z eqn:L; [|discriminate I].
  split; [now apply Z.leb_le in L | exact (distance_at_most _ _ _ _ T)].
Qed.

(** What holds of a kept state from call to call, with the window of
    32K: the copy whose data waits reaches no further than the data
    written, nor than 32768; and a copy could reach, when the call
    stopped, over all the data or over 32768 bytes of it. *)
Definition fine_w (s : kept_w) : Prop :=
  let '(_, out, _, _, dp, reach) := s in
  (dp <= Z.of_nat (length out))%Z /\ (dp <= 32768)%Z /\
  (Z.min (Z.of_nat (length out)) 32768 <= reach)%Z.

Lemma fine_start_w : fine_w start_w.
Proof. cbn. lia. Qed.

Ltac fine := unfold fine_w, reach_of; lia.

Definition same_32k (a : option (rstop * kept_w * list bool * nat))
    (b : option (rstop * kept_state * list bool * nat)) : Prop :=
  match a with
  | Some (h, s, rest, room') => b = Some (h, forget s, rest, room') /\ fine_w s
  | None => b = None
  end.

Lemma go_room_w_32k how r wr : forall fuel n0 p out pend dp far bits room,
  n0 <= length out ->
  (dp <= Z.of_nat (length out))%Z -> (dp <= 32768)%Z ->
  same_32k (go_room_w how r wr 32768%Z n0 fuel p out pend dp far bits room)
           (go_room how r fuel p out pend far bits room).
Proof.
  induction fuel as [|f IH]; intros n0 p out pend dp far bits room N D1 D2;
    cbn [go_room_w go_room]; cbv zeta;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    (assert (L1 : length out <= length (out ++ firstn k pend))
       by (rewrite length_app; lia));
    remember (out ++ firstn k pend) as out1 eqn:Ho; clear Ho;
    (destruct (skipn k pend) as [|x pend1];
     [|cbn [same_32k forget]; split; [reflexivity | fine]]);
    (destruct far;
     [cbn [same_32k forget]; split; [reflexivity | fine]|]);
    (destruct (ended (p, out1));
     [cbn [same_32k forget]; split; [reflexivity | fine]|]);
    (destruct ((negb (reads_on r) || (stored_waits r && is_data p))
               && (room - k =? 0));
     [cbn [same_32k forget]; split; [reflexivity | fine]|]);
    (destruct (item_z how (p, out1) bits) as [[[p' out'] bits']| |] eqn:I;
     [| cbn [same_32k forget]; split; [reflexivity | fine]
      | destruct (if far_waits r && (room - k =? 0)
                  then far_back how (p, out1) bits else None);
        cbn [same_32k forget]; split;
        [reflexivity | fine | reflexivity | fine]]);
    (assert (W : Z.ltb (if next_call_looks wr && (room - k =? 0) then 32768%Z
                        else reach_of 32768%Z n0 (length out1))
                   match copy_at how (p, out1) bits with
                   | Some d => d
                   | None => 0%Z
                   end = false)
       by (apply Z.ltb_ge; unfold reach_of;
           destruct (copy_at how (p, out1) bits) as [d|] eqn:C;
           [destruct (copy_at_bounds _ _ _ _ _ _ _ _ I C) as [B1 B2];
            destruct (next_call_looks wr && (room - k =? 0)); lia
           | destruct (next_call_looks wr && (room - k =? 0)); lia]));
    rewrite W.
  - exact eq_refl.
  - destruct (item_z_extends _ _ _ _ _ _ _ I) as [more Em].
    apply IH; [lia| |].
    + destruct (copy_at how (p, out1) bits) as [d|] eqn:C; [|lia].
      destruct (copy_at_bounds _ _ _ _ _ _ _ _ I C) as [B1 B2]. lia.
    + destruct (copy_at how (p, out1) bits) as [d|] eqn:C; [|lia].
      destruct (copy_at_bounds _ _ _ _ _ _ _ _ I C) as [B1 B2]. lia.
Qed.

(** **With the window of 32K, a call is a call of the function of
    [Room.v].**  And what is kept stays fine.  So what is proven of that
    function holds of this one with that window. *)
Theorem room_call_w_32k how r wr s held piece room :
  fine_w s ->
  same_32k (room_call_w how r wr 32768%Z s held piece room)
           (room_call how r (forget s) held piece room).
Proof.
  destruct s as [[[[[p out] pend] far] dp] reach]. intros [D1 [D2 _]].
  unfold room_call_w, room_call. cbn [forget].
  destruct pend as [|x pend].
  - apply go_room_w_32k; [lia | exact D1 | exact D2].
  - assert (E : waiting_looked_at wr && (0 <? room)
                && Z.ltb (Z.min 32768%Z (Z.of_nat (length out))) dp
                = false).
    { apply andb_false_iff. right. apply Z.ltb_ge. lia. }
    rewrite E. apply go_room_w_32k; [lia | exact D1 | exact D2].
Qed.
