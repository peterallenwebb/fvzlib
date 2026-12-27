(** * The function with room and a window, fast enough to run

    [go_room_wf] is [go_room_w] of [Window.v] as [FastRoom.v]
    keeps the data: newest first, with its count beside it. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Window.
Import ListNotations.

Definition fkept_w : Type := (place * (list Z * Z) * list Z * bool * Z * Z)%type.

Definition start_wf : fkept_w := (Block, ([], 0%Z), [], false, 0%Z, 0%Z).

(** [copy_at], which needs only the place. *)
Definition copy_at_f (how : checks) (p : place) (bits : list bool) : option Z :=
  match p with
  | Symbols last litlen dist =>
      match read_symbol litlen bits with
      | Ok (sym, bits1) =>
          if sym <? 257 then None
          else
            match (let* (len, bits2) :=
                     read_table_f (length_rows how) sym bits1 in
                   let* (d, bits3) := distance_z dist bits2 in
                   read_table_f distance_table d bits3) with
            | Ok (distance, _) => Some distance
            | _ => None
            end
      | _ => None
      end
  | _ => None
  end.

Definition reach_f (W n0 n1 : Z) : Z := (Z.max 0 (n1 - n0) + Z.min W n0)%Z.

(** One call.  The same as [go_room_w], line for line. *)
Fixpoint go_room_wf (how : checks) (r : rules) (wr : wrules) (W n0 : Z)
    (fuel : nat)
    (p : place) (rout : list Z) (n : Z) (pend : list Z) (dp : Z) (far : bool)
    (bits : list bool) (room : nat)
  : option (rstop * fkept_w * list bool * nat) :=
  let k := Nat.min room (length pend) in
  let rout1 := rev_append (firstn k pend) rout in
  let n1 := (n + Z.of_nat k)%Z in
  let pend1 := skipn k pend in
  let room1 := room - k in
  let reach := reach_f W n0 n1 in
  match pend1 with
  | _ :: _ => Some (RFull, (p, (rout1, n1), pend1, far, dp, reach), bits, room1)
  | [] =>
      if far then
        Some (if room1 =? 0 then RFull else RRefused,
              (p, (rout1, n1), [], true, 0%Z, reach), bits, room1)
      else if ended (p, []) then
        Some (RDone, (p, (rout1, n1), [], false, 0%Z, reach), bits, room1)
      else if (negb (reads_on r) || (stored_waits r && is_data p))
              && (room1 =? 0)
      then Some (RFull, (p, (rout1, n1), [], false, 0%Z, reach), bits, room1)
      else
        match item_f how (p, (rout1, n1)) bits with
        | Short =>
            Some (RWants, (p, (rout1, n1), [], false, 0%Z, reach), bits, room1)
        | Bad =>
            match (if far_waits r && (room1 =? 0)
                   then far_back_f how p n1 bits else None)
            with
            | Some bits' =>
                Some (RFull, (p, (rout1, n1), [], true, 0%Z, reach), bits',
                      room1)
            | None =>
                Some (RRefused, (p, (rout1, n1), [], false, 0%Z, reach), bits,
                      room1)
            end
        | Ok ((p', (rout', n')), bits') =>
            let d := match copy_at_f how p bits with
                     | Some d => d
                     | None => 0%Z
                     end in
            if Z.ltb (if next_call_looks wr && (room1 =? 0) then W else reach) d
            then
              if far_waits r && (room1 =? 0)
              then Some (RFull, (p, (rout1, n1), [], true, 0%Z, reach), bits',
                         room1)
              else Some (RRefused, (p, (rout1, n1), [], false, 0%Z, reach),
                         bits, room1)
            else
              match fuel with
              | 0 => None
              | S f =>
                  go_room_wf how r wr W n0 f p' rout1 n1
                    (rev (firstn (Z.to_nat (n' - n1)) rout')) d false bits'
                    room1
              end
        end
  end.

Definition room_call_wf (how : checks) (r : rules) (wr : wrules) (W : Z)
    (s : fkept_w)
    (held : list bool) (piece : list Z) (room : nat)
  : option (rstop * fkept_w * list bool * nat) :=
  let '(p, (rout, n), pend, far, dp, reach) := s in
  let bits := held ++ bits_of_bytes piece in
  match pend with
  | _ :: _ =>
      if waiting_looked_at wr && (0 <? room) && Z.ltb (Z.min W n) dp
      then Some (RRefused, s, bits, room)
      else go_room_wf how r wr W n (S (length bits)) p rout n pend dp far bits
             room
  | [] => go_room_wf how r wr W n (S (length bits)) p rout n pend dp far bits
            room
  end.

(** ** The fast function computes what the other computes *)

Definition kept_fast_w (s : kept_w) : fkept_w :=
  let '(p, out, pend, far, dp, reach) := s in
  (p, (rev out, Z.of_nat (length out)), pend, far, dp, reach).

Definition answer_fast_w (a : rstop * kept_w * list bool * nat)
  : rstop * fkept_w * list bool * nat :=
  let '(h, s, rest, room) := a in (h, kept_fast_w s, rest, room).

Lemma copy_at_f_same how p out bits :
  copy_at_f how p bits = copy_at how (p, out) bits.
Proof.
  unfold copy_at_f, copy_at.
  destruct p as [|last|last todo|last|last litlen dist|]; try reflexivity.
  destruct (read_symbol litlen bits) as [[sym bits1]| |]; try reflexivity.
  destruct (sym <? 257); [reflexivity|].
  rewrite read_table_f_same.
  destruct (read_table (length_rows how) sym bits1) as [[len bits2]| |];
    cbn [bind]; try reflexivity.
  destruct (distance_z dist bits2) as [[d bits3]| |]; cbn [bind];
    try reflexivity.
  now rewrite read_table_f_same.
Qed.

Lemma reach_f_same W n0 n1 :
  reach_f W (Z.of_nat n0) (Z.of_nat n1) = reach_of W n0 n1.
Proof. unfold reach_f, reach_of. lia. Qed.

Lemma go_room_wf_same how r wr W n0 : forall fuel p out pend dp far bits room,
  go_room_wf how r wr W (Z.of_nat n0) fuel p (rev out) (Z.of_nat (length out))
    pend dp far bits room
  = option_map answer_fast_w
      (go_room_w how r wr W n0 fuel p out pend dp far bits room).
Proof.
  induction fuel as [|f IH]; intros p out pend dp far bits room;
    cbn [go_room_wf go_room_w]; cbv zeta;
    pose proof (Nat.le_min_r room (length pend)) as Kp;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    (assert (E1 : rev_append (firstn k pend) (rev out)
                  = rev (out ++ firstn k pend))
       by (now rewrite rev_append_rev, rev_app_distr));
    (assert (E2 : (Z.of_nat (length out) + Z.of_nat k)%Z
                  = Z.of_nat (length (out ++ firstn k pend)))
       by (rewrite length_app, length_firstn; lia));
    rewrite E1, E2, reach_f_same; clear E1 E2;
    remember (out ++ firstn k pend) as out1 eqn:Ho; clear Ho;
    (destruct (skipn k pend) as [|x pend1]; [|reflexivity]);
    (destruct far; [reflexivity|]);
    change (ended (p, [])) with (ended (p, out1));
    (destruct (ended (p, out1)); [reflexivity|]);
    (destruct ((negb (reads_on r) || (stored_waits r && is_data p))
               && (room - k =? 0)); [reflexivity|]);
    change (p, (rev out1, Z.of_nat (length out1))) with (kept_fast (p, out1));
    rewrite item_f_same, far_back_f_same, (copy_at_f_same how p out1 bits);
    (destruct (item_z how (p, out1) bits) as [[[p' out'] bits']| |] eqn:I;
     [| reflexivity
      | destruct (if far_waits r && (room - k =? 0)
                  then far_back how (p, out1) bits else None); reflexivity]);
    cbn [option_map kept_fast fst snd];
    (destruct (Z.ltb (if next_call_looks wr && (room - k =? 0) then W
                      else reach_of W n0 (length out1))
                 match copy_at how (p, out1) bits with
                 | Some d => d
                 | None => 0%Z
                 end);
     [destruct (far_waits r && (room - k =? 0)); reflexivity|]).
  - reflexivity.
  - destruct (item_z_extends _ _ _ _ _ _ _ I) as [more ->].
    rewrite added_same. apply IH.
Qed.

(** One call of the fast function gives what one call of the function of
    [Window.v] gives, as the fast one keeps it. *)
Theorem room_call_wf_same how r wr W s held piece room :
  room_call_wf how r wr W (kept_fast_w s) held piece room
  = option_map answer_fast_w (room_call_w how r wr W s held piece room).
Proof.
  destruct s as [[[[[p out] pend] far] dp] reach].
  unfold room_call_wf, room_call_w. cbn [kept_fast_w].
  destruct pend as [|x pend]; [apply go_room_wf_same|].
  destruct (waiting_looked_at wr && (0 <? room)
            && Z.ltb (Z.min W (Z.of_nat (length out))) dp);
    [reflexivity | apply go_room_wf_same].
Qed.
