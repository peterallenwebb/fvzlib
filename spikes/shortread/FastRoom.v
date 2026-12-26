(** * The function with room, fast enough to run

    [Fast.v] makes the decoder of [Timing.v] fast, and proves the fast
    one computes the same.  It does not take room for the output.  This
    file does the same for the function of [Room.v], which does.

    [go_room_f] is [go_room] with the data written kept newest first,
    with its count beside it, and with the fast reader of an item.  The
    data read and not yet written is kept as [go_room] keeps it.

    [room_call_f_same]: a call of the fast function gives exactly what a
    call of the function of [Room.v] gives, as the fast one keeps it.
    So what is proven and tried of that one holds of this one. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts.
Require Import Resume Items Timing Room RoomEnd Fast.
Import ListNotations.

(** What is kept between calls: the place, the data written newest first
    with its count, the data read and not yet written, and whether a
    copy from too far back has been read and not yet refused. *)
Definition fkept : Type := (place * (list Z * Z) * list Z * bool)%type.

Definition room_start_f : fkept := (Block, ([], 0%Z), [], false).

(** [far_back], with the count of the data in place of the data. *)
Definition far_back_f (how : checks) (p : place) (n : Z) (bits : list bool)
  : option (list bool) :=
  match p with
  | Symbols last litlen dist =>
      match read_symbol litlen bits with
      | Ok (sym, bits1) =>
          if sym <? 257 then None
          else
            match (let* (len, bits2) :=
                     read_table_f (length_rows how) sym bits1 in
                   let* (d, bits3) := read_symbol dist bits2 in
                   read_table_f distance_table d bits3) with
            | Ok (distance, bits4) =>
                if (distance <=? n)%Z then None else Some bits4
            | _ => None
            end
      | _ => None
      end
  | _ => None
  end.

(** One call.  The same as [go_room], line for line. *)
Fixpoint go_room_f (how : checks) (r : rules) (fuel : nat) (p : place)
    (rout : list Z) (n : Z) (pend : list Z) (far : bool) (bits : list bool)
    (room : nat) : option (rstop * fkept * list bool * nat) :=
  let k := Nat.min room (length pend) in
  let rout1 := rev_append (firstn k pend) rout in
  let n1 := (n + Z.of_nat k)%Z in
  let pend1 := skipn k pend in
  let room1 := room - k in
  match pend1 with
  | _ :: _ => Some (RFull, (p, (rout1, n1), pend1, far), bits, room1)
  | [] =>
      if far then
        Some (if room1 =? 0 then RFull else RRefused,
              (p, (rout1, n1), [], true), bits, room1)
      else if ended (p, []) then
        Some (RDone, (p, (rout1, n1), [], false), bits, room1)
      else if (negb (reads_on r) || (stored_waits r && is_data p))
              && (room1 =? 0)
      then Some (RFull, (p, (rout1, n1), [], false), bits, room1)
      else
        match item_f how (p, (rout1, n1)) bits with
        | Short => Some (RWants, (p, (rout1, n1), [], false), bits, room1)
        | Bad =>
            match (if far_waits r && (room1 =? 0)
                   then far_back_f how p n1 bits else None)
            with
            | Some bits' =>
                Some (RFull, (p, (rout1, n1), [], true), bits', room1)
            | None => Some (RRefused, (p, (rout1, n1), [], false), bits, room1)
            end
        | Ok ((p', (rout', n')), bits') =>
            match fuel with
            | 0 => None
            | S f =>
                go_room_f how r f p' rout1 n1
                  (rev (firstn (Z.to_nat (n' - n1)) rout')) false bits' room1
            end
        end
  end.

Definition room_call_f (how : checks) (r : rules) (s : fkept)
    (held : list bool) (piece : list Z) (room : nat)
  : option (rstop * fkept * list bool * nat) :=
  let '(p, (rout, n), pend, far) := s in
  let bits := held ++ bits_of_bytes piece in
  go_room_f how r (S (length bits)) p rout n pend far bits room.

Definition zlib_room_call_f := room_call_f zlib_checks as_zlib.

(** ** The fast function computes what the other computes *)

(** What [Room.v] keeps between calls, as the fast function keeps it. *)
Definition kept_fast_room (s : kept_state) : fkept :=
  let '(p, out, pend, far) := s in
  (p, (rev out, Z.of_nat (length out)), pend, far).

Definition answer_fast_room (a : rstop * kept_state * list bool * nat)
  : rstop * fkept * list bool * nat :=
  let '(h, s, rest, room) := a in (h, kept_fast_room s, rest, room).

Lemma far_back_f_same how p out bits :
  far_back_f how p (Z.of_nat (length out)) bits = far_back how (p, out) bits.
Proof.
  unfold far_back_f, far_back.
  destruct p as [|last|last todo|last|last litlen dist|]; try reflexivity.
  destruct (read_symbol litlen bits) as [[sym bits1]| |]; try reflexivity.
  destruct (sym <? 257); [reflexivity|].
  rewrite read_table_f_same.
  destruct (read_table (length_rows how) sym bits1) as [[len bits2]| |];
    cbn [bind]; try reflexivity.
  destruct (read_symbol dist bits2) as [[d bits3]| |]; cbn [bind];
    try reflexivity.
  now rewrite read_table_f_same.
Qed.

(** The bytes an item added, taken from the front of the data kept
    newest first. *)
Lemma added_same (out1 more : list Z) :
  rev (firstn (Z.to_nat (Z.of_nat (length (out1 ++ more))
                         - Z.of_nat (length out1)))
         (rev (out1 ++ more)))
  = skipn (length out1) (out1 ++ more).
Proof.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. cbn [app].
  rewrite length_app.
  replace (Z.to_nat (Z.of_nat (length out1 + length more)
                     - Z.of_nat (length out1))) with (length more) by lia.
  rewrite rev_app_distr, <- (length_rev more), firstn_app, Nat.sub_diag,
    firstn_all, firstn_O, app_nil_r.
  apply rev_involutive.
Qed.

Lemma go_room_f_same how r : forall fuel p out pend far bits room,
  go_room_f how r fuel p (rev out) (Z.of_nat (length out)) pend far bits room
  = option_map answer_fast_room (go_room how r fuel p out pend far bits room).
Proof.
  induction fuel as [|f IH]; intros p out pend far bits room;
    cbn [go_room_f go_room]; cbv zeta;
    pose proof (Nat.le_min_r room (length pend)) as Kp;
    remember (Nat.min room (length pend)) as k eqn:Hk; clear Hk;
    (assert (E1 : rev_append (firstn k pend) (rev out)
                  = rev (out ++ firstn k pend))
       by (now rewrite rev_append_rev, rev_app_distr));
    (assert (E2 : (Z.of_nat (length out) + Z.of_nat k)%Z
                  = Z.of_nat (length (out ++ firstn k pend)))
       by (rewrite length_app, length_firstn; lia));
    rewrite E1, E2; clear E1 E2;
    remember (out ++ firstn k pend) as out1 eqn:Ho; clear Ho;
    (destruct (skipn k pend) as [|x pend1]; [|reflexivity]);
    (destruct far; [reflexivity|]);
    change (ended (p, [])) with (ended (p, out1));
    (destruct (ended (p, out1)); [reflexivity|]);
    (destruct ((negb (reads_on r) || (stored_waits r && is_data p))
               && (room - k =? 0)); [reflexivity|]);
    change (p, (rev out1, Z.of_nat (length out1))) with (kept_fast (p, out1));
    rewrite item_f_same, far_back_f_same;
    (destruct (item_z how (p, out1) bits) as [[[p' out'] bits']| |] eqn:I;
     [| reflexivity
      | destruct (if far_waits r && (room - k =? 0)
                  then far_back how (p, out1) bits else None); reflexivity]).
  - reflexivity.
  - unfold kept_fast. cbn [fst snd].
    destruct (item_z_extends _ _ _ _ _ _ _ I) as [more ->].
    rewrite added_same. apply IH.
Qed.

(** One call of the fast function gives what one call of the function of
    [Room.v] gives, as the fast one keeps it.  So the same holds of any
    number of calls, each from the state the one before left. *)
Theorem room_call_f_same how r s held piece room :
  room_call_f how r (kept_fast_room s) held piece room
  = option_map answer_fast_room (room_call how r s held piece room).
Proof.
  destruct s as [[[p out] pend] far]. unfold room_call_f, room_call.
  cbn [kept_fast_room]. apply go_room_f_same.
Qed.

Lemma room_start_f_same : room_start_f = kept_fast_room room_start.
Proof. reflexivity. Qed.
