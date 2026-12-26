(** * The same decoder, with room for the output

    A call of zlib's [inflate] is given room for the output as well as
    input, and stops when either runs out.  This file is the decoder of
    [Items.v] and [Timing.v] with that added, as a function, to be run
    against zlib by [trial.py].

    It is a trial of what the function of step 4 has to say.  It is here
    so that the trial's findings are written down as something that
    runs.  **Two things are proven of it,** in [RoomEnd.v]: when it says
    a stream has ended, the data written is the stream's; and whatever
    it has written is the start of the stream's data.  **A third,** in
    [RoomProgress.v] and [RoomPieces.v]: given a stream, whole or in
    pieces, and room at every call, it ends the stream within a number
    of calls.  **And a fourth:** it does not refuse the start of a
    stream.  The rest is on test only.

    What the trial found zlib to do, and this function does:

    - Data that an item gives is written as far as there is room.  What
      is left is kept, and a call writes it before it reads anything.
    - With output still to write, a call reads nothing.
    - With no room left, a call reads on for as long as nothing has to
      be written: so it may end the stream.  But it does not take a byte
      of a stored block, which goes straight to the output.
    - A copy from further back than there is data is refused only when
      there is room to write.  With none, the call stops, and the next
      call refuses it.

    The last three are each a switch of [go_room], so that the trial can
    run the function with one of them turned off and see that zlib then
    differs.  [as_zlib] has all three on. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts.
Require Import Resume Items Timing.
Import ListNotations.

(** How a call with room stops: the three ways of [Resume.stop], and for
    want of room. *)
Inductive rstop : Type := RDone | RWants | RRefused | RFull.

(** What is kept between calls: the place, the data written, the data
    read and not yet written, and whether a copy from too far back has
    been read and not yet refused. *)
Definition kept_state : Type := (place * list Z * list Z * bool)%type.

Definition room_start : kept_state := (Block, [], [], false).

Definition is_data (p : place) : bool :=
  match p with
  | Data _ _ => true
  | _ => false
  end.

(** If the item at [s] is a copy from further back than there is data:
    the bits after it. *)
Definition far_back (how : checks) (s : state) (bits : list bool)
  : option (list bool) :=
  match s with
  | (Symbols last litlen dist, out) =>
      match read_symbol litlen bits with
      | Ok (sym, bits1) =>
          if sym <? 257 then None
          else
            match (let* (len, bits2) := read_table (length_rows how) sym bits1 in
                   let* (d, bits3) := read_symbol dist bits2 in
                   read_table distance_table d bits3) with
            | Ok (distance, bits4) =>
                if (distance <=? Z.of_nat (length out))%Z then None
                else Some bits4
            | _ => None
            end
      | _ => None
      end
  | _ => None
  end.

(** The three switches.
    - [reads_on]: with no room left, a call reads on for as long as
      nothing has to be written.  Off, it stops as soon as the room is
      used up.
    - [stored_waits]: with no room left, a byte of a stored block is not
      taken.  Off, it is taken and kept to be written.
    - [far_waits]: a copy from too far back is refused only when there
      is room.  Off, it is refused when it is read. *)
Record rules : Type :=
  { reads_on : bool; stored_waits : bool; far_waits : bool }.

Definition as_zlib : rules :=
  {| reads_on := true; stored_waits := true; far_waits := true |}.

(** One call.  [fuel] bounds the items read: as many as there are bits,
    and one, is enough. *)
Fixpoint go_room (how : checks) (r : rules) (fuel : nat) (p : place)
    (out pend : list Z) (far : bool) (bits : list bool) (room : nat)
  : option (rstop * kept_state * list bool * nat) :=
  let k := Nat.min room (length pend) in
  let out1 := out ++ firstn k pend in
  let pend1 := skipn k pend in
  let room1 := room - k in
  match pend1 with
  | _ :: _ => Some (RFull, (p, out1, pend1, far), bits, room1)
  | [] =>
      if far then
        Some (if room1 =? 0 then RFull else RRefused,
              (p, out1, [], true), bits, room1)
      else if ended (p, out1) then Some (RDone, (p, out1, [], false), bits, room1)
      else if (negb (reads_on r) || (stored_waits r && is_data p))
              && (room1 =? 0)
      then Some (RFull, (p, out1, [], false), bits, room1)
      else
        match item_z how (p, out1) bits with
        | Short => Some (RWants, (p, out1, [], false), bits, room1)
        | Bad =>
            match (if far_waits r && (room1 =? 0)
                   then far_back how (p, out1) bits else None)
            with
            | Some bits' => Some (RFull, (p, out1, [], true), bits', room1)
            | None => Some (RRefused, (p, out1, [], false), bits, room1)
            end
        | Ok ((p', out'), bits') =>
            match fuel with
            | 0 => None
            | S f =>
                go_room how r f p' out1 (skipn (length out1) out') false
                  bits' room1
            end
        end
  end.

(** A call: the bits held, with those of the new bytes after them. *)
Definition room_call (how : checks) (r : rules) (s : kept_state)
    (held : list bool) (piece : list Z) (room : nat)
  : option (rstop * kept_state * list bool * nat) :=
  let '(p, out, pend, far) := s in
  let bits := held ++ bits_of_bytes piece in
  go_room how r (S (length bits)) p out pend far bits room.

(** The stream of the review of the plan: the letter A and a copy of
    twenty more, given whole with room for one byte.  The first call
    writes one byte and stops with all the input read but the seven bits
    that end the block.  The second, given no input, writes the twenty
    and ends the stream. *)
Example pending_copy_first :
  option_map (fun x => match x with (how', (_, out, pend, _), rest, _) =>
                         (how', out, length pend, length rest) end)
    (room_call zlib_checks as_zlib room_start [] [115; 196; 6; 0]%Z 1)
  = Some (RFull, [65%Z], 20, 7).
Proof. vm_compute. reflexivity. Qed.

Example pending_copy_second :
  match room_call zlib_checks as_zlib room_start [] [115; 196; 6; 0]%Z 1 with
  | Some (_, s, rest, _) =>
      option_map (fun x => match x with (how', (_, out, _, _), _, room') =>
                             (how', out, room') end)
        (room_call zlib_checks as_zlib s rest [] 63)
  | None => None
  end = Some (RDone, repeat 65%Z 21, 43).
Proof. vm_compute. reflexivity. Qed.
