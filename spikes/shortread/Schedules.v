(** * Calls that tell callers and timings apart

    Computed examples.  They are the collaborator's, from the review of
    the branch of 2026-12-26.

    - A call can want input and have used up its room at once.  The
      loop of [RoomPieces.v] then gives the next piece, and ends this
      stream in two calls.  The caller of [pieces.c] and [driver.ml]
      first calls again with no new input, and takes three.
    - A code for the code lengths with no code in it is not refused
      until a bit has come for every code length declared.  This is the
      third timing of [Timing.v], which has the bytes at which it is
      refused.
    - What [room_call] hands back as [rest] holds bits that zlib has
      not taken from its caller.  Here the caller of zlib may still
      change them, and this function's caller may not.  So [rest] as it
      stands is not the state of a call model. *)

From Stdlib Require Import ZArith List.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts.
Require Import Resume Items Timing Room RoomEnd RoomProgress RoomPieces.
Import ListNotations.

(** Raw [73 04 00] is the one letter A.  The first two bytes, with room
    for one byte: the call wants input, and no room is left. *)
Example wants_with_full_room :
  match room_call zlib_checks as_zlib room_start [] [115;4]%Z 1 with
  | Some (RWants, _, _, 0) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** The loop of [RoomPieces.v] ends that stream in two calls. *)
Example loop_takes_two_calls :
  option_map fst (loop zlib_checks as_zlib [1;1] room_start []
                       [115;4]%Z [[0%Z]]) = Some 2.
Proof. vm_compute. reflexivity. Qed.

(** Raw [05 00 00 00]: a dynamic block whose four code lengths for the
    code lengths are all nought.  zlib waits; so does this. *)
Example waits_on_empty_code_length_code :
  match room_call zlib_checks as_zlib room_start [] [5;0;0;0]%Z 1 with
  | Some (RWants, _, _, _) => true
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** A stored block of the two letters AB, with room for one.  zlib uses
    six bytes and leaves B with its caller, who may give C in its place:
    zlib then writes C.  Here [rest] still holds B, and with C given
    after it the function writes B. *)
Example rest_holds_what_zlib_has_not_taken :
  match room_call zlib_checks as_zlib room_start []
          [1;2;0;253;255;65;66]%Z 1 with
  | Some (RFull, s, rest, _) =>
      match room_call zlib_checks as_zlib s rest [67]%Z 1 with
      | Some (RDone, t, _, _) => Some (length rest, written t)
      | _ => None
      end
  | _ => None
  end = Some (8, [65;66]%Z).
Proof. vm_compute. reflexivity. Qed.
