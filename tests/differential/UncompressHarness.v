(** * uncompress: what zlib gives back against the specification

    This file is test code.  It is not part of any layer.

    [tools/zlib_differential.py] calls zlib's [uncompress2] and
    [uncompress] on a fixed set of sources, each with several amounts of
    room, and writes a generated file with each source and what each call
    gave back.  That file then states

      Example all_meet : failures calls = [].

    and proves it with [vm_cast_no_check (eq_refl (@nil Z))].  So Rocq's
    kernel runs [check_against] of [spec/api/UncompressFacts.v] on what
    zlib gave back, when it checks the proof at [Qed].

    [call_ok_meets], below, says what that shows: each call the check
    passes meets [uncompress2_spec], the relation of
    [spec/api/Uncompress.v].  It rests on [uncompress2_check_iff].

    The relation allows [Z_MEM_ERROR] for any call.  So the script, not
    this file, requires that zlib never returned it.

    The sources and the buffers are held in primitive strings, as in
    [Adler32Harness.v], whose reader of hexadecimal is used here. *)

From Stdlib Require Import ZArith List Bool Uint63 PrimString.
From fvzlib.format Require Import Bytes DeflateDecode ZlibDecode
  ZlibDecodeFacts.
From fvzlib.api Require Import Uncompress UncompressFacts.
From fvzlib.tests.differential Require Import Adler32Harness.
Import ListNotations.
Local Open Scope Z_scope.

(** ** A call

    The room, and what zlib gave back: the value returned, bytes of the
    destination in hexadecimal, [*destLen], and [*sourceLen].

    The bytes are not always the whole destination.  They are all of it
    if the value is [Z_BUF_ERROR], and its first [*destLen] bytes
    otherwise.  The relation speaks of no byte beyond those: for [Z_OK] it
    looks at the first [*destLen] bytes, and for [Z_BUF_ERROR] at as many
    as there was room for. *)
Definition call : Type := Z * Z * string * Z * Z.

Definition given_back (c : call) : returned :=
  let '(_, result, bytes, dest_len, source_len) := c in
  {| code := result; buffer := bytes_of_hex bytes;
     buffer_len := Z.to_nat dest_len; consumed := Z.to_nat source_len |}.

Definition room_of (c : call) : nat :=
  let '(room, _, _, _, _) := c in Z.to_nat room.

(** [o] is the decoder's answer for the source. *)
Definition call_ok (o : zlib_outcome) (c : call) : bool :=
  check_against o (room_of c) (given_back c).

(** A call that the check passes meets the specification. *)
Lemma call_ok_meets (source : list Z) (c : call) :
  forallb is_byteb source = true ->
  call_ok (decode_zlib_1_4 source) c = true ->
  uncompress2_spec source (room_of c) (code (given_back c))
    (buffer (given_back c)) (buffer_len (given_back c))
    (consumed (given_back c)).
Proof.
  intros Hbytes H. apply checked_bytes in Hbytes.
  now apply (uncompress2_check_iff source (room_of c) (given_back c)).
Qed.

(** ** A source, in hexadecimal, and the calls made on it

    The decoder is run once for the source. *)
Definition calls_on : Type := string * list call.

Definition all_ok (s : calls_on) : bool :=
  let source := bytes_of_hex (fst s) in
  forallb is_byteb source
  && (let o := decode_zlib_1_4 source in forallb (call_ok o) (snd s)).

(** The positions, counted from 0, of the sources with a call that does
    not meet the specification. *)
Fixpoint failures_from (position : Z) (sources : list calls_on) : list Z :=
  match sources with
  | [] => []
  | s :: rest =>
      if all_ok s then failures_from (position + 1) rest
      else position :: failures_from (position + 1) rest
  end.

Definition failures (sources : list calls_on) : list Z :=
  failures_from 0 sources.

(** The number of calls. *)
Definition calls_count (sources : list calls_on) : Z :=
  fold_left (fun n s => n + Z.of_nat (List.length (snd s))) sources 0.

(** ** The harness on a few calls *)

Local Open Scope pstring_scope.

(** A stream for the one byte 97: with room, without, and with more. *)
Example a_stream :
  failures [("789c4b040000620062",
             [(1, 0, "61", 1, 9); (0, -5, "", 0, 4);
              (65536, 0, "61", 1, 9)])] = [].
Proof. vm_compute. reflexivity. Qed.

Example other_data_fails :
  failures [("789c4b040000620062", [(1, 0, "62", 1, 9)])] = [0].
Proof. vm_compute. reflexivity. Qed.

Example another_length_fails :
  failures [("789c4b040000620062", [(1, 0, "61", 0, 9)])] = [0].
Proof. vm_compute. reflexivity. Qed.

Example another_count_consumed_fails :
  failures [("789c4b040000620062", [(1, 0, "61", 1, 8)])] = [0].
Proof. vm_compute. reflexivity. Qed.

Example an_error_with_room_fails :
  failures [("789c4b040000620062", [(1, -5, "61", 1, 9)]);
            ("789c4b040000620062", [(1, -3, "", 0, 9)])] = [0; 1].
Proof. vm_compute. reflexivity. Qed.

Example ok_without_room_fails :
  failures [("789c4b040000620062", [(0, 0, "", 0, 9)])] = [0].
Proof. vm_compute. reflexivity. Qed.

(** A buffer that is not filled with the data. *)
Example buffer_not_filled_fails :
  failures [("789ccb48cdc9c9d751c8c0a4007c160935",
             [(3, -5, "68656c", 3, 5)]);
            ("789ccb48cdc9c9d751c8c0a4007c160935",
             [(3, -5, "686500", 3, 5)])] = [1].
Proof. vm_compute. reflexivity. Qed.

(** A stream cut short: either error, and not [Z_OK]. *)
Example no_stream :
  failures [("789c4b0400006200", [(1, -3, "61", 1, 8)]);
            ("789c4b0400006200", [(0, -5, "", 0, 4)]);
            ("789c4b0400006200", [(1, 0, "61", 1, 8)])] = [2].
Proof. vm_compute. reflexivity. Qed.

(** One call that fails among calls that do not. *)
Example one_call_of_several_fails :
  failures [("789c4b040000620062",
             [(1, 0, "61", 1, 9); (0, 0, "", 0, 9);
              (65536, 0, "61", 1, 9)])] = [0].
Proof. vm_compute. reflexivity. Qed.

Example calls_count_example :
  calls_count [("789c4b040000620062", [(1, 0, "61", 1, 9); (0, -5, "", 0, 4)]);
               ("", [(0, -3, "", 0, 0)])] = 3%Z.
Proof. vm_compute. reflexivity. Qed.
