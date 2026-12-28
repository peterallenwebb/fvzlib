(** * Kept runs of the whole call with a window

    Runs of zlib that the test keeps ([test.py], KEPT), computed here of
    the function.  The test shows zlib gives these answers; these
    examples show the function gives them, inside Rocq.

    Each answer is shown as: the return value, the bytes used, how many
    bytes were written, and whether the window was asked for. *)
From Stdlib Require Import List ZArith.
Require InflateStream.
Require Import Whole AnyWindow.
Import ListNotations.

Definition shown (a : InflateStream.answer) : Z * nat * nat * bool :=
  (InflateStream.ret a, InflateStream.used a,
   length (InflateStream.written a), InflateStream.asked a).

(** The answers of some calls, and the size of the window at the end. *)
Fixpoint answers (s : whole_w) (cs : list InflateStream.call)
  : list (Z * nat * nat * bool) * Z :=
  match cs with
  | [] => ([], window_bytes s)
  | c :: rest =>
      match any_call s c with
      | None => ([], 0%Z)
      | Some (a, s') =>
          let '(more, W) := answers s' rest in (shown a :: more, W)
      end
  end.

Definition offered (bytes : list Z) (room : nat) : InflateStream.call :=
  {| InflateStream.given := bytes; InflateStream.room := room;
     InflateStream.how := InflateStream.No_flush;
     InflateStream.granted := true |}.

(** The zlib stream of "aa", whose header names the 32K window. *)
Definition aa : list Z := [120; 156; 75; 76; 4; 0; 1; 37; 0; 195]%Z.

(** The same data under a header that names 256 bytes. *)
Definition aa_256 : list Z := [8; 215; 75; 76; 4; 0; 1; 37; 0; 195]%Z.

(** **A header that names a larger window than was asked for is refused
    at the header:** two bytes used, and the same for good. *)
Example header_larger_refused :
  fst (answers (start_any InflateStream.Zlib_wrapped 8)
         [offered aa 2; offered (skipn 2 aa) 2])
  = [(InflateStream.Z_DATA_ERROR, 2, 0, false);
     (InflateStream.Z_DATA_ERROR, 0, 0, false)].
Proof. vm_compute. reflexivity. Qed.

(** **Asked for nought, the window is the one the header names,** and
    that is what the allocator is asked for: 256 bytes. *)
Example header_own_window :
  answers (start_any InflateStream.Zlib_wrapped 0)
    [offered (firstn 9 aa_256) 2; offered (skipn 9 aa_256) 2]
  = ([(InflateStream.Z_OK, 9, 2, true);
      (InflateStream.Z_STREAM_END, 1, 0, false)], 256%Z).
Proof. vm_compute. reflexivity. Qed.

(** The same stream asked for 15: the allocator is asked for 32K. *)
Example header_smaller_window_asked_15 :
  answers (start_any InflateStream.Zlib_wrapped 15)
    [offered (firstn 9 aa_256) 2; offered (skipn 9 aa_256) 2]
  = ([(InflateStream.Z_OK, 9, 2, true);
      (InflateStream.Z_STREAM_END, 1, 0, false)], 32768%Z).
Proof. vm_compute. reflexivity. Qed.

(** One of the two streams of finding F1: its header names 256 bytes,
    and its data is 257 bytes and then a copy of three from 257 back.
    [review_window_256_distance_257] of the differential test. *)
Definition f1_review : list Z :=
  [8; 153; 115; 116; 26; 225; 0; 24; 0; 0; 45; 143; 67; 7]%Z.

(** **Paused with 256 bytes written it comes to its end.** The copy is
    read by the second call, which has itself written the byte the copy
    reaches. *)
Example f1_paused_at_256_ends :
  fst (answers (start_any InflateStream.Zlib_wrapped 0)
         [offered f1_review 256; offered (skipn 7 f1_review) 1000])
  = [(InflateStream.Z_OK, 7, 256, true);
     (InflateStream.Z_STREAM_END, 7, 4, false)].
Proof. vm_compute. reflexivity. Qed.

(** **Paused a byte later it is refused.** The copy is read with no
    room, and the next call looks at it against the window alone. *)
Example f1_paused_at_257_refused :
  fst (answers (start_any InflateStream.Zlib_wrapped 0)
         [offered f1_review 257; offered (skipn 9 f1_review) 1000])
  = [(InflateStream.Z_OK, 9, 257, true);
     (InflateStream.Z_DATA_ERROR, 0, 0, false)].
Proof. vm_compute. reflexivity. Qed.

(** **Asked for 512 bytes or more, the same pause comes to the end.** *)
Example f1_paused_at_257_window_512 :
  fst (answers (start_any InflateStream.Zlib_wrapped 9)
         [offered f1_review 257; offered (skipn 9 f1_review) 1000])
  = [(InflateStream.Z_OK, 9, 257, true);
     (InflateStream.Z_STREAM_END, 5, 3, false)].
Proof. vm_compute. reflexivity. Qed.
