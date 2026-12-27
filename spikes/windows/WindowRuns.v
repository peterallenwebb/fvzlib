(** * Runs of the function with a window, in Rocq's kernel

    Two streams made by hand, by [craft.py].  Each is 257 bytes in a
    stored block, then one copy from 257 bytes back, two letters, and
    the end.  The copy is of three bytes in the first and of 258 in the
    second.  With a window of 256 bytes the copy reaches one byte
    further back than the window holds.

    Each run here is a run of pristine zlib too: the trial's programs
    print the same of it.  **The same stream at the same window comes
    to its end when it is given room for everything, and is refused
    when the room ends before the copy, or in the middle of it.** *)

From Stdlib Require Import ZArith List PeanoNat Bool.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts.
Require Import Resume Items Timing Room RoomEnd Call Window WindowCall.
Import ListNotations.

(** 257 bytes stored, a copy of 3 from 257 back, two letters. *)
Definition short_copy : list Z :=
  [0; 1; 1; 254; 254; 28; 97; 210; 176; 232; 148; 85; 13; 153; 86; 35;
   67; 138; 106; 93; 241; 42; 203; 26; 220; 47; 49; 2; 85; 153; 99; 172;
   106; 109; 64; 184; 207; 46; 139; 172; 138; 28; 121; 143; 98; 44; 252;
   71; 5; 202; 205; 179; 252; 81; 60; 136; 79; 70; 183; 236; 247; 88;
   28; 212; 8; 24; 190; 30; 155; 120; 57; 110; 125; 5; 246; 201; 153;
   228; 125; 242; 37; 142; 126; 135; 143; 75; 157; 219; 38; 112; 1; 146;
   137; 88; 155; 255; 208; 35; 54; 62; 124; 49; 67; 16; 31; 92; 98; 121;
   202; 249; 176; 27; 59; 142; 211; 81; 195; 80; 198; 11; 249; 99; 101;
   108; 33; 208; 184; 37; 89; 69; 255; 143; 137; 144; 130; 139; 8; 218;
   21; 25; 15; 163; 109; 187; 222; 129; 38; 136; 176; 152; 144; 15; 96;
   216; 61; 241; 215; 250; 75; 60; 61; 56; 114; 137; 219; 207; 204; 214;
   210; 53; 103; 33; 126; 26; 140; 201; 167; 33; 206; 164; 109; 91; 209;
   223; 242; 135; 224; 153; 197; 12; 44; 63; 17; 178; 229; 165; 138; 36;
   251; 233; 19; 38; 177; 8; 47; 150; 230; 61; 46; 36; 35; 29; 20; 209;
   99; 116; 72; 41; 166; 221; 1; 63; 52; 35; 112; 109; 178; 91; 173;
   200; 230; 189; 100; 102; 73; 71; 60; 79; 82; 16; 10; 68; 125; 109;
   186; 50; 29; 197; 249; 116; 231; 52; 164; 204; 58; 226; 240; 31; 47;
   34; 94; 244; 3; 6; 64; 98; 18; 0]%Z.

(** 257 bytes stored, a copy of 258 from 257 back, two letters. *)
Definition long_copy : list Z :=
  [0; 1; 1; 254; 254; 28; 97; 210; 176; 232; 148; 85; 13; 153; 86; 35;
   67; 138; 106; 93; 241; 42; 203; 26; 220; 47; 49; 2; 85; 153; 99; 172;
   106; 109; 64; 184; 207; 46; 139; 172; 138; 28; 121; 143; 98; 44; 252;
   71; 5; 202; 205; 179; 252; 81; 60; 136; 79; 70; 183; 236; 247; 88;
   28; 212; 8; 24; 190; 30; 155; 120; 57; 110; 125; 5; 246; 201; 153;
   228; 125; 242; 37; 142; 126; 135; 143; 75; 157; 219; 38; 112; 1; 146;
   137; 88; 155; 255; 208; 35; 54; 62; 124; 49; 67; 16; 31; 92; 98; 121;
   202; 249; 176; 27; 59; 142; 211; 81; 195; 80; 198; 11; 249; 99; 101;
   108; 33; 208; 184; 37; 89; 69; 255; 143; 137; 144; 130; 139; 8; 218;
   21; 25; 15; 163; 109; 187; 222; 129; 38; 136; 176; 152; 144; 15; 96;
   216; 61; 241; 215; 250; 75; 60; 61; 56; 114; 137; 219; 207; 204; 214;
   210; 53; 103; 33; 126; 26; 140; 201; 167; 33; 206; 164; 109; 91; 209;
   223; 242; 135; 224; 153; 197; 12; 44; 63; 17; 178; 229; 165; 138; 36;
   251; 233; 19; 38; 177; 8; 47; 150; 230; 61; 46; 36; 35; 29; 20; 209;
   99; 116; 72; 41; 166; 221; 1; 63; 52; 35; 112; 109; 178; 91; 173;
   200; 230; 189; 100; 102; 73; 71; 60; 79; 82; 16; 10; 68; 125; 109;
   186; 50; 29; 197; 249; 116; 231; 52; 164; 204; 58; 226; 240; 31; 47;
   34; 94; 244; 27; 13; 128; 196; 36; 0]%Z.

(** A call of the function as zlib does it, from the start, given all
    the bytes and some room. *)
Definition first (W : Z) (bytes : list Z) (room : nat) :=
  call_w zlib_checks as_zlib as_zlib_w W true shaped_start_w bytes room.

(** Of an answer: how the call stopped, the bytes it took, and the data
    written so far. *)
Definition brief (a : option (rstop * shaped (K := kept_w) * nat * nat))
  : option (rstop * nat * nat) :=
  option_map (fun '(stop, (k, _, _), taken, _) =>
                (stop, taken, length (written (forget k)))) a.

(** A second call, given what the first left and new room. *)
Definition second (W : Z) (bytes : list Z) (room1 room2 : nat) :=
  match first W bytes room1 with
  | Some (_, c, taken, _) =>
      brief (call_w zlib_checks as_zlib as_zlib_w W true c
               (skipn taken bytes) room2)
  | None => None
  end.

(** ** A window of 256 bytes *)

(** Room for everything: the stream comes to its end.  The copy reaches
    over what this call has written, which is not the window. *)
Example whole_ends : brief (first 256 short_copy 1000) = Some (RDone, 268, 262).
Proof. vm_compute. reflexivity. Qed.

(** Room for the 257 bytes before the copy.  The call fills it, and has
    read the copy. *)
Example cut_before_the_copy :
  brief (first 256 short_copy 257) = Some (RFull, 265, 257).
Proof. vm_compute. reflexivity. Qed.

(** The next call refuses, taking nothing: the window holds 256 of the
    257 bytes. *)
Example cut_before_the_copy_refused :
  second 256 short_copy 257 1000 = Some (RRefused, 0, 257).
Proof. vm_compute. reflexivity. Qed.

(** Room for one byte of the copy.  It is written. *)
Example cut_in_the_copy :
  brief (first 256 long_copy 258) = Some (RFull, 265, 258).
Proof. vm_compute. reflexivity. Qed.

(** The next call refuses, with one byte of the copy written and 257
    still to write. *)
Example cut_in_the_copy_refused :
  second 256 long_copy 258 1000 = Some (RRefused, 0, 258).
Proof. vm_compute. reflexivity. Qed.

(** The same, and room for everything: it comes to its end. *)
Example long_whole_ends :
  brief (first 256 long_copy 1000) = Some (RDone, 268, 517).
Proof. vm_compute. reflexivity. Qed.

(** ** A window of 512 bytes: no call refuses *)

Example cut_before_the_copy_512 :
  second 512 short_copy 257 1000 = Some (RDone, 3, 262).
Proof. vm_compute. reflexivity. Qed.

Example cut_in_the_copy_512 :
  second 512 long_copy 258 1000 = Some (RDone, 3, 517).
Proof. vm_compute. reflexivity. Qed.

(** ** With the second switch off, a copy once begun is finished *)

Example a_copy_begun_is_finished_with_the_switch_off :
  match call_w zlib_checks as_zlib
          {| next_call_looks := true; waiting_looked_at := false |}
          256 true shaped_start_w long_copy 258 with
  | Some (_, c, taken, _) =>
      brief (call_w zlib_checks as_zlib
               {| next_call_looks := true; waiting_looked_at := false |}
               256 true c (skipn taken long_copy) 1000)
  | None => None
  end = Some (RDone, 3, 517).
Proof. vm_compute. reflexivity. Qed.
