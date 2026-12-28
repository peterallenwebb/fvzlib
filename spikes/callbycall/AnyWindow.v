(** * One whole call of inflate, with the window asked for

    A DRAFT, for step 5 of the design of Milestone 4.  Not trusted
    reading.  Tested against zlib call by call.

    [Whole.v] (spikes/wholecall) says a whole call with the 32K window:
    the flush value, the window's memory, the counters.  [Window.v] and
    [WindowZ.v] (spikes/windows) say what a call takes and writes with a
    smaller window.  This file puts the first around the second, and
    changes neither.  [AnyWindow15.v] proves that with 15 asked for it
    is the function of [Whole.v].

    The window asked for is [bits]: 8 to 15, the logarithm of its size;
    or, for a zlib stream, 0 for the window its header names. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall.
Require Import Window WindowFast WindowCall WindowZ.
Require InflateStream.
Require Import Whole.
Import ListNotations.

(** ** What is kept *)

(** The function for the data, given the size of the window. *)
Definition data_call (W : Z) :=
  call_wf zlib_checks as_zlib as_zlib_w W true.

Inductive inner_w : Type :=
| WrappedW (w : wrapped (C := with_window (C := shaped (K := fkept_w))))
| BareW (c : shaped (K := fkept_w)).

Record whole_w : Type :=
  { under_w : inner_w; bits : Z; win_w : window;
    counted_in_w : nat; counted_out_w : nat }.

Definition start_any (k : InflateStream.kind) (asked : Z) : whole_w :=
  {| under_w := match k with
                | InflateStream.Zlib_wrapped =>
                    WrappedW (ZHead [], (32768%Z, shaped_start_wf))
                | InflateStream.Raw => BareW shaped_start_wf
                end;
     bits := asked; win_w := Unasked;
     counted_in_w := 0; counted_out_w := 0 |}.

Definition data_so_far_w (u : inner_w) : list Z :=
  match u with
  | WrappedW (_, c) => data_cw data_wf c
  | BareW c => data_wf c
  end.

(** The size of the window in bytes: what zlib asks the allocator for.
    For a zlib stream it means nothing until the header is read, and no
    call asks before then. *)
Definition window_bytes (s : whole_w) : Z :=
  match under_w s with
  | WrappedW (_, (W, _)) => W
  | BareW _ => (2 ^ bits s)%Z
  end.

(** ** One call of the function under it *)
Definition step_w (asked : Z) (u : inner_w) (given : list Z) (room : nat)
  : option (zstop * inner_w * nat) :=
  match u with
  | WrappedW w =>
      match wrapped_call_w data_call data_wf asked w given room with
      | Some (stop, w', taken, _) => Some (stop, WrappedW w', taken)
      | None => None
      end
  | BareW c =>
      match data_call (2 ^ asked)%Z c given room with
      | Some (stop, c', taken, _) =>
          Some (match stop with
                | RDone => ZDone
                | RWants => ZWants
                | RFull => ZFull
                | RRefused => ZRefused
                end, BareW c', taken)
      | None => None
      end
  end.

Definition before_check_w (u : inner_w) : bool :=
  match u with
  | WrappedW (ZCheck _, _) => false
  | _ => true
  end.

Definition wants_window_w (u' : inner_w) (stop : zstop)
    (how : InflateStream.flush) (wrote : list Z) : bool :=
  match wrote with
  | [] => false
  | _ =>
      match stop with
      | ZWants | ZFull => before_check_w u' || negb (is_finish how)
      | ZDone =>
          match u' with
          | WrappedW _ => false
          | BareW _ => negb (is_finish how)
          end
      | ZRefused | ZDict => false
      end
  end.

Definition adler_of_w (u : inner_w) (counted : nat) : Z :=
  match u with
  | WrappedW (ZAsked id, _) => id
  | WrappedW (_, c) => update 1 (firstn counted (data_cw data_wf c))
  | BareW _ => 0%Z
  end.

(** ** One whole call *)
Definition any_call (s : whole_w) (c : InflateStream.call)
  : option (InflateStream.answer * whole_w) :=
  match win_w s with
  | No_memory =>
      Some ({| InflateStream.ret := InflateStream.Z_MEM_ERROR;
               InflateStream.used := 0; InflateStream.written := [];
               InflateStream.asked := false;
               InflateStream.total_in := counted_in_w s;
               InflateStream.total_out := counted_out_w s;
               InflateStream.adler :=
                 adler_of_w (under_w s) (counted_out_w s) |}, s)
  | _ =>
      match step_w (bits s) (under_w s) (InflateStream.given c)
              (InflateStream.room c) with
      | None => None
      | Some (stop, u', taken) =>
          let wrote := skipn (length (data_so_far_w (under_w s)))
                         (data_so_far_w u') in
          let ask := match win_w s with
                     | Unasked =>
                         wants_window_w u' stop (InflateStream.how c) wrote
                     | _ => false
                     end in
          if ask && negb (InflateStream.granted c) then
            Some ({| InflateStream.ret := InflateStream.Z_MEM_ERROR;
                     InflateStream.used := taken;
                     InflateStream.written := wrote;
                     InflateStream.asked := true;
                     InflateStream.total_in := counted_in_w s;
                     InflateStream.total_out := counted_out_w s;
                     InflateStream.adler :=
                       adler_of_w (under_w s) (counted_out_w s) |},
                  {| under_w := u'; bits := bits s; win_w := No_memory;
                     counted_in_w := counted_in_w s;
                     counted_out_w := counted_out_w s |})
          else
            let tin := counted_in_w s + taken in
            let tout := counted_out_w s + length wrote in
            Some ({| InflateStream.ret :=
                       ret_of (InflateStream.how c) stop taken wrote;
                     InflateStream.used := taken;
                     InflateStream.written := wrote;
                     InflateStream.asked := ask;
                     InflateStream.total_in := tin;
                     InflateStream.total_out := tout;
                     InflateStream.adler := adler_of_w u' tout |},
                  {| under_w := u'; bits := bits s;
                     win_w := if ask then Made else win_w s;
                     counted_in_w := tin; counted_out_w := tout |})
      end
  end.

(** The window was made: [inflateEnd] has it to give back. *)
Definition window_made (s : whole_w) : bool :=
  match win_w s with Made => true | _ => false end.

Fixpoint run_any (s : whole_w) (cs : list InflateStream.call)
  : option (list InflateStream.event) :=
  match cs with
  | [] => Some []
  | c :: rest =>
      match any_call s c with
      | None => None
      | Some (a, s') =>
          match run_any s' rest with
          | None => None
          | Some es => Some ((c, a) :: es)
          end
      end
  end.
