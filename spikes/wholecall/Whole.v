(** * One whole call of inflate: the flush value, the window's memory, the counters

    A DRAFT, for step 4 of the design of Milestone 4.  Not trusted
    reading.  Tested against zlib call by call, and to be tied to the
    obligations by theorems.

    The function of [ZCall.v] and [Call.v] says what a call takes and
    writes with [Z_NO_FLUSH] and no word of memory.  This file puts
    around it what is left of one call of [inflate], in the words of the
    obligations ([spikes/streamobligations/InflateStream.v]): a [call]
    is what the caller gives, with the flush value and the allocator's
    answer, and an [answer] is what comes back, with the return value,
    whether memory was asked for, and the three reported fields.

    Source: zlib's code as read, [inflate.c] of the pinned release, the
    label [inf_leave] and the cases [CHECK], [DICT], [DONE], [BAD] and
    [MEM].

    - The flush value changes two things and no others.  With
      [Z_FINISH] a call does not return [Z_OK]: it returns
      [Z_BUF_ERROR].  And with [Z_FINISH] a call that leaves at the
      check value or after it does not ask for the window.
      [Z_SYNC_FLUSH] is as [Z_NO_FLUSH].
    - The window is asked for when a call leaves, if it has not been
      made: by a call that wrote something and has not refused the
      stream.  A call that takes the whole check value of a zlib
      stream does not ask, whatever it wrote: zlib has by then counted
      what it wrote.
    - A call refused the window returns [Z_MEM_ERROR] with what it took
      and wrote, and the reported fields as they were.  After it every
      call returns [Z_MEM_ERROR] and does nothing.
    - The reported fields are the bytes taken and written by the calls
      before, and for a zlib stream the Adler-32 of what was written,
      or the identifier of the dictionary asked for.

    For the 32K window, as the function under it is. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall.
Require InflateStream.
Import ListNotations.

(** ** What is kept *)

(** The function under this one: for a zlib stream or for a raw one. *)
Inductive inner : Type :=
| Wrapped (w : wrapped (C := shaped (K := fkept)))
| Bare (c : shaped (K := fkept)).

(** The window's memory: not asked for, made, or refused. *)
Inductive window : Type := Unasked | Made | No_memory.

Record whole : Type :=
  { under : inner; win : window; counted_in : nat; counted_out : nat }.

Definition start (k : InflateStream.kind) : whole :=
  {| under := match k with
              | InflateStream.Zlib_wrapped => Wrapped wrapped_start_f
              | InflateStream.Raw => Bare shaped_start_f
              end;
     win := Unasked; counted_in := 0; counted_out := 0 |}.

(** The data written so far. *)
Definition data_so_far (u : inner) : list Z :=
  match u with
  | Wrapped (_, c) => data_f c
  | Bare c => data_f c
  end.

(** ** One call of the function under it

    How it stopped, what is kept, and the bytes taken.  A raw stream's
    stops are named as a zlib stream's. *)
Definition step (u : inner) (given : list Z) (room : nat)
  : option (zstop * inner * nat) :=
  match u with
  | Wrapped w =>
      match zlib_wrapped_call_f true w given room with
      | Some (stop, w', taken, _) => Some (stop, Wrapped w', taken)
      | None => None
      end
  | Bare c =>
      match call_fast zlib_checks as_zlib true c given room with
      | Some (stop, c', taken, _) =>
          Some (match stop with
                | RDone => ZDone
                | RWants => ZWants
                | RFull => ZFull
                | RRefused => ZRefused
                end, Bare c', taken)
      | None => None
      end
  end.

(** ** The return value

    "Z_OK if some progress has been made", "Z_BUF_ERROR if no progress
    was possible or if there was not enough room in the output buffer
    when Z_FINISH is used".  zlib: [if (((in == 0 && out == 0) || flush
    == Z_FINISH) && ret == Z_OK) ret = Z_BUF_ERROR;]. *)
Definition is_finish (how : InflateStream.flush) : bool :=
  match how with InflateStream.Finish => true | _ => false end.

Definition nothing (taken : nat) (wrote : list Z) : bool :=
  (taken =? 0) && match wrote with [] => true | _ => false end.

Definition ret_of (how : InflateStream.flush) (stop : zstop) (taken : nat)
    (wrote : list Z) : Z :=
  match stop with
  | ZDone => InflateStream.Z_STREAM_END
  | ZRefused => InflateStream.Z_DATA_ERROR
  | ZDict => InflateStream.Z_NEED_DICT
  | ZWants | ZFull =>
      if is_finish how || nothing taken wrote then InflateStream.Z_BUF_ERROR else InflateStream.Z_OK
  end.

(** ** When the window is asked for

    zlib: [if (state->wsize || (out != strm->avail_out && state->mode <
    BAD && (state->mode < CHECK || flush != Z_FINISH)))].

    [before_check u]: the place is before the check value of a zlib
    stream, or anywhere in a raw stream that has not ended.  zlib's
    mode is then less than [CHECK].

    A call that ends a zlib stream has taken the whole check value, and
    zlib has set [out] to what is left of the room there: it does not
    ask.  A call that ends a raw stream is at [DONE], which is not
    before [CHECK] and is before [BAD]: it asks unless the flush value
    is [Z_FINISH]. *)
Definition before_check (u : inner) : bool :=
  match u with
  | Wrapped (ZCheck _, _) => false
  | _ => true
  end.

Definition wants_window (u' : inner) (stop : zstop) (how : InflateStream.flush)
    (wrote : list Z) : bool :=
  match wrote with
  | [] => false
  | _ =>
      match stop with
      | ZWants | ZFull => before_check u' || negb (is_finish how)
      | ZDone =>
          match u' with
          | Wrapped _ => false
          | Bare _ => negb (is_finish how)
          end
      | ZRefused | ZDict => false
      end
  end.

(** ** The reported [adler]

    For a zlib stream: the Adler-32 of what the counted calls wrote, or
    the identifier of the dictionary asked for.  For a raw stream zlib
    leaves the field as the caller set it: nought here. *)
Definition adler_of (u : inner) (counted : nat) : Z :=
  match u with
  | Wrapped (ZAsked id, _) => id
  | Wrapped (_, c) => update 1 (firstn counted (data_f c))
  | Bare _ => 0%Z
  end.

(** ** One whole call *)
Definition whole_call (s : whole) (c : InflateStream.call) : option (InflateStream.answer * whole) :=
  match win s with
  | No_memory =>
      Some ({| InflateStream.ret := InflateStream.Z_MEM_ERROR; InflateStream.used := 0; InflateStream.written := [];
               InflateStream.asked := false; InflateStream.total_in := counted_in s;
               InflateStream.total_out := counted_out s;
               InflateStream.adler := adler_of (under s) (counted_out s) |}, s)
  | _ =>
      match step (under s) (InflateStream.given c) (InflateStream.room c) with
      | None => None
      | Some (stop, u', taken) =>
          let wrote := skipn (length (data_so_far (under s))) (data_so_far u') in
          let ask := match win s with
                     | Unasked => wants_window u' stop (InflateStream.how c) wrote
                     | _ => false
                     end in
          if ask && negb (InflateStream.granted c) then
            Some ({| InflateStream.ret := InflateStream.Z_MEM_ERROR; InflateStream.used := taken;
                     InflateStream.written := wrote; InflateStream.asked := true;
                     InflateStream.total_in := counted_in s;
                     InflateStream.total_out := counted_out s;
                     InflateStream.adler := adler_of (under s) (counted_out s) |},
                  {| under := u'; win := No_memory;
                     counted_in := counted_in s;
                     counted_out := counted_out s |})
          else
            let tin := counted_in s + taken in
            let tout := counted_out s + length wrote in
            Some ({| InflateStream.ret := ret_of (InflateStream.how c) stop taken wrote;
                     InflateStream.used := taken; InflateStream.written := wrote; InflateStream.asked := ask;
                     InflateStream.total_in := tin; InflateStream.total_out := tout;
                     InflateStream.adler := adler_of u' tout |},
                  {| under := u'; win := if ask then Made else win s;
                     counted_in := tin; counted_out := tout |})
      end
  end.

(** ** The calls of a stream, one after another

    Each call's event, oldest first.  The caller gives what it likes at
    each call: nothing here says that what a call left is given
    again. *)
Fixpoint run (s : whole) (cs : list InflateStream.call) : option (list InflateStream.event) :=
  match cs with
  | [] => Some []
  | c :: rest =>
      match whole_call s c with
      | None => None
      | Some (a, s') =>
          match run s' rest with
          | None => None
          | Some es => Some ((c, a) :: es)
          end
      end
  end.
