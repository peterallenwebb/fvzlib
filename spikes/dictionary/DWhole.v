(** * The whole call, with a dictionary set

    A DRAFT, for step 7 of the design of Milestone 4.  Not trusted
    reading, and seen by no review.  Tested against zlib, script by
    script.

    [Whole.v] of [spikes/wholecall] gives one call of [inflate].  This
    file writes it again over a state that can hold a dictionary, and
    adds [inflateSetDictionary], by the rules that [rules.py] tries
    against zlib.  Source: zlib's code as read, [inflate.c] of the
    pinned release, [inflateSetDictionary], [updatewindow] and the case
    [DICT].

    - For a zlib stream a dictionary is taken only when the last call
      asked for one, and only if its Adler-32 is the identifier.  It
      may be given more than once before [inflate] is called again;
      what was given stands, in order, as the data before the stream's
      data.  The check value and [adler] are of the data alone.
    - For a raw stream a dictionary is taken at any time, and stands as
      if it had been written and not given to the caller.  Two cases
      are left out, and the function answers nothing for them: a copy
      that the room has cut, and a copy from too far back that has not
      yet been refused.  In both, zlib's answer depends on what the
      new dictionary is.
    - Taking a dictionary makes the window, if it is not made.  If the
      allocator refuses, the stream is dead: [inflate] returns
      [Z_MEM_ERROR] for good.

    For the 32K window. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall.
Require Import Whole.
Require InflateStream.
Import ListNotations.

(** ** The function for the data, with a dictionary before it *)

(** The state of step 4's function, and how many bytes at the front of
    its data are a dictionary and not data. *)
Definition dshaped : Type := (shaped (K := fkept) * nat)%type.

Definition dcall (c : dshaped) (given : list Z) (room : nat)
  : option (rstop * dshaped * nat * nat) :=
  match call_fast zlib_checks as_zlib true (fst c) given room with
  | Some (stop, c', taken, room') => Some (stop, (c', snd c), taken, room')
  | None => None
  end.

(** The data alone: what the check value is of. *)
Definition ddata (c : dshaped) : list Z := skipn (snd c) (data_f (fst c)).

Definition dwrapped_call := wrapped_call dcall ddata.

(** [dict] put after the data so far, as if it had been written. *)
Definition seed (c : shaped (K := fkept)) (dict : list Z)
  : shaped (K := fkept) :=
  let '(k, held, refused) := c in
  let '(p, (newest_first, n), pend, far) := k in
  ((p, (rev_append dict newest_first, (n + Z.of_nat (length dict))%Z),
    pend, far), held, refused).

(** Whether a raw stream stands where a dictionary can be taken as
    written: no data waits for room, be it a literal or the rest of a
    copy, and no copy from too far back waits to be refused.

    Where data waits, the function cannot say what zlib does next.  It
    keeps the bytes that wait, and not whether they are a literal or a
    copy, nor a copy's length and distance.  zlib writes the rest of a
    copy from the window as it is then, the new dictionary in it. *)
Definition can_seed (c : shaped (K := fkept)) : bool :=
  let '(k, _, _) := c in
  let '(_, _, pend, far) := k in
  match pend with [] => negb far | _ => false end.

(** ** What is kept *)

(** For a zlib stream: the wrapper's state, and the dictionaries taken
    since the request and not yet entered by a call of [inflate]. *)
Inductive dinner : Type :=
| DWrapped (w : wrapped (C := dshaped)) (have : option (list Z))
| DBare (c : shaped (K := fkept)).

(** [dmade]: the window is made.  [ddead]: a request for memory was
    refused.  After a refusal a raw stream's window can still be made,
    by a later dictionary, and the stream stays dead. *)
Record dwhole : Type :=
  { dunder : dinner; dmade : bool; ddead : bool;
    din : nat; dout : nat }.

Definition dstart (k : InflateStream.kind) : dwhole :=
  {| dunder := match k with
               | InflateStream.Zlib_wrapped => DWrapped (ZHead [], (shaped_start_f, 0)) None
               | InflateStream.Raw => DBare shaped_start_f
               end;
     dmade := false; ddead := false; din := 0; dout := 0 |}.

(** All that the function for the data holds, a dictionary with it. *)
Definition dall (u : dinner) : list Z :=
  match u with
  | DWrapped (_, c) _ => data_f (fst c)
  | DBare c => data_f c
  end.

(** A call of [inflate] after dictionaries were taken goes on into the
    data, with them before it. *)
Definition enter (u : dinner) : dinner :=
  match u with
  | DWrapped (ZAsked _, (c, _)) (Some h) =>
      DWrapped (ZBody, (seed c h, length h)) None
  | _ => u
  end.

Definition dstep (u : dinner) (given : list Z) (room : nat)
  : option (zstop * dinner * nat) :=
  match u with
  | DWrapped w have =>
      match dwrapped_call w given room with
      | Some (stop, w', taken, _) => Some (stop, DWrapped w' have, taken)
      | None => None
      end
  | DBare c =>
      match call_fast zlib_checks as_zlib true c given room with
      | Some (stop, c', taken, _) =>
          Some (match stop with
                | RDone => ZDone
                | RWants => ZWants
                | RFull => ZFull
                | RRefused => ZRefused
                end, DBare c', taken)
      | None => None
      end
  end.

Definition dbefore_check (u : dinner) : bool :=
  match u with
  | DWrapped (ZCheck _, _) _ => false
  | _ => true
  end.

Definition dwants_window (u' : dinner) (stop : zstop) (how : InflateStream.flush)
    (wrote : list Z) : bool :=
  match wrote with
  | [] => false
  | _ =>
      match stop with
      | ZWants | ZFull => dbefore_check u' || negb (is_finish how)
      | ZDone =>
          match u' with
          | DWrapped _ _ => false
          | DBare _ => negb (is_finish how)
          end
      | ZRefused | ZDict => false
      end
  end.

Definition dadler_of (u : dinner) (counted : nat) : Z :=
  match u with
  | DWrapped (ZAsked id, _) _ => id
  | DWrapped (_, c) _ => update 1 (firstn counted (ddata c))
  | DBare _ => 0%Z
  end.

(** [adler] as the stream reports it now. *)
Definition dadler (s : dwhole) : Z := dadler_of (dunder s) (dout s).

(** ** One call of [inflate] *)
Definition dwhole_call (s : dwhole) (c : InflateStream.call) : option (InflateStream.answer * dwhole) :=
  if ddead s then
    Some ({| InflateStream.ret := InflateStream.Z_MEM_ERROR; InflateStream.used := 0; InflateStream.written := [];
             InflateStream.asked := false; InflateStream.total_in := din s; InflateStream.total_out := dout s;
             InflateStream.adler := dadler s |}, s)
  else
    let u0 := enter (dunder s) in
    match dstep u0 (InflateStream.given c) (InflateStream.room c) with
    | None => None
    | Some (stop, u', taken) =>
        let wrote := skipn (length (dall u0)) (dall u') in
        let ask := if dmade s then false
                   else dwants_window u' stop (InflateStream.how c) wrote in
        if ask && negb (InflateStream.granted c) then
          Some ({| InflateStream.ret := InflateStream.Z_MEM_ERROR; InflateStream.used := taken;
                   InflateStream.written := wrote; InflateStream.asked := true;
                   InflateStream.total_in := din s; InflateStream.total_out := dout s;
                   InflateStream.adler := dadler s |},
                {| dunder := u'; dmade := false; ddead := true;
                   din := din s; dout := dout s |})
        else
          let tin := din s + taken in
          let tout := dout s + length wrote in
          Some ({| InflateStream.ret := ret_of (InflateStream.how c) stop taken wrote;
                   InflateStream.used := taken; InflateStream.written := wrote; InflateStream.asked := ask;
                   InflateStream.total_in := tin; InflateStream.total_out := tout;
                   InflateStream.adler := dadler_of u' tout |},
                {| dunder := u'; dmade := dmade s || ask; ddead := false;
                   din := tin; dout := tout |})
    end.

(** ** One call of [inflateSetDictionary]

    The return value, whether it asked for memory, and what is kept.
    [granted]: what the allocator answers if it is asked.

    For a raw stream it answers nothing where [can_seed] is false and
    the stream is live.  A raw stream that has failed for good, by bad
    data or by memory refused, takes a dictionary wherever it stands:
    nothing more is written, so what waits does not matter.  The
    window is made if it is not, and the stream stays as it failed. *)
Definition Z_STREAM_ERROR : Z := (-2)%Z.

(** The window is made if it is not; [then_] is the stream with the
    dictionary taken. *)
Definition with_window (s : dwhole) (granted : bool) (then_ : dinner)
  : Z * bool * dwhole :=
  if dmade s then
    (InflateStream.Z_OK, false,
     {| dunder := then_; dmade := true; ddead := ddead s;
        din := din s; dout := dout s |})
  else if granted then
    (InflateStream.Z_OK, true,
     {| dunder := then_; dmade := true; ddead := ddead s;
        din := din s; dout := dout s |})
  else
    (InflateStream.Z_MEM_ERROR, true,
     {| dunder := dunder s; dmade := false; ddead := true;
        din := din s; dout := dout s |}).

Definition set_dictionary (s : dwhole) (dict : list Z) (granted : bool)
  : option (Z * bool * dwhole) :=
  match dunder s with
  | DWrapped (ZAsked id, c) have =>
      if ddead s then Some (Z_STREAM_ERROR, false, s)
      else if (update 1 dict =? id)%Z then
        Some (with_window s granted
                (DWrapped (ZAsked id, c)
                   (Some (match have with
                          | Some h => h ++ dict
                          | None => dict
                          end))))
      else Some (InflateStream.Z_DATA_ERROR, false, s)
  | DWrapped _ _ => Some (Z_STREAM_ERROR, false, s)
  | DBare c =>
      if can_seed c then Some (with_window s granted (DBare (seed c dict)))
      else if ddead s || snd c then Some (with_window s granted (DBare c))
      else None
  end.
