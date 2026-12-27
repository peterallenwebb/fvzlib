(** * The zlib stream around the function with a window

    [ZCall.v]'s wrapper, and the window: the one asked for, or
    with nought asked for the one the header names.  A header that names
    a larger window than was asked for is refused, as zlib refuses it. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts Adler32.
Require Import Resume Items Timing Room RoomEnd Fast FastRoom Call ZCall
  ZCallOne.
Import ListNotations.

(** The size of the window of a zlib stream: [asked] is 0, or 8 to 15,
    the logarithm of the size asked for.  The header names
    [cmf / 16 + 8]. *)
Definition window_of (asked cmf : Z) : option Z :=
  let named := (cmf / 16 + 8)%Z in
  if (asked =? 0)%Z then Some (2 ^ named)%Z
  else if (asked <? named)%Z then None
  else Some (2 ^ asked)%Z.

Section WrappedW.
  Context {C : Type}.
  (** The function for the Deflate data, given the size of the window. *)
  Variable call : Z -> C -> list Z -> nat -> option (rstop * C * nat * nat).
  Variable data_of : C -> list Z.

  (** The window is kept with what the function for the data keeps.
      Until the header is read it is 32768, and means nothing. *)
  Definition with_window : Type := (Z * C)%type.

  Definition call_cw (c : with_window) (given : list Z) (room : nat)
    : option (rstop * with_window * nat * nat) :=
    let '(W, c0) := c in
    option_map (fun '(s, c', t, rm) => (s, (W, c'), t, rm))
      (call W c0 given room).

  Definition data_cw (c : with_window) : list Z := data_of (snd c).

  Definition head_part_w (asked : Z) (c : with_window) (got given : list Z)
      (room : nat) : option (zstop * wrapped (C := with_window) * nat * nat) :=
    let '(got', n) := fill 2 got given in
    match got' with
    | [cmf; flg] =>
        if header_ok cmf flg then
          match window_of asked cmf with
          | None => Some (ZRefused, (ZBad, c), n, room)
          | Some W =>
              let c' := (W, snd c) in
              if fdict_set flg then id_part c' [] (skipn n given) room n
              else data_part call_cw data_cw c' (skipn n given) room n
          end
        else Some (ZRefused, (ZBad, c), n, room)
    | _ => Some (ZWants, (ZHead got', c), n, room)
    end.

  Definition wrapped_call_w (asked : Z) (w : wrapped (C := with_window))
      (given : list Z) (room : nat)
    : option (zstop * wrapped (C := with_window) * nat * nat) :=
    let '(p, c) := w in
    match p with
    | ZHead got => head_part_w asked c got given room
    | _ => wrapped_call call_cw data_cw w given room
    end.

  (** ** Asked for 32K, it is the wrapper of [ZCall.v] *)

  Definition at_32k (c : C) : with_window := (32768%Z, c).

  Lemma call_cw_32k c given room :
    call_cw (at_32k c) given room
    = option_map (fun '(s, c', t, rm) => (s, at_32k c', t, rm))
        (call 32768%Z c given room).
  Proof. reflexivity. Qed.

  Lemma data_cw_32k c : data_cw (at_32k c) = data_of c.
  Proof. reflexivity. Qed.

  Lemma window_of_15 cmf flg :
    header_ok cmf flg = true -> window_of 15 cmf = Some 32768%Z.
  Proof.
    unfold header_ok, window_of. intro H.
    apply andb_prop in H. destruct H as [H _].
    apply andb_prop in H. destruct H as [_ H]. apply Z.leb_le in H.
    cbn [Z.eqb].
    destruct (15 <? cmf / 16 + 8)%Z eqn:E; [apply Z.ltb_lt in E; lia|].
    reflexivity.
  Qed.

  Theorem wrapped_call_w_15 p c given room :
    wrapped_call_w 15 (p, at_32k c) given room
    = option_map (answer_same at_32k)
        (wrapped_call (call 32768%Z) data_of (p, c) given room).
  Proof.
    destruct p;
      try exact (same_wrapped (call 32768%Z) call_cw data_of data_cw at_32k
                   call_cw_32k data_cw_32k _ c given room).
    unfold wrapped_call_w, wrapped_call, head_part_w, head_part.
    destruct (fill 2 got given) as [got' n].
    destruct got' as [|cmf [|flg [|x l]]]; try reflexivity.
    destruct (header_ok cmf flg) eqn:Hh; [|reflexivity].
    rewrite (window_of_15 cmf flg Hh). cbn [snd at_32k].
    destruct (fdict_set flg).
    - exact (id_part_same at_32k c [] (skipn n given) room n).
    - exact (data_part_same (call 32768%Z) call_cw data_of data_cw at_32k
               call_cw_32k data_cw_32k c (skipn n given) room n).
  Qed.
End WrappedW.
