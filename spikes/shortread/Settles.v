(** * Bytes that settle the next byte of the data

    A DRAFT.  Proofs, not trusted text.

    Obligation 24 of [../streamobligations/InflateStream.v] asks, of a
    call that leaves input unread, that the next byte of the data is
    settled by the bytes used: in every stream that begins with them.
    Two runs of zlib there stand on such a fact, as a premise:
    [aa_no_room_meets] and [stored_no_room_meets] of [Cases.v].  The
    two facts are proven here, and the two runs are closed.

    The means is this spike's function with room, of [Room.v].  It reads
    the start of a stream, and [zlib_room_written_is_right] says that
    what it has written, and what it has read and not yet written, are
    the start of the data of every stream that goes on from there.  The
    function is run by Rocq's kernel on the bytes in question.  It is a
    means of proof only: nothing here is about what zlib's C does.

    These are two facts about two prefixes.  That every call of the
    step 4 function which leaves input unread has settled the next
    byte is proven apart, in [CallSettles.v]. *)

From Stdlib Require Import ZArith List PeanoNat Bool Lia.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts.
Require Import Resume Items Timing Room RoomEnd.
Require Import InflateStream CaseFacts CaseRuns Cases.
Import ListNotations.

(** What the function with room, given [pre] and [room] in one call,
    has written and has still to write. *)
Definition read_data (pre : list Z) (room : nat) : option (list Z) :=
  match room_call zlib_checks as_zlib room_start [] pre room with
  | Some (_, s', _, _) => Some (RoomEnd.written s' ++ RoomEnd.pending s')
  | None => None
  end.

(** Every Deflate stream that begins with [pre] has data that begins
    with it. *)
Lemma starts_with (pre : list Z) (room : nat) (got more data : list Z) :
  read_data pre room = Some got ->
  zlib_deflate (pre ++ more) data ->
  exists tail, data = got ++ tail.
Proof.
  unfold read_data. intros G W.
  destruct (room_call zlib_checks as_zlib room_start [] pre room)
    as [[[[stop' s'] rest] room']|] eqn:C; [|discriminate G].
  injection G as <-.
  assert (Hb : all_bytes (pre ++ more)) by exact (whole_all_bytes Raw _ _ W).
  apply (whole_is_decoded Raw) in W. cbn [decode] in W.
  destruct (zlib_inflate (pre ++ more)) as [d n | |] eqn:D; try discriminate W.
  injection W as -> _.
  destruct (zlib_room_written_is_right as_zlib [(pre, room)] stop' s' rest
              more data n) as [tail T].
  - cbn [map fst concat]. rewrite app_nil_r.
    now apply bytes_checked.
  - cbn [map fst concat]. rewrite app_nil_r. exact D.
  - exact (room_last _ _ _ _ _ _ _ _ _ _ C).
  - exists tail. rewrite T. now rewrite app_assoc.
Qed.

(** ** The stream of [aa]: its first letter *)

Theorem aa_start_is_settled : aa_start_settled.
Proof.
  intros more data (cmf & flg & comp & tr & E & _ & Hd & _).
  injection E as _ _ E.
  assert (S : exists tail, data = [97%Z] ++ tail).
  { destruct comp as [|x [|y t]].
    - apply (whole_is_decoded Raw) in Hd. vm_compute in Hd. discriminate Hd.
    - injection E as <- _.
      apply (whole_is_decoded Raw) in Hd. vm_compute in Hd. discriminate Hd.
    - injection E as <- <- _.
      apply (starts_with [75; 76]%Z 0 [97%Z] t data); [|exact Hd].
      vm_compute. reflexivity. }
  destruct S as [tail ->]. reflexivity.
Qed.

Theorem aa_no_room_meets_text : meets Zlib_wrapped aa_no_room.
Proof. exact (aa_no_room_meets aa_start_is_settled). Qed.

Theorem aa_no_room_lives_text : lives Zlib_wrapped aa_no_room_life.
Proof. exact (aa_no_room_lives aa_start_is_settled). Qed.

(** ** A stored block of one byte: the byte after its lengths *)

(** For each byte [b], the function given the lengths and [b], and room
    for one, has [b] first in its data. *)
Definition first_is (b : Z) : bool :=
  match read_data [1; 1; 0; 254; 255; b]%Z 1 with
  | Some (x :: _) => (x =? b)%Z
  | _ => false
  end.

Lemma first_is_each :
  forallb first_is (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma first_is_byte (b : Z) : is_byte b -> first_is b = true.
Proof.
  intro Hb. unfold is_byte in Hb.
  apply (proj1 (forallb_forall first_is _) first_is_each).
  rewrite <- (Z2Nat.id b) by lia. apply in_map. apply in_seq. lia.
Qed.

Theorem stored_start_is_settled : stored_start_settled.
Proof.
  intros more data (cmf & flg & comp & tr & E & _ & Hd & _).
  injection E as _ _ E.
  assert (Hbytes : all_bytes comp) by exact (whole_all_bytes Raw _ _ Hd).
  assert (Short : forall c0, c0 ++ tr = [1; 1; 0; 254; 255]%Z ++ more ->
            (length c0 < 5)%nat -> zlib_deflate c0 data -> False).
  { intros c0 E0 L0 H0. symmetry in E0.
    destruct c0 as [|a [|b [|c [|d [|e l]]]]]; [..|simpl in L0; lia];
      repeat (let Q := fresh "Q" in injection E0 as Q E0; symmetry in Q);
      subst; apply (whole_is_decoded Raw) in H0; vm_compute in H0;
      discriminate H0. }
  destruct comp as [|a [|b [|c [|d [|e l]]]]];
    try (exfalso; apply (Short _ (eq_sym E)); [simpl; lia | exact Hd]).
  injection E as Qa Qb Qc Qd Qe E. subst a b c d e.
  destruct l as [|b0 l].
  - apply (whole_is_decoded Raw) in Hd. vm_compute in Hd. discriminate Hd.
  - exists b0. split; [now rewrite E|].
    assert (B0 : is_byte b0).
    { unfold all_bytes in Hbytes.
      do 5 (apply Forall_inv_tail in Hbytes). now apply Forall_inv in Hbytes. }
    pose proof (first_is_byte b0 B0) as F. unfold first_is in F.
    destruct (read_data [1; 1; 0; 254; 255; b0]%Z 1) as [[|x got]|] eqn:R;
      try discriminate F.
    apply Z.eqb_eq in F. subst x.
    destruct (starts_with [1; 1; 0; 254; 255; b0]%Z 1 (b0 :: got) l data R)
      as [tail ->]; [exact Hd|]. reflexivity.
Qed.

Theorem stored_no_room_meets_text : meets Zlib_wrapped stored_no_room.
Proof. exact (stored_no_room_meets stored_start_is_settled). Qed.

Theorem stored_no_room_lives_text : lives Zlib_wrapped stored_no_room_life.
Proof. exact (stored_no_room_lives stored_start_is_settled). Qed.
