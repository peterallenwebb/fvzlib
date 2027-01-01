(** The room, at its edges: three cases that tell the room a caller gives
    from the limit zlib keeps.

    The C function is never told how much room it has.  The contract's
    [N] is the caller's, and [room_for] is the caller's promise.  zlib's
    own limit, 852 or 592 entries, is another thing: it is what the
    function refuses beyond, with 1.

    Of the model only.  The cases are the collaborator's, from the
    review of 2027-01-01. *)
From Stdlib Require Import List ZArith Lia.
Require Import Table Safe RoomFor RoomExact.
Import ListNotations.
Local Open Scope nat_scope.

(** **Two entries are room for the client's call:** a distance code of
    two lengths of one bit.  The client gives 592, which is more than
    the contract asks of it. *)
Example main_two_enough : room_for DISTS [1;1] 6 2%Z.
Proof.
  apply (proj2 (room_exact_on_success DISTS [1;1] 6
    [Some (16%Z,1%Z,1%Z); Some (16%Z,1%Z,2%Z)] 1 2
    ltac:(repeat constructor) ltac:(simpl; lia) ltac:(lia) eq_refl)).
  reflexivity.
Qed.

(** **127 entries are not room for a complete code of the code
    lengths** on eight symbols, which builds 128.  So the 128 of
    [room_codes] cannot be made less. *)
Definition c8 := [1;2;3;4;5;6;7;7].
Lemma full_code :
  match inflate_table CODES c8 7 with
  | Built t r => length t = 128 /\ r = 7
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Example too_small_127 : ~ room_for CODES c8 7 127%Z.
Proof.
  pose proof full_code as F.
  destruct (inflate_table CODES c8 7) as [t r| | |] eqn:E; try contradiction.
  intro R. apply (proj1 (room_exact_on_success CODES c8 7 t r 127%Z
    ltac:(unfold c8; repeat constructor; lia)
    ltac:(simpl; lia) ltac:(lia) E)) in R. lia.
Qed.

(** **Room does not make a table.**  With a root of ten bits, which
    [inflate] does not ask for, this distance code has room in 2,048
    entries and the model still answers that there is not enough: it
    goes past zlib's limit of 592.  The contract then says the function
    returns 1. *)
Example ample_but_refused :
  let dl := [1;2;3;4;5;6;7;8;9;10;10] in
  room_for DISTS dl 10 2048%Z /\ inflate_table DISTS dl 10 = Not_enough.
Proof. split; [apply room_dists; lia|vm_compute; reflexivity]. Qed.
