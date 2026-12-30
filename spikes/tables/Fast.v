(** The link tests of zlib's C, on the entries a lookup comes to.
    inflate.c's LEN state takes an entry for a link when
    [op && (op & 0xf0) == 0]; its DIST state when [(op & 0xf0) == 0];
    inffast.c, for a length, when op is not 0 and has neither bit 4
    nor bit 6, and for a distance when it has neither.  On the entries
    that the model makes they are one test.  [means] in Agrees.v does
    not see bit 4 of op, so this is said apart. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode.
Require Import Table Agrees Means.
Import ListNotations.
Open Scope Z_scope.

Definition op_of (e : entry) : Z := let '(op, _, _) := e in op.

Definition len_link (op : Z) : bool := negb (op =? 0) && (Z.land op 240 =? 0).
Definition dist_link (op : Z) : bool := Z.land op 240 =? 0.
Definition fast_len_link (op : Z) : bool :=
  negb (op =? 0) && (Z.land op 16 =? 0) && (Z.land op 64 =? 0).
Definition fast_dist_link (op : Z) : bool :=
  (Z.land op 16 =? 0) && (Z.land op 64 =? 0).

Lemma op_any_bits ty s bits :
  op_of (entry_for ty s bits) = op_of (entry_for ty s 0).
Proof.
  unfold entry_for. destruct (s + 1 <? match_of ty)%nat; [reflexivity|].
  destruct (match_of ty <=? s)%nat; reflexivity.
Qed.

(** **A link is a link to all four tests.** *)
Lemma link_is_link c :
  (1 <= c <= 15)%nat ->
  len_link (Z.of_nat c) = true /\ dist_link (Z.of_nat c) = true
  /\ fast_len_link (Z.of_nat c) = true /\ fast_dist_link (Z.of_nat c) = true.
Proof.
  intro H.
  do 16 (destruct c as [|c]; [first [now repeat split | exfalso; lia]|]).
  exfalso; lia.
Qed.

(** **The entry of a literal or length symbol is a link to neither
    test for lengths,** for every symbol from 0 to 287. *)
Theorem litlen_not_link s bits :
  (s < 288)%nat ->
  len_link (op_of (entry_for LENS s bits)) = false
  /\ fast_len_link (op_of (entry_for LENS s bits)) = false.
Proof.
  intro H. rewrite op_any_bits.
  pose proof (all_below
    (fun s => negb (len_link (op_of (entry_for LENS s 0)))
              && negb (fast_len_link (op_of (entry_for LENS s 0)))) 288
    ltac:(vm_compute; reflexivity) s H) as K.
  cbv beta in K. apply andb_true_iff in K. destruct K as [K1 K2].
  now rewrite negb_true_iff in K1, K2.
Qed.

(** **The entry of a distance symbol is a link to neither test for
    distances,** for every symbol from 0 to 31. *)
Theorem dist_not_link s bits :
  (s < 32)%nat ->
  dist_link (op_of (entry_for DISTS s bits)) = false
  /\ fast_dist_link (op_of (entry_for DISTS s bits)) = false.
Proof.
  intro H. rewrite op_any_bits.
  pose proof (all_below
    (fun s => negb (dist_link (op_of (entry_for DISTS s 0)))
              && negb (fast_dist_link (op_of (entry_for DISTS s 0)))) 32
    ltac:(vm_compute; reflexivity) s H) as K.
  cbv beta in K. apply andb_true_iff in K. destruct K as [K1 K2].
  now rewrite negb_true_iff in K1, K2.
Qed.

(** Past zlib's tables of base values, which end at symbol 287 and at
    symbol 31, the model makes a literal 0.  So the bounds above are
    needed.  Every caller of inflate_table in zlib keeps them. *)
Example past_the_tables :
  entry_for LENS 300 1 = (0, 1, 0) /\ entry_for DISTS 40 1 = (0, 1, 0).
Proof. split; reflexivity. Qed.
