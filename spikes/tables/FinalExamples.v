(** The theorem on codes with sub-tables: a small one, and the two
    that need the most room zlib allows. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From fvzlib.format Require Import Deflate DeflateDecode DeflateDecodeFacts
  DeflateCodeFacts.
Require Import Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Final.
Import ListNotations.

Definition small_lens : list nat := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 12]%nat.

Example small :
  exists t, inflate_table LENS small_lens 9 = Built t 9
    /\ (512 < length t)%nat
    /\ forall b, agrees LENS (code_table small_lens) t 9 b.
Proof.
  pose proof (inflate_table_decodes LENS small_lens 9
                ltac:(apply fullb_ok; vm_compute; reflexivity)) as K.
  destruct (inflate_table LENS small_lens 9) as [t r| | |] eqn:E;
    try (vm_compute in E; discriminate).
  assert (R : r = 9%nat /\ (512 < length t)%nat).
  { vm_compute in E. injection E as <- <-. split; [reflexivity|vm_compute; lia]. }
  destruct R as [-> Lt]. exists t. repeat split; [exact Lt|exact K].
Qed.

Definition needs_852_lens : list nat := [1; 2; 3; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 11; 12; 12; 12; 12; 12; 12; 12; 12; 12; 12; 12; 12; 12; 12; 12; 12; 12; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 14; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15]%nat.

Example needs_852 :
  exists t, inflate_table LENS needs_852_lens 9 = Built t 9
    /\ length t = 852%nat
    /\ forall b, agrees LENS (code_table needs_852_lens) t 9 b.
Proof.
  pose proof (inflate_table_decodes LENS needs_852_lens 9
                ltac:(apply fullb_ok; vm_compute; reflexivity)) as K.
  destruct (inflate_table LENS needs_852_lens 9) as [t r| | |] eqn:E;
    try (vm_compute in E; discriminate).
  assert (R : r = 9%nat /\ length t = 852%nat).
  { vm_compute in E. injection E as <- <-. split; reflexivity. }
  destruct R as [-> Lt]. exists t. repeat split; [exact Lt|exact K].
Qed.

Definition needs_592_lens : list nat := [1; 2; 3; 4; 7; 8; 8; 8; 8; 8; 8; 8; 8; 8; 9; 9; 9; 9; 9; 9; 9; 9; 9; 10; 11; 12; 13; 14; 15; 15]%nat.

Example needs_592 :
  exists t, inflate_table DISTS needs_592_lens 6 = Built t 6
    /\ length t = 592%nat
    /\ forall b, agrees DISTS (code_table needs_592_lens) t 6 b.
Proof.
  pose proof (inflate_table_decodes DISTS needs_592_lens 6
                ltac:(apply fullb_ok; vm_compute; reflexivity)) as K.
  destruct (inflate_table DISTS needs_592_lens 6) as [t r| | |] eqn:E;
    try (vm_compute in E; discriminate).
  assert (R : r = 6%nat /\ length t = 592%nat).
  { vm_compute in E. injection E as <- <-. split; reflexivity. }
  destruct R as [-> Lt]. exists t. repeat split; [exact Lt|exact K].
Qed.

Definition needs_854_lens : list nat := [1; 2; 3; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 10; 11; 12; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 13; 14; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15; 15]%nat.

Example needs_854 :
  inflate_table LENS needs_854_lens 9 = Not_enough.
Proof. vm_compute. reflexivity. Qed.

Definition needs_594_lens : list nat := [1; 2; 3; 4; 7; 7; 7; 8; 9; 9; 9; 9; 9; 9; 9; 9; 9; 9; 9; 9; 9; 9; 9; 9; 9; 10; 11; 12; 13; 14; 15; 15]%nat.

Example needs_594 :
  inflate_table DISTS needs_594_lens 6 = Not_enough.
Proof. vm_compute. reflexivity. Qed.
