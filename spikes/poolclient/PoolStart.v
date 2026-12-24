(** * The pool when the program starts, and what an answer of the pool
      says of whether it may refuse

    Three facts about the pool of [pool.h], for a client that has it.

    - [pool_start] and [mem_mgr_init]: the pool's four variables, as a
      program has them when it starts, are the pool with no block out.
    - [pool_gave]: if the pool gave a block of [n] bytes when [k] were
      out, then it was not one that may refuse [n] bytes with [k] out.
      The interface says only when an allocator may refuse.  The pool
      refuses exactly then. *)
Require Import VST.floyd.proofauto.
Require Import AllocAPI.
Require Import prog_clight PoolSize Base PoolContracts.

Lemma pool_start p :
  data_at Ews (tarray tlong (ncells * cellw))
    (Zrepeat (Vlong Int64.zero) (ncells * cellw)) p
  |-- memory_block Ews (ncells * cell_size) p.
Proof.
  eapply derives_trans; [ apply data_at_data_at_ | ].
  rewrite data_at__memory_block. apply andp_left2.
  apply derives_refl'. f_equal.
Qed.

Lemma mem_mgr_init gv :
  headptr (gv _pool) ->
  data_at Ews tuint (Vint (Int.repr 0)) (gv _pool_out) *
  data_at Ews tcell nullval (gv _freelist) *
  data_at Ews tint (Vint (Int.repr 0)) (gv _pool_index) *
  memory_block Ews (ncells * cell_size) (gv _pool)
  |-- mgr pool_allocator gv 0.
Proof.
  intros Hh. cbn [mgr pool_allocator]. unfold mem_mgr. Exists 0 nullval O.
  rewrite freelistrep_nil.
  destruct Hh as (b & Eb). rewrite Eb, pool_off.
  change (0 * cell_size) with 0. rewrite Z.sub_0_r.
  entailer!.
  - exists b; reflexivity.
  - apply derives_refl.
Qed.

Lemma pool_gave gv k p n :
  mgr pool_allocator gv (k + 1) * tok pool_allocator gv p n
  |-- !! (~ refuses pool_allocator k n).
Proof.
  cbn [mgr tok refuses pool_allocator]. unfold mem_mgr, token.
  Intros i fl m. apply prop_right. intros [E | E]; lia.
Qed.
