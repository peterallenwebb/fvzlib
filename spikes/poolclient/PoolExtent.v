(** * A token of the pool does not keep the size that was asked

    Found by a review of 2026-12-24, which proved it.

    The pool hands out whole cells.  Its token for a block of [n] bytes
    is the rest of the cell, so a block and its token are one cell,
    whatever [n] was.

    - [repartition_cell]: whoever holds a block of [n] bytes with its
      token can hold instead a block of any [m] bytes, up to a cell,
      with a token that says [m].
    - [full_cell_from_one_byte]: a block got by asking for one byte can
      be held as a block of a whole cell.

    This is about what a proof may hold.  It does not run the
    allocator, and it gives no one a second copy of a cell.  For the
    pool it is harmless: a cell is a cell.

    **What it means for proofs.**  A proof that reads the pool's
    definition could use the room a cell has beyond what was asked, and
    so pass where it would fail over another allocator.  The proofs of
    zlib's functions here are for any allocator of the interface and do
    not read this file or the pool's definition: [ZInitAny.v],
    [ZEndAny.v], [ZutilAny.v].  If the size that was asked is itself
    wanted of an allocator, the token cannot give it; a record of
    allocations beside the allocator would. *)
Require Import VST.floyd.proofauto.
Require Import AllocAPI.
Require Import prog_clight PoolSize Base PoolContracts.

Lemma repartition_cell gv p n m :
  0 <= m <= cell_size ->
  token gv p n * memory_block Ews n p
  |-- token gv p m * memory_block Ews m p.
Proof.
  intros Hm. sep_apply (token_cell gv p n). Intros.
  match goal with H : pool_cell gv p |- _ =>
    pose proof (pool_cell_compatible gv p H) as MC end.
  rewrite (cell_split p m) by assumption.
  unfold token. entailer!.
Qed.

Example full_cell_from_one_byte gv p :
  token gv p 1 * memory_block Ews 1 p
  |-- token gv p cell_size * memory_block Ews cell_size p.
Proof. apply repartition_cell. sizes; lia. Qed.
