(** * What the pool's token says

    What the pool's token says, as lemmas.  None of this is assumed:
    the token has a definition, in [PoolContracts.v].

    - **Base.**  A token is only of the start of a cell of the pool.
      There is none of a pointer one byte into a cell.
    - **Extent.**  A token and the block it is of are one whole cell.
    - **Once.**  No one holds two blocks with their tokens for one
      cell, whatever sizes the two tokens say.

    That while a token and its block are held the allocator counts at
    least one block out, and that with none out no token with its block
    can be held, are in [PoolCount.v].  They need a count of the
    cells. *)
Require Import VST.floyd.proofauto.
Require Import AllocAPI.
Require Import prog_clight PoolSize Base PoolContracts.

Lemma token_base gv p n : token gv p n |-- !! pool_cell gv p.
Proof. unfold token. Intros. apply prop_right. assumption. Qed.

Lemma no_cell_inside gv q : pool_cell gv q -> ~ pool_cell gv (offset_val 1 q).
Proof.
  intros ((b & Eb) & i & Hi & ->) (_ & j & Hj & E).
  rewrite Eb, !pool_off in E. simpl in E.
  apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in E.
  rewrite ptrofs_add_repr in E.
  rewrite !Ptrofs.unsigned_repr in E by (sizes; rep_lia).
  sizes. lia.
Qed.

Lemma no_token_inside gv q n : pool_cell gv q -> token gv (offset_val 1 q) n |-- FF.
Proof.
  intros PC. unfold token. Intros.
  match goal with H : pool_cell gv (offset_val 1 q) |- _ =>
    exact (False_ind _ (no_cell_inside gv q PC H)) end.
Qed.

(** The same for any distance inside a cell, not only one byte. *)
Lemma no_cell_within gv q d :
  0 < d < cell_size -> pool_cell gv q -> ~ pool_cell gv (offset_val d q).
Proof.
  intros Hd ((b & Eb) & i & Hi & ->) (_ & j & Hj & E).
  rewrite Eb, !pool_off in E. simpl in E.
  apply (f_equal (fun v => match v with Vptr _ o => Ptrofs.unsigned o | _ => 0 end)) in E.
  rewrite ptrofs_add_repr in E.
  rewrite !Ptrofs.unsigned_repr in E by (sizes; rep_lia).
  sizes. lia.
Qed.

Lemma no_token_within gv q d n :
  0 < d < cell_size -> pool_cell gv q -> token gv (offset_val d q) n |-- FF.
Proof.
  intros Hd PC. unfold token. Intros.
  match goal with H : pool_cell gv (offset_val d q) |- _ =>
    exact (False_ind _ (no_cell_within gv q d Hd PC H)) end.
Qed.

Lemma token_extent gv p n :
  token gv p n * memory_block Ews n p |-- memory_block Ews cell_size p.
Proof. sep_apply (token_cell gv p n). entailer!. Qed.

Lemma held_once gv p n n' :
  (token gv p n * memory_block Ews n p) * (token gv p n' * memory_block Ews n' p)
  |-- FF.
Proof.
  sep_apply (token_extent gv p n). sep_apply (token_extent gv p n').
  apply memory_block_conflict.
  - apply sepalg.nonidentity_nonunit. apply readable_nonidentity.
    apply writable_readable. apply writable_Ews.
  - sizes; rep_lia.
  - sizes; rep_lia.
Qed.
