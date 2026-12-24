(** * What the pool's count means

    What the pool's count means.  None of this is assumed.

    [mgr pool gv k] says the pool counts [k] blocks out.  These results
    tie the count to what a caller can hold.

    - [out_at_least]: whoever holds the pool at count [k] together with
      some blocks and their tokens holds at most [k] of them.  And [k]
      is from 0 to the number of cells.
    - [none_out_none_held]: with the count at 0, no block with its
      token can be held beside the pool.

    So "the count is 0" is not only a number the pool keeps: no block
    of the pool is owned by anyone.

    The proof is a count of cells.  Each cell on the list of cells
    given back, and each block held with its token, is one whole cell.
    Whole cells that are held apart are different cells, and none is
    among the cells the pool has never handed out.  So together they
    are at most as many as the cells handed out. *)
Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
Require Import AllocAPI.
Require Import prog_clight PoolSize Base PoolContracts.

Definition cell_at (b : block) (j : Z) : mpred :=
  memory_block Ews cell_size (Vptr b (Ptrofs.repr (j * cell_size))).

Fixpoint cells (b : block) (l : list Z) : mpred :=
  match l with
  | nil => emp
  | j :: r => (cell_at b j * cells b r)%logic
  end.

Definition in_pool (j : Z) : Prop := 0 <= j < ncells.

(* The left side holds [FF]. *)
Ltac ff :=
  Intros;
  first [ contradiction
        | rewrite ?FF_sepcon, ?sepcon_FF; apply FF_left
        | entailer! ].

Lemma cells_app b l1 l2 :
  (cells b l1 * cells b l2)%logic = cells b (l1 ++ l2).
Proof.
  induction l1; simpl.
  - apply emp_sepcon.
  - rewrite sepcon_assoc, IHl1. reflexivity.
Qed.

(** One cell cannot be held twice. *)
Lemma cell_twice b j : in_pool j -> cell_at b j * cell_at b j |-- FF.
Proof.
  intros Hj. unfold cell_at, in_pool in *.
  apply memory_block_conflict.
  - apply sepalg.nonidentity_nonunit. apply readable_nonidentity.
    apply writable_readable. apply writable_Ews.
  - sizes; rep_lia.
  - sizes; rep_lia.
Qed.

Lemma cells_not_in b l j :
  in_pool j -> cell_at b j * cells b l |-- !! (~ In j l).
Proof.
  intros Hj. induction l as [| a r IH]; simpl.
  - apply prop_right. tauto.
  - destruct (Z.eq_dec a j) as [-> | Na].
    + sep_apply (cell_twice b j Hj). ff.
    + assert_PROP (~ In j r) as Nr.
      { sep_apply IH. Intros. apply prop_right. assumption. }
      apply prop_right. intros [E | I]; [ exact (Na E) | exact (Nr I) ].
Qed.

Lemma cells_nodup b l : Forall in_pool l -> cells b l |-- !! NoDup l.
Proof.
  induction l as [| j r IH]; intros F; simpl.
  - apply prop_right. constructor.
  - inversion F as [| ? ? Hj Fr]; subst.
    assert_PROP (~ In j r) as Nj.
    { sep_apply (cells_not_in b r j Hj). Intros. apply prop_right. assumption. }
    assert_PROP (NoDup r) as Nr.
    { sep_apply (IH Fr). Intros. apply prop_right. assumption. }
    apply prop_right. constructor; assumption.
Qed.

(** The part of the pool never handed out, from cell [i] on. *)
Definition untouched (b : block) (i : Z) : mpred :=
  memory_block Ews ((ncells - i) * cell_size)
    (Vptr b (Ptrofs.repr (i * cell_size))).

Lemma untouched_has b i j :
  0 <= i <= j -> j < ncells -> untouched b i |-- cell_at b j * TT.
Proof.
  intros Hi Hj. unfold untouched, cell_at.
  replace ((ncells - i) * cell_size)
    with ((j - i) * cell_size + (ncells - j) * cell_size) by ring.
  rewrite (memory_block_split Ews b (i * cell_size) ((j - i) * cell_size)
             ((ncells - j) * cell_size)) by (sizes; rep_lia).
  replace (i * cell_size + (j - i) * cell_size) with (j * cell_size) by ring.
  rewrite (pool_carve b j) by lia.
  cancel.
Qed.

Lemma cells_below b i l :
  0 <= i <= ncells -> Forall in_pool l ->
  cells b l * untouched b i |-- !! Forall (fun j => j < i) l.
Proof.
  intros Hi. induction l as [| j r IH]; intros F; simpl.
  - apply prop_right. constructor.
  - inversion F as [| ? ? Hj Fr]; subst.
    assert_PROP (Forall (fun j => j < i) r) as Br.
    { sep_apply (IH Fr). Intros. apply prop_right. assumption. }
    destruct (Z_lt_dec j i) as [L | G].
    + apply prop_right. constructor; assumption.
    + unfold in_pool in Hj.
      sep_apply (untouched_has b i j ltac:(lia) ltac:(lia)).
      sep_apply (cell_twice b j Hj). ff.
Qed.

(** The cells given back are whole cells of the pool. *)
Lemma freelist_cells gv b n fl :
  gv _pool = Vptr b Ptrofs.zero ->
  freelistrep gv n fl
  |-- EX l : list Z, !! (length l = n /\ Forall in_pool l) && cells b l.
Proof.
  intros Eb. revert fl. induction n as [| n IH]; intros fl.
  - rewrite freelistrep_nil. Intros. Exists (@nil Z). simpl.
    entailer!.
  - rewrite freelistrep_cons. Intros q.
    match goal with H : pool_cell gv fl |- _ =>
      pose proof (pool_cell_compatible gv fl H) as MC;
      destruct H as (_ & j & Hj & ->) end.
    sep_apply (cell_unlink q (offset_val (j * cell_size) (gv _pool)) MC).
    sep_apply (IH q). Intros l. Exists (j :: l). simpl.
    rewrite Eb, pool_off. unfold cell_at.
    Intros. apply andp_right; [ | cancel ].
    apply prop_right. split; [ simpl; congruence | constructor; assumption ].
Qed.

(** Blocks held with their tokens. *)
Fixpoint blocks (gv : globals) (ps : list (val * Z)) : mpred :=
  match ps with
  | nil => emp
  | pn :: r =>
      ((token gv (fst pn) (snd pn) * memory_block Ews (snd pn) (fst pn)) *
       blocks gv r)%logic
  end.

Lemma blocks_cells gv b ps :
  gv _pool = Vptr b Ptrofs.zero ->
  blocks gv ps
  |-- EX l : list Z,
      !! (length l = length ps /\ Forall in_pool l) && cells b l.
Proof.
  intros Eb. induction ps as [| [p n] r IH]; simpl.
  - Exists (@nil Z). simpl. entailer!.
  - sep_apply (token_cell gv p n). Intros.
    match goal with H : pool_cell gv p |- _ =>
      destruct H as (_ & j & Hj & ->) end.
    sep_apply IH. Intros l. Exists (j :: l). simpl.
    rewrite Eb, pool_off. unfold cell_at.
    Intros. apply andp_right; [ | cancel ].
    apply prop_right. split; [ simpl; congruence | constructor; assumption ].
Qed.

(** Different cells below [i] are at most [i]. *)
Lemma pigeon (l : list Z) i :
  0 <= i -> NoDup l -> Forall (fun j => 0 <= j < i) l ->
  Z.of_nat (length l) <= i.
Proof.
  intros Hi ND F.
  assert (H : (length l <= length (map Z.of_nat (seq 0 (Z.to_nat i))))%nat).
  { apply NoDup_incl_length; [ exact ND | ].
    intros j Hj. rewrite Forall_forall in F. specialize (F j Hj).
    apply in_map_iff. exists (Z.to_nat j). split; [ lia | ].
    apply in_seq. lia. }
  first [ rewrite length_map, length_seq in H
        | rewrite map_length, seq_length in H ].
  lia.
Qed.

Theorem out_at_least gv k ps :
  mem_mgr gv k * blocks gv ps
  |-- !! (Z.of_nat (length ps) <= k <= ncells).
Proof.
  unfold mem_mgr. Intros i fl n.
  match goal with H : headptr (gv _pool) |- _ => destruct H as (b & Eb) end.
  sep_apply (freelist_cells gv b n fl Eb). Intros l1.
  sep_apply (blocks_cells gv b ps Eb). Intros l2.
  rewrite Eb, pool_off. fold (untouched b i).
  sep_apply (derives_refl' _ _ (cells_app b l2 l1)).
  assert (F : Forall in_pool (l2 ++ l1)) by (apply Forall_app; split; assumption).
  assert_PROP (NoDup (l2 ++ l1)) as ND.
  { sep_apply (cells_nodup b (l2 ++ l1) F). Intros. apply prop_right. assumption. }
  assert_PROP (Forall (fun j => j < i) (l2 ++ l1)) as Bl.
  { sep_apply (cells_below b i (l2 ++ l1) ltac:(lia) F).
    Intros. apply prop_right. assumption. }
  apply prop_right.
  assert (Z.of_nat (length (l2 ++ l1)) <= i) as Hc.
  { apply pigeon; [ lia | exact ND | ].
    rewrite Forall_forall in *. intros j Hj.
    specialize (F j Hj). specialize (Bl j Hj). unfold in_pool in F. lia. }
  first [ rewrite length_app in Hc | rewrite app_length in Hc ].
  lia.
Qed.

(** The count is never below 0 or above the number of cells. *)
Corollary count_in_range gv k : mem_mgr gv k |-- !! (0 <= k <= ncells).
Proof.
  rewrite <- (sepcon_emp (mem_mgr gv k)).
  change emp with (blocks gv nil).
  sep_apply (out_at_least gv k nil). Intros.
  apply prop_right. simpl in *. lia.
Qed.

(** While a block is held with its token, the count is at least 1. *)
Corollary held_is_counted gv k p n :
  mem_mgr gv k * (token gv p n * memory_block Ews n p) |-- !! (1 <= k).
Proof.
  rewrite <- (sepcon_emp (token gv p n * memory_block Ews n p)%logic).
  change (token gv p n * memory_block Ews n p * emp)%logic
    with (blocks gv ((p, n) :: nil)).
  sep_apply (out_at_least gv k ((p, n) :: nil)). Intros.
  apply prop_right. simpl in *. lia.
Qed.

(** The pool has the interface's property [counts_held]. *)
Corollary pool_counts_held : counts_held pool_allocator.
Proof. intros gv k p n. exact (held_is_counted gv k p n). Qed.

(** With none out, no block with its token is held by anyone. *)
Corollary none_out_none_held gv p n :
  mem_mgr gv 0 * (token gv p n * memory_block Ews n p) |-- FF.
Proof.
  sep_apply (held_is_counted gv 0 p n). Intros. lia.
Qed.

(** ** With none out, the pool owns the whole of its array again

    At the start the pool is its three variables and its array, whole
    ([mem_mgr_init] in the clients).  This is the way back: whenever
    the count is 0, the pool holds the whole array, whatever was
    given and given back in between. *)
From Stdlib Require Import Permutation.

Lemma cells_perm b l l' : Permutation l l' -> cells b l = cells b l'.
Proof.
  induction 1; simpl.
  - reflexivity.
  - rewrite IHPermutation. reflexivity.
  - rewrite <- !sepcon_assoc. rewrite (sepcon_comm (cell_at b y)). reflexivity.
  - congruence.
Qed.

Definition first_cells (m : nat) : list Z := map Z.of_nat (seq 0 m).

Lemma first_cells_block b m :
  Z.of_nat m <= ncells ->
  cells b (first_cells m)
  = memory_block Ews (Z.of_nat m * cell_size) (Vptr b (Ptrofs.repr 0)).
Proof.
  induction m; intros H.
  - simpl. rewrite memory_block_zero_Vptr. reflexivity.
  - unfold first_cells. rewrite seq_S, Nat.add_0_l, map_app.
    rewrite <- cells_app.
    fold (first_cells m). rewrite IHm by lia.
    change (cells b (map Z.of_nat [m]))
      with (cell_at b (Z.of_nat m) * emp)%logic.
    rewrite sepcon_emp, Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat m) * cell_size)
      with (Z.of_nat m * cell_size + cell_size) by lia.
    rewrite (memory_block_split Ews b 0 (Z.of_nat m * cell_size) cell_size)
      by (sizes; rep_lia).
    unfold cell_at. rewrite Z.add_0_l. reflexivity.
Qed.

Theorem none_out_whole_pool gv :
  mem_mgr gv 0
  |-- EX i : Z, EX fl : val,
      !! headptr (gv _pool) &&
      (data_at Ews tuint (Vint (Int.repr 0)) (gv _pool_out) *
       data_at Ews tint (Vint (Int.repr i)) (gv _pool_index) *
       data_at Ews tcell fl (gv _freelist) *
       memory_block Ews (ncells * cell_size) (gv _pool)).
Proof.
  unfold mem_mgr. Intros i fl n.
  match goal with H : headptr (gv _pool) |- _ =>
    pose proof H as Hh; destruct H as (b & Eb) end.
  sep_apply (freelist_cells gv b n fl Eb). Intros l.
  rewrite Eb, pool_off. fold (untouched b i).
  assert_PROP (NoDup l) as ND.
  { sep_apply (cells_nodup b l ltac:(assumption)). Intros.
    apply prop_right. assumption. }
  assert_PROP (Forall (fun j => j < i) l) as Bl.
  { sep_apply (cells_below b i l ltac:(lia) ltac:(assumption)).
    Intros. apply prop_right. assumption. }
  assert (Ei : i = Z.of_nat n) by lia.
  assert (P : Permutation l (first_cells n)).
  { apply NoDup_Permutation_bis; [ exact ND | | ].
    - unfold first_cells.
      first [ rewrite length_map, length_seq | rewrite map_length, seq_length ].
      lia.
    - intros j Hj.
      match goal with F : Forall in_pool l |- _ =>
        rewrite Forall_forall in F; specialize (F j Hj); unfold in_pool in F end.
      rewrite Forall_forall in Bl. specialize (Bl j Hj).
      unfold first_cells. apply in_map_iff. exists (Z.to_nat j).
      split; [ lia | ]. apply in_seq. lia. }
  rewrite (cells_perm b _ _ P), (first_cells_block b n) by lia.
  Exists i fl. unfold untouched. rewrite <- Ei.
  change (Vptr b Ptrofs.zero) with (Vptr b (Ptrofs.repr 0)).
  replace (ncells * cell_size) with (i * cell_size + (ncells - i) * cell_size)
    by ring.
  rewrite (memory_block_split Ews b 0 (i * cell_size) ((ncells - i) * cell_size))
    by (sizes; rep_lia).
  rewrite Z.add_0_l.
  apply andp_right; [ apply prop_right; exists b; reflexivity | ].
  cancel.
Qed.
