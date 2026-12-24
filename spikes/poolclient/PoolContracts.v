(** * The pool meets the interface for allocators

    The allocator of [pool.h] meets the interface of [AllocAPI.v].

    - [mem_mgr gv k] is what the allocator owns when [k] cells are out:
      the part of the pool not yet handed out, and its list of cells
      given back.
    - [token gv p n] is what a caller holds beside the [n] bytes it
      asked for: the rest of the cell, and the fact that [p] is the
      start of a cell of the pool.  Block and token together are one
      whole cell, which is what [my_free] needs to put it on the list.
    - A request is refused only when all [ncells] cells are out or it
      is larger than a cell.

    Nothing in this file depends on the two sizes or on the rest of the
    program: it is compiled unchanged for a small pool and for one
    large enough for zlib, and for each client. *)
Require Import VST.floyd.proofauto.
Require Import AllocAPI.
Require Import prog_clight PoolSize.
Require Export Base.

(** The first word of a cell on the list: the next cell. *)
Definition tcell : type := tptr tvoid.
Definition cell_size : Z := cellw * 8.

(** The sizes this file was compiled for are those of the program. *)
Lemma pool_type : gvar_info v_pool = tarray tlong (ncells * cellw).
Proof. reflexivity. Qed.

Ltac sizes := unfold cell_size, cellw, ncells in *.
Arguments cell_size : simpl never.

(** [p] is the start of a cell of the pool. *)
Definition pool_cell (gv : globals) (p : val) : Prop :=
  headptr (gv _pool) /\
  exists i, 0 <= i < ncells /\ p = offset_val (i * cell_size) (gv _pool).

(** A list of [n] cells given back, starting at [p]. *)
Fixpoint freelistrep (gv : globals) (n : nat) (p : val) : mpred :=
  match n with
  | O => !! (p = nullval) && emp
  | S n' => EX q : val,
            !! pool_cell gv p &&
            (data_at Ews tcell q p *
             memory_block Ews (cell_size - 8) (offset_val 8 p) *
             freelistrep gv n' q)
  end.

Lemma freelistrep_nil gv p : freelistrep gv O p = (!! (p = nullval) && emp).
Proof. reflexivity. Qed.

Lemma freelistrep_cons gv n p :
  freelistrep gv (S n) p
  = EX q : val,
    !! pool_cell gv p &&
    (data_at Ews tcell q p *
     memory_block Ews (cell_size - 8) (offset_val 8 p) *
     freelistrep gv n q).
Proof. reflexivity. Qed.

(** [i] cells have been taken from the pool and [n] of them are on the
    list, so [i - n] are out.  The program's own count, [pool_out],
    holds that number. *)
Definition mem_mgr (gv : globals) (k : Z) : mpred :=
  EX i : Z, EX fl : val, EX n : nat,
  !! (0 <= i <= ncells /\ k = i - Z.of_nat n /\ headptr (gv _pool)) &&
  (data_at Ews tuint (Vint (Int.repr k)) (gv _pool_out) *
   data_at Ews tint (Vint (Int.repr i)) (gv _pool_index) *
   data_at Ews tcell fl (gv _freelist) *
   freelistrep gv n fl *
   memory_block Ews ((ncells - i) * cell_size)
     (offset_val (i * cell_size) (gv _pool))).

Definition token (gv : globals) (p : val) (n : Z) : mpred :=
  !! (0 <= n <= cell_size /\ pool_cell gv p) &&
  memory_block Ews (cell_size - n) (offset_val n p).

Definition pool_allocator : allocator :=
  {| mgr := mem_mgr;
     tok := token;
     refuses := fun k n => k = ncells \/ cell_size < n |}.

Definition my_alloc_spec : ident * funspec :=
  DECLARE _my_alloc (alloc_funspec pool_allocator).
Definition my_free_spec : ident * funspec :=
  DECLARE _my_free (free_funspec pool_allocator).

(** ** Facts about cells *)

Lemma pool_off b k : offset_val k (Vptr b Ptrofs.zero) = Vptr b (Ptrofs.repr k).
Proof. simpl. rewrite Ptrofs.add_zero_l. reflexivity. Qed.

Lemma compatible_less n m p :
  0 <= n <= m -> malloc_compatible m p -> malloc_compatible n p.
Proof.
  intros Hn MC. destruct p; try contradiction. destruct MC as [A B].
  split; [ exact A | lia ].
Qed.

(** A cell of the pool is aligned and in range. *)
Lemma pool_cell_compatible gv p :
  pool_cell gv p -> malloc_compatible cell_size p.
Proof.
  intros ((b & Eb) & i & Hi & ->). rewrite Eb, pool_off.
  unfold malloc_compatible.
  rewrite Ptrofs.unsigned_repr by (sizes; rep_lia).
  split.
  - unfold cell_size. exists (i * cellw). unfold natural_alignment. ring.
  - sizes; rep_lia.
Qed.

Lemma pool_cell_at gv b i :
  gv _pool = Vptr b Ptrofs.zero -> 0 <= i < ncells ->
  pool_cell gv (Vptr b (Ptrofs.repr (i * cell_size))).
Proof.
  intros Eb Hi. split; [ exists b; exact Eb | ].
  exists i. split; [ exact Hi | ]. rewrite Eb, pool_off. reflexivity.
Qed.

Lemma freelistrep_local_facts gv n p :
  freelistrep gv n p |-- !! (is_pointer_or_null p /\ (p = nullval <-> n = O)).
Proof.
  destruct n; [ rewrite freelistrep_nil | rewrite freelistrep_cons ].
  - entailer!. split; auto.
  - Intros q. entailer!. split; intros; [ subst; contradiction | discriminate ].
Qed.
#[export] Hint Resolve freelistrep_local_facts : saturate_local.

Lemma freelistrep_valid_pointer gv n p :
  freelistrep gv n p |-- valid_pointer p.
Proof.
  destruct n; [ rewrite freelistrep_nil | rewrite freelistrep_cons ].
  - entailer!.
  - Intros q. entailer!.
Qed.
#[export] Hint Resolve freelistrep_valid_pointer : valid_pointer.

(** A whole cell is the first [n] bytes and the rest of it. *)
Lemma cell_split p n :
  0 <= n <= cell_size -> malloc_compatible cell_size p ->
  memory_block Ews cell_size p
  = (memory_block Ews n p * memory_block Ews (cell_size - n) (offset_val n p))%logic.
Proof.
  intros Hn MC. destruct p; try contradiction. destruct MC as [_ B].
  replace cell_size with (n + (cell_size - n)) at 1 by lia.
  rewrite <- (Ptrofs.repr_unsigned i) at 1 2.
  rewrite (memory_block_split Ews b (Ptrofs.unsigned i) n (cell_size - n))
    by (sizes; rep_lia).
  simpl offset_val. f_equal. f_equal. f_equal.
  unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr n) by (sizes; rep_lia).
  reflexivity.
Qed.

Lemma cell_compatible p :
  malloc_compatible cell_size p -> field_compatible tcell [] p.
Proof.
  intros MC. apply malloc_compatible_field_compatible; auto.
  apply (compatible_less _ cell_size); [ sizes; simpl; lia | exact MC ].
Qed.

(** A whole cell, seen as its link and the rest. *)
Lemma cell_whole p :
  malloc_compatible cell_size p ->
  memory_block Ews cell_size p
  = (data_at_ Ews tcell p * memory_block Ews (cell_size - 8) (offset_val 8 p))%logic.
Proof.
  intros MC.
  rewrite (cell_split p 8) by (auto; sizes; lia).
  rewrite <- (memory_block_data_at_ Ews tcell p (cell_compatible p MC)).
  reflexivity.
Qed.

(** A cell on the list is a whole cell. *)
Lemma cell_unlink q p :
  malloc_compatible cell_size p ->
  data_at Ews tcell q p * memory_block Ews (cell_size - 8) (offset_val 8 p)
  |-- memory_block Ews cell_size p.
Proof.
  intros MC. rewrite (cell_whole p MC). cancel.
Qed.

(** Taking the next cell from the part of the pool not handed out. *)
Lemma pool_carve b i :
  0 <= i < ncells ->
  memory_block Ews ((ncells - i) * cell_size) (Vptr b (Ptrofs.repr (i * cell_size)))
  = (memory_block Ews cell_size (Vptr b (Ptrofs.repr (i * cell_size))) *
     memory_block Ews ((ncells - (i + 1)) * cell_size)
       (Vptr b (Ptrofs.repr ((i + 1) * cell_size))))%logic.
Proof.
  intros Hi.
  replace ((ncells - i) * cell_size)
    with (cell_size + (ncells - (i + 1)) * cell_size) by ring.
  rewrite (memory_block_split Ews b (i * cell_size) cell_size
             ((ncells - (i + 1)) * cell_size)) by (sizes; rep_lia).
  replace (i * cell_size + cell_size) with ((i + 1) * cell_size) by ring.
  reflexivity.
Qed.

(** ** The two functions *)

Definition Gprog_alloc : funspecs := [my_alloc_spec; my_free_spec].

(** What is left to show after VST has matched the memory. *)
Ltac fin :=
  repeat match goal with |- _ /\ _ => split end;
  try assumption; try lia;
  try (left; lia); try (right; sizes; lia);
  try (eapply compatible_less; [ | eapply pool_cell_compatible; eassumption ]; lia);
  try (eapply pool_cell_at; eassumption);
  try (eexists; reflexivity); try (eexists; eassumption).

Lemma body_my_alloc : semax_body Vprog Gprog_alloc f_my_alloc my_alloc_spec.
Proof.
  unfold my_alloc_spec, alloc_funspec.
  start_function.
  cbn [mgr tok refuses pool_allocator] in *.
  unfold mem_mgr. Intros i fl n.
  match goal with H : headptr (gv _pool) |- _ =>
    pose proof H as Hh; destruct H as (b & Eb) end.
  forward_if.
  { (* too large for a cell *)
    forward. Exists nullval. rewrite if_true by reflexivity.
    cbn [mgr tok refuses pool_allocator].
    unfold mem_mgr. Exists i fl n. entailer!. all: fin. }
  assert (Hsz : 0 <= items * size <= cell_size) by (sizes; split; [ nia | lia ]).
  forward.
  forward_if.
  { (* a cell that was given back *)
    destruct n as [| n'].
    { rewrite freelistrep_nil. Intros. contradiction. }
    rewrite freelistrep_cons. Intros q.
    forward. forward. forward. forward. forward.
    rewrite ?add_repr.
    Exists fl. rewrite if_false by (intro; subst; contradiction).
    cbn [mgr tok refuses pool_allocator].
    unfold mem_mgr, token. Exists i q n'.
    assert (PC : pool_cell gv fl) by assumption.
    pose proof (pool_cell_compatible gv fl PC) as MC.
    sep_apply (cell_unlink q fl MC).
    rewrite (cell_split fl (items * size)) by assumption.
    entailer!. all: fin. }
  (* the list is empty *)
  subst fl.
  destruct n as [| n'].
  2: { rewrite freelistrep_cons. Intros q.
       match goal with H : pool_cell _ nullval |- _ =>
         apply pool_cell_compatible in H; elim H end. }
  rewrite freelistrep_nil. Intros.
  forward.
  forward_if.
  { (* the next cell of the pool *)
    assert (Hi : 0 <= i < ncells).
    { match goal with H : Int.signed (Int.repr i) < _ |- _ =>
        rewrite Int.signed_repr in H by (sizes; rep_lia); sizes; lia end. }
    pose proof (pool_cell_at gv b i Eb Hi) as PC.
    pose proof (pool_cell_compatible gv _ PC) as MC.
    forward.
    { entailer!. rewrite !Int.signed_repr by (sizes; rep_lia). sizes; rep_lia. }
    match goal with |- context [temp _p ?v] =>
      replace v with (Vptr b (Ptrofs.repr (i * cell_size))) end.
    2: { rewrite Eb. sizes. simpl. rewrite Ptrofs.add_zero_l.
         unfold Ptrofs.of_ints. rewrite mul_repr.
         rewrite Int.signed_repr by rep_lia.
         rewrite ptrofs_mul_repr. f_equal. f_equal. lia. }
    rewrite Eb, pool_off, (pool_carve b i Hi).
    Intros.
    forward.
    { entailer!. rewrite !Int.signed_repr by (sizes; rep_lia). sizes; rep_lia. }
    rewrite add_repr.
    forward. forward. rewrite ?add_repr.
    forward.
    Exists (Vptr b (Ptrofs.repr (i * cell_size))).
    rewrite if_false by (intro; discriminate).
    cbn [mgr tok refuses pool_allocator].
    unfold mem_mgr, token. Exists (i + 1) nullval O.
    rewrite freelistrep_nil.
    rewrite (cell_split _ (items * size)) by assumption.
    rewrite Eb, pool_off.
    entailer!. all: fin. }
  (* nothing left *)
  forward. Exists nullval. rewrite if_true by reflexivity.
  cbn [mgr tok refuses pool_allocator].
  unfold mem_mgr. Exists i nullval O. rewrite freelistrep_nil.
  entailer!. all: fin.
  left.
  match goal with H : Int.signed (Int.repr i) >= _ |- _ =>
    rewrite Int.signed_repr in H by (sizes; rep_lia); sizes; lia end.
Qed.

Lemma body_my_free : semax_body Vprog Gprog_alloc f_my_free my_free_spec.
Proof.
  unfold my_free_spec, free_funspec.
  start_function.
  cbn [mgr tok refuses pool_allocator] in *.
  unfold mem_mgr, token. Intros i fl j.
  assert (PC : pool_cell gv p) by assumption.
  pose proof (pool_cell_compatible gv p PC) as MC.
  gather_SEP (memory_block Ews n p) (memory_block Ews (cell_size - n) (offset_val n p)).
  rewrite <- (cell_split p n) by assumption.
  rewrite (cell_whole p MC). Intros.
  forward. forward. forward. forward. forward.
  rewrite ?sub_repr.
  cbn [mgr tok refuses pool_allocator].
  unfold mem_mgr. Exists i p (S j).
  rewrite freelistrep_cons. Exists fl.
  entailer!. all: fin.
Qed.

(** ** What a token is

    A token says that its pointer is the start of a cell of the pool,
    and with its block it is that whole cell. *)

Lemma token_cell gv p n :
  token gv p n * memory_block Ews n p
  |-- !! (0 <= n <= cell_size /\ pool_cell gv p)
      && memory_block Ews cell_size p.
Proof.
  unfold token. Intros.
  match goal with H : pool_cell gv p |- _ =>
    pose proof (pool_cell_compatible gv p H) as MC end.
  rewrite (cell_split p n) by assumption.
  entailer!.
Qed.
