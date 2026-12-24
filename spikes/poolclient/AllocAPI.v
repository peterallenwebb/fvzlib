(** * An interface for allocators

    What a caller may know of an allocator: one interface, for any
    allocator.  Nothing here depends on a program.

    An allocator is described by three things.

    - [mgr gv k] is the allocator's own memory when [k] blocks are out.
    - [tok gv p n] is what a caller holds beside a block of [n] bytes
      at [p]: its right to give the block back.
    - [refuses k n] says when a request for [n] bytes, with [k] blocks
      out, may be answered null.  For an allocator of which nothing is
      known it is always true.

    The two contracts have the shape of the contracts of [zcalloc] and
    [zcfree] in [spikes/initclient], with [mgr] beside them.  A caller
    proven against them for any allocator is proven for each one.

    **Limits.**

    - **[opaque] is tied to nothing.**  It is a parameter of both
      contracts, and nothing says what it is to the allocator.  An
      allocator that finds its memory through [opaque], as one with an
      arena for each stream does, cannot be described.
    - **Nothing says what [mgr] and [tok] mean.**  An allocator may
      give a [tok] that holds nothing and an [mgr] that does not
      depend on the count.  [counts_held], below, is a property that
      ties the count to what is held; the pool has it, and it is not
      asked of every allocator.
    - **[tok gv p n] need not keep [n].**  The pool's does not:
      [PoolExtent.v]. *)
Require Import VST.floyd.proofauto.

Record allocator : Type := {
  mgr : globals -> Z -> mpred;
  tok : globals -> val -> Z -> mpred;
  refuses : Z -> Z -> Prop
}.

Definition alloc_funspec (A : allocator) : funspec :=
  WITH opaque : val, items : Z, size : Z, k : Z, gv : globals
  PRE [ tptr tvoid, tuint, tuint ]
    PROP (0 <= items <= Int.max_unsigned; 0 <= size <= Int.max_unsigned;
          items * size <= Int.max_unsigned)
    PARAMS (opaque; Vint (Int.repr items); Vint (Int.repr size))
    GLOBALS (gv)
    SEP (mgr A gv k)
  POST [ tptr tvoid ]
    EX p : val,
    PROP ()
    RETURN (p)
    SEP (if eq_dec p nullval
         then !! refuses A k (items * size) && mgr A gv k
         else (!! malloc_compatible (items * size) p
               && (mgr A gv (k + 1) * tok A gv p (items * size)
                   * memory_block Ews (items * size) p)%logic)).

Definition free_funspec (A : allocator) : funspec :=
  WITH opaque : val, p : val, n : Z, k : Z, gv : globals
  PRE [ tptr tvoid, tptr tvoid ]
    PROP ()
    PARAMS (opaque; p)
    GLOBALS (gv)
    SEP (mgr A gv k; tok A gv p n; memory_block Ews n p)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (mgr A gv (k - 1)).

(** ** A property an allocator may have: its count is of what is held

    While a block is held with its token, the allocator counts at
    least one block out.  So with the count at 0 no block is held.

    It is not asked of every allocator.  The pool has it
    ([PoolCount.pool_counts_held]).  An allocator whose own memory does
    not depend on the count cannot have it. *)
Definition counts_held (A : allocator) : Prop :=
  forall (gv : globals) (k : Z) (p : val) (n : Z),
    mgr A gv k * (tok A gv p n * memory_block Ews n p) |-- !! (1 <= k).
