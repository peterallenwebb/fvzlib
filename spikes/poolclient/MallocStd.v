(** * The interface under the shapes of [malloc] and [free]

    The interface of [AllocAPI.v] under the shapes of the C library's
    [malloc] and [free], for any allocator.  One size in place of two
    numbers, and no [opaque].

    Two things C says of the library's two functions are kept, which
    an earlier form of this file did not have.

    - **Any size may be asked.**  The size is an [unsigned long].  A
      size that does not fit in 32 bits is answered null; the
      interface's functions take 32 bits.
    - **A null pointer may be given back,** and nothing happens. *)
Require Import VST.floyd.proofauto.
Require Import AllocAPI.

(** Why a request may be answered null. *)
Definition too_large_or_refused (A : allocator) (k n : Z) : Prop :=
  Int.max_unsigned < n \/ refuses A k n.

Definition malloc_funspec (A : allocator) : funspec :=
  WITH n : Z, k : Z, gv : globals
  PRE [ tulong ]
    PROP (0 <= n <= Int64.max_unsigned)
    PARAMS (Vlong (Int64.repr n))
    GLOBALS (gv)
    SEP (mgr A gv k)
  POST [ tptr tvoid ]
    EX p : val,
    PROP ()
    RETURN (p)
    SEP (if eq_dec p nullval
         then !! too_large_or_refused A k n && mgr A gv k
         else (!! malloc_compatible n p
               && (mgr A gv (k + 1) * tok A gv p n
                   * memory_block Ews n p)%logic)).

(** What a caller hands [free] beside the allocator's own memory:
    nothing for a null pointer, and for any other the token and the
    block. *)
Definition held (A : allocator) (gv : globals) (p : val) (n : Z) : mpred :=
  if eq_dec p nullval then emp
  else (tok A gv p n * memory_block Ews n p)%logic.

(** The count after: as it was for a null pointer, one less for any
    other. *)
Definition count_after (p : val) (k : Z) : Z :=
  if eq_dec p nullval then k else k - 1.

Definition mfree_funspec (A : allocator) : funspec :=
  WITH p : val, n : Z, k : Z, gv : globals
  PRE [ tptr tvoid ]
    PROP ()
    PARAMS (p)
    GLOBALS (gv)
    SEP (mgr A gv k; held A gv p n)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (mgr A gv (count_after p k)).

Lemma held_null A gv n : held A gv nullval n = emp.
Proof. unfold held. rewrite if_true by reflexivity. reflexivity. Qed.

Lemma held_block A gv p n :
  tok A gv p n * memory_block Ews n p |-- held A gv p n.
Proof.
  unfold held. destruct (eq_dec p nullval) as [E | NE].
  - subst p. rewrite memory_block_isptr. Intros. contradiction.
  - apply derives_refl.
Qed.

Lemma held_ptr A gv p n :
  p <> nullval -> held A gv p n = (tok A gv p n * memory_block Ews n p)%logic.
Proof. intros NE. unfold held. rewrite if_false by assumption. reflexivity. Qed.

Lemma count_after_ptr p k : p <> nullval -> count_after p k = k - 1.
Proof. intros NE. unfold count_after. rewrite if_false by assumption. reflexivity. Qed.

Lemma count_after_null k : count_after nullval k = k.
Proof. unfold count_after. rewrite if_true by reflexivity. reflexivity. Qed.
