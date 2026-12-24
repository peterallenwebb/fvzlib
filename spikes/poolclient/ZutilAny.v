(** * zlib's [zcalloc] and [zcfree], proven for any allocator

    The two functions of zlib's [zutil.c], as zlib ships them: a call
    of [malloc] and a call of [free].  Each meets the interface's
    contract for an allocator, given that [malloc] and [free] meet the
    contracts of [MallocStd.v] for the same allocator.  The proof
    knows nothing of the allocator but the interface.

    - [zcalloc] has a branch that calls [calloc], taken where an
      [unsigned] has 2 bytes or fewer.  Here it has 4, and the branch
      is shown not to be taken.  [calloc] has no contract.
    - [zcalloc] takes the product of its two numbers in 32 bits.  Its
      contract asks that the product fit, so nothing wraps.
    - [zcfree] is given a block, and a block is never at a null
      pointer; so the call of [free] is with a pointer that is not
      null, and the count goes down by one. *)
Require Import VST.floyd.proofauto.
Require Import AllocAPI.
Require Import prog_clight Base MallocStd.

Section ANY_ALLOCATOR.
Variable A : allocator.

Definition zcalloc_any_spec : ident * funspec := (_zcalloc, alloc_funspec A).
Definition zcfree_any_spec : ident * funspec := (_zcfree, free_funspec A).

Definition Gzutil : funspecs :=
  [(_malloc, malloc_funspec A); (_free, mfree_funspec A);
   zcalloc_any_spec; zcfree_any_spec].

Lemma body_zcalloc_any : semax_body Vprog Gzutil f_zcalloc zcalloc_any_spec.
Proof.
  start_function.
  forward_if
    (EX p : val,
     PROP ()
     LOCAL (temp _t'1 p)
     SEP (if eq_dec p nullval
          then !! refuses A k (items * size) && mgr A gv k
          else (!! malloc_compatible (items * size) p
                && (mgr A gv (k + 1) * tok A gv p (items * size)
                    * memory_block Ews (items * size) p)%logic))).
  { forward_call (items * size, k, gv).
    Intros p.
    forward.
    Exists p. destruct (eq_dec p nullval).
    - entailer!.
      match goal with H : too_large_or_refused _ _ _ |- _ =>
        destruct H as [H | H]; [ rep_lia | exact H ] end.
    - entailer!. }
  { (* the branch with [calloc]: 2 is not at least 4 *)
    exfalso.
    match goal with H : Int64.unsigned _ >= Int64.unsigned _ |- _ =>
      rewrite !Int64.unsigned_repr in H by rep_lia; lia end. }
  Intros p.
  forward.
  Exists p. destruct (eq_dec p nullval); entailer!.
Qed.

Lemma body_zcfree_any : semax_body Vprog Gzutil f_zcfree zcfree_any_spec.
Proof.
  start_function.
  assert_PROP (p <> nullval) as NE.
  { rewrite memory_block_isptr. Intros. entailer!. }
  forward_call (p, n, k, gv).
  { sep_apply (held_block A gv p n). cancel. }
  rewrite (count_after_ptr _ _ NE). entailer!.
Qed.

End ANY_ALLOCATOR.
