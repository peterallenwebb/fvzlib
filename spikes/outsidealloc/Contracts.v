(** * The small program: contracts, and the proof of its [main]

    [alloc.c] gets a block from [zcalloc] through a function pointer
    kept in a structure, sets it to zero with [memset], reads a byte,
    and gives the block back through another pointer, to [zcfree].  All
    three functions are outside the program.

    The three contracts are those drafted for zlib's client in
    [spikes/initclient/InitContracts.v], word for word.  They are
    written again here because that file is about zlib's program.
    Nothing here proves that any of the three functions meets its
    contract.

    [token p n] stands for: [p] is a block of [n] bytes that [zcalloc]
    gave and that has not been given back.  It is a variable of this
    file, and everything here holds whatever it is.

    [body_main] is proven from the three contracts.  The program
    returns 0, the byte it read, or 1 when [zcalloc] answered null.

    One thing about VST shows in the proof.  Before the call of
    [zcfree] the zeroed bytes have to be turned back into the block
    that was given.  Done before the call, that rewriting spoils the
    contract VST holds for the function pointer, and the call then
    fails.  It is done inside the call's side condition instead. *)

Require Import VST.floyd.proofauto.
Require Import alloc_clight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition memset_spec : ident * funspec :=
 DECLARE _memset
  WITH sh : share, p : val, c : Z, n : Z
  PRE [ tptr tvoid, tint, tulong ]
    PROP (writable_share sh; 0 <= c <= 255; 0 <= n <= Int.max_unsigned)
    PARAMS (p; Vint (Int.repr c); Vlong (Int64.repr n))
    SEP (memory_block sh n p)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (p)
    SEP (data_at sh (tarray tuchar n) (Zrepeat (Vint (Int.repr c)) n) p).

Section TOKEN.
Variable token : val -> Z -> mpred.

Definition zcalloc_spec : ident * funspec :=
 DECLARE _zcalloc
  WITH opaque : val, items : Z, size : Z
  PRE [ tptr tvoid, tuint, tuint ]
    PROP (0 <= items <= Int.max_unsigned; 0 <= size <= Int.max_unsigned;
          items * size <= Int.max_unsigned)
    PARAMS (opaque; Vint (Int.repr items); Vint (Int.repr size))
    SEP ()
  POST [ tptr tvoid ]
    EX p : val,
    PROP ()
    RETURN (p)
    SEP (if eq_dec p nullval then emp
         else (!! malloc_compatible (items * size) p
               && (token p (items * size) * memory_block Ews (items * size) p)%logic)).

Definition zcfree_spec : ident * funspec :=
 DECLARE _zcfree
  WITH opaque : val, p : val, n : Z
  PRE [ tptr tvoid, tptr tvoid ]
    PROP ()
    PARAMS (opaque; p)
    SEP (token p n; memory_block Ews n p)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP ().

Definition main_spec : ident * funspec :=
 DECLARE _main
  WITH gv : globals
  PRE [] main_pre prog tt gv
  POST [ tint ]
    EX r : Z,
    PROP (r = 0 \/ r = 1) RETURN (Vint (Int.repr r)) SEP (TT).

Definition Gprog : funspecs :=
  ltac:(with_library prog [zcalloc_spec; zcfree_spec; memset_spec; main_spec]).

Lemma body_main : semax_body Vprog Gprog f_main main_spec.
Proof.
  start_function.
  make_func_ptr _zcalloc. make_func_ptr _zcfree.
  forward. forward. forward.
  forward. forward.
  forward_call (nullval, 1, 16).
  Intros p.
  change (1 * 16) with 16.
  forward.
  forward_if.
  { (* is p a pointer that may be compared with null *)
    destruct (eq_dec p nullval) as [-> | N]; entailer!. }
  - (* no memory *)
    forward. Exists 1. entailer!.
  - rewrite if_false by assumption.
    Intros.
    forward_call (Ews, p, 0, 16).
    forward.
    forward. forward.
    forward_call (nullval, p, 16).
    { (* the bytes, whatever they hold, are the block that was given *)
      sep_apply (data_at_memory_block Ews (tarray tuchar 16)
                   (Zrepeat (Vint (Int.repr 0)) 16) p).
      change (sizeof (tarray tuchar 16)) with 16. cancel. }
    forward.
    Exists 0. entailer!.
Qed.
End TOKEN.
