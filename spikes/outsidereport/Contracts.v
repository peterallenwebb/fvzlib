(** * The small program that reports: contracts, and the proof of its
      [main]

    [report.c] is the program of [spikes/outsidealloc] with one call
    more: after the block is set to zero it is handed to [report], a
    function outside the program.

    The contracts of [memset], [zcalloc] and [zcfree] are those of that
    spike, word for word.  The contract of [report] is new: what it is
    handed is sixteen bytes that are zero, and it gives them back as
    they were.  That contract is where the program's output is said.
    Nothing here proves that any of the four functions meets its
    contract. *)
Require Import VST.floyd.proofauto.
Require Import report_clight.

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

(** What [report] is handed: sixteen bytes that are zero.  The contract
    is where the program's output is said. *)
Definition reported : list int := repeat Int.zero 16.

Definition report_spec : ident * funspec :=
 DECLARE _report
  WITH sh : share, p : val
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share sh)
    PARAMS (p; Vlong (Int64.repr 16))
    SEP (data_at sh (tarray tuchar 16) (map Vint reported) p)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh (tarray tuchar 16) (map Vint reported) p).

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
  ltac:(with_library prog
          [zcalloc_spec; zcfree_spec; memset_spec; report_spec; main_spec]).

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
  { destruct (eq_dec p nullval) as [-> | N]; entailer!. }
  - forward. Exists 1. entailer!.
  - rewrite if_false by assumption.
    Intros.
    forward_call (Ews, p, 0, 16).
    forward_call (Ews, p).
    change (map Vint reported) with (Zrepeat (Vint (Int.repr 0)) 16).
    forward.
    forward. forward.
    forward_call (nullval, p, 16).
    { sep_apply (data_at_memory_block Ews (tarray tuchar 16)
                   (Zrepeat (Vint (Int.repr 0)) 16) p).
      change (sizeof (tarray tuchar 16)) with 16. cancel. }
    forward.
    Exists 0. entailer!.
Qed.
End TOKEN.
