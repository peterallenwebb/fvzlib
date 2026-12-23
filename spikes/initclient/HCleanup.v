(** Copied on 2026-12-22 from [spikes/pieces/Cleanup.v], with one change:
    the state is held with a share of its own, [sht], beside the
    stream's, [shs].  The contract proven from these pieces is
    [inflate_raw_stored_spec] of [InitContracts.v].  The comment that
    follows is the original's. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces HState.

(** * The cleanup code

    The code at the label [inf_leave].  With the jumps removed there
    are 37 copies of it in the function, and the lemma at the end of
    this file is about every one of them: they are the same statement.

    It is for the two modes in which the function has finished, DONE
    with the answer 1 and BAD with the answer -3.  There is no window,
    [flush] is [Z_FINISH], and some input has been read.  The code
    writes the local copies back, moves the counts on, sets the data
    type, and returns the answer.

    The code is gone through once for each of the two modes, for
    whether the last block has been seen, and for whether anything was
    written: eight lemmas.  On each path every test is decided, so one
    tactic proves them all. *)
Ltac run_cleanup :=
  intros; unfold loop_at, returned, cleanup;
  change (64 * 0) with 0; change (64 * 1) with 64; rewrite ?Z.add_0_r;
  abbreviate_semax;
  loop_once (do 6 forward);
  drive;
  cancel.

Lemma cleanup_done_0_none {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits have next put lenv IN OUT MORE,
  writable_share shs -> writable_share sht ->
  0 <= have < nin -> nin <= Int.max_unsigned ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       1 16208 0 hold bits have next m put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs sht state zalloc zfree nin m tin tout total
             1 16208 0 hold bits have next m put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

Lemma cleanup_done_1_none {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits have next put lenv IN OUT MORE,
  writable_share shs -> writable_share sht ->
  0 <= have < nin -> nin <= Int.max_unsigned ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       1 16208 1 hold bits have next m put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs sht state zalloc zfree nin m tin tout total
             1 16208 1 hold bits have next m put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

Lemma cleanup_bad_0_none {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits have next put lenv IN OUT MORE,
  writable_share shs -> writable_share sht ->
  0 <= have < nin -> nin <= Int.max_unsigned ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       (-3) 16209 0 hold bits have next m put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs sht state zalloc zfree nin m tin tout total
             (-3) 16209 0 hold bits have next m put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

Lemma cleanup_bad_1_none {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits have next put lenv IN OUT MORE,
  writable_share shs -> writable_share sht ->
  0 <= have < nin -> nin <= Int.max_unsigned ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       (-3) 16209 1 hold bits have next m put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs sht state zalloc zfree nin m tin tout total
             (-3) 16209 1 hold bits have next m put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

Lemma cleanup_done_0_some {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits have next left put lenv IN OUT MORE,
  writable_share shs -> writable_share sht ->
  0 <= have < nin -> nin <= Int.max_unsigned ->
  0 <= left <= m -> left <> m ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       1 16208 0 hold bits have next left put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs sht state zalloc zfree nin m tin tout total
             1 16208 0 hold bits have next left put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

Lemma cleanup_done_1_some {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits have next left put lenv IN OUT MORE,
  writable_share shs -> writable_share sht ->
  0 <= have < nin -> nin <= Int.max_unsigned ->
  0 <= left <= m -> left <> m ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       1 16208 1 hold bits have next left put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs sht state zalloc zfree nin m tin tout total
             1 16208 1 hold bits have next left put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

Lemma cleanup_bad_0_some {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits have next left put lenv IN OUT MORE,
  writable_share shs -> writable_share sht ->
  0 <= have < nin -> nin <= Int.max_unsigned ->
  0 <= left <= m -> left <> m ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       (-3) 16209 0 hold bits have next left put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs sht state zalloc zfree nin m tin tout total
             (-3) 16209 0 hold bits have next left put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

Lemma cleanup_bad_1_some {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits have next left put lenv IN OUT MORE,
  writable_share shs -> writable_share sht ->
  0 <= have < nin -> nin <= Int.max_unsigned ->
  0 <= left <= m -> left <> m ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       (-3) 16209 1 hold bits have next left put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs sht state zalloc zfree nin m tin tout total
             (-3) 16209 1 hold bits have next left put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

(** The eight, as one. *)
Lemma cleanup_returns {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         ret mode last hold bits have next left put lenv IN OUT MORE,
  writable_share shs -> writable_share sht ->
  (mode = 16208 /\ ret = 1) \/ (mode = 16209 /\ ret = -3) ->
  last = 0 \/ last = 1 ->
  0 <= have < nin -> nin <= Int.max_unsigned ->
  0 <= left <= m -> m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       ret mode last hold bits have next left put lenv IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs sht state zalloc zfree nin m tin tout total
             ret mode last hold bits have next left put lenv IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof.
  intros until MORE.
  intros Wshs Wsht MODE LAST HAVE NIN LEFT M BITS Pnext Pput.
  destruct (Z.eq_dec left m) as [-> | LM];
    destruct MODE as [[-> ->] | [-> ->]];
    destruct LAST as [-> | ->];
    [ apply cleanup_done_0_none
    | apply cleanup_done_1_none
    | apply cleanup_bad_0_none
    | apply cleanup_bad_1_none
    | apply cleanup_done_0_some
    | apply cleanup_done_1_some
    | apply cleanup_bad_0_some
    | apply cleanup_bad_1_some ];
    assumption.
Qed.
