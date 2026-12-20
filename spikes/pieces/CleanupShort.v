Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State Cleanup.

(** * The cleanup code, where the input has run out

    The mode is CODELENS and the answer so far is 0.  All the input has
    been read, and nothing has been written in this call.  The code
    answers [Z_BUF_ERROR], which is -5. *)

Lemma cleanup_short_0 {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits next put lenv IN OUT MORE,
  writable_share shs ->
  0 < nin -> nin <= Int.max_unsigned ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16198 0 hold bits 0 next m put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs state zalloc zfree nin m tin tout total
             (-5) 16198 0 hold bits 0 next m put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

Lemma cleanup_short_1 {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         hold bits next put lenv IN OUT MORE,
  writable_share shs ->
  0 < nin -> nin <= Int.max_unsigned ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16198 1 hold bits 0 next m put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs state zalloc zfree nin m tin tout total
             (-5) 16198 1 hold bits 0 next m put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof. run_cleanup. Qed.

(** The two, as one. *)
Lemma cleanup_short {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         last hold bits next put lenv IN OUT MORE,
  writable_share shs ->
  last = 0 \/ last = 1 ->
  0 < nin -> nin <= Int.max_unsigned ->
  m <= Int.max_unsigned ->
  0 <= bits < 64 ->
  isptr next -> isptr put ->
  semax Delta_inflate
    (loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16198 last hold bits 0 next m put lenv
       IN OUT MORE)
    cleanup
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs state zalloc zfree nin m tin tout total
             (-5) 16198 last hold bits 0 next m put lenv
             IN OUT MORE))
       (stackframe_of f_inflate_split)).
Proof.
  intros until MORE.
  intros Wshs LAST NIN NMAX M BITS Pnext Pput.
  destruct LAST as [-> | ->];
    [ apply cleanup_short_0 | apply cleanup_short_1 ]; assumption.
Qed.
