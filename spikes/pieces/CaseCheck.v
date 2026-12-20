Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State.

(** * The cases CHECK and LENGTH, where the stream is raw

    There is no wrapper, so there is no check value and no length to
    read.  Each case sets the mode to the next and runs on. *)
Lemma check_runs_on {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         last hold bits have next left put lenv IN OUT MORE R,
  writable_share shs ->
  semax Delta_inflate
    (loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16206 last hold bits have next left put lenv IN OUT MORE)
    case_check
    {| RA_normal :=
         loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16207 last hold bits have next left put lenv IN OUT MORE;
       RA_break := FF; RA_continue := FF; RA_return := R |}.
Proof.
  intros.
  unfold loop_at, case_check.
  abbreviate_semax.
  step.
  branch; [ dead | ].
  forward. entailer!.
Qed.

Lemma length_runs_on {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         last hold bits have next left put lenv IN OUT MORE R,
  writable_share shs ->
  semax Delta_inflate
    (loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16207 last hold bits have next left put lenv IN OUT MORE)
    case_length
    {| RA_normal :=
         loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16208 last hold bits have next left put lenv IN OUT MORE;
       RA_break := FF; RA_continue := FF; RA_return := R |}.
Proof.
  intros.
  unfold loop_at, case_length.
  abbreviate_semax.
  step.
  join; [ dead | forward; norm_bool; apply ENTAIL_refl | ].
  branch; [ dead | ].
  forward. entailer!.
Qed.
