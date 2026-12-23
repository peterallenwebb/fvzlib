(** Copied on 2026-12-22 from [spikes/pieces/CaseCheck.v], with one change:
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

(** * The cases CHECK and LENGTH, where the stream is raw

    There is no wrapper, so there is no check value and no length to
    read.  Each case sets the mode to the next and runs on. *)
Lemma check_runs_on {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         last hold bits have next left put lenv IN OUT MORE R,
  writable_share shs -> writable_share sht ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16206 last hold bits have next left put lenv IN OUT MORE)
    case_check
    {| RA_normal :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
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
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         last hold bits have next left put lenv IN OUT MORE R,
  writable_share shs -> writable_share sht ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16207 last hold bits have next left put lenv IN OUT MORE)
    case_length
    {| RA_normal :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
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
