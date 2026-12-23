(** Copied on 2026-12-22 from [spikes/pieces/CaseType.v], with one change:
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

(** * The case TYPE

    [flush] is [Z_FINISH], so the case does not leave: it runs on into
    TYPEDO with nothing changed. *)
Lemma type_runs_on {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         last hold bits have next left put lenv IN OUT MORE R,
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16191 last hold bits have next left put lenv IN OUT MORE)
    case_type
    {| RA_normal :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16191 last hold bits have next left put lenv IN OUT MORE;
       RA_break := FF; RA_continue := FF; RA_return := R |}.
Proof.
  intros.
  unfold loop_at, case_type.
  abbreviate_semax.
  join; [ absurd
        | forward; norm_bool; apply ENTAIL_refl
        | ].
  forward_if; [ dead | ].
  forward. entailer!.
Qed.
