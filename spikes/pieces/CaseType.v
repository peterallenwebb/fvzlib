Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State.

(** * The case TYPE

    [flush] is [Z_FINISH], so the case does not leave: it runs on into
    TYPEDO with nothing changed. *)
Lemma type_runs_on {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         last hold bits have next left put lenv IN OUT MORE R,
  semax Delta_inflate
    (loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16191 last hold bits have next left put lenv IN OUT MORE)
    case_type
    {| RA_normal :=
         loop_at strm shs state zalloc zfree inp nin outp m tin tout total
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
