(** * The case HEAD of the [switch], for a raw stream

    [inflateInit2_] leaves the mode HEAD.  For a raw stream the case
    does one thing: it sets the mode to TYPEDO and ends by a [break].
    Nothing else of the state is read or written. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces HState.

Definition case_head : statement := ltac:(the_case 16180).

Lemma run_head : run_from 16180 = Ssequence case_head (run_from 16181).
Proof. reflexivity. Qed.

Lemma head_raw {Espec : OracleKind} :
  forall strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         ret last hold bits have next left put lenv IN OUT MORE R,
  writable_share shs -> writable_share sht ->
  semax Delta_inflate
    (loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       ret 16180 last hold bits have next left put lenv IN OUT MORE)
    case_head
    {| RA_normal := FF;
       RA_break :=
         loop_at strm shs sht state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           ret 16192 last hold bits have next left put lenv IN OUT MORE;
       RA_continue := FF; RA_return := R |}.
Proof.
  intros.
  unfold loop_at, case_head.
  abbreviate_semax.
  repeat apply seq_assoc1.
  forward.
  apply semax_if_seq. forward_if.
  - forward. forward. entailer!.
  - exfalso. first [ contradiction | congruence
                   | match goal with H : _ <> _ |- _ => apply H; reflexivity end ].
Qed.
