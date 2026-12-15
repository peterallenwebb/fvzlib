(** * VST's start, on [inflate]

    [start_function] is tried on [inflate] four ways: as clightgen gives
    it, with its jumps removed, and each of those with the structure
    copies taken out.  The contract says nothing: it is here so that the
    tactic has one to start from.  No goal is proven, and each trial is
    given up after the start. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census.
Require Import inflate_clight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition inflate_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, flush : Z
  PRE [ tptr (Tstruct _z_stream_s noattr), tint ]
    PROP () PARAMS (strm; Vint (Int.repr flush)) SEP ()
  POST [ tint ]
    EX r : Z, PROP () RETURN (Vint (Int.repr r)) SEP ().

(** As clightgen gives it: refused.  [Census.verdicts] says why. *)
Goal semax_body Vprog [] f_inflate inflate_spec.
Proof.
  Fail start_function.
Abort.

(** With its jumps removed: refused, for the same reason. *)
Goal semax_body Vprog [] f_inflate_leave inflate_spec.
Proof.
  Fail start_function.
Abort.

(** With the jumps removed and the copies taken out: started.  The three
    local variables whose address is taken are there, by name. *)
Goal semax_body Vprog [] f_probe_leave inflate_spec.
Proof.
  Time start_function.
  lazymatch goal with
  | |- semax _ (PROPx _ (LOCALx ?L (SEPx ?S))) _ _ =>
      lazymatch L with context [lvar _here] => idtac end;
      lazymatch L with context [lvar _last] => idtac end;
      lazymatch L with context [lvar _hbuf] => idtac end;
      lazymatch S with context [data_at_ Tsh (tarray tuchar 4)] => idtac end
  end.
Abort.

(** With the jumps left in and the copies taken out: started too.  The
    start does not look for a jump.  VST's logic allows a jump only from
    a precondition that entails falsehood: [Transfer.v] of
    [spikes/transfer] quotes the lemma.  So a proof would stop where it
    came to the first jump that can be reached.  That was not tried
    here. *)
Goal semax_body Vprog [] f_probe_jumps inflate_spec.
Proof.
  Time start_function.
Abort.
