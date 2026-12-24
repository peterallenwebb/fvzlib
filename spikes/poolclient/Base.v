(** * The structures and the variables of the client

    The structures are those of [inflate.c], as the proofs of the
    spikes have them: the pool declares none.  The global variables are
    those of the client, the pool's among them. *)
Require Import VST.floyd.proofauto.
Require Contracts.
Require Import prog_clight.

#[export] Existing Instance Contracts.CompSpecs.
Definition Vprog : varspecs. mk_varspecs prog. Defined.
