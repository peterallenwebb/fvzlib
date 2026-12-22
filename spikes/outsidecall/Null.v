(** * VST's tactic refuses the contract of [memcpy]

    The whole program is given to VST with the empty specification of
    outside functions, as [proofs/adler32_client] gives its program.  The
    step for [memcpy] fails.  [NoOutside.v] says why no step could
    succeed. *)

Require Import VST.floyd.proofauto.
Require Import outside_clight Contracts.
#[local] Existing Instance NullExtension.Espec.

Goal semax_prog prog tt Vprog Gprog.
Proof.
  prove_semax_prog.
  Fail semax_func_cons_ext.
Abort.
