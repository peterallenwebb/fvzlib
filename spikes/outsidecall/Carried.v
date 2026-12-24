(** * The small program, carried to a statement about executions

    [Assumed.v] verifies the whole of [outside.c] in VST, against a
    specification of outside functions made from the contracts.  This
    file takes that through [OutsideSound.v]:
    [outside_program_never_goes_wrong].

    The statement has three hypotheses.  Two are those of
    [proofs/lib/Soundness.v], about calls that CompCert may expand
    inline.  The third is the assumed contract:
    [outside_functions_meet], that the outside functions meet the
    contracts they were given.

    It is asked of every outside function, and not of [memcpy] alone.
    Of a function whose contract can never be used it asks nothing,
    since its precondition never holds.  That [memcpy] is the only
    outside function of this program with another kind of contract is
    read from [Contracts.v] and from VST's list of built-in functions.
    It is not proven here. *)

Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep.
From fvzlib.proofs.lib Require Import Executions Soundness.
Require Import outside_clight Contracts Assumed.
From fvzlib.proofs.lib Require Import OutsideSound.

#[local] Existing Instance Assumed.Espec.

Lemma outside_starts : exists m, Genv.init_mem prog = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  assert (F : forallb (fun d : ident * globdef Clight.fundef type =>
                         match snd d with Gfun _ => true | Gvar _ => false end)
                (AST.prog_defs prog) = true) by reflexivity.
  rewrite forallb_forall in F. specialize (F _ Hin). discriminate.
Qed.

Theorem outside_program_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  outside_functions_meet prog ->
  never_goes_wrong prog.
Proof.
  intros Jsub det Meet. destruct outside_starts as (m0 & Hm).
  pose proof assumed_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_with_outside_calls_never_goes_wrong Jsub det prog
            _ _ m0 f_main _ V Hm).
  - (* a program may end with any value *)
    intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - (* the frame rule for the specification *)
    apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - (* arguments have their types *)
    intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog prog) Gprog); [| exact P].
    intros. contradiction.
  - exact Meet.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
