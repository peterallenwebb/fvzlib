(** * The client that is fed from outside, with ticks, never goes wrong

    [InputProg.v] verifies the program with ticks in VST, with
    [next] assumed to meet its contract.  This file carries that to
    executions, and then to the program as clightgen gives it. *)

Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors.
From Stdlib Require Import List Lia.
From fvzlib.proofs.lib Require Import Executions Soundness OutsideSound
  Declared DeclaredSound Ticks
  TickStatements TickBound EraseGlobals EraseSound TickCount StepCount
  EraseSteps.
From fvzlib.proofs.adler32 Require Import Ticked StepBound.
Require Import input_clight InputTicked InputProg.
Import ListNotations.

#[local] Existing Instance InputProg.Espec.

(** ** The program with ticks never goes wrong *)

Lemma ticked_fed_starts : exists m, Genv.init_mem ticked_prog = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  assert (F : forallb (fun d : ident * globdef Clight.fundef type =>
                         match snd d with
                         | Gfun _ => true
                         | Gvar v => match gvar_init v with
                                     | Init_int64 _ :: nil => true
                                     | _ => false
                                     end
                         end)
                (AST.prog_defs ticked_prog) = true) by reflexivity.
  rewrite forallb_forall in F. specialize (F _ Hin). simpl in F.
  destruct (gvar_init v) as [| [] []]; try discriminate. split.
  - simpl. split; [apply Z.divide_0_r | exact I].
  - intros sym ofs [E | []]. discriminate.
Qed.

(** What is assumed: the outside functions of the program with ticks
    meet the contracts they were given.  [next] is the only one with a
    contract that can be used. *)
Definition fed_outside_meet : Prop := outside_functions_meet ticked_prog.

Theorem ticked_fed_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  fed_outside_meet ->
  never_goes_wrong ticked_prog.
Proof.
  intros Jsub det Meet. destruct ticked_fed_starts as (m0 & Hm).
  pose proof fed_ticked_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_with_outside_calls_never_goes_wrong Jsub det
            ticked_prog _ _ m0 f_main_ticked _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog ticked_prog) TickedGprog); [| exact P].
    intros. contradiction.
  - exact Meet.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** The same, with nothing asked of how many results [next] has

    [inline_calls_deterministic] says of every function CompCert does
    not know that it has one result from a given memory.  A function
    that reads input has not.  [DeclaredSound.v] asks one result only of
    the builtins the program declares, and [next] is not one. *)

Lemma ticked_fed_no_builtin_statement :
  no_builtin_statement ticked_prog = true.
Proof. vm_compute. reflexivity. Qed.

Theorem ticked_fed_never_goes_wrong_declared :
  more_permission_same_call ->
  declared_inline_one_result ticked_prog ->
  fed_outside_meet ->
  never_goes_wrong ticked_prog.
Proof.
  intros Jsub One Meet. destruct ticked_fed_starts as (m0 & Hm).
  pose proof fed_ticked_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong_declared Jsub
            ticked_prog _ _ m0 f_main_ticked _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog ticked_prog) TickedGprog); [| exact P].
    intros. contradiction.
  - exact Meet.
  - exact ticked_fed_no_builtin_statement.
  - exact One.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** [next] is not among what that hypothesis speaks of: CompCert does
    not expand a call of it inline. *)
Example next_is_not_inline :
  ef_inline (EF_external "next" (mksignature nil AST.Xint cc_default))
  = false.
Proof. reflexivity. Qed.
