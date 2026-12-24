(** * The small program, carried to a statement about executions

    [alloc_program_never_goes_wrong]: whatever the token is, if the
    outside functions meet the contracts they were given, the program
    never goes wrong.  The hypotheses are those of
    [spikes/outsidecall/Carried.v], and the theorem used is the one of
    [OutsideSound.v], which is copied from that spike.

    So it is enough that the outside functions meet their contracts for
    one token.  [Model.v] shows that there is a token and a behaviour
    for which [zcalloc] and [zcfree] do. *)

Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep.
From fvzlib.proofs.lib Require Import Executions Soundness.
Require Import alloc_clight Contracts Assumed.
From fvzlib.proofs.lib Require Import OutsideSound.

Lemma alloc_starts : exists m, Genv.init_mem prog = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  assert (F : forallb (fun d : ident * globdef Clight.fundef type =>
                         match snd d with Gfun _ => true | Gvar _ => false end)
                (AST.prog_defs prog) = true) by reflexivity.
  rewrite forallb_forall in F. specialize (F _ Hin). discriminate.
Qed.

Theorem alloc_program_never_goes_wrong :
  forall token : val -> Z -> mpred,
  more_permission_same_call -> inline_calls_deterministic ->
  @outside_functions_meet (Espec token) prog ->
  never_goes_wrong prog.
Proof.
  intros token Jsub det Meet. destruct alloc_starts as (m0 & Hm).
  pose proof (assumed_verified token) as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_with_outside_calls_never_goes_wrong
            (Espec := Espec token) Jsub det prog _ _ m0 f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog prog) (Gprog token)); [| exact P].
    intros. contradiction.
  - exact Meet.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
