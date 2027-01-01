(** * The client that asks for two tables in one array never goes wrong

    From VST's statement about the client with its copies split and its
    [switch] ended, to the client as clightgen gives it, with
    [inftrees.c] as zlib compiles it.

    - [ended_verified] is VST's statement.  [inflate_table] and [main]
      are proven.  [inflate_fixed] has a contract that can never be
      used; nothing is proven of it, and VST's statement says that this
      program never calls it.
    - [ended_never_goes_wrong] is that statement carried to executions,
      by [proofs/lib/Soundness.v].
    - [client_never_goes_wrong] is of the program as written.  The
      [break] is taken away by the theorem of [../switchended], and the
      copies are put back by the theorem of [proofs/lib], T0004.

    The hypotheses are in the statements: the two of
    [proofs/lib/Soundness.v], and the one of [proofs/lib/Reach.v] that
    the theorem about copies asks.

    The limits.  The statement is that the program does not get stuck.
    That [main] returns 0, which is to say that every entry it reads of both tables is what it expects,
    is in VST's postcondition and not in this statement. *)
Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors Globalenvs.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Copies CopiesSound Reach.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Import WholeDefs Ended WholeEnded.
Require readtwo_clight TwoProgram.
Require Import ClientStart.
Require Import EndSwitch EndSwitchSound.
Require Import TwoMain.

(** ** The whole program with its copies split and its [switch] ended *)

Opaque f_inflate_table_ended.

#[local] Existing Instance NullExtension.Espec.

Lemma ended_verified : semax_prog ended_prog tt Vprog Gprog.
Proof.
  prove_semax_prog.
  semax_func_cons body_table_here.
  (* inflate_fixed: no contract, and never called *)
  vac.
  semax_func_cons body_main.
Qed.

Lemma ended_starts : exists m, Genv.init_mem ended_prog = Some m.
Proof. apply starts. vm_compute. reflexivity. Qed.

Theorem ended_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong ended_prog.
Proof.
  intros Jsub det. destruct ended_starts as (m0 & Hm).
  pose proof ended_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong Jsub det ended_prog _ _ m0
            readtwo_clight.f_main V Hm).
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** The program as written *)

Lemma split_never_goes_wrong sp :
  TwoProgram.split_only = Some sp ->
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong sp.
Proof.
  intros S Jsub det.
  pose proof ended_prog_is_both as B. unfold TwoProgram.both in B.
  unfold TwoProgram.split_only in S. rewrite S in B. cbn [option_map] in B.
  apply (f_equal (fun o => match o with Some x => x | None => ended_prog end)) in B.
  cbv beta iota in B.
  apply (switches_ended [inftrees_clight._inflate_table]).
  rewrite B. exact (ended_never_goes_wrong Jsub det).
Qed.

(** [inftrees.c] as zlib compiles it, with [main] after it, never goes
    wrong: it calls [inflate_table] for a distance code. *)
Theorem client_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  Reach.outside_calls_within_reach ->
  never_goes_wrong readtwo_clight.prog.
Proof.
  intros Jsub det Out.
  destruct TwoProgram.split_only as [sp |] eqn:S.
  2: { pose proof TwoProgram.split_within_reach as W. rewrite S in W. discriminate W. }
  pose proof TwoProgram.split_within_reach as W. rewrite S in W.
  cbn [option_map] in W. injection W as W.
  exact (proj1 (CopiesSound.copies_split_checked TwoProgram.code_shape
                  [inftrees_clight._inflate_table] readtwo_clight.prog sp S
                  (split_never_goes_wrong sp S Jsub det) W Out)).
Qed.

(** And whatever it does, the program with its copies split and its
    [switch] ended does. *)
Theorem client_behaves_as_ended :
  more_permission_same_call -> inline_calls_deterministic ->
  Reach.outside_calls_within_reach ->
  forall beh,
  program_behaves (Clight.semantics2 readtwo_clight.prog) beh ->
  program_behaves (Clight.semantics2 ended_prog) beh.
Proof.
  intros Jsub det Out beh Hb.
  destruct TwoProgram.split_only as [sp |] eqn:S.
  2: { pose proof TwoProgram.split_within_reach as W. rewrite S in W. discriminate W. }
  pose proof TwoProgram.split_within_reach as W. rewrite S in W.
  cbn [option_map] in W. injection W as W.
  pose proof (proj2 (CopiesSound.copies_split_checked TwoProgram.code_shape
                  [inftrees_clight._inflate_table] readtwo_clight.prog sp S
                  (split_never_goes_wrong sp S Jsub det) W Out) beh Hb) as Hs.
  pose proof ended_prog_is_both as B. unfold TwoProgram.both in B.
  unfold TwoProgram.split_only in S. rewrite S in B. cbn [option_map] in B.
  apply (f_equal (fun o => match o with Some x => x | None => ended_prog end)) in B.
  cbv beta iota in B.
  rewrite <- B.
  apply (switches_ended_behaviour [inftrees_clight._inflate_table]); [| exact Hs].
  rewrite B. exact (ended_never_goes_wrong Jsub det).
Qed.
