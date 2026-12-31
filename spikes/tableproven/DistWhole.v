(** * The client that asks for a distance table never goes wrong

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
    [proofs/lib/Executions.v], and the one of [proofs/lib/Reach.v] that
    the theorem about copies asks.

    The limits.  The statement is that the program does not get stuck.
    That [main] returns 0 is in VST's postcondition and not in this
    statement.  One program, with one list of two lengths. *)
Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors Globalenvs.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Copies CopiesSound Reach.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Import WholeDefs Ended WholeEnded.
Require dclient_clight DistProgram.
Require Import EndSwitch EndSwitchSound.
Require Import DistMain.

(** ** The whole program with its copies split and its [switch] ended *)

(** A function of the program that was given no contract. *)
Ltac vac :=
  eapply semax_func_cons_int_vacuous;
  [ reflexivity | reflexivity | LookupID | LookupB
  | repeat apply Forall_cons; try apply Forall_nil; reflexivity
  | apply compute_list_norepet_e; reflexivity
  | apply compute_list_norepet_e; reflexivity
  | unfold var_sizes_ok; repeat constructor; try (simpl; rep_lia)
  | ].

Ltac next :=
  match goal with
  | |- semax_func _ _ _ ((?id, _) :: _) _ => idtac "next:" id
  | |- semax_func _ _ _ nil _ => idtac "next: none"
  | |- ?g => idtac "next: other goal"
  end.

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

(** ** The memory the program starts in *)
Fixpoint aligned_b (p : Z) (il : list init_data) : bool :=
  match il with
  | nil => true
  | i :: rest =>
      andb (Z.eqb (p mod Genv.init_data_alignment i) 0)
           (aligned_b (p + init_data_size i) rest)
  end.

Lemma aligned_b_sound il : forall p,
  aligned_b p il = true -> Genv.init_data_list_aligned p il.
Proof.
  induction il as [| i rest IH]; simpl; intros p H; auto.
  apply andb_true_iff in H. destruct H as (A & B). split; auto.
  apply Z.eqb_eq in A. apply Z.mod_divide; auto.
  destruct i; vm_compute; intro X; discriminate X.
Qed.

Definition no_address (il : list init_data) : bool :=
  forallb (fun i => match i with Init_addrof _ _ => false | _ => true end) il.

Definition variables_start (p : Clight.program) : bool :=
  forallb (fun d : ident * globdef Clight.fundef type =>
             match snd d with
             | Gvar v => andb (aligned_b 0 (gvar_init v)) (no_address (gvar_init v))
             | Gfun _ => true
             end) (AST.prog_defs p).

Lemma starts p : variables_start p = true -> exists m, Genv.init_mem p = Some m.
Proof.
  intros H. apply Genv.init_mem_exists. intros id v Hin.
  unfold variables_start in H. rewrite forallb_forall in H.
  specialize (H _ Hin). simpl in H.
  apply andb_true_iff in H. destruct H as (A & N). split.
  - apply aligned_b_sound. exact A.
  - intros i o Hio. unfold no_address in N. rewrite forallb_forall in N.
    specialize (N _ Hio). discriminate.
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
            dclient_clight.f_main V Hm).
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** The program as written *)

Lemma split_never_goes_wrong sp :
  DistProgram.split_only = Some sp ->
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong sp.
Proof.
  intros S Jsub det.
  pose proof ended_prog_is_both as B. unfold DistProgram.both in B.
  unfold DistProgram.split_only in S. rewrite S in B. cbn [option_map] in B.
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
  never_goes_wrong dclient_clight.prog.
Proof.
  intros Jsub det Out.
  destruct DistProgram.split_only as [sp |] eqn:S.
  2: { pose proof DistProgram.split_within_reach as W. rewrite S in W. discriminate W. }
  pose proof DistProgram.split_within_reach as W. rewrite S in W.
  cbn [option_map] in W. injection W as W.
  exact (proj1 (CopiesSound.copies_split_checked DistProgram.code_shape
                  [inftrees_clight._inflate_table] dclient_clight.prog sp S
                  (split_never_goes_wrong sp S Jsub det) W Out)).
Qed.

(** And whatever it does, the program with its copies split and its
    [switch] ended does. *)
Theorem client_behaves_as_ended :
  more_permission_same_call -> inline_calls_deterministic ->
  Reach.outside_calls_within_reach ->
  forall beh,
  program_behaves (Clight.semantics2 dclient_clight.prog) beh ->
  program_behaves (Clight.semantics2 ended_prog) beh.
Proof.
  intros Jsub det Out beh Hb.
  destruct DistProgram.split_only as [sp |] eqn:S.
  2: { pose proof DistProgram.split_within_reach as W. rewrite S in W. discriminate W. }
  pose proof DistProgram.split_within_reach as W. rewrite S in W.
  cbn [option_map] in W. injection W as W.
  pose proof (proj2 (CopiesSound.copies_split_checked DistProgram.code_shape
                  [inftrees_clight._inflate_table] dclient_clight.prog sp S
                  (split_never_goes_wrong sp S Jsub det) W Out) beh Hb) as Hs.
  pose proof ended_prog_is_both as B. unfold DistProgram.both in B.
  unfold DistProgram.split_only in S. rewrite S in B. cbn [option_map] in B.
  apply (f_equal (fun o => match o with Some x => x | None => ended_prog end)) in B.
  cbv beta iota in B.
  rewrite <- B.
  apply (switches_ended_behaviour [inftrees_clight._inflate_table]); [| exact Hs].
  rewrite B. exact (ended_never_goes_wrong Jsub det).
Qed.
