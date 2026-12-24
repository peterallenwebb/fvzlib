(** * The client program as written never goes wrong

    From VST's statement about the program with its jumps removed and
    its copies split, to the program as clightgen gives it, with
    [inflate.c] as zlib compiles it.

    - [split_never_goes_wrong]: by the theorem of [spikes/outsidecall]
      for a verified program that calls outside functions.
    - [client_never_goes_wrong]: back through the split of structure
      copies and then the removal of jumps, by the two theorems of
      [proofs/lib].

    The hypotheses, all in the statement.  The two about external calls
    that [proofs/lib/Soundness.v] takes.  [outside_functions_meet]: the
    outside functions meet the contracts they were given, which for this
    program asks something of [memcpy] alone, since no other contract
    can be used.  And [outside_calls_within_reach]: no outside function
    makes a block larger than a pointer can reach.

    The limits.  The statement is that the program does not get stuck.
    What [inflate] writes is in VST's postcondition and not in this
    statement.  One program, with one stream of seven bytes. *)
Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors Globalenvs.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Jumps JumpsSound Copies CopiesSound Reach.
Require client_clight Whole.
Require Import Client ClientMain ClientWhole.
From fvzlib.proofs.lib Require Import OutsideSound.
#[local] Existing Instance ClientWhole.Espec.

(** ** The memory the program starts in

    The program has variables: the messages of inflate.c and one table.
    Each is checked to be laid out as CompCert asks, and to hold no
    address. *)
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

Lemma split_starts : exists m, Genv.init_mem split_prog = Some m.
Proof. apply starts. vm_compute. reflexivity. Qed.

(** ** The program with its jumps removed and its copies split *)
Theorem split_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  outside_functions_meet split_prog ->
  never_goes_wrong split_prog.
Proof.
  intros Jsub det Meet. destruct split_starts as (m0 & Hm).
  pose proof whole_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_with_outside_calls_never_goes_wrong Jsub det
            split_prog _ _ m0 client_clight.f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog split_prog) Gwhole); [| exact P].
    intros. contradiction.
  - exact Meet.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** The program as written *)
Theorem client_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  outside_functions_meet split_prog ->
  Reach.outside_calls_within_reach ->
  never_goes_wrong client_clight.prog.
Proof.
  intros Jsub det Meet Out.
  pose proof split_prog_is_both as B. unfold Whole.both in B.
  destruct (Jumps.remove_jumps_program
              [(inflate_clight._inflate, inflate_clight._inf_leave)]
              client_clight.prog) as [tp1 |] eqn:J; [| discriminate].
  eapply JumpsSound.jumps_removed; [exact J |].
  refine (proj1 (CopiesSound.copies_split_checked Whole.code_shape
                   [inflate_clight._inflate] tp1 split_prog B
                   (split_never_goes_wrong Jsub det Meet) _ Out)).
  vm_compute. reflexivity.
Qed.

(** And whatever it does, the program with its jumps removed and its
    copies split does. *)
Theorem client_behaves_as_split :
  more_permission_same_call -> inline_calls_deterministic ->
  outside_functions_meet split_prog ->
  Reach.outside_calls_within_reach ->
  forall beh,
  program_behaves (Clight.semantics2 client_clight.prog) beh ->
  program_behaves (Clight.semantics2 split_prog) beh.
Proof.
  intros Jsub det Meet Out beh Hb.
  pose proof split_prog_is_both as B. unfold Whole.both in B.
  destruct (Jumps.remove_jumps_program
              [(inflate_clight._inflate, inflate_clight._inf_leave)]
              client_clight.prog) as [tp1 |] eqn:J; [| discriminate].
  assert (W : Reach.variables_within_reach split_prog = true)
    by (vm_compute; reflexivity).
  destruct (CopiesSound.copies_split_checked Whole.code_shape
              [inflate_clight._inflate] tp1 split_prog B
              (split_never_goes_wrong Jsub det Meet) W Out) as (N1 & Beh1).
  apply Beh1. eapply JumpsSound.jumps_removed_behaviour; eassumption.
Qed.
