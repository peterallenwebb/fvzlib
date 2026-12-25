(** * The program as written takes no more steps than the one with ticks

    [erased_steps_within]: take a program that can be instrumented, whose
    form with ticks never goes wrong.  Every sequence of steps of the
    program as written, from its start, is matched by a sequence at
    least as long of the program with ticks, from its start.  So a bound
    on the steps of the program with ticks is a bound on the steps of
    the program as written.

    How.  [EraseSound.v] shows that a step of the program with ticks is
    one step of the program as written or none.  Here that is turned
    round by hand, with the steps counted.  The program with ticks never
    goes wrong, so it has a next step.  The program as written is
    determinate, so the step it takes is the matching one, once the
    outside world has given the program with ticks the same answer.

    Needs CompCert only. *)

From compcert Require Import Coqlib Maps Integers AST Ctypes Values Memory
  Events Globalenvs Smallstep Behaviors Clight Clightdefs.
From Stdlib Require Import List Lia Classical Wf_nat.
From fvzlib.proofs.lib Require Import Executions Ticks TickStatements
  TickBound ClightDeterminate.
From fvzlib.proofs.lib Require Import EraseGlobals EraseExprs EraseFrames EraseSound StepCount.

Section BACK.

Variable budget : int64.
Variable p : Clight.program.

Hypothesis fresh : ~ In _fvz_ticks (map fst (Ctypes.prog_defs p)).
Hypothesis private : ~ In _fvz_ticks (Ctypes.prog_public p).
Hypothesis no_address : counter_not_in_data p.
Hypothesis funs_ok :
  forall id f, In (id, Gfun (Internal f)) (Ctypes.prog_defs p) -> fun_ok f.

Let tp : Clight.program := instrument_program budget p.
Let ge : genv := Clight.globalenv tp.
Let oge : genv := Clight.globalenv p.

Hypothesis safe_tp : never_goes_wrong tp.

Lemma one_or_none S1 t S1' n S2 :
  step2 ge S1 t S1' -> match_states budget p n S1 S2 ->
  exists n' S2',
    (step2 oge S2 t S2' \/ (S2' = S2 /\ t = E0 /\ (n' < n)%nat)) /\
    match_states budget p n' S1' S2'.
Proof.
  intros ST MS. exploit (step_sim budget p); eauto.
  intros (n' & S2' & _ & A & B). eauto.
Qed.

Lemma traces_match t1 t2 :
  match_traces (symbolenv (semantics2 p)) t1 t2 ->
  match_traces (symbolenv (semantics2 tp)) t1 t2.
Proof.
  apply match_traces_preserved. intros id. simpl. symmetry.
  apply public_same; assumption.
Qed.

(** One step of the program as written is matched by one or more steps of
    the program with ticks. *)
Lemma back_one :
  forall i S1 S2 t S2a,
    match_states budget p i S1 S2 -> reachable tp S1 -> step2 oge S2 t S2a ->
    exists m S1a i',
      nsteps ge (S m) S1 S1a /\ match_states budget p i' S1a S2a.
Proof.
  induction i as [i IH] using lt_wf_ind. intros S1 S2 t S2a MS R ST.
  destruct (reachable_safe tp S1 safe_tp R S1 (star_refl _ _ _))
    as [(r & F) | (t1 & S1b & ST1)].
  - exfalso.
    eapply (sd_final_nostep (clight_determinate p));
      [eapply final_sim; eauto | exact ST].
  - assert (R1 : forall tx S1x, step2 ge S1 tx S1x -> reachable tp S1x).
    { intros tx S1x X. eapply reachable_step; [exact R |].
      apply star_one. exact X. }
    destruct (one_or_none _ _ _ _ _ ST1 MS)
      as (n' & S2b & [ST2 | (E1 & E2 & LT)] & MS1).
    + destruct (sd_determ (clight_determinate p) _ _ _ _ _ ST2 ST) as [MT EQ].
      destruct (classic (t1 = t)) as [E | NE].
      * rewrite (EQ E) in MS1. exists 0%nat, S1b, n'.
        split; [econstructor; [exact ST1 | constructor] | exact MS1].
      * assert (X : exists S1c, step2 ge S1 t S1c).
        { eapply (sr_receptive (clight_receptive tp));
            [exact ST1 | exact (traces_match _ _ MT)]. }
        destruct X as (S1c & ST1c).
        destruct (one_or_none _ _ _ _ _ ST1c MS)
          as (n'' & S2c & [ST2c | (E1 & E2 & LT)] & MS1c).
        -- destruct (sd_determ (clight_determinate p) _ _ _ _ _ ST2c ST)
             as [_ EQ'].
           rewrite (EQ' eq_refl) in MS1c. exists 0%nat, S1c, n''.
           split; [econstructor; [exact ST1c | constructor] | exact MS1c].
        -- subst S2c.
           destruct (IH _ LT _ _ _ _ MS1c (R1 _ _ ST1c) ST)
             as (m & S1a & i' & NS & MSa).
           exists (S m), S1a, i'.
           split; [econstructor; [exact ST1c | exact NS] | exact MSa].
    + subst S2b.
      destruct (IH _ LT _ _ _ _ MS1 (R1 _ _ ST1) ST)
        as (m & S1a & i' & NS & MSa).
      exists (S m), S1a, i'.
      split; [econstructor; [exact ST1 | exact NS] | exact MSa].
Qed.

Lemma back_steps k S2 S2' :
  nsteps oge k S2 S2' ->
  forall i S1, match_states budget p i S1 S2 -> reachable tp S1 ->
  exists n S1', nsteps ge n S1 S1' /\ (k <= n)%nat.
Proof.
  induction 1 as [s | s t s1 k s2 ST NS IH]; intros i S1 MS R.
  - exists 0%nat, S1. split; [constructor | lia].
  - destruct (back_one _ _ _ _ _ MS R ST) as (m & S1a & i' & NS1 & MSa).
    assert (Ra : reachable tp S1a).
    { destruct (nsteps_star _ _ _ _ NS1) as (tt & SS).
      eapply reachable_step; [exact R | exact SS]. }
    destruct (IH _ _ MSa Ra) as (n & S1' & NS2 & LE).
    exists (S m + n)%nat, S1'.
    split; [eapply nsteps_app; eauto | lia].
Qed.

Theorem steps_within s0' k s' :
  initial_state p s0' -> nsteps oge k s0' s' ->
  exists s0 n s, initial_state tp s0 /\ nsteps ge n s0 s /\ (k <= n)%nat.
Proof.
  intros I' NS.
  destruct (classic (exists s0, initial_state tp s0)) as [(s0 & I) | No].
  - exploit (initial_sim budget p); eauto. intros (S2 & I2 & MS).
    assert (E : S2 = s0')
      by (eapply (sd_initial_determ (clight_determinate p)); eauto).
    subst S2.
    destruct (back_steps _ _ _ NS _ _ MS) as (n & s & NS' & LE).
    { exists s0, E0. split; [exact I | apply star_refl]. }
    exists s0, n, s. auto.
  - exfalso. apply (safe_tp (Goes_wrong E0)).
    apply program_goes_initially_wrong. intros s I. apply No. eauto.
Qed.

End BACK.

(** For a program that can be instrumented and whose form with ticks
    never goes wrong: any sequence of steps of the program as written,
    from its start, is no longer than some sequence of steps of the
    program with ticks, from its start. *)
Theorem erased_steps_within budget p :
  can_be_instrumented p ->
  never_goes_wrong (instrument_program budget p) ->
  forall s0' k s',
    initial_state p s0' -> nsteps (globalenv p) k s0' s' ->
    exists s0 n s,
      initial_state (instrument_program budget p) s0 /\
      nsteps (globalenv (instrument_program budget p)) n s0 s /\ (k <= n)%nat.
Proof.
  intros C N. pose proof (instrumentable_functions p C) as Fok.
  destruct C as ((Fresh & New) & Priv & NoAddr & NoJ).
  apply steps_within; auto.
Qed.
