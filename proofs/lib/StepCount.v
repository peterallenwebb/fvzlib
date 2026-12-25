(** * Counting steps

    - [nsteps ge n s s']: there are exactly [n] steps from [s] to [s'].
    - [nsteps_run]: every such sequence is a [run] of
      [TickStatements.v], with some count of ticks.
    - [bounded_program_terminates]: a program that never goes wrong, and
      none of whose executions from the start is longer than a bound,
      has only behaviors that end.  It cannot run forever, since a run
      forever has sequences of steps of every length.

    The semantics is the one in which parameters are temporaries.

    Needs CompCert only. *)

From compcert Require Import Coqlib Integers AST Ctypes Values Memory Events
  Globalenvs Smallstep Behaviors Clight.
From Stdlib Require Import List Lia Classical.
From fvzlib.proofs.lib Require Import Executions Ticks TickStatements TickBound.
Import ListNotations.

(** ** Counting steps *)

Section STEPS.
Variable ge : genv.

Inductive nsteps : nat -> state -> state -> Prop :=
| nsteps_O s : nsteps 0 s s
| nsteps_S s t s1 n s2 :
    step2 ge s t s1 -> nsteps n s1 s2 -> nsteps (S n) s s2.

Lemma nsteps_app n s s1 :
  nsteps n s s1 -> forall m s2, nsteps m s1 s2 -> nsteps (n + m) s s2.
Proof.
  induction 1; simpl; intros; auto. econstructor; eauto.
Qed.

Lemma star_nsteps s t s' :
  star step2 ge s t s' -> exists n, nsteps n s s'.
Proof.
  induction 1.
  - exists 0%nat. constructor.
  - destruct IHstar as (n & Hn). exists (S n). econstructor; eauto.
Qed.

Lemma star_nsteps_pos s t s' :
  star step2 ge s t s' -> t <> E0 -> exists n, nsteps (S n) s s'.
Proof.
  intros H Ht. inv H; [congruence |].
  match goal with H : star _ _ _ _ _ |- _ =>
    destruct (star_nsteps _ _ _ H) as (n & Hn) end.
  exists n. econstructor; eauto.
Qed.

Lemma silent_nsteps n :
  forall s, forever_silent step2 ge s -> exists s', nsteps n s s'.
Proof.
  induction n; intros s H.
  - exists s. constructor.
  - inv H.
    match goal with H : forever_silent _ _ _ |- _ =>
      destruct (IHn _ H) as (s' & Hs') end.
    exists s'. econstructor; eauto.
Qed.

Lemma reactive_nsteps n :
  forall s T, forever_reactive step2 ge s T ->
  exists m s', (n <= m)%nat /\ nsteps m s s'.
Proof.
  induction n; intros s T H.
  - exists 0%nat, s. split; [lia | constructor].
  - inv H.
    match goal with H : forever_reactive _ _ _ _ |- _ =>
      destruct (IHn _ _ H) as (m & s' & Hm & Hs') end.
    match goal with H : star _ _ _ _ _, N : _ <> E0 |- _ =>
      destruct (star_nsteps_pos _ _ _ H N) as (k & Hk) end.
    exists (S k + m)%nat, s'. split; [lia |].
    eapply nsteps_app; eauto.
Qed.

(** Every sequence of steps is a [run], with some count of ticks. *)
Lemma nsteps_run n s s' :
  nsteps n s s' -> exists c, run ge (function_entry2 ge) s n c s'.
Proof.
  induction 1.
  - exists 0%nat. constructor.
  - destruct IHnsteps as (c & Hc).
    destruct (classic (spending s)).
    + exists (S c). eapply run_spend; eauto.
    + exists c. eapply run_other; eauto.
Qed.

End STEPS.

(** ** A program whose executions are bounded ends *)

Lemma bounded_program_terminates (p : Clight.program) (B : nat) :
  (forall s0, initial_state p s0 -> forall n c s,
     run (globalenv p) (function_entry2 (globalenv p)) s0 n c s ->
     (n <= B)%nat) ->
  never_goes_wrong p ->
  forall beh, program_behaves (semantics2 p) beh ->
  exists t r, beh = Terminates t r.
Proof.
  intros Hb N beh H. pose proof (N beh H) as NW.
  destruct H as [s0 beh Hi Hs | Hnone]; [| simpl in NW; contradiction].
  simpl in Hi. specialize (Hb _ Hi).
  destruct Hs as [t s' r Hstar Hfin | t s' Hstar Hf | T Hf | t s' Hstar Hno Hnf].
  - eauto.
  - exfalso. simpl in Hstar, Hf.
    destruct (star_nsteps _ _ _ _ Hstar) as (k & Hk).
    destruct (silent_nsteps _ (S B) _ Hf) as (s2 & H2).
    pose proof (nsteps_app _ _ _ _ Hk _ _ H2) as Hall.
    destruct (nsteps_run _ _ _ _ Hall) as (c & Hc).
    specialize (Hb _ _ _ Hc). lia.
  - exfalso. simpl in Hf.
    destruct (reactive_nsteps _ (S B) _ _ Hf) as (m & s2 & Hm & H2).
    destruct (nsteps_run _ _ _ _ H2) as (c & Hc).
    specialize (Hb _ _ _ Hc). lia.
  - simpl in NW. contradiction.
Qed.

Lemma initial_is_call (p : Clight.program) s0 :
  initial_state p s0 ->
  exists b fd m, s0 = Callstate fd nil Kstop m /\
                 Genv.find_funct_ptr (globalenv p) b = Some fd.
Proof.
  intros H. inv H. eauto.
Qed.

Lemma nsteps_star (ge : genv) n s s' :
  nsteps ge n s s' -> exists t, star step2 ge s t s'.
Proof.
  induction 1 as [s | s t s1 n s2 ST NS (t' & IH)].
  - exists E0. apply star_refl.
  - exists (t ** t'). eapply star_step; eauto.
Qed.
