(** * The client as written ends, within a bound

    The first statements about the client as clightgen gives it, with no
    tick and no counter, that come from the contracts with a cost bound.

    - [client_can_be_instrumented]: the client meets the four side
      conditions of [proofs/lib/EraseGlobals.v], by computation.
    - [client_behaves_as_ticked]: whatever the client does, the client
      with ticks and a budget of 86 does.
    - [client_terminates]: every behavior of the client is a run that
      returns.  It does not go wrong and it does not run forever.
    - [client_bounded]: no sequence of steps of the client, from its
      start, is longer than [step_limit], which is 59,945.

    How.  [ClientTicked.v] shows the client with ticks never goes wrong.
    [counter_counts] then says it spends at most 86 ticks, and
    [ClientSteps.v] that it takes at most [689 * (86 + 1) + 2] steps.  So
    it ends.  [erasure_preserves_behavior] carries its behaviors, and
    [erased_steps_within] its bound on steps, to the client as written.

    The limits.  One client, whose calls are on buffers of 9 bytes at
    most.  Steps are steps of CompCert's semantics of Clight, not
    instructions.  The bound is loose.  The two
    hypotheses about outside calls are those of every statement about
    executions here.

    The first two results need CompCert only.  The others rest on
    [ClientTicked.v], which needs VST. *)

From compcert Require Import Coqlib Maps Integers AST Ctypes Values Memory
  Events Globalenvs Smallstep Behaviors Clight Clightdefs.
From Stdlib Require Import List Lia Classical.
From fvzlib.proofs.lib Require Import Executions Soundness Ticks
  TickStatements TickBound EraseGlobals EraseSound TickCount StepCount
  EraseSteps.
From fvzlib.proofs.adler32_client Require Import client_clight ClientTicked
  ClientSteps.
Import ListNotations.

Lemma not_in_by_computation (x : ident) l :
  existsb (Pos.eqb x) l = false -> ~ In x l.
Proof.
  intros H Hin.
  assert (existsb (Pos.eqb x) l = true).
  { apply existsb_exists. exists x. split; auto. apply Pos.eqb_refl. }
  congruence.
Qed.

Definition new_in_function_b (id : ident) (f : function) : bool :=
  negb (existsb (Pos.eqb id) (var_names (fn_params f))) &&
  negb (existsb (Pos.eqb id) (var_names (fn_vars f))) &&
  negb (existsb (Pos.eqb id) (var_names (fn_temps f))) &&
  negb (stmt_uses id (fn_body f)).

Lemma new_in_function_by_computation id f :
  new_in_function_b id f = true -> new_in_function id f.
Proof.
  unfold new_in_function_b, new_in_function. intros H.
  apply andb_prop in H. destruct H as [H H4].
  apply andb_prop in H. destruct H as [H H3].
  apply andb_prop in H. destruct H as [H1 H2].
  apply negb_true_iff in H1, H2, H3, H4.
  split; [| split; [| split]]; auto using not_in_by_computation.
Qed.

Definition client_functions_list : list function :=
  [f_adler32_z; f_adler32; f_adler32_combine_; f_adler32_combine;
   f_adler32_combine64; f_main].

Lemma client_functions id f :
  In (id, Gfun (Internal f)) (Ctypes.prog_defs prog) ->
  In f client_functions_list.
Proof.
  intros Hin. change (In (id, Gfun (Internal f)) global_definitions) in Hin.
  unfold global_definitions in Hin.
  repeat (destruct Hin as [Hin | Hin];
          [first [ discriminate Hin
                 | injection Hin as <- <-;
                   unfold client_functions_list;
                   repeat first [left; reflexivity | right] ] |]).
  contradiction.
Qed.

(** The client has no global variable at all. *)
Lemma client_no_data : counter_not_in_data prog.
Proof.
  intros id v ofs Hin. change (In (id, Gvar v) global_definitions) in Hin.
  unfold global_definitions in Hin.
  repeat (destruct Hin as [Hin | Hin]; [discriminate Hin |]).
  contradiction.
Qed.

Lemma client_can_be_instrumented : can_be_instrumented prog.
Proof.
  split; [split | split; [| split]].
  - apply not_in_by_computation. vm_compute. reflexivity.
  - intros id f Hin. apply client_functions in Hin.
    assert (F : forallb (fun f => new_in_function_b _fvz_ticks f &&
                                  new_in_function_b _fvz_t f &&
                                  new_in_function_b _fvz_exhausted f)
                  client_functions_list = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in F. specialize (F _ Hin).
    apply andb_prop in F. destruct F as [F F3].
    apply andb_prop in F. destruct F as [F1 F2].
    split; [| split]; apply new_in_function_by_computation; assumption.
  - apply not_in_by_computation. vm_compute. reflexivity.
  - exact client_no_data.
  - intros id f Hin. apply client_functions in Hin.
    assert (F : forallb (fun f => TickBound.plain (fn_body f)) client_functions_list
                = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in F. exact (F _ Hin).
Qed.

(** Whatever the client as written does, the client with ticks does. *)
Theorem client_behaves_as_ticked :
  more_permission_same_call -> inline_calls_deterministic ->
  forall beh,
    program_behaves (semantics2 prog) beh ->
    program_behaves (semantics2 (instrument_program (Int64.repr 86) prog)) beh.
Proof.
  intros A B. apply erasure_preserves_behavior.
  - exact client_can_be_instrumented.
  - apply instrumented_client_never_goes_wrong; assumption.
Qed.

(** The client as written never goes wrong, by way of the ticks. *)
Theorem client_never_goes_wrong_by_ticks :
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong prog.
Proof.
  intros A B. eapply erased_never_goes_wrong.
  - exact client_can_be_instrumented.
  - apply (instrumented_client_never_goes_wrong A B).
Qed.

(** ** What follows for the client as written *)

Section END.
Hypothesis Jsub : more_permission_same_call.
Hypothesis det : inline_calls_deterministic.

(** No execution of the client with ticks is longer than this. *)
Definition step_limit : nat := 689 * 87 + 2.

Lemma ticked_client_bounded s0 :
  initial_state ticked_prog s0 -> forall n c s,
  run (globalenv ticked_prog) (function_entry2 (globalenv ticked_prog))
      s0 n c s ->
  (n <= step_limit)%nat.
Proof.
  intros Hi n c s Hrun.
  assert (Hc : Z.of_nat c <= 86).
  { pose proof (counter_counts budget prog client_can_be_instrumented
                  s0 n c s) as C.
    rewrite <- ticked_prog_is in C. specialize (C Hi Hrun).
    assert (E : Int64.unsigned budget = 86) by reflexivity.
    rewrite E in C. exact C. }
  destruct (initial_is_call _ _ Hi) as (b & fd & m & -> & Hfd).
  pose proof (ticked_client_steps_by_ticks _ _ _ _ _ _ _ Hfd Hrun) as Hn.
  unfold step_limit. lia.
Qed.

(** The client with ticks ends, whatever happens. *)
Lemma ticked_client_terminates :
  forall beh, program_behaves (semantics2 ticked_prog) beh ->
  exists t r, beh = Terminates t r.
Proof.
  apply (bounded_program_terminates ticked_prog step_limit).
  - exact ticked_client_bounded.
  - exact (ticked_client_never_goes_wrong Jsub det).
Qed.

(** The client as clightgen gives it, with no tick and no counter, ends:
    every behavior it has is a run that returns. *)
Theorem client_terminates :
  forall beh, program_behaves (semantics2 prog) beh ->
  exists t r, beh = Terminates t r.
Proof.
  intros beh H. apply ticked_client_terminates.
  rewrite ticked_prog_is. apply erasure_preserves_behavior.
  - exact client_can_be_instrumented.
  - rewrite <- ticked_prog_is. exact (ticked_client_never_goes_wrong Jsub det).
  - exact H.
Qed.

(** And it takes no more steps than the client with ticks can: no
    sequence of its steps from the start is longer than the limit. *)
Theorem client_bounded s0 k s :
  initial_state prog s0 -> nsteps (globalenv prog) k s0 s ->
  (k <= step_limit)%nat.
Proof.
  intros I NS.
  assert (N : never_goes_wrong (instrument_program budget prog)).
  { rewrite <- ticked_prog_is. exact (ticked_client_never_goes_wrong Jsub det). }
  destruct (erased_steps_within budget prog client_can_be_instrumented N
              s0 k s I NS) as (t0 & n & ts & TI & TNS & LE).
  rewrite <- ticked_prog_is in TI, TNS.
  destruct (nsteps_run _ _ _ _ TNS) as (c & RUN).
  pose proof (ticked_client_bounded _ TI _ _ _ RUN). lia.
Qed.

End END.
