(** * The client program: what its results rest on

    Every result about executions, with the assumptions it depends on
    printed.  [tools/check_axioms.py] compiles this file.  A result here
    may depend on the six axioms in [audit/allowed-axioms.txt] and also on
    the five in [audit/execution-axioms.txt], which VST's soundness theorem
    and CompCert's semantics bring in.  That file says what each is.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

From fvzlib.proofs.lib Require Soundness GuardSound ClightDeterminate
  JumpsSound Reach CopiesSound OutsideSound Declared DeclaredSound
  ReachSound ReachDeclared EraseSound TickCount EraseSteps EraseNeedsData.
From fvzlib.proofs.adler32_client Require Client Guarded ClientTicked
  ClientSteps ClientEnds.

(** The general theorems, which are about any program.  All but the
    first two are not used by this client: they are printed here so that
    [make proofs] checks what they rest on, and not only a spike. *)
Print Assumptions Soundness.verified_program_never_goes_wrong.
Print Assumptions GuardSound.guards_removed.
Print Assumptions ClightDeterminate.clight_determinate.
Print Assumptions JumpsSound.jumps_removed.
Print Assumptions JumpsSound.jumps_removed_behaviour.
Print Assumptions Reach.reachable_within_reach.
Print Assumptions CopiesSound.copies_split.
Print Assumptions CopiesSound.copies_split_behaviour.
Print Assumptions CopiesSound.copies_split_checked.

(** The theorems about outside functions, moved here from the spikes on
    2026-12-24.  This client calls no outside function and uses none of
    them. *)
Print Assumptions OutsideSound.verified_program_with_outside_calls_never_goes_wrong.
Print Assumptions Declared.tidy_reachable.
Print Assumptions DeclaredSound.verified_program_never_goes_wrong_declared.
Print Assumptions DeclaredSound.declared_one_result_of_builtins.
Print Assumptions ReachSound.verified_within_reach.
Print Assumptions ReachSound.within_reach_of_sound.
Print Assumptions ReachDeclared.verified_within_reach_declared.
Print Assumptions ReachSound.declared_reach_of_builtins.

(** The client: each function's contract, the whole program in VST's
    logic, and what follows for executions. *)
Print Assumptions Client.body_adler32_z.
Print Assumptions Client.body_adler32.
Print Assumptions Client.body_combine_internal.
Print Assumptions Client.body_adler32_combine.
Print Assumptions Client.body_adler32_combine64.
Print Assumptions Client.body_main.
Print Assumptions Client.client_verified.
Print Assumptions Client.client_never_goes_wrong.

(** The client with the guarded function, and what T0003 then gives for
    the client as written. *)
Print Assumptions Guarded.body_combine_internal_guarded_client.
Print Assumptions Guarded.guarded_verified.
Print Assumptions Guarded.guarded_never_goes_wrong.
Print Assumptions Guarded.client_tests_never_true.
Print Assumptions Guarded.remainder_operand_not_negative.

(** The client with ticks: [main] and the whole program against the
    contracts with a cost bound, what follows for executions, and the
    bound on steps by ticks spent. *)
Print Assumptions ClientTicked.ticked_body_main.
Print Assumptions ClientTicked.ticked_client_verified.
Print Assumptions ClientTicked.ticked_client_never_goes_wrong.
Print Assumptions ClientTicked.instrumented_client_never_goes_wrong.
Print Assumptions ClientSteps.ticked_client_steps_by_ticks.

(** The second theorem of T0002, that erasing the ticks keeps behavior,
    with what bounds the ticks and the steps.  They are about any
    program.  The last is the program that shows the theorem needs its
    condition about data. *)
Print Assumptions EraseSound.erasure_preserves_behavior.
Print Assumptions EraseSound.erased_never_goes_wrong.
Print Assumptions TickCount.counter_counts.
Print Assumptions EraseSteps.erased_steps_within.
Print Assumptions EraseNeedsData.first_statement_is_false.

(** The client as written: it meets the side conditions, behaves as the
    client with ticks does, ends, and within a bound on its steps. *)
Print Assumptions ClientEnds.client_can_be_instrumented.
Print Assumptions ClientEnds.client_behaves_as_ticked.
Print Assumptions ClientEnds.client_never_goes_wrong_by_ticks.
Print Assumptions ClientEnds.client_terminates.
Print Assumptions ClientEnds.client_bounded.
