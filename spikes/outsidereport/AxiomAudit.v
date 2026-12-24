(** * A program that reports: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    hypothesis that the outside functions meet their contracts, and the
    two hypotheses about events, are in the statements of the theorems
    of [Carried.v] and [Seen.v], and are not listed here.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Contracts Assumed ArrayLoaded Carried Seen SeenCanHold.
From fvzlib.proofs.lib Require Declared ReachSound.

(** The small program in VST's logic. *)
Print Assumptions Contracts.body_main.
Print Assumptions Assumed.assumed_verified.

(** Every state a verified program reaches is safe, and tidy. *)
Print Assumptions Declared.tidy_reachable.
Print Assumptions ReachSound.initial_osafe.
Print Assumptions ReachSound.reachable_osafe.

(** From VST's array of bytes to CompCert's memory. *)
Print Assumptions ArrayLoaded.array_in_memory.
Print Assumptions ArrayLoaded.zero_bytes.

(** The two statements about executions. *)
Print Assumptions Carried.report_starts.
Print Assumptions Carried.report_program_never_goes_wrong.
Print Assumptions Carried.safe_report_call.
Print Assumptions Carried.report_reachable_osafe.
Print Assumptions Carried.reported_bytes.

(** What is seen from outside. *)
Print Assumptions Seen.declared_inline_quiet.
Print Assumptions Seen.four_are_not_builtins.
Print Assumptions Seen.pre_which.
Print Assumptions Seen.step_seen.
Print Assumptions Seen.seen_reports.
Print Assumptions Seen.seen_in_behaviours.

(** The hypothesis about what [report] emits can hold. *)
Print Assumptions SeenCanHold.report_sem_ok.
Print Assumptions SeenCanHold.report_sem_emits.
Print Assumptions SeenCanHold.first_form_contradicts.
