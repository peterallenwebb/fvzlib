(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require AnyWindow AnyWindow15 AnyWindowRuns Taken.

Print Assumptions AnyWindow15.check_part_alike.
Print Assumptions AnyWindow15.data_part_alike.
Print Assumptions AnyWindow15.id_part_alike.
Print Assumptions AnyWindow15.head_part_alike.
Print Assumptions AnyWindow15.wrapped_alike.
Print Assumptions AnyWindow15.tied_start.
Print Assumptions AnyWindow15.data_tied.
Print Assumptions AnyWindow15.call_tied.
Print Assumptions AnyWindow15.start_tied.
Print Assumptions AnyWindow15.data_so_far_tied.
Print Assumptions AnyWindow15.adler_tied.
Print Assumptions AnyWindow15.before_check_tied.
Print Assumptions AnyWindow15.wants_window_tied.
Print Assumptions AnyWindow15.step_tied.
Print Assumptions AnyWindow15.any_call_15.
Print Assumptions AnyWindow15.run_any_15.
Print Assumptions AnyWindow15.run_any_15_from_start.
Print Assumptions AnyWindowRuns.header_larger_refused.
Print Assumptions AnyWindowRuns.header_own_window.
Print Assumptions AnyWindowRuns.header_smaller_window_asked_15.
Print Assumptions AnyWindowRuns.f1_paused_at_256_ends.
Print Assumptions AnyWindowRuns.f1_paused_at_257_refused.
Print Assumptions AnyWindowRuns.f1_paused_at_257_window_512.
Print Assumptions Taken.taken_decided.
Print Assumptions Taken.the_window_is_one_zlib_makes.
Print Assumptions Taken.the_window_is_the_one_asked_for.
