(** * The removal of jumps: what its results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

From fvzlib.proofs.lib Require ClightDeterminate JumpsSound.
Require Join Real Wrong.

(** The foundations, which are about any program. *)
Print Assumptions ClightDeterminate.clight_determinate.
Print Assumptions ClightDeterminate.clight_receptive.
Print Assumptions JumpsSound.jumps_forward.
Print Assumptions JumpsSound.jumps_removed.
Print Assumptions JumpsSound.jumps_removed_behaviour.

(** The small program: each function without its jumps, the whole of it
    in VST's logic, and what follows for the program as written. *)
Print Assumptions Join.removed_prog_is_the_removal.
Print Assumptions Join.body_count_down.
Print Assumptions Join.body_meet.
Print Assumptions Join.body_main.
Print Assumptions Join.removed_verified.
Print Assumptions Join.removed_never_goes_wrong.
Print Assumptions Join.written_never_goes_wrong.
Print Assumptions Join.written_behaves_as_removed.

(** The real functions. *)
Print Assumptions Real.inflate_is_removed.
Print Assumptions Real.inflate_checks.
Print Assumptions Real.inflate_unit.
Print Assumptions Real.inflate_in_unit.
Print Assumptions Real.back_is_removed.
Print Assumptions Real.back_checks.
Print Assumptions Real.fast_refused.

(** The functions that must be refused. *)
Print Assumptions Wrong.good_accepted.
Print Assumptions Wrong.leaves_refused.
Print Assumptions Wrong.runs_on_refused.
Print Assumptions Wrong.twice_refused.
Print Assumptions Wrong.another_refused.
