(** * The split of structure copies: what its results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    hypothesis that no outside function makes a block larger than a
    pointer can reach is in the statements of
    [CopiesSound.copies_split_checked] and of the two theorems about
    [copy.c], and is not listed here.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

From fvzlib.proofs.lib Require Reach CopiesSound.
Require Join Real.

(** The foundations, which are about any program. *)
Print Assumptions Reach.reachable_within_reach.
Print Assumptions CopiesSound.three_stores_are_a_copy.
Print Assumptions CopiesSound.split_backward.
Print Assumptions CopiesSound.copies_split.
Print Assumptions CopiesSound.copies_split_behaviour.
Print Assumptions CopiesSound.copies_split_checked.

(** The small program: each function with its copies split, the whole of
    it in VST's logic, and what follows for the program as written. *)
Print Assumptions Join.pass_is_split.
Print Assumptions Join.split_prog_is_the_split.
Print Assumptions Join.split_prog_small.
Print Assumptions Join.body_pass.
Print Assumptions Join.body_main.
Print Assumptions Join.split_verified.
Print Assumptions Join.split_never_goes_wrong.
Print Assumptions Join.written_never_goes_wrong.
Print Assumptions Join.written_behaves_as_split.

(** The real functions. *)
Print Assumptions Real.shape_holds.
Print Assumptions Real.inflate_checks.
Print Assumptions Real.back_checks.
Print Assumptions Real.table_checks.
Print Assumptions Real.inflate_is_split.
Print Assumptions Real.back_is_split.
Print Assumptions Real.table_is_split.
Print Assumptions Real.both_apply.
