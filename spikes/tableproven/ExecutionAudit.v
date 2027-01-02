(** * [inflate_table], proven of zlib's C: the results about executions

    The four statements about how the client's whole program runs, with
    the assumptions each depends on printed.  [tools/check_axioms.py],
    given [--complete], compiles this file too, and allows these results
    the five axioms in [audit/execution-axioms.txt] as well as the six in
    [audit/allowed-axioms.txt].  Every other result of the spike is in
    [AxiomAudit.v], and is allowed the six alone.

    They go through VST's soundness theorem and through CompCert's
    semantics, which bring in the five.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    two about external calls that [proofs/lib/Soundness.v] takes, and
    the one about their reach that [proofs/lib/Reach.v] takes, are in
    the statements of these theorems and are not listed here.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require DistWhole.

Print Assumptions DistWhole.ended_never_goes_wrong.
Print Assumptions DistWhole.split_never_goes_wrong.
Print Assumptions DistWhole.client_never_goes_wrong.
Print Assumptions DistWhole.client_behaves_as_ended.
