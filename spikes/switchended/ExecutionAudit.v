(** * A [break] at the end of a [switch]: the results about executions

    The results of the spike that are about how a program runs, with the
    assumptions each depends on printed.  [tools/check_axioms.py],
    given [--complete], compiles this file too, and allows these results
    the five axioms in [audit/execution-axioms.txt] as well as the six in
    [audit/allowed-axioms.txt].  Every other result of the spike is in
    [AxiomAudit.v], and is allowed the six alone.

    The simulation and its theorems go through CompCert's semantics of
    an external call, which brings in two of the five.  The statements
    about [last.c] go through VST's soundness theorem too, which brings
    in the other three.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    two hypotheses about external calls that [proofs/lib/Soundness.v]
    takes are in the statements of the three theorems about [last.c],
    and are not listed here.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require EndSwitch EndSwitchSound Join.

(** The simulation. *)
Print Assumptions EndSwitchSound.external_call'.
Print Assumptions EndSwitchSound.step_sim.
Print Assumptions EndSwitchSound.end_forward.
Print Assumptions EndSwitchSound.end_backward.

(** The theorems. *)
Print Assumptions EndSwitchSound.switches_ended_behaviour.
Print Assumptions EndSwitchSound.switches_ended.
Print Assumptions EndSwitchSound.same_behaviours_if_ended_safe.

(** The small program. *)
Print Assumptions Join.ended_never_goes_wrong.
Print Assumptions Join.written_never_goes_wrong.
Print Assumptions Join.written_behaves_as_ended.
