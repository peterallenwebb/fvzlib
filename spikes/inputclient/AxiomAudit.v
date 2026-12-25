(** * A client that takes its input from outside: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    three hypotheses of the statements about executions are in the
    statements of [InputEnds.v], and are not listed here.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require OneValue NextModel InputTicked InputProg InputSafe InputBytes
  InputEnds NextCanHold.

(** What one call of an outside function can bring in. *)
Print Assumptions OneValue.one_value_per_call.

(** What is assumed of [next], from the bytes of memory to VST's words. *)
Print Assumptions NextModel.model_next_meets.

(** The program with ticks, in VST's logic. *)
Print Assumptions InputTicked.ticked_prog_is.
Print Assumptions InputTicked.ticked_body_take.
Print Assumptions InputTicked.ticked_body_main.
Print Assumptions InputProg.fed_ticked_verified.

(** The program with ticks never goes wrong. *)
Print Assumptions InputSafe.ticked_fed_never_goes_wrong.
Print Assumptions InputSafe.ticked_fed_never_goes_wrong_declared.
Print Assumptions InputBytes.fed_outside_from_bytes.
Print Assumptions InputBytes.ticked_fed_never_goes_wrong_bytes.

(** The program as written ends, within a bound. *)
Print Assumptions InputEnds.fed_can_be_instrumented.
Print Assumptions InputEnds.ticked_fed_steps_by_ticks.
Print Assumptions InputEnds.fed_terminates.
Print Assumptions InputEnds.fed_bounded.

(** The hypothesis about [next] can hold, by a relation that reads. *)
Print Assumptions NextCanHold.next_sem_ok.
Print Assumptions NextCanHold.next_sem_behaves.
Print Assumptions NextCanHold.next_sem_reads.
Print Assumptions NextCanHold.a_semantics_exists.
