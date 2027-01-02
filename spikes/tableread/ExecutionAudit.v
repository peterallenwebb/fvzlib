(** What the statements about how the two clients run rest on.
    [tools/check_axioms.py], given [--complete], compiles this file too,
    and requires each axiom printed here to be in
    [audit/allowed-axioms.txt] or in [audit/execution-axioms.txt].  Every
    other result of the spike is in [AxiomAudit.v], and is held to the
    first list alone. *)

Require OneWhole TwoWhole.

Print Assumptions OneWhole.ended_never_goes_wrong.
Print Assumptions OneWhole.split_never_goes_wrong.
Print Assumptions OneWhole.client_never_goes_wrong.
Print Assumptions OneWhole.client_behaves_as_ended.
Print Assumptions TwoWhole.ended_never_goes_wrong.
Print Assumptions TwoWhole.split_never_goes_wrong.
Print Assumptions TwoWhole.client_never_goes_wrong.
Print Assumptions TwoWhole.client_behaves_as_ended.
