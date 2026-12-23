(** * Drafts of the contracts for init: what the computed facts rest on

    The contracts of this spike are statements with no proof, and
    nothing is printed for them.  Three facts are computed, and
    [tools/check_axioms.py] compiles this file to show what they depend
    on, with the three that the copy of [Whole.v] computes for this
    client.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Whole InitContracts InitClient.

(** The client is zlib's [inflate.c], and the two transformations give
    the function the contracts are about. *)
Print Assumptions Whole.inflate_same.
Print Assumptions Whole.both_apply.
Print Assumptions Whole.inflate_is_split.
Print Assumptions InitClient.split_prog_is_both.

(** The fields of the state and the gaps between them. *)
Print Assumptions InitContracts.state_fields_are.
Print Assumptions InitContracts.state_gaps_are.
