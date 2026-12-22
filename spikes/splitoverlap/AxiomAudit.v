(** * The split and an overlapping copy: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    only on the six axioms in [audit/allowed-axioms.txt].

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Overlap Wrap Shapes.

(** The example. *)
Print Assumptions Overlap.copy_needs_apart.
Print Assumptions Overlap.side_conditions.
Print Assumptions Overlap.split_body.
Print Assumptions Overlap.such_a_state.
Print Assumptions Overlap.copy_is_stuck.
Print Assumptions Overlap.split_runs.

(** The second example: fields that wrap round. *)
Print Assumptions Wrap.such_a_wrapped_state.
Print Assumptions Wrap.wrapped_copy_is_stuck.
Print Assumptions Wrap.wrapped_split_runs.

(** What a variable of the function on one side gives. *)
Print Assumptions Overlap.only_four_bytes.
Print Assumptions Overlap.loads_reach.
Print Assumptions Overlap.local_destination_is_apart.

(** The eighteen copies of zlib. *)
Print Assumptions Shapes.table_copies.
Print Assumptions Shapes.inflate_copies.
Print Assumptions Shapes.back_copies.
Print Assumptions Shapes.every_copy_has_a_local_side.
Print Assumptions Shapes.locals_are_structures.
Print Assumptions Shapes.locals_are_not_named_otherwise.
Print Assumptions Shapes.bare_counts.
