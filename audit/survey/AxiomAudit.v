(** What the results of the survey rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require Semantics Probe Unions.

(* what CompCert's semantics gives *)
Print Assumptions Semantics.pointer_as_number_is_the_pointer.
Print Assumptions Semantics.pointer_masked_has_no_value.
Print Assumptions Semantics.pointers_apart_have_no_order.
Print Assumptions Semantics.pointers_apart_have_no_difference.
Print Assumptions Semantics.null_minus_null_has_no_value.
Print Assumptions Semantics.unset_plus_zero_has_no_value.

(* the probes *)
Print Assumptions Probe.body_same_member.
Print Assumptions Probe.no_value_is_no_number.
Print Assumptions Probe.by_either_member.
Print Assumptions Probe.body_other_member.
Print Assumptions Probe.table_by_either_member.
Print Assumptions Probe.body_in_a_table.

(* the rule for zlib's own unions *)
Print Assumptions Unions.entry_by_either_member.
Print Assumptions Unions.tree_by_either_member.
Print Assumptions Unions.alike_upd.
