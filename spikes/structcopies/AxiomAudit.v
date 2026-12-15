(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require SplitMade SplitStart TableZero.

Print Assumptions SplitMade.carriers_are_members.
Print Assumptions SplitMade.code_has_no_padding.
Print Assumptions SplitMade.temps_are_fresh.
Print Assumptions SplitMade.made_table.
Print Assumptions SplitMade.made_inflate_split.
Print Assumptions SplitMade.made_back_split.
Print Assumptions SplitMade.undefined_is_not_stored.
Print Assumptions SplitStart.split_accepted.
Print Assumptions TableZero.body_inflate_table_zero.
