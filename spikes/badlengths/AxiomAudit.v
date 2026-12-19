(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require WrongLengths NoStream Refused.

Print Assumptions WrongLengths.lengths_equal.
Print Assumptions WrongLengths.body_inflate_bad_lengths.
Print Assumptions NoStream.blocks_first_stored.
Print Assumptions NoStream.wrong_lengths_no_stream.
Print Assumptions Refused.refuses_sub.
Print Assumptions Refused.body_inflate_refuses.
