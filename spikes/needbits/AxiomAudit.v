(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require Returning NoInput StoredHeader.

Print Assumptions Returning.semax_once_any.
Print Assumptions NoInput.body_inflate_no_input.
Print Assumptions StoredHeader.body_inflate_stored.
