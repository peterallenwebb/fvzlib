(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require Steps Contracts EndState LastBlock.

Print Assumptions Steps.semax_once.
Print Assumptions Contracts.body_inflateStateCheck.
Print Assumptions EndState.body_inflate_done.
Print Assumptions LastBlock.body_inflate_last.
