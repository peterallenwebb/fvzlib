(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require LoopsMade FastLink.

Print Assumptions LoopsMade.outer_first_refused.
Print Assumptions LoopsMade.inner_first_ok.
Print Assumptions LoopsMade.then_outer_ok.
Print Assumptions LoopsMade.made_dist.
Print Assumptions LoopsMade.made_loops.
Print Assumptions LoopsMade.fast_after.
Print Assumptions LoopsMade.fast_no_jump.
Print Assumptions LoopsMade.flags_are_fresh.
Print Assumptions FastLink.loops_accepted.
Print Assumptions FastLink.body_inflate_fast_link.
