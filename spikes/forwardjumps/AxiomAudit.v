(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt].

    There is no proof of a C function's contract here.  The results are
    statements that Rocq computes, and one lemma about the two side
    conditions. *)

Require Leave Made Census.

Print Assumptions Leave.straight_closed.
Print Assumptions Made.strict_refuses_inflate.
Print Assumptions Made.why_refused.
Print Assumptions Made.made_inflate.
Print Assumptions Made.inflate_after.
Print Assumptions Made.inflate_no_jump.
Print Assumptions Made.made_back.
Print Assumptions Made.back_after.
Print Assumptions Made.back_no_jump.
Print Assumptions Made.fast_not_removed.
Print Assumptions Census.loud_inflate.
Print Assumptions Census.loud_infback.
Print Assumptions Census.loud_inffast.
Print Assumptions Census.loud_inftrees.
Print Assumptions Census.verdicts.
Print Assumptions Census.verdicts_made.
Print Assumptions Census.loud_others.
Print Assumptions Census.functions_counted.
Print Assumptions Census.probes_accepted.
