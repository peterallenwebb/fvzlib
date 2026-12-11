(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require ZPlain ZTicked CPlain CTicked CGuarded CBoth EPlain ETicked.

Print Assumptions ZPlain.body_adler32_z_buffer.
Print Assumptions ZTicked.body_adler32_z_buffer.
Print Assumptions CPlain.body_combine_internal.
Print Assumptions CTicked.body_combine_internal.
Print Assumptions CGuarded.body_combine_internal.
Print Assumptions CBoth.body_combine_internal.
Print Assumptions EPlain.body_adler32_combine.
Print Assumptions ETicked.body_adler32_combine.
