(** What the results of this spike rest on, but for the statements about
    how a program runs.  [tools/check_axioms.py] compiles this file and
    requires each printed axiom to be in [audit/allowed-axioms.txt]: the
    six, and no more.  The proofs in VST are here.

    The statements about how the two clients run are in
    [ExecutionAudit.v].  [tools/check_axioms.py], given [--complete],
    compiles both files and requires that every lemma, theorem and
    example of the spike is printed in one of the two, and none twice. *)

Require ClientStart OneProgram OneMain OneWhole TwoProgram TwoMain TwoWhole.

Print Assumptions ClientStart.leave_globvar.
Print Assumptions ClientStart.aligned_b_sound.
Print Assumptions ClientStart.starts.
Print Assumptions OneProgram.table_same.
Print Assumptions OneProgram.composites_same.
Print Assumptions OneProgram.both_apply.
Print Assumptions OneProgram.table_is_ended.
Print Assumptions OneProgram.split_within_reach.
Print Assumptions OneMain.ended_prog_is_both.
Print Assumptions OneMain.body_table_here.
Print Assumptions OneMain.the_table.
Print Assumptions OneMain.body_main.
Print Assumptions OneWhole.ended_verified.
Print Assumptions OneWhole.ended_starts.
Print Assumptions TwoProgram.table_same.
Print Assumptions TwoProgram.composites_same.
Print Assumptions TwoProgram.both_apply.
Print Assumptions TwoProgram.table_is_ended.
Print Assumptions TwoProgram.split_within_reach.
Print Assumptions TwoMain.first_table.
Print Assumptions TwoMain.ended_prog_is_both.
Print Assumptions TwoMain.the_ltable.
Print Assumptions TwoMain.ltab_length.
Print Assumptions TwoMain.after_first.
Print Assumptions TwoMain.lfirst_length.
Print Assumptions TwoMain.lfirst_511.
Print Assumptions TwoMain.lfirst_512.
Print Assumptions TwoMain.lfirst_513.
Print Assumptions TwoMain.the_dtable.
Print Assumptions TwoMain.body_table_here.
Print Assumptions TwoMain.body_main.
Print Assumptions TwoWhole.ended_verified.
Print Assumptions TwoWhole.ended_starts.
