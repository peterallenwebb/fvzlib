(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require Window WindowFast WindowCall WindowZ WindowSound WindowRuns.

Print Assumptions Window.distance_at_most.
Print Assumptions Window.copy_at_bounds.
Print Assumptions Window.go_room_w_32k.
Print Assumptions Window.room_call_w_32k.
Print Assumptions WindowFast.copy_at_f_same.
Print Assumptions WindowFast.reach_f_same.
Print Assumptions WindowFast.go_room_wf_same.
Print Assumptions WindowFast.room_call_wf_same.
Print Assumptions WindowCall.refused_wf_same.
Print Assumptions WindowCall.least_refused_w_same.
Print Assumptions WindowCall.call_wf_same.
Print Assumptions WindowCall.refused_w_32k.
Print Assumptions WindowCall.least_refused_32k.
Print Assumptions WindowCall.call_w_32k.
Print Assumptions WindowZ.window_of_15.
Print Assumptions WindowZ.wrapped_call_w_15.
Print Assumptions WindowSound.go_room_w_reads.
Print Assumptions WindowSound.far_keeps_w.
Print Assumptions WindowSound.call_keeps_w.
Print Assumptions WindowSound.calls_keep_w.
Print Assumptions WindowSound.window_written_is_right.
Print Assumptions WindowSound.zlib_window_written_is_right.
Print Assumptions WindowRuns.whole_ends.
Print Assumptions WindowRuns.cut_before_the_copy.
Print Assumptions WindowRuns.cut_before_the_copy_refused.
Print Assumptions WindowRuns.cut_in_the_copy.
Print Assumptions WindowRuns.cut_in_the_copy_refused.
Print Assumptions WindowRuns.long_whole_ends.
Print Assumptions WindowRuns.cut_before_the_copy_512.
Print Assumptions WindowRuns.cut_in_the_copy_512.
Print Assumptions WindowRuns.a_copy_begun_is_finished_with_the_switch_off.
