(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require Resume Items Timing Examples Room RoomEnd Fast.

Print Assumptions Resume.run_one.
Print Assumptions Resume.run_exists.
Print Assumptions Resume.run_kept.
Print Assumptions Resume.taken_up.
Print Assumptions Resume.fed_whole.
Print Assumptions Resume.whole_fed.
Print Assumptions Resume.same_end.
Print Assumptions Resume.fed_exists.
Print Assumptions Resume.call_run.
Print Assumptions Items.item_good.
Print Assumptions Items.item_kept.
Print Assumptions Items.item_shorter.
Print Assumptions Items.whole_agrees.
Print Assumptions Items.pieces_agree.
Print Assumptions Items.rfc_pieces_agree.
Print Assumptions Items.zlib_pieces_agree.
Print Assumptions Items.deflate_taken_up.
Print Assumptions Items.deflate_same_end.
Print Assumptions Timing.item_z_ok.
Print Assumptions Timing.done_z_done.
Print Assumptions Examples.feed_fed.
Print Assumptions Examples.As_at_once.
Print Assumptions Examples.As_first_byte.
Print Assumptions Examples.As_1_3.
Print Assumptions Examples.As_2_2.
Print Assumptions Examples.As_3_1.
Print Assumptions Examples.As_each.
Print Assumptions Examples.As_two_bytes.
Print Assumptions Examples.As_three_bytes.
Print Assumptions Examples.As_and_more.
Print Assumptions Examples.abc_at_once.
Print Assumptions Examples.abc_cut.
Print Assumptions Examples.abc_in_length.
Print Assumptions Examples.abc_in_data.
Print Assumptions Examples.bad_complement.
Print Assumptions Examples.bad_complement_before.
Print Assumptions Examples.cut_short.
Print Assumptions Examples.dropping_at_once.
Print Assumptions Examples.dropping_differs.
Print Assumptions Examples.dropping_differs_stored.
Print Assumptions Room.pending_copy_first.
Print Assumptions Room.pending_copy_second.
Print Assumptions RoomEnd.go_room_reads.
Print Assumptions RoomEnd.far_never_done.
Print Assumptions RoomEnd.room_end_is_right.
Print Assumptions RoomEnd.rfc_room_end_is_right.
Print Assumptions RoomEnd.zlib_room_end_is_right.
Print Assumptions RoomEnd.far_keeps.
Print Assumptions RoomEnd.room_written_is_right.
Print Assumptions RoomEnd.rfc_room_written_is_right.
Print Assumptions RoomEnd.zlib_room_written_is_right.
Print Assumptions Fast.read_number_f_same.
Print Assumptions Fast.read_table_f_same.
Print Assumptions Fast.copy_r_rev.
Print Assumptions Fast.item_f_same.
Print Assumptions Fast.go_f_same.
Print Assumptions Fast.call_f_same.
