(** * The obligations of a caller of inflate: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  Each result here is to be
    closed: it rests on no axiom.  Nothing here uses VST or CompCert.

    [Print Assumptions] does not show the hypotheses of a theorem.  Each
    theorem about a loop has for hypotheses that the calls meet the
    obligations and that the caller follows the loop.  Two have
    [expands_within] as well, which is not among the obligations and is
    not established of zlib's C: [loop_calls_any], and
    [no_output_from_nothing].  They are in the
    statements, and are not listed here.

    The modules are required and not imported, so each result is printed
    under one fixed name. *)

Require InflateStream InflateLoop Headers CaseRuns CaseFacts Cases
  Uncompress2 Uncompress2Calls UncompressPattern ShortRoom NoExpansion
  HeaderAlone Unread StillAdmitted WrongDecoders DeliveredRuns
  BadData Expansion.

(** A caller's loop, over any calls that meet the obligations. *)
Print Assumptions InflateLoop.buf_error_nothing_to_do.
Print Assumptions InflateLoop.drains_or_ends.
Print Assumptions InflateLoop.check_after_data.
Print Assumptions InflateLoop.loop_calls_stream.
Print Assumptions InflateLoop.loop_ends_stream.
Print Assumptions InflateLoop.same_end_however_cut.
Print Assumptions InflateLoop.loop_calls_work.
Print Assumptions InflateLoop.loop_calls_any.
Print Assumptions InflateLoop.end_check.

(** A header that names a dictionary, given in pieces. *)
Print Assumptions Headers.part_of_header_calls.
Print Assumptions Headers.dictionary_in_pieces.

(** The loop of [uncompr.c], over any calls that meet the obligations. *)
Print Assumptions UncompressPattern.pattern_own.
Print Assumptions UncompressPattern.pattern_calls.
Print Assumptions UncompressPattern.run_set_up.
Print Assumptions UncompressPattern.run_refused.
Print Assumptions UncompressPattern.run_refused_wrote.
Print Assumptions UncompressPattern.run_wrong_check.
Print Assumptions UncompressPattern.run_short_check.
Print Assumptions UncompressPattern.run_with_memory.
Print Assumptions UncompressPattern.calls_strong.
Print Assumptions UncompressPattern.strong_is_stronger.

(** The collaborator's, from the review of 2026-12-26: what
    [uncompress2] answers with less room than the data; and that
    nothing is written from nothing, without the bound. *)
Print Assumptions ShortRoom.too_little_room.
Print Assumptions NoExpansion.empty_input_history.
Print Assumptions NoExpansion.no_output_from_nothing_for_lives.

(** The collaborator's, from the review of 2026-12-26 of the open
    questions: what [uncompress2] answers of a header alone, with
    obligation 23 in the text. *)
Print Assumptions HeaderAlone.plain_header_result.

(** The collaborator's, from the review of 2026-12-26 of the owner's
    decisions: what [uncompress2] answers of a short source, without
    obligation 24; and what follows from obligation 24. *)
Print Assumptions UncompressPattern.header_can_end_empty.
Print Assumptions UncompressPattern.short_result.
Print Assumptions Unread.settled_is_more.
Print Assumptions Unread.not_all_written.
Print Assumptions UncompressPattern.run_buf_more.
Print Assumptions UncompressPattern.buffer_error_needs_more.
Print Assumptions UncompressPattern.calls_buffer_error_needs_more.

(** Runs that the text still lets by, and zlib does not make: all of a
    body taken with no room, the collaborator's from the review of
    2026-12-27; and a window asked for at a wrong check.  They are
    results about the text, kept so that the gaps are not lost. *)
Print Assumptions StillAdmitted.reads_ahead_accepted.
Print Assumptions StillAdmitted.asks_on_bad_accepted.

(** Runs of zlib meet the obligations, and the lives of their streams. *)
Print Assumptions Cases.pending_copy_meets.
Print Assumptions Cases.raw_sync_meets.
Print Assumptions Cases.finish_no_room_meets.
Print Assumptions Cases.raw_all_room_meets.
Print Assumptions Cases.raw_all_room_finish_meets.
Print Assumptions Cases.aa_whole_meets.
Print Assumptions Cases.aa_no_memory_meets.
Print Assumptions Cases.aa_finish_nine_meets.
Print Assumptions Cases.dictionary_meets.
Print Assumptions Cases.bad_check_meets.
Print Assumptions Cases.bad_check_exact_meets.
Print Assumptions Cases.bad_check_exact_finish_meets.
Print Assumptions Cases.bad_check_split_meets.
Print Assumptions Cases.no_header_meets.
Print Assumptions Cases.dictionary_split_meets.
Print Assumptions Cases.dictionary_split_finish_meets.
Print Assumptions Cases.aa_header_split_meets.
Print Assumptions Cases.header_no_room_meets.
Print Assumptions Cases.block_byte_no_room_meets.
Print Assumptions Cases.aa_cut_check_meets.
Print Assumptions Cases.pending_copy_lives.
Print Assumptions Cases.raw_sync_lives.
Print Assumptions Cases.finish_no_room_lives.
Print Assumptions Cases.raw_all_room_lives.
Print Assumptions Cases.raw_all_room_finish_lives.
Print Assumptions Cases.aa_whole_lives.
Print Assumptions Cases.aa_no_memory_lives.
Print Assumptions Cases.aa_finish_nine_lives.
Print Assumptions Cases.dictionary_lives.
Print Assumptions Cases.bad_check_lives.
Print Assumptions Cases.bad_check_exact_lives.
Print Assumptions Cases.bad_check_exact_finish_lives.
Print Assumptions Cases.bad_check_split_lives.
Print Assumptions Cases.no_header_lives.
Print Assumptions Cases.dictionary_split_lives.
Print Assumptions Cases.dictionary_split_finish_lives.
Print Assumptions Cases.aa_header_split_lives.
Print Assumptions Cases.header_no_room_lives.
Print Assumptions Cases.block_byte_no_room_lives.
Print Assumptions Cases.aa_cut_check_lives.
Print Assumptions Cases.no_state_lives.

(** Runs of zlib that leave input unread.  The last two of each kind
    stand on a fact about every stream that begins with given bytes,
    as a premise.  [spikes/shortread/Settles.v] proves the two facts. *)
Print Assumptions Cases.pending_copy_settled.
Print Assumptions Cases.pending_copy_and_more_meets.
Print Assumptions Cases.stored_length_no_room_meets.
Print Assumptions Cases.aa_no_room_meets.
Print Assumptions Cases.stored_no_room_meets.
Print Assumptions Cases.pending_copy_and_more_lives.
Print Assumptions Cases.stored_length_no_room_lives.
Print Assumptions Cases.aa_no_room_lives.
Print Assumptions Cases.stored_no_room_lives.

(** The collaborator's pair: the same bytes used and written, and
    another cleanup. *)
Print Assumptions Cases.aa_nine_window_meets.
Print Assumptions Cases.aa_nine_no_window_meets.
Print Assumptions Cases.aa_nine_window_lives.
Print Assumptions Cases.aa_nine_no_window_lives.
Print Assumptions Cases.same_bytes_another_cleanup.

(** Runs that are wrong on purpose do not. *)
Print Assumptions WrongDecoders.holds_back_is_safe.
Print Assumptions WrongDecoders.holds_back_fails.
Print Assumptions WrongDecoders.reads_past_fails.
Print Assumptions WrongDecoders.ends_early_fails.
Print Assumptions WrongDecoders.writes_wrong_fails.
Print Assumptions WrongDecoders.refuses_fails.
Print Assumptions WrongDecoders.will_not_start_fails.
Print Assumptions WrongDecoders.miscounts_fails.
Print Assumptions WrongDecoders.reads_check_early_fails.
Print Assumptions WrongDecoders.stops_short_fails.
Print Assumptions WrongDecoders.swallows_refusal_fails.
Print Assumptions WrongDecoders.check_early_misleads.
Print Assumptions WrongDecoders.masks_dictionary_fails.
Print Assumptions WrongDecoders.wrong_bytes_fails.
Print Assumptions WrongDecoders.wrong_bytes_not_uncompress2.
Print Assumptions WrongDecoders.idle_finish_fails.
Print Assumptions WrongDecoders.spare_both_fails.
Print Assumptions WrongDecoders.invented_window_fails.
Print Assumptions WrongDecoders.invented_window_fails_19.
Print Assumptions WrongDecoders.invented_window_not_uncompress2.
Print Assumptions WrongDecoders.no_output_from_nothing.
Print Assumptions WrongDecoders.refuses_part_of_header_is_safe.
Print Assumptions WrongDecoders.refuses_part_of_header_fails.
Print Assumptions WrongDecoders.stalled_fails.
Print Assumptions WrongDecoders.stalled_not_uncompress2.
Print Assumptions WrongDecoders.stops_at_check_fails.
Print Assumptions WrongDecoders.stops_at_check_not_uncompress2.
Print Assumptions WrongDecoders.stops_at_cut_check_fails.
Print Assumptions WrongDecoders.stops_at_cut_check_not_uncompress2.
Print Assumptions WrongDecoders.idles_on_header_fails.
Print Assumptions WrongDecoders.stalls_at_block_byte_fails.
Print Assumptions WrongDecoders.stalls_at_header_of_aa_fails.
Print Assumptions WrongDecoders.stalls_in_stored_length_fails.
Print Assumptions WrongDecoders.header_alone_not_uncompress2.
Print Assumptions WrongDecoders.block_byte_not_uncompress2.
Print Assumptions WrongDecoders.block_byte_calls.

(** Data that may not be kept back: rules 25 and 26 of
    [InflateStream.v], and the run the review of 2026-12-28 found. *)
Print Assumptions DeliveredRuns.tight_is_one_whole_block.
Print Assumptions DeliveredRuns.partial_stored_meets.
Print Assumptions DeliveredRuns.no_whole_block.
Print Assumptions DeliveredRuns.whole_blocks_let_it_by.
Print Assumptions DeliveredRuns.two_stored.
Print Assumptions DeliveredRuns.a_stored_block_so_far_refuses_it.
Print Assumptions DeliveredRuns.plain_header.
Print Assumptions DeliveredRuns.partial_stored_does_not_deliver.
Print Assumptions DeliveredRuns.nothing_written_is_allowed.
Print Assumptions DeliveredRuns.identifier_block_meets.
Print Assumptions DeliveredRuns.the_identifier_as_a_block.
Print Assumptions DeliveredRuns.an_identifier_is_not_deflate.
Print Assumptions DeliveredRuns.nothing_is_said_of_an_identifier.
Print Assumptions DeliveredRuns.zlib's_run_delivers.
Print Assumptions BadData.bad_block_refused.
Print Assumptions BadData.no_stream_begins.
Print Assumptions BadData.no_data_begins.
Print Assumptions BadData.never_reports_meets.
Print Assumptions BadData.three_bits.
Print Assumptions BadData.no_whole_block.
Print Assumptions BadData.no_stored_block.
Print Assumptions BadData.bad_delivers.
Print Assumptions BadData.never_reports_accepted.
Print Assumptions BadData.invents_meets.
Print Assumptions BadData.invents_accepted.
Print Assumptions BadData.what_zlib_answers.
Print Assumptions BadData.zlib's_run_meets.
Print Assumptions BadData.zlib's_run_lives.
Print Assumptions BadData.is_one.
Print Assumptions BadData.three_ones_not_full.
Print Assumptions BadData.last_block_inv.
Print Assumptions BadData.type_two_inv.
Print Assumptions BadData.dynamic_codes_inv.
Print Assumptions BadData.no_stream_begins_with_four.
Print Assumptions BadData.four_begin_nothing.
Print Assumptions BadData.zlib_goes_on_where_no_stream_begins.
Print Assumptions BadData.late_not_yet.
Print Assumptions BadData.late_refused.
Print Assumptions BadData.what_zlib_answers_late.
Print Assumptions BadData.late_run_meets.
Print Assumptions BadData.late_run_lives.

(** A run that reports the error and invents data; and obligation 27,
    which refuses the three runs and which zlib's own run keeps. *)
Print Assumptions BadData.reports_and_invents_meets.
Print Assumptions BadData.reports_and_invents_accepted.
Print Assumptions BadData.default_before.
Print Assumptions BadData.seven_reserved.
Print Assumptions BadData.at_the_first_call.
Print Assumptions BadData.never_reports_refused.
Print Assumptions BadData.invents_refused.
Print Assumptions BadData.reports_and_invents_refused.
Print Assumptions BadData.a_life_that_lives_and_is_not_obliged.
Print Assumptions BadData.zlib's_run_keeps_27.

(** The bound on what is written does not follow from the obligations. *)
Print Assumptions Expansion.possible.
Print Assumptions Expansion.exceeds.
