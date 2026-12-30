(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require Table Lemmas Accepts Single InOrder Walk Filled Tile Agrees Decodes
  Order Multi General Final One Total Means Inffixed Fixed FinalExamples
  Fast Checks Safe Written Sort Room Exact Count Opens Lengths Enough
  Returned Refused Review.

Print Assumptions Lemmas.back_increment_next.
Print Assumptions Accepts.too_many_refused.
Print Assumptions Accepts.full_not_refused.
Print Assumptions Accepts.too_few_refused.
Print Assumptions Accepts.too_few_codes_refused.
Print Assumptions Accepts.no_codes_table.
Print Assumptions Single.make_single.
Print Assumptions InOrder.table_is_walk.
Print Assumptions Walk.sorted_trace.
Print Assumptions Walk.full_ends_at_nought.
Print Assumptions Filled.writes_sound.
Print Assumptions Filled.writes_hit.
Print Assumptions Filled.number_of_mod.
Print Assumptions Tile.every_string.
Print Assumptions Decodes.single_level_decodes.
Print Assumptions Decodes.code_lengths_decode.
Print Assumptions Order.value_before.
Print Assumptions Order.sub_table_enough.
Print Assumptions Order.no_return.
Print Assumptions Order.no_prefix.
Print Assumptions Multi.fill_A.
Print Assumptions Multi.fill_B.
Print Assumptions Multi.new_table.
Print Assumptions General.make_general.
Print Assumptions Final.good_agrees_exactly.
Print Assumptions Final.inflate_table_decodes_exactly.
Print Assumptions Final.good_agrees.
Print Assumptions Final.inflate_table_decodes.
Print Assumptions One.single_code_is.
Print Assumptions One.no_code_decodes.
Print Assumptions Total.model_answers.
Print Assumptions Means.litlen_entries.
Print Assumptions Means.dist_entries.
Print Assumptions Means.code_length_entries.
Print Assumptions Fixed.model_and_lenfix.
Print Assumptions Fixed.model_builds_distfix.
Print Assumptions Fixed.lenfix_decodes.
Print Assumptions Fixed.distfix_decodes.
Print Assumptions FinalExamples.small.
Print Assumptions FinalExamples.needs_852.
Print Assumptions FinalExamples.needs_592.
Print Assumptions FinalExamples.needs_854.
Print Assumptions FinalExamples.needs_594.
Print Assumptions Fast.link_is_link.
Print Assumptions Fast.litlen_not_link.
Print Assumptions Fast.dist_not_link.
Print Assumptions Checks.refuses_as_zlib_checks.
Print Assumptions Safe.safe_general.
Print Assumptions Safe.safe_with_more.
Print Assumptions Safe.full_code_safe.
Print Assumptions Safe.single_code_safe.
Print Assumptions Safe.every_run_safe.
Print Assumptions Safe.code_lengths_room.
Print Assumptions Safe.a_count_of_nought_is_not_safe.
Print Assumptions Safe.a_write_past_the_table_is_not_safe.
Print Assumptions Written.never_unwritten.
Print Assumptions Written.first_table_written.
Print Assumptions Written.links_say_root.
Print Assumptions Written.second_tables_written.
Print Assumptions Sort.sort_symbols_is.
Print Assumptions Sort.sort_writes_within.
Print Assumptions Room.lens_room.
Print Assumptions Room.dists_room.
Print Assumptions Exact.grow_exact.
Print Assumptions Count.make_count.
Print Assumptions Opens.opens_closes.
Print Assumptions Lengths.closes_reckon.
Print Assumptions Lengths.completes_from.
Print Assumptions Lengths.total_counts.
Print Assumptions Enough.lens_room_is_enough.
Print Assumptions Enough.dists_room_is_enough.
Print Assumptions Enough.lens_table_built.
Print Assumptions Enough.dists_table_built.
Print Assumptions Returned.built_fits.
Print Assumptions Returned.combined_size.
Print Assumptions Refused.refusal_exact.
Print Assumptions Review.literal_invalid_after_eob_guard.
Print Assumptions Review.generated_lenfix_exact.
Print Assumptions Review.empty_code_lengths.
