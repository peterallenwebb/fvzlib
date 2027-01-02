(** * [inflate_table], proven of zlib's C: what its results rest on

    Every lemma, theorem and example of the spike is printed, here or in
    [ExecutionAudit.v], with the assumptions it depends on.
    [tools/check_axioms.py], given [--complete], compiles both files and
    requires that none is left out, and that none is printed twice.

    A result printed here may depend on the six axioms in
    [audit/allowed-axioms.txt] and on no other.  The proofs in VST are
    here: the two of the function, the client's [main], and the
    verification of the client's whole program.  The four statements
    about how the client runs rest on more, and are in
    [ExecutionAudit.v].

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Loop Parts Bridge Frame PartA PartB PartC PartD Body Tail SetUp.
Require CountsZ Pre SortV RoomFor RoomExact RoomWitness WholeDefs ReadBack.
Require Ended Applied Whole WholeEnded.
Require Constants DistProgram DistMain DistWhole.

Print Assumptions Loop.split_body_is_the_body.
Print Assumptions Loop.eight_loops.
Print Assumptions Parts.the_parts.
Print Assumptions Parts.from_set_up.
Print Assumptions Parts.set_up_is.
Print Assumptions Bridge.Zlength_tabv.
Print Assumptions Bridge.Zlength_natv.
Print Assumptions Bridge.Znth_natv_app.
Print Assumptions Bridge.Znth_natv.
Print Assumptions Bridge.zext8.
Print Assumptions Bridge.zext16.
Print Assumptions Bridge.tables_range.
Print Assumptions Bridge.Znth_zsv.
Print Assumptions Bridge.nth_as_Znth.
Print Assumptions Bridge.shl_pow.
Print Assumptions Bridge.entry_for_fits.
Print Assumptions Bridge.set_at_same_comm.
Print Assumptions Bridge.set_at_fill.
Print Assumptions Bridge.fill_one_more.
Print Assumptions Bridge.length_set_at.
Print Assumptions Bridge.length_fill.
Print Assumptions Bridge.tabv_set.
Print Assumptions Bridge.tabv_set_Z.
Print Assumptions Bridge.table_split.
Print Assumptions Bridge.pow_split.
Print Assumptions Bridge.pow_nat_pos.
Print Assumptions Bridge.shru_repr.
Print Assumptions Bridge.shiftr_small.
Print Assumptions Bridge.fill_step_mem.
Print Assumptions Bridge.land_pow2.
Print Assumptions Bridge.and_bit.
Print Assumptions Bridge.incr_of_range.
Print Assumptions Bridge.incr_of_half.
Print Assumptions Bridge.back_increment_range.
Print Assumptions Bridge.pow_le_16384.
Print Assumptions Bridge.land_incr_zero.
Print Assumptions Bridge.bit_of_land.
Print Assumptions Bridge.natv_set.
Print Assumptions Bridge.nth_set_at_le.
Print Assumptions Bridge.Forall_nth_le.
Print Assumptions Bridge.Forall_nth_le_nat.
Print Assumptions Bridge.syms_le.
Print Assumptions Bridge.tabv_app_none.
Print Assumptions Bridge.code_diff0.
Print Assumptions Bridge.land_mask_range.
Print Assumptions Bridge.pow_le_32768.
Print Assumptions Bridge.eq_low.
Print Assumptions Bridge.grow_stop.
Print Assumptions Bridge.grow_step.
Print Assumptions Bridge.next_add.
Print Assumptions Bridge.shl1.
Print Assumptions Bridge.code_is_lens.
Print Assumptions Bridge.code_is_dists.
Print Assumptions Bridge.code_not_lens.
Print Assumptions Bridge.code_not_dists.
Print Assumptions Bridge.zlt_ltb.
Print Assumptions Bridge.link_val.
Print Assumptions Bridge.set_step_mem.
Print Assumptions Bridge.table_add.
Print Assumptions Bridge.code_range.
Print Assumptions Bridge.code_is_codes.
Print Assumptions Bridge.code_1_lens.
Print Assumptions Bridge.code_2_dists.
Print Assumptions Bridge.tabv_none.
Print Assumptions Frame.tables_sep_unfold.
Print Assumptions PartA.part_a_ok.
Print Assumptions PartB.part_b_ok.
Print Assumptions PartC.part_c_ok.
Print Assumptions PartD.part_d_ok.
Print Assumptions Body.body_step.
Print Assumptions Body.at_head_prop.
Print Assumptions Body.the_loop.
Print Assumptions Tail.the_tail.
Print Assumptions SetUp.switch_ok.
Print Assumptions SetUp.switch_ended_ok.
Print Assumptions SetUp.from_set.
Print Assumptions SetUp.from_sorted.
Print Assumptions CountsZ.Zlength_cnts.
Print Assumptions CountsZ.Znth_lengths16.
Print Assumptions CountsZ.Znth_cnts.
Print Assumptions CountsZ.occ_snoc.
Print Assumptions CountsZ.occ_bounds.
Print Assumptions CountsZ.cnts_nil.
Print Assumptions CountsZ.cnts_snoc.
Print Assumptions CountsZ.occ_model.
Print Assumptions CountsZ.nth_counts.
Print Assumptions CountsZ.Znth_cnts_model.
Print Assumptions Pre.Zlength_lenz.
Print Assumptions Pre.Znth_lenz.
Print Assumptions Pre.Znth_lenv.
Print Assumptions Pre.Znth_cntv.
Print Assumptions Pre.cntv_nil.
Print Assumptions Pre.cntv_snoc.
Print Assumptions Pre.occ_count.
Print Assumptions Pre.max_found.
Print Assumptions Pre.max_skip.
Print Assumptions Pre.left_step.
Print Assumptions Pre.max_le.
Print Assumptions Pre.count_fits.
Print Assumptions Pre.count_nonzero.
Print Assumptions Pre.count_zero.
Print Assumptions Pre.left_next.
Print Assumptions Pre.shl_one.
Print Assumptions Pre.lenv_natv.
Print Assumptions Pre.Zlength_natv'.
Print Assumptions Pre.length_counts.
Print Assumptions Pre.cntv_natv.
Print Assumptions Pre.min_step.
Print Assumptions Pre.min_found.
Print Assumptions Pre.min_end.
Print Assumptions SortV.sorted_at.
Print Assumptions SortV.sorted_place.
Print Assumptions SortV.base_le_all.
Print Assumptions SortV.upto_none.
Print Assumptions SortV.upto_all.
Print Assumptions SortV.work_start.
Print Assumptions SortV.sort_skip.
Print Assumptions SortV.sort_step.
Print Assumptions SortV.sort_done.
Print Assumptions RoomFor.make_not_invalid.
Print Assumptions RoomFor.make_grows.
Print Assumptions RoomFor.room_lens.
Print Assumptions RoomFor.room_dists.
Print Assumptions RoomFor.room_codes.
Print Assumptions WholeDefs.sublist_past2.
Print Assumptions WholeDefs.tabv_nil.
Print Assumptions WholeDefs.min_from_range.
Print Assumptions WholeDefs.flat_filter_cons.
Print Assumptions WholeDefs.flat_filter_le.
Print Assumptions WholeDefs.sorted_le.
Print Assumptions WholeDefs.occ_chunk.
Print Assumptions WholeDefs.Znth_lenz_nth.
Print Assumptions WholeDefs.counts_fit.
Print Assumptions WholeDefs.left_stop.
Print Assumptions Ended.zlibs_is.
Print Assumptions Ended.ended_differs.
Print Assumptions Ended.ended_frame.
Print Assumptions Ended.from_sorted_ended.
Print Assumptions Applied.ended_is_the_transformation.
Print Assumptions Constants.lbase_is.
Print Assumptions Constants.lext_is.
Print Assumptions Constants.dbase_is.
Print Assumptions Constants.dext_is.
Print Assumptions Constants.the_four_are_constant.
Print Assumptions Constants.the_four_are_the_programs.
Print Assumptions Whole.body_inflate_table.
Print Assumptions WholeEnded.body_inflate_table_ended.
Print Assumptions DistProgram.table_same.
Print Assumptions DistProgram.composites_same.
Print Assumptions DistProgram.both_apply.
Print Assumptions DistProgram.table_is_ended.
Print Assumptions DistProgram.split_within_reach.
Print Assumptions DistMain.ended_prog_is_both.
Print Assumptions DistMain.body_table_here.
Print Assumptions DistMain.leave_globvar.
Print Assumptions DistMain.the_table.
Print Assumptions DistMain.body_main.
Print Assumptions DistWhole.ended_verified.
Print Assumptions DistWhole.aligned_b_sound.
Print Assumptions DistWhole.starts.
Print Assumptions DistWhole.ended_starts.

(** The room by the table built, its three cases, and what a caller
    reads back. *)
Print Assumptions RoomExact.finish_fits.
Print Assumptions RoomExact.room_exact_on_success.
Print Assumptions RoomExact.enough_after_lens.
Print Assumptions RoomWitness.main_two_enough.
Print Assumptions RoomWitness.full_code.
Print Assumptions RoomWitness.too_small_127.
Print Assumptions RoomWitness.ample_but_refused.
Print Assumptions ReadBack.read_entry.
Print Assumptions ReadBack.written_in_memory.
Print Assumptions ReadBack.first_read.
Print Assumptions ReadBack.linked_read.
