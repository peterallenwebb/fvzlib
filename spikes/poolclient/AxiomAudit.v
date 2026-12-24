(** * A client of zlib over an allocator that is part of the program:
      what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    hypotheses of the statements about executions are in the statements
    and are not listed here.  [RAssemble.v] gives [memcpy], [memset]
    and [report] their contracts by VST's lemma for outside functions,
    which asks nothing of what they do; that they are assumed shows in
    the statements about executions, as a hypothesis for each.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require PoolContracts PoolFacts PoolCount PoolExtent MallocStd PoolStart.

(** The interface for allocators, and the pool that meets it. *)
(* PoolContracts.v *)
Print Assumptions PoolContracts.pool_type.
Print Assumptions PoolContracts.freelistrep_nil.
Print Assumptions PoolContracts.freelistrep_cons.
Print Assumptions PoolContracts.pool_off.
Print Assumptions PoolContracts.compatible_less.
Print Assumptions PoolContracts.pool_cell_compatible.
Print Assumptions PoolContracts.pool_cell_at.
Print Assumptions PoolContracts.freelistrep_local_facts.
Print Assumptions PoolContracts.freelistrep_valid_pointer.
Print Assumptions PoolContracts.cell_split.
Print Assumptions PoolContracts.cell_compatible.
Print Assumptions PoolContracts.cell_whole.
Print Assumptions PoolContracts.cell_unlink.
Print Assumptions PoolContracts.pool_carve.
Print Assumptions PoolContracts.body_my_alloc.
Print Assumptions PoolContracts.body_my_free.
Print Assumptions PoolContracts.token_cell.
(* PoolFacts.v *)
Print Assumptions PoolFacts.token_base.
Print Assumptions PoolFacts.no_cell_inside.
Print Assumptions PoolFacts.no_token_inside.
Print Assumptions PoolFacts.no_cell_within.
Print Assumptions PoolFacts.no_token_within.
Print Assumptions PoolFacts.token_extent.
Print Assumptions PoolFacts.held_once.
(* PoolCount.v *)
Print Assumptions PoolCount.cells_app.
Print Assumptions PoolCount.cell_twice.
Print Assumptions PoolCount.cells_not_in.
Print Assumptions PoolCount.cells_nodup.
Print Assumptions PoolCount.untouched_has.
Print Assumptions PoolCount.cells_below.
Print Assumptions PoolCount.freelist_cells.
Print Assumptions PoolCount.blocks_cells.
Print Assumptions PoolCount.pigeon.
Print Assumptions PoolCount.out_at_least.
Print Assumptions PoolCount.count_in_range.
Print Assumptions PoolCount.held_is_counted.
Print Assumptions PoolCount.pool_counts_held.
Print Assumptions PoolCount.none_out_none_held.
Print Assumptions PoolCount.cells_perm.
Print Assumptions PoolCount.first_cells_block.
Print Assumptions PoolCount.none_out_whole_pool.
(* PoolExtent.v *)
Print Assumptions PoolExtent.repartition_cell.
Print Assumptions PoolExtent.full_cell_from_one_byte.
(* MallocStd.v *)
Print Assumptions MallocStd.held_null.
Print Assumptions MallocStd.held_block.
Print Assumptions MallocStd.held_ptr.
Print Assumptions MallocStd.count_after_ptr.
Print Assumptions MallocStd.count_after_null.
(* PoolStart.v *)
Print Assumptions PoolStart.pool_start.
Print Assumptions PoolStart.mem_mgr_init.
Print Assumptions PoolStart.pool_gave.

Require StartAddr.

(** A program whose variables hold addresses has a memory to start in. *)
(* StartAddr.v *)
Print Assumptions StartAddr.aligned_b_sound.
Print Assumptions StartAddr.starts.

Require ZWhole ZClient.

(** The client is zlib's [inflate.c], and the two transformations give
    the function the contracts are about. *)
(* ZWhole.v *)
Print Assumptions ZWhole.inflate_same.
Print Assumptions ZWhole.composites_same.
Print Assumptions ZWhole.both_apply.
Print Assumptions ZWhole.inflate_is_split.
Print Assumptions ZWhole.pool_untouched.
(* ZClient.v *)
Print Assumptions ZClient.split_prog_is_both.
Print Assumptions ZClient.alloc_any.
Print Assumptions ZClient.free_any.
Print Assumptions ZClient.alloc_ptr_any.
Print Assumptions ZClient.free_ptr_any.

Require ZBoth ZBothKeep.

(** The contracts of [inflateInit2_] follow from the one it is proven
    against. *)
(* ZBoth.v *)
Print Assumptions ZBoth.given_from_both.
Print Assumptions ZBoth.tree_from_both.
Print Assumptions ZBoth.tree_zcalloc_gives.
Print Assumptions ZBoth.tree_zcfree_gives.
(* ZBothKeep.v *)
Print Assumptions ZBothKeep.both_from_keep.

Require ZResets ZInitAny ZEndAny ZutilAny.

(** zlib's functions, for any allocator of the interface. *)
(* ZResets.v *)
Print Assumptions ZResets.body_inflateStateCheck_shares.
Print Assumptions ZResets.body_inflateResetKeep.
Print Assumptions ZResets.body_inflateReset.
Print Assumptions ZResets.body_inflateReset2.
(* ZInitAny.v *)
Print Assumptions ZInitAny.alloc_ptr_both.
Print Assumptions ZInitAny.free_ptr_both.
Print Assumptions ZInitAny.body_init_any.
(* ZEndAny.v *)
Print Assumptions ZEndAny.body_end_any.
(* ZutilAny.v *)
Print Assumptions ZutilAny.body_zcalloc_any.
Print Assumptions ZutilAny.body_zcfree_any.

Require RStatement RMain RAssemble.

(** The contracts of the program, [main], and the whole program in VST. *)
(* RStatement.v *)
Print Assumptions RStatement.same_builtins.
Print Assumptions RStatement.no_alloc_builtin.
Print Assumptions RStatement.report_declared.
(* RMain.v *)
Print Assumptions RMain.body_main.
(* RAssemble.v *)
Print Assumptions RAssemble.variables_in.
Print Assumptions RAssemble.widen.
Print Assumptions RAssemble.head_in.
Print Assumptions RAssemble.init_in.
Print Assumptions RAssemble.initany_in.
Print Assumptions RAssemble.endany_in.
Print Assumptions RAssemble.zutil_in.
Print Assumptions RAssemble.widen_zutil.
Print Assumptions RAssemble.alloc_in.
Print Assumptions RAssemble.widen_pool.
Print Assumptions RAssemble.body_pool_malloc.
Print Assumptions RAssemble.body_pool_free.
Print Assumptions RAssemble.whole_verified.

Require IntLoaded GhostNext SplitNext AfterNext.

(** What VST's memory holds can be read from CompCert's; a call that
    changes no memory, with the outside world's state in the contract. *)
(* IntLoaded.v *)
Print Assumptions IntLoaded.uint_in_memory.
(* GhostNext.v *)
Print Assumptions GhostNext.raw_whole.
Print Assumptions GhostNext.raw_frame.
Print Assumptions GhostNext.head_frame.
Print Assumptions GhostNext.ghost_update.
(* SplitNext.v *)
Print Assumptions SplitNext.has_ext_of_ghost.
Print Assumptions SplitNext.has_ext_ghost.
Print Assumptions SplitNext.split_ghost.
Print Assumptions SplitNext.rebuilt_split_next.
(* AfterNext.v *)
Print Assumptions AfterNext.fmap_identity.
Print Assumptions AfterNext.aged_join.
Print Assumptions AfterNext.top_join_bot.
Print Assumptions AfterNext.owned_whole.
Print Assumptions AfterNext.rebuilt_after_nothing_next.
Print Assumptions AfterNext.rebuilt_after_alloc_next.
Print Assumptions AfterNext.rebuilt_after_free_next.

Require RCarried RCanHold RBytes RWitness RDeclared RFits.

(** The statements about executions, and that their hypotheses can
    hold. *)
(* RCarried.v *)
Print Assumptions RCarried.split_starts.
Print Assumptions RCarried.mgr_count.
Print Assumptions RCarried.bytes_first.
Print Assumptions RCarried.gvars_symbol.
Print Assumptions RCarried.ubyte_is.
Print Assumptions RCarried.bytes_are.
Print Assumptions RCarried.Gr_norepeat.
Print Assumptions RCarried.report_in.
Print Assumptions RCarried.safe_report_call.
Print Assumptions RCarried.split_never_goes_wrong.
Print Assumptions RCarried.client_never_goes_wrong.
Print Assumptions RCarried.report_reachable_osafe.
Print Assumptions RCarried.client_reports.
(* RCanHold.v *)
Print Assumptions RCanHold.Gprog_norepeat.
Print Assumptions RCanHold.report_in.
Print Assumptions RCanHold.report_can_hold.
Print Assumptions RCanHold.report_rel_ok.
Print Assumptions RCanHold.report_rel_meets.
Print Assumptions RCanHold.model_report_meets.
(* RBytes.v *)
Print Assumptions RBytes.client_names_are.
Print Assumptions RBytes.client_names_norepet.
Print Assumptions RBytes.link_name.
Print Assumptions RBytes.client_cases.
Print Assumptions RBytes.memcpy_in.
Print Assumptions RBytes.memset_in.
Print Assumptions RBytes.outside_from_bytes.
Print Assumptions RBytes.client_bytes.
Print Assumptions RBytes.client_reports_bytes.
(* RWitness.v *)
Print Assumptions RWitness.report_rel_reach.
Print Assumptions RWitness.report_rel_one.
Print Assumptions RWitness.report_rel_behaves.
Print Assumptions RWitness.a_semantics_exists.
(* RDeclared.v *)
Print Assumptions RDeclared.model_report_reach.
Print Assumptions RDeclared.client_pre_reach.
Print Assumptions RDeclared.client_builtins_are.
Print Assumptions RDeclared.client_builtins_count.
Print Assumptions RDeclared.client_builtins_the_trees.
Print Assumptions RDeclared.three_are_not_builtins.
Print Assumptions RDeclared.split_reachable_sound.
Print Assumptions RDeclared.split_never_goes_wrong_declared.
Print Assumptions RDeclared.split_within_reach.
Print Assumptions RDeclared.client_declared.
Print Assumptions RDeclared.client_reports_declared.
(* RFits.v *)
Print Assumptions RFits.state_fits.
Print Assumptions RFits.reported_fits.
Print Assumptions RFits.client_reports_the_output.
