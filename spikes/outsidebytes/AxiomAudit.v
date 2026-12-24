(** * The outside functions, assumed of bytes: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    four hypotheses about the bytes of memory, and the three others, are
    in the statements of [ClientBytes.client_never_goes_wrong_bytes] and
    [ClientReach.client_never_goes_wrong_from_bytes], and are not listed
    here.  Nor are the two in the statements of [AdlerDeclared].

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Rebuilt Ghost AfterCall ExtSpec ExtNames BytesAt BytesData
  AfterStore MemBytes SetGet AfterFresh SizedModel MemsetModel MemcpyModel
  CanHold ModelsSay ClientBytes InlineDet ClientReach MorePerm
  AdlerDeclared.
From fvzlib.proofs.lib Require Declared DeclaredSound ReachSound.

(** VST's memory after an outside call, as in the spike on an outside
    allocator, compiled here for this client. *)
Print Assumptions Rebuilt.rebuilt_fresh.
Print Assumptions Rebuilt.rebuilt_where_same.
Print Assumptions Rebuilt.rebuilt_other.
Print Assumptions Ghost.ext_compat_join_sub.
Print Assumptions AfterCall.rebuilt_split.
Print Assumptions AfterCall.rebuilt_after_alloc.
Print Assumptions AfterCall.rebuilt_after_nothing.
Print Assumptions AfterCall.rebuilt_after_free.

(** What a specification made from contracts says. *)
Print Assumptions ExtSpec.add_funspecs_ext_spec.
Print Assumptions ExtNames.add_funspecs_pre_names.
Print Assumptions ExtNames.ext_link_names.
Print Assumptions ExtNames.pre_names.
Print Assumptions ExtNames.name_of_in.

(** Known bytes. *)
Print Assumptions BytesAt.bytes_at_split.
Print Assumptions BytesAt.bytes_at_one.
Print Assumptions BytesAt.bytes_at_none.
Print Assumptions BytesAt.bytes_at_ext.
Print Assumptions BytesAt.bytes_at_one_back.
Print Assumptions BytesData.bytes_data_at.
Print Assumptions BytesData.data_at_bytes.
Print Assumptions MemBytes.known_bytes_in_memory.
Print Assumptions MemBytes.written_not_read.
Print Assumptions SetGet.get_setN_at.
Print Assumptions SetGet.getN_bytes.

(** VST's memory after a store, and after a block is made and written
    in. *)
Print Assumptions AfterStore.written_range.
Print Assumptions AfterStore.storebytes_other.
Print Assumptions AfterStore.rebuilt_after_store.
Print Assumptions AfterFresh.rebuilt_after_fresh.
Print Assumptions AfterFresh.bytes_at_chunk.
Print Assumptions AfterFresh.bytes_at_range.

(** The models meet the contracts, in any program. *)
Print Assumptions SizedModel.alloc_mem_evolve.
Print Assumptions SizedModel.free_mem_evolve.
Print Assumptions SizedModel.store_after_alloc_evolve.
Print Assumptions SizedModel.token_block_whole.
Print Assumptions SizedModel.whole_token_block.
Print Assumptions SizedModel.sized_zcalloc_meets.
Print Assumptions SizedModel.sized_zcfree_meets.
Print Assumptions MemsetModel.store_mem_evolve.
Print Assumptions MemsetModel.model_memset_meets.
Print Assumptions MemcpyModel.model_memcpy_meets.

(** The hypotheses about bytes can hold. *)
Print Assumptions CanHold.malloc_is.
Print Assumptions CanHold.free_is.
Print Assumptions CanHold.zcalloc_sem_ok.
Print Assumptions CanHold.zcfree_sem_ok.
Print Assumptions CanHold.memset_sem_ok.
Print Assumptions CanHold.memcpy_sem_ok.
Print Assumptions CanHold.zcalloc_sem_behaves.
Print Assumptions CanHold.zcfree_sem_behaves.
Print Assumptions CanHold.memset_sem_behaves.
Print Assumptions CanHold.memcpy_sem_behaves.
Print Assumptions CanHold.a_semantics_exists.

(** The client. *)
Print Assumptions ClientBytes.client_names_are.
Print Assumptions ClientBytes.link_name.
Print Assumptions ClientBytes.client_cases.
Print Assumptions ClientBytes.outside_from_bytes.
Print Assumptions ClientBytes.client_never_goes_wrong_bytes.

(** What the models say, read back. *)
Print Assumptions ModelsSay.memcpy_says.
Print Assumptions ModelsSay.memset_says.
Print Assumptions ModelsSay.zcalloc_says.
Print Assumptions ModelsSay.zcfree_says.

(** A program with no builtin statement calls only what it declares. *)
Print Assumptions Declared.find_label_nob.
Print Assumptions Declared.tidy_step.
Print Assumptions Declared.tidy_reachable.
Print Assumptions Declared.builtin_declared.

(** A verified program never goes wrong, with one result asked only of
    what it declares. *)
Print Assumptions DeclaredSound.step2_after_core_step_tidy.
Print Assumptions DeclaredSound.osafe_step_tidy.
Print Assumptions DeclaredSound.reachable_sound.
Print Assumptions DeclaredSound.verified_program_never_goes_wrong_declared.
Print Assumptions DeclaredSound.declared_one_result_of_builtins.

(** Memory within reach, in a verified program. *)
Print Assumptions ReachSound.step_inv.
Print Assumptions ReachSound.initial_osafe.
Print Assumptions ReachSound.reachable_osafe.
Print Assumptions ReachSound.within_reach_of_sound.
Print Assumptions ReachSound.verified_within_reach.
Print Assumptions ReachSound.declared_reach_of_builtins.

(** What the hypothesis that an inline call has one result asks. *)
Print Assumptions InlineDet.inline_det_of_unknown.
Print Assumptions InlineDet.unknown_of_inline_det.
Print Assumptions InlineDet.inline_det_iff.
Print Assumptions InlineDet.outside_function_has_one_result.

(** The client, with reach and one result asked only of the builtins it
    declares. *)
Print Assumptions ClientReach.model_memcpy_reach.
Print Assumptions ClientReach.model_memset_reach.
Print Assumptions ClientReach.sized_zcalloc_reach.
Print Assumptions ClientReach.sized_zcfree_reach.
Print Assumptions ClientReach.client_pre_reach.
Print Assumptions ClientReach.client_builtins_are.
Print Assumptions ClientReach.four_are_not_builtins.
Print Assumptions ClientReach.split_reachable_sound.
Print Assumptions ClientReach.split_never_goes_wrong_declared.
Print Assumptions ClientReach.split_within_reach.
Print Assumptions ClientReach.client_never_goes_wrong_from_bytes.

(** What VST's own hypothesis asks of an outside function, and that the
    four relations have it. *)
Print Assumptions MorePerm.more_permission_asks.
Print Assumptions MorePerm.explained_more.
Print Assumptions MorePerm.memset_explained.
Print Assumptions MorePerm.memcpy_explained.
Print Assumptions MorePerm.zcalloc_explained.
Print Assumptions MorePerm.zcfree_explained.
Print Assumptions MorePerm.four_more_permission_same.
Print Assumptions MorePerm.a_semantics_more_permission.
Print Assumptions MorePerm.picky_not.

(** The statements about executions of the claim for [adler32.c], with
    one result asked only of the builtins its program declares. *)
Print Assumptions AdlerDeclared.adler_builtins_are.
Print Assumptions AdlerDeclared.guarded_builtins_are.
Print Assumptions AdlerDeclared.client_never_goes_wrong_declared.
Print Assumptions AdlerDeclared.guarded_never_goes_wrong_declared.
Print Assumptions AdlerDeclared.client_tests_never_true_declared.
Print Assumptions AdlerDeclared.remainder_operand_not_negative_declared.
