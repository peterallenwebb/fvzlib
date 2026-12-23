(** * The outside functions, assumed of bytes: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    four hypotheses about the bytes of memory, and the three others, are
    in the statement of [ClientBytes.client_never_goes_wrong_bytes], and
    are not listed here.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Rebuilt Ghost AfterCall ExtSpec ExtNames BytesAt BytesData AfterStore
  MemBytes SetGet AfterFresh SizedModel MemsetModel MemcpyModel CanHold
  ClientBytes.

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
