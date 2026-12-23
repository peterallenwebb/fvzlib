(** * An outside allocator: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    hypothesis that the outside functions meet their contracts is in the
    statement of [Carried.alloc_program_never_goes_wrong], and is not
    listed here.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Contracts Assumed Carried Rebuilt Ghost Split Model.

(** The small program in VST's logic. *)
Print Assumptions Contracts.body_main.
Print Assumptions Assumed.assumed_verified.

(** The statement about executions. *)
Print Assumptions Carried.alloc_starts.
Print Assumptions Carried.alloc_program_never_goes_wrong.

(** VST's memory after an outside call. *)
Print Assumptions Rebuilt.rebuilt_fresh.
Print Assumptions Rebuilt.rebuilt_where_same.
Print Assumptions Rebuilt.rebuilt_other.
Print Assumptions Ghost.ext_compat_join_sub.
Print Assumptions Split.rebuilt_split.
Print Assumptions Split.rebuilt_after_alloc.
Print Assumptions Split.rebuilt_after_nothing.
Print Assumptions Split.rebuilt_after_free.

(** The model of the two memory functions. *)
Print Assumptions Model.alloc_mem_evolve.
Print Assumptions Model.free_mem_evolve.
Print Assumptions Model.model_zcalloc_meets.
Print Assumptions Model.model_zcfree_meets.
