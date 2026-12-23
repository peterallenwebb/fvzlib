(** * A client that lets zlib make its state: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.

    The contracts for [memset], [zcalloc] and [zcfree] are assumed.
    They are not axioms and are not printed here: each is in the list of
    contracts a proof is made against.  What is proven is: if those
    functions do that, then [inflateInit2_] does this.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Whole InitContracts InitClient StateWhole Ptrs InitResets InitMake.

(** The client is zlib's [inflate.c], and the two transformations give
    the function the contracts are about. *)
Print Assumptions Whole.inflate_same.
Print Assumptions Whole.both_apply.
Print Assumptions Whole.inflate_is_split.
Print Assumptions InitClient.split_prog_is_both.

(** The fields of the state and the gaps between them. *)
Print Assumptions InitContracts.state_fields_are.
Print Assumptions InitContracts.state_gaps_are.

(** The state is its fields and its gaps. *)
Print Assumptions StateWhole.state_whole.
Print Assumptions StateWhole.state_take.
Print Assumptions StateWhole.block_is_state.
Print Assumptions StateWhole.made_fields_are.
Print Assumptions StateWhole.end_fields_are.
Print Assumptions StateWhole.codes_of_offset.

(** A function pointer whose contract is known, held as one of which
    nothing is known. *)
Print Assumptions Ptrs.zcalloc_any.
Print Assumptions Ptrs.zcfree_any.

(** The functions of the init side. *)
Print Assumptions InitResets.body_inflateStateCheck_shares.
Print Assumptions InitResets.body_inflateResetKeep.
Print Assumptions InitResets.body_inflateReset.
Print Assumptions InitResets.body_inflateReset2.
Print Assumptions InitMake.body_inflateInit2_.
