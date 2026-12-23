(** * A client that lets zlib make its state: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    four hypotheses of the theorems of [CarriedInit.v] are in their
    statements and are not listed here.  That the contracts for
    [memcpy], [memset], [zcalloc] and [zcfree] are assumed shows as one
    of them, [outside_functions_meet].

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Whole InitContracts InitClient StateWhole Ptrs InitResets InitMake.
Require HState HCaseType HCaseTypedo HCaseStored HCaseCopy HCaseCheck HCleanup HBlocksInv HBlocksPlace0 HBlocksPlace1 HBlocksPlace2 HBlocksPlace3 HBlocksPlace4 HCaseHead HBlocksPlaceHead HJoin ClientState EndProof MainProof WholeProg CarriedInit.
Require OldContract.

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

(** [inflate] from the mode init leaves, from pieces; [inflateEnd];
    [main]; the whole program; and the statement about executions. *)
(* HState.v *)
Print Assumptions HState.use_piece.
Print Assumptions HState.use_returning_piece.
Print Assumptions HState.use_whole.
Print Assumptions HState.once_round.
Print Assumptions HState.use_returning_whole.
Print Assumptions HState.switch_runs.
Print Assumptions HState.with_gvars.
(* HCaseType.v *)
Print Assumptions HCaseType.type_runs_on.
(* HCaseTypedo.v *)
Print Assumptions HCaseTypedo.typedo_header.
Print Assumptions HCaseTypedo.typedo_last.
(* HCaseStored.v *)
Print Assumptions HCaseStored.stored_agree.
(* HCaseCopy.v *)
Print Assumptions HCaseCopy.copy_runs_on.
Print Assumptions HCaseCopy.copy_some.
Print Assumptions HCaseCopy.copy_none.
(* HCaseCheck.v *)
Print Assumptions HCaseCheck.check_runs_on.
Print Assumptions HCaseCheck.length_runs_on.
(* HCleanup.v *)
Print Assumptions HCleanup.cleanup_done_0_none.
Print Assumptions HCleanup.cleanup_done_1_none.
Print Assumptions HCleanup.cleanup_bad_0_none.
Print Assumptions HCleanup.cleanup_bad_1_none.
Print Assumptions HCleanup.cleanup_done_0_some.
Print Assumptions HCleanup.cleanup_done_1_some.
Print Assumptions HCleanup.cleanup_bad_0_some.
Print Assumptions HCleanup.cleanup_bad_1_some.
Print Assumptions HCleanup.cleanup_returns.
(* HBlocksPlace0.v *)
Print Assumptions HBlocksPlace0.blocks_place_0.
(* HBlocksPlace1.v *)
Print Assumptions HBlocksPlace1.blocks_place_1.
(* HBlocksPlace2.v *)
Print Assumptions HBlocksPlace2.blocks_place_2.
(* HBlocksPlace3.v *)
Print Assumptions HBlocksPlace3.blocks_place_3.
(* HBlocksPlace4.v *)
Print Assumptions HBlocksPlace4.blocks_place_4.
(* HCaseHead.v *)
Print Assumptions HCaseHead.run_head.
Print Assumptions HCaseHead.head_raw.
(* HBlocksPlaceHead.v *)
Print Assumptions HBlocksPlaceHead.blocks_place_head.
(* HJoin.v *)
Print Assumptions HJoin.body_inflate_raw_stored.
(* ClientState.v *)
Print Assumptions ClientState.other_made_is.
Print Assumptions ClientState.unmade_is.
Print Assumptions ClientState.end_rest_is.
Print Assumptions ClientState.sat_next_in.
Print Assumptions ClientState.sat_avail_in.
Print Assumptions ClientState.sat_total_in.
Print Assumptions ClientState.sat_next_out.
Print Assumptions ClientState.sat_avail_out.
Print Assumptions ClientState.sat_total_out.
Print Assumptions ClientState.sat_msg.
Print Assumptions ClientState.sat_state.
Print Assumptions ClientState.sat_zalloc.
Print Assumptions ClientState.sat_zfree.
Print Assumptions ClientState.sat_opaque.
Print Assumptions ClientState.sat_data_type.
Print Assumptions ClientState.sat_adler.
Print Assumptions ClientState.sat_reserved.
Print Assumptions ClientState.stream_as_fields.
(* EndProof.v *)
Print Assumptions EndProof.body_inflateEnd.
(* MainProof.v *)
Print Assumptions MainProof.body_main.
(* WholeProg.v *)
Print Assumptions WholeProg.whole_verified.
(* CarriedInit.v *)
Print Assumptions CarriedInit.aligned_b_sound.
Print Assumptions CarriedInit.starts.
Print Assumptions CarriedInit.split_starts.
Print Assumptions CarriedInit.split_never_goes_wrong.
Print Assumptions CarriedInit.client_never_goes_wrong.
Print Assumptions CarriedInit.client_behaves_as_split.
(* OldContract.v *)
Print Assumptions OldContract.old_from_new.
