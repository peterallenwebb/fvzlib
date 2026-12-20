(** What the results of this spike rest on.  [tools/check_axioms.py]
    compiles this file and requires each printed axiom to be in
    [audit/allowed-axioms.txt]. *)

Require Pieces State.
Require CaseType CaseTypedo CaseStored CaseStoredBad CaseCopy CaseCheck.
Require Cleanup JoinInside.
Require BlocksPlace0 BlocksPlace1 BlocksPlace2 BlocksPlace3 BlocksPlace4.
Require JoinBlocks.
Require WrongPlace0 WrongPlace1 WrongPlace2 JoinWrong.
Require Largest CleanupShort CodelensNoInput CodelensNoEnd.

(* the pieces are the function's *)
Print Assumptions Pieces.split_body_is_the_body.
Print Assumptions Pieces.loop_body_has_the_switch.
Print Assumptions Pieces.run_type.
Print Assumptions Pieces.run_bad.

(* the rules for using a piece *)
Print Assumptions State.use_piece.
Print Assumptions State.use_returning_piece.
Print Assumptions State.use_whole.
Print Assumptions State.use_returning_whole.
Print Assumptions State.once_round.
Print Assumptions State.switch_runs.
Print Assumptions State.with_gvars.

(* the lemmas for the cases and for the cleanup code *)
Print Assumptions CaseType.type_runs_on.
Print Assumptions CaseTypedo.typedo_header.
Print Assumptions CaseTypedo.typedo_last.
Print Assumptions CaseStored.stored_agree.
Print Assumptions CaseStoredBad.stored_disagree.
Print Assumptions CaseCopy.copy_runs_on.
Print Assumptions CaseCopy.copy_some.
Print Assumptions CaseCopy.copy_none.
Print Assumptions CaseCheck.check_runs_on.
Print Assumptions CaseCheck.length_runs_on.
Print Assumptions Cleanup.cleanup_returns.

(* the lemmas for the places *)
Print Assumptions BlocksPlace0.blocks_place_0.
Print Assumptions BlocksPlace1.blocks_place_1.
Print Assumptions BlocksPlace2.blocks_place_2.
Print Assumptions BlocksPlace3.blocks_place_3.
Print Assumptions BlocksPlace4.blocks_place_4.
Print Assumptions WrongPlace0.wrong_place_0.
Print Assumptions WrongPlace1.wrong_place_1.
Print Assumptions WrongPlace2.wrong_place_2.

(* the contracts *)
Print Assumptions JoinInside.body_inflate_stored_blocks_in_pieces.
Print Assumptions JoinBlocks.body_inflate_stored_blocks_by_places.
Print Assumptions JoinWrong.body_inflate_wrong_lengths.

(* the largest case: that it is the function's, and the lemmas for two
   paths through it *)
Print Assumptions Largest.run_codelens.
Print Assumptions Largest.leave_copy_is_the_cleanup.
Print Assumptions CleanupShort.cleanup_short.
Print Assumptions CodelensNoInput.codelens_no_input.
Print Assumptions CodelensNoEnd.codelens_no_end.
