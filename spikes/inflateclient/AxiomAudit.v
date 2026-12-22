(** * A client of [inflate], carried to executions: what its results
      rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    four hypotheses of the theorems of [Carried.v] are in their
    statements and are not listed here.  That the contract for [memcpy]
    is assumed shows as one of them, [outside_functions_meet].

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Whole StateMem Client ClientMain ClientWhole Carried.

(** The client is zlib's [inflate.c], and the two transformations give
    the function the contracts are about. *)
Print Assumptions Whole.inflate_same.
Print Assumptions Whole.both_apply.
Print Assumptions Whole.inflate_is_split.
Print Assumptions Client.split_prog_is_both.

(** The two structures as their bytes. *)
Print Assumptions StateMem.state_as_pieces.
Print Assumptions StateMem.stream_as_pieces.
Print Assumptions StateMem.state_fold.
Print Assumptions StateMem.stream_fold.

(** [main], and the whole program in VST's logic. *)
Print Assumptions Client.body_no_alloc.
Print Assumptions Client.body_no_free.
Print Assumptions ClientMain.body_main.
Print Assumptions ClientWhole.whole_verified.

(** The statements about executions. *)
Print Assumptions Carried.split_starts.
Print Assumptions Carried.split_never_goes_wrong.
Print Assumptions Carried.client_never_goes_wrong.
Print Assumptions Carried.client_behaves_as_split.
