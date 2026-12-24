(** * An outside call: what the results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    hypothesis that the outside functions meet their contracts is in the
    statement of [Carried.outside_program_never_goes_wrong], and is not
    listed here.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require Contracts NoOutside Assumed Carried.
From fvzlib.proofs.lib Require OutsideSound.

(** The functions of the small program, one at a time. *)
Print Assumptions Contracts.body_main.
Print Assumptions Contracts.body_refused.

(** With VST's empty specification, a verified program reaches no call
    of an outside function. *)
Print Assumptions NoOutside.no_outside_call.

(** The whole program, verified against a specification made from the
    contracts. *)
Print Assumptions Assumed.assumed_verified.

(** The general theorem, and what it gives for the small program. *)
Print Assumptions OutsideSound.dry_of_fits.
Print Assumptions OutsideSound.add_funspecs_pre_typed.
Print Assumptions OutsideSound.verified_program_with_outside_calls_never_goes_wrong.
Print Assumptions Carried.outside_program_never_goes_wrong.
