(** * A [break] at the end of a [switch]: what its results rest on

    Every result, with the assumptions it depends on printed.
    [tools/check_axioms.py] compiles this file.  A result here may depend
    on the six axioms in [audit/allowed-axioms.txt] and also on the five
    in [audit/execution-axioms.txt], which VST's soundness theorem and
    CompCert's semantics bring in.

    [Print Assumptions] does not show the hypotheses of a theorem.  The
    two hypotheses about external calls that [proofs/lib/Soundness.v]
    takes are in the statements of the three theorems about [last.c],
    and are not listed here.

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require EndSwitch EndSwitchSound Count InZlib Join.

(** The two programs, and the cases of a [switch]. *)
Print Assumptions EndSwitchSound.end_program_related.
Print Assumptions EndSwitchSound.select_default_end.
Print Assumptions EndSwitchSound.select_case_end.
Print Assumptions EndSwitchSound.select_end.

(** Continuations and labels. *)
Print Assumptions EndSwitchSound.mc_call_cont.
Print Assumptions EndSwitchSound.mc_is_call_cont.
Print Assumptions EndSwitchSound.mc_any.
Print Assumptions EndSwitchSound.find_label_end.
Print Assumptions EndSwitchSound.find_label_same.

(** The simulation. *)
Print Assumptions EndSwitchSound.step_sim.
Print Assumptions EndSwitchSound.initial_sim.
Print Assumptions EndSwitchSound.final_sim.
Print Assumptions EndSwitchSound.end_forward.
Print Assumptions EndSwitchSound.end_backward.

(** The theorem. *)
Print Assumptions EndSwitchSound.switches_ended_behaviour.
Print Assumptions EndSwitchSound.switches_ended.

(** What the transformation changes, and where zlib has it. *)
Print Assumptions Count.nothing_to_end.
Print Assumptions Count.function_as_it_was.
Print Assumptions InZlib.in_inflate.
Print Assumptions InZlib.in_inftrees.
Print Assumptions InZlib.in_infback.
Print Assumptions InZlib.in_inffast.
Print Assumptions InZlib.in_deflate.
Print Assumptions InZlib.in_gzlib.
Print Assumptions InZlib.in_gzread.
Print Assumptions InZlib.in_zutil.

(** The small program. *)
Print Assumptions Join.written_runs_off_the_end.
Print Assumptions Join.main_as_it_was.
Print Assumptions Join.ended_prog_is_the_transformation.
Print Assumptions Join.body_choose.
Print Assumptions Join.body_main.
Print Assumptions Join.ended_verified.
Print Assumptions Join.ended_starts.
Print Assumptions Join.ended_never_goes_wrong.
Print Assumptions Join.written_never_goes_wrong.
Print Assumptions Join.written_behaves_as_ended.
