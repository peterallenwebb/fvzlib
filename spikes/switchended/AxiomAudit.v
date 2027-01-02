(** * A [break] at the end of a [switch]: what its results rest on

    Every lemma, theorem and example of the spike is printed, here or in
    [ExecutionAudit.v], with the assumptions it depends on.
    [tools/check_axioms.py], given [--complete], compiles both files and
    requires that none is left out, and that none is printed twice.

    A result printed here may depend on the six axioms in
    [audit/allowed-axioms.txt] and on no other.  The proofs in VST of the
    small program's contracts are here, and so is every step of the
    argument that is not about how a program runs.  The results that are
    about how a program runs rest on more, and are in [ExecutionAudit.v].

    The modules are required and not imported, so each axiom is printed
    under one fixed name. *)

Require EndSwitch EndSwitchSound SwitchCount InZlib Join.

(** The two programs, and the cases of a [switch]. *)
Print Assumptions EndSwitchSound.end_program_related.
Print Assumptions EndSwitchSound.end_cases_one.
Print Assumptions EndSwitchSound.end_cases_cons.
Print Assumptions EndSwitchSound.select_default_end.
Print Assumptions EndSwitchSound.select_case_end.
Print Assumptions EndSwitchSound.select_end.

(** Continuations and labels. *)
Print Assumptions EndSwitchSound.mc_call_cont.
Print Assumptions EndSwitchSound.mc_is_call_cont.
Print Assumptions EndSwitchSound.mc_any.
Print Assumptions EndSwitchSound.found_or.
Print Assumptions EndSwitchSound.found_none.
Print Assumptions EndSwitchSound.find_label_end.
Print Assumptions EndSwitchSound.find_label_same.

(** What the two programs have in common. *)
Print Assumptions EndSwitchSound.related.
Print Assumptions EndSwitchSound.cenv_same.
Print Assumptions EndSwitchSound.symbols_same.
Print Assumptions EndSwitchSound.senv_same.
Print Assumptions EndSwitchSound.type_of_trfd.
Print Assumptions EndSwitchSound.function_found.
Print Assumptions EndSwitchSound.eval_expr'.
Print Assumptions EndSwitchSound.eval_lvalue'.
Print Assumptions EndSwitchSound.eval_exprlist'.
Print Assumptions EndSwitchSound.assign_loc'.
Print Assumptions EndSwitchSound.function_entry_same.
Print Assumptions EndSwitchSound.function_entry_ended.

(** Where the two start and end, and a behaviour carried along a
    simulation.  The step between is in [ExecutionAudit.v]. *)
Print Assumptions EndSwitchSound.initial_sim.
Print Assumptions EndSwitchSound.final_sim.
Print Assumptions EndSwitchSound.forward_safe_only.

(** What the transformation changes, and where zlib has it. *)
Print Assumptions SwitchCount.nothing_to_end.
Print Assumptions SwitchCount.function_as_it_was.
Print Assumptions SwitchCount.counted_though_it_cannot_run_off.
Print Assumptions SwitchCount.still_no_case_for_it.
Print Assumptions InZlib.in_inflate.
Print Assumptions InZlib.in_inftrees.
Print Assumptions InZlib.in_infback.
Print Assumptions InZlib.in_inffast.
Print Assumptions InZlib.in_deflate.
Print Assumptions InZlib.in_gzlib.
Print Assumptions InZlib.in_gzread.
Print Assumptions InZlib.in_zutil.
Print Assumptions InZlib.in_the_other_files.

(** The small program: what it is, its contracts proven in VST, and that
    it can start. *)
Print Assumptions Join.written_runs_off_the_end.
Print Assumptions Join.main_as_it_was.
Print Assumptions Join.ended_prog_is_the_transformation.
Print Assumptions Join.body_choose.
Print Assumptions Join.body_main.
Print Assumptions Join.ended_verified.
Print Assumptions Join.ended_starts.
