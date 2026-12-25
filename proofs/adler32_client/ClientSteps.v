(** * The client with ticks: few ticks mean few steps

    [bounded_ticks_bound_steps_holds], in [proofs/lib/TickBound.v], is
    about programs whose functions all have the instrumented form.  This
    file checks that of the six functions of the client with ticks, and
    states the bound: an execution that has spent [c] ticks has taken at
    most [689 * (c + 1) + 2] steps.

    [ClientTicked.v] shows that this program never goes wrong, so no tick
    finds its counter at zero.  The two are not yet a bound on steps:
    nothing in this file shows that an execution spends at most 86
    ticks.  [counter_counts] of [proofs/lib/TickCount.v] shows it, and
    [ClientEnds.v] puts the three together.

    This file needs CompCert only. *)

From compcert Require Import Coqlib AST Ctypes Globalenvs Clight.
From Stdlib Require Import List Lia.
From fvzlib.proofs.lib Require Import Ticks TickStatements TickBound.
From fvzlib.proofs.adler32 Require Import Ticked StepBound.
From fvzlib.proofs.adler32_client Require Import client_clight ClientTicked.
Import ListNotations.
Local Open Scope nat_scope.

Definition ticked_client_functions : list function := f_main_ticked :: ticked_functions.

Example ticked_client_sizes :
  map (fun f => size (fn_body f)) ticked_client_functions = [140; 689; 24; 74; 24; 24].
Proof. reflexivity. Qed.

(** A function the program can call is among its definitions.  Stated for
    any program, so that nothing of the program at hand is computed. *)
Lemma funct_in (p : Clight.program) b fd :
  Genv.find_funct_ptr (globalenv p) b = Some fd ->
  exists id, In (id, Gfun fd) (AST.prog_defs p).
Proof.
  intros H. exact (Genv.find_funct_ptr_inversion (program_of_program p) _ H).
Qed.

(** Every function the program with ticks defines is one of the six. *)
Lemma ticked_prog_functions b f :
  Genv.find_funct_ptr (globalenv ticked_prog) b = Some (Internal f) ->
  In f ticked_client_functions.
Proof.
  intros H. apply funct_in in H. destruct H as (id & Hin).
  change (In (id, Gfun (Internal f)) ticked_definitions) in Hin.
  unfold ticked_definitions in Hin.
  repeat (destruct Hin as [Hin | Hin];
          [first [ discriminate Hin
                 | injection Hin as <- <-;
                   unfold ticked_client_functions, ticked_functions;
                   repeat first [left; reflexivity | right] ] |]).
  contradiction.
Qed.

Lemma ticked_client_instrumented f : In f ticked_client_functions -> instrumented f.
Proof.
  intros [<- | H].
  - exact (instrument_function_instrumented f_main eq_refl).
  - apply all_instrumented. exact H.
Qed.

Lemma ticked_client_small f : In f ticked_client_functions -> size (fn_body f) <= 689.
Proof.
  intros H.
  pose proof (in_map (fun f => size (fn_body f)) _ _ H) as Hin.
  rewrite ticked_client_sizes in *. simpl in *. lia.
Qed.

(** An execution of the client with ticks that has spent [c] ticks has
    taken at most [689 * (c + 1) + 2] steps. *)
Theorem ticked_client_steps_by_ticks :
  forall b fd args m s n c,
    Genv.find_funct_ptr (globalenv ticked_prog) b = Some fd ->
    run (globalenv ticked_prog) (function_entry2 (globalenv ticked_prog))
        (Callstate fd args Kstop m) n c s ->
    n <= 689 * (c + 1) + 2.
Proof.
  apply (bounded_ticks_bound_steps_holds (globalenv ticked_prog) _ 689).
  intros b f Hf. apply ticked_prog_functions in Hf.
  split; [apply ticked_client_instrumented | apply ticked_client_small]; exact Hf.
Qed.
