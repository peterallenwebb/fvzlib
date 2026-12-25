(** * The client that is fed from outside ends

    [InputSafe.v] shows that the program with ticks never goes
    wrong, given what is assumed of [next].  This file carries that to
    the program as clightgen gives it: it ends, within a bound. *)

From compcert Require Import Coqlib Maps Integers AST Ctypes Values Memory
  Events Globalenvs Smallstep Behaviors Clight Clightdefs.
From Stdlib Require Import List Lia Classical.
From fvzlib.proofs.lib Require Import Executions Soundness OutsideSound
  DeclaredSound Ticks
  TickStatements TickBound EraseGlobals EraseSound TickCount StepCount
  EraseSteps.
From fvzlib.proofs.adler32 Require Import Ticked StepBound.
Require Import input_clight NextModel InputTicked InputProg InputSafe InputBytes.
Import ListNotations.

(** ** The program as written can be instrumented *)

Lemma not_in_by_computation (x : ident) l :
  existsb (Pos.eqb x) l = false -> ~ In x l.
Proof.
  intros H Hin.
  assert (existsb (Pos.eqb x) l = true).
  { apply existsb_exists. exists x. split; auto. apply Pos.eqb_refl. }
  congruence.
Qed.

Definition new_in_function_b (id : ident) (f : function) : bool :=
  negb (existsb (Pos.eqb id) (var_names (fn_params f))) &&
  negb (existsb (Pos.eqb id) (var_names (fn_vars f))) &&
  negb (existsb (Pos.eqb id) (var_names (fn_temps f))) &&
  negb (stmt_uses id (fn_body f)).

Lemma new_in_function_by_computation id f :
  new_in_function_b id f = true -> new_in_function id f.
Proof.
  unfold new_in_function_b, new_in_function. intros H.
  apply andb_prop in H. destruct H as [H H4].
  apply andb_prop in H. destruct H as [H H3].
  apply andb_prop in H. destruct H as [H1 H2].
  apply negb_true_iff in H1, H2, H3, H4.
  split; [| split; [| split]]; auto using not_in_by_computation.
Qed.

Definition fed_functions_list : list function :=
  [f_adler32_z; f_adler32; f_adler32_combine_; f_adler32_combine;
   f_adler32_combine64; f_take; f_main].

Lemma fed_functions id f :
  In (id, Gfun (Internal f)) (Ctypes.prog_defs prog) ->
  In f fed_functions_list.
Proof.
  intros Hin. change (In (id, Gfun (Internal f)) global_definitions) in Hin.
  unfold global_definitions in Hin.
  repeat (destruct Hin as [Hin | Hin];
          [first [ discriminate Hin
                 | injection Hin as <- <-;
                   unfold fed_functions_list;
                   repeat first [left; reflexivity | right] ] |]).
  contradiction.
Qed.

Lemma fed_no_data : counter_not_in_data prog.
Proof.
  intros id v ofs Hin. change (In (id, Gvar v) global_definitions) in Hin.
  unfold global_definitions in Hin.
  repeat (destruct Hin as [Hin | Hin]; [discriminate Hin |]).
  contradiction.
Qed.

Lemma fed_can_be_instrumented : can_be_instrumented prog.
Proof.
  split; [split | split; [| split]].
  - apply not_in_by_computation. vm_compute. reflexivity.
  - intros id f Hin. apply fed_functions in Hin.
    assert (F : forallb (fun f => new_in_function_b _fvz_ticks f &&
                                  new_in_function_b _fvz_t f &&
                                  new_in_function_b _fvz_exhausted f)
                  fed_functions_list = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in F. specialize (F _ Hin).
    apply andb_prop in F. destruct F as [F F3].
    apply andb_prop in F. destruct F as [F1 F2].
    split; [| split]; apply new_in_function_by_computation; assumption.
  - apply not_in_by_computation. vm_compute. reflexivity.
  - exact fed_no_data.
  - intros id f Hin. apply fed_functions in Hin.
    assert (F : forallb (fun f => TickBound.plain (fn_body f)) fed_functions_list
                = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in F. exact (F _ Hin).
Qed.

(** ** Few ticks mean few steps *)

Definition ticked_fed_functions : list function :=
  f_main_ticked :: f_take_ticked :: ticked_functions.

Example ticked_fed_sizes :
  map (fun f => size (fn_body f)) ticked_fed_functions = [44; 71; 689; 24; 74; 24; 24]%nat.
Proof. reflexivity. Qed.

Lemma funct_in (p : Clight.program) b fd :
  Genv.find_funct_ptr (globalenv p) b = Some fd ->
  exists id, In (id, Gfun fd) (AST.prog_defs p).
Proof.
  intros H. exact (Genv.find_funct_ptr_inversion (program_of_program p) _ H).
Qed.

Lemma ticked_prog_functions b f :
  Genv.find_funct_ptr (globalenv ticked_prog) b = Some (Internal f) ->
  In f ticked_fed_functions.
Proof.
  intros H. apply funct_in in H. destruct H as (id & Hin).
  change (In (id, Gfun (Internal f)) ticked_definitions) in Hin.
  unfold ticked_definitions in Hin.
  repeat (destruct Hin as [Hin | Hin];
          [first [ discriminate Hin
                 | injection Hin as <- <-;
                   unfold ticked_fed_functions, ticked_functions;
                   repeat first [left; reflexivity | right] ] |]).
  contradiction.
Qed.

Lemma ticked_fed_instrumented f : In f ticked_fed_functions -> instrumented f.
Proof.
  intros [<- | [<- | H]].
  - exact (instrument_function_instrumented f_main eq_refl).
  - exact (instrument_function_instrumented f_take eq_refl).
  - apply all_instrumented. exact H.
Qed.

Lemma ticked_fed_small f :
  In f ticked_fed_functions -> (size (fn_body f) <= 689)%nat.
Proof.
  intros H.
  pose proof (in_map (fun f => size (fn_body f)) _ _ H) as Hin.
  rewrite ticked_fed_sizes in *. simpl in *. lia.
Qed.

Theorem ticked_fed_steps_by_ticks :
  forall b fd args m s n c,
    Genv.find_funct_ptr (globalenv ticked_prog) b = Some fd ->
    run (globalenv ticked_prog) (function_entry2 (globalenv ticked_prog))
        (Callstate fd args Kstop m) n c s ->
    (n <= 689 * (c + 1) + 2)%nat.
Proof.
  apply (bounded_ticks_bound_steps_holds (globalenv ticked_prog) _ 689%nat).
  intros b f Hf. apply ticked_prog_functions in Hf.
  split; [apply ticked_fed_instrumented | apply ticked_fed_small]; exact Hf.
Qed.

(** ** The program as written ends *)

Section END.
Hypothesis Jsub : more_permission_same_call.
Hypothesis One : DeclaredSound.declared_inline_one_result ticked_prog.
Hypothesis Hnext : behaves_as next_ef model_next.

(** 689 * (4374 + 1) + 2. *)
Definition step_limit : nat := 689 * 4375 + 2.

Lemma ticked_fed_bounded s0 :
  initial_state ticked_prog s0 -> forall n c s,
  run (globalenv ticked_prog) (function_entry2 (globalenv ticked_prog))
      s0 n c s ->
  (n <= step_limit)%nat.
Proof.
  intros Hi n c s Hrun.
  assert (Hc : Z.of_nat c <= 4374).
  { pose proof (counter_counts budget prog fed_can_be_instrumented
                  s0 n c s) as C.
    rewrite <- ticked_prog_is in C. specialize (C Hi Hrun).
    assert (E : Int64.unsigned budget = 4374) by reflexivity.
    rewrite E in C. exact C. }
  destruct (initial_is_call _ _ Hi) as (b & fd & m & -> & Hfd).
  pose proof (ticked_fed_steps_by_ticks _ _ _ _ _ _ _ Hfd Hrun) as Hn.
  unfold step_limit. lia.
Qed.

Lemma ticked_fed_terminates :
  forall beh, program_behaves (semantics2 ticked_prog) beh ->
  exists t r, beh = Terminates t r.
Proof.
  apply (bounded_program_terminates ticked_prog step_limit).
  - exact ticked_fed_bounded.
  - exact (ticked_fed_never_goes_wrong_bytes Jsub One Hnext).
Qed.

(** The program as clightgen gives it, with no tick and no counter:
    every behavior it has is a run that returns, whatever [next] writes
    and whatever length it answers within its contract. *)
Theorem fed_terminates :
  forall beh, program_behaves (semantics2 prog) beh ->
  exists t r, beh = Terminates t r.
Proof.
  intros beh H. apply ticked_fed_terminates.
  rewrite ticked_prog_is. apply erasure_preserves_behavior.
  - exact fed_can_be_instrumented.
  - rewrite <- ticked_prog_is. exact (ticked_fed_never_goes_wrong_bytes Jsub One Hnext).
  - exact H.
Qed.

Theorem fed_bounded s0 k s :
  initial_state prog s0 -> nsteps (globalenv prog) k s0 s ->
  (k <= step_limit)%nat.
Proof.
  intros I NS.
  assert (N : never_goes_wrong (instrument_program budget prog)).
  { rewrite <- ticked_prog_is. exact (ticked_fed_never_goes_wrong_bytes Jsub One Hnext). }
  destruct (erased_steps_within budget prog fed_can_be_instrumented N
              s0 k s I NS) as (t0 & n & ts & TI & TNS & LE).
  rewrite <- ticked_prog_is in TI, TNS.
  destruct (nsteps_run _ _ _ _ TNS) as (c & RUN).
  pose proof (ticked_fed_bounded _ TI _ _ _ RUN). lia.
Qed.

End END.
