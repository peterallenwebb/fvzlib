(** * Adler-32: few ticks mean few steps

    [bounded_ticks_bound_steps_holds], in [proofs/lib/TickBound.v], is about
    programs whose functions all have the instrumented form.  This file
    checks that the five functions of [adler32.c] with ticks have that
    form, computes their sizes, and states the bound for a program made of
    them.

    This is half of what a statement about time needs, and the smaller
    half.  It counts steps of CompCert's semantics against ticks spent.
    How many ticks a call spends is in the contracts with a cost bound,
    which are statements in VST's logic.  Those contracts are taken
    through VST's soundness theorem for one program, the client with
    ticks, in [proofs/adler32_client/ClientTicked.v].  That shows no tick
    of it finds the counter at zero.  Since 2026-12-24 the rest is done
    for that program, in [proofs/adler32_client/ClientEnds.v]: the ticks
    an execution spends are bounded by [counter_counts] of
    [proofs/lib/TickCount.v], and the client without ticks is reached by
    [erasure_preserves_behavior] of [proofs/lib/EraseSound.v].  It ends.
    There is no theorem that a call from another caller terminates. *)

From compcert Require Import Coqlib AST Ctypes Globalenvs Clight.
From Stdlib Require Import List Lia.
From fvzlib.proofs.lib Require Import Ticks TickStatements TickBound.
From fvzlib.proofs.adler32 Require Import adler32_clight Ticked.
Import ListNotations.
Local Open Scope nat_scope.

Definition ticked_functions : list function :=
  [f_adler32_z_ticked; f_adler32_ticked; f_adler32_combine__ticked;
   f_adler32_combine_ticked; f_adler32_combine64_ticked].

(** None of the five original bodies has a jump or a label, so each
    function with ticks has the form the theorem asks for. *)
Lemma all_instrumented f : In f ticked_functions -> instrumented f.
Proof.
  simpl. intros [<- | [<- | [<- | [<- | [<- | []]]]]].
  - exact (instrument_function_instrumented f_adler32_z eq_refl).
  - exact (instrument_function_instrumented f_adler32 eq_refl).
  - exact (instrument_function_instrumented f_adler32_combine_ eq_refl).
  - exact (instrument_function_instrumented f_adler32_combine eq_refl).
  - exact (instrument_function_instrumented f_adler32_combine64 eq_refl).
Qed.

(** Their sizes, in the order of the list.  The largest is [adler32_z],
    with its two loops that are unrolled sixteen times. *)
Example sizes :
  map (fun f => size (fn_body f)) ticked_functions = [689; 24; 74; 24; 24].
Proof. reflexivity. Qed.

Lemma all_small f : In f ticked_functions -> size (fn_body f) <= 689.
Proof.
  intros H.
  pose proof (in_map (fun f => size (fn_body f)) _ _ H) as Hin.
  rewrite sizes in *. simpl in *. lia.
Qed.

(** Take any program whose functions are among these five.  Start one of
    them.  An execution that has spent [c] ticks has taken at most
    [689 * (c + 1) + 2] steps.

    The contracts in [CostContract.v] bound the ticks a call spends: at
    most [len / 5552 + len / 16 + 19] for [adler32_z] with a buffer.
    Putting the two together would bound the steps of a call by a linear
    function of [len].  That link is not made here.  It is made for one
    whole program, with fixed lengths, in
    [proofs/adler32_client/ClientEnds.v]. *)
Theorem adler32_steps_bounded (ge : genv) entry :
  (forall b f, Genv.find_funct_ptr ge b = Some (Internal f) ->
               In f ticked_functions) ->
  forall b fd args m s n c,
    Genv.find_funct_ptr ge b = Some fd ->
    run ge entry (Callstate fd args Kstop m) n c s ->
    n <= 689 * (c + 1) + 2.
Proof.
  intros Hin.
  apply (bounded_ticks_bound_steps_holds ge entry 689).
  intros b f Hf. split; [apply all_instrumented | apply all_small]; eauto.
Qed.
