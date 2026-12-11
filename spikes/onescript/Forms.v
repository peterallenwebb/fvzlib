(** * One proof script for several forms of a function

    A function of zlib is proven in more than one form: as it is, with
    ticks added, with guards added, or with both.  The proofs differ in a
    regular way.  This file has what a script needs so that one text can
    be run against each form.

    A form is two booleans: whether the function has ticks, and whether
    it has guards.  A file that says what one form is sets them, as
    [TICKS] and [GUARDS].  [form.py] puts the script after it, and the two
    together are compiled as one file.

    Three things in a script depend on the form.

    - A step at each tick, [tick_form], and at each guard, [guard_form].
      Where the form has no tick or no guard, the step does nothing.
    - What an invariant says of the counter.  [locals] and [counter] add
      the counter to an invariant where the form has ticks, and add
      nothing where it has not.  [if_ticks] does the same for a pure fact
      about the cost.
    - One more witness, for the ticks used, where a postcondition is
      proven: [spent_form].
    - A call: [call_form] and [result_form].  With ticks the callee is
      given what is left of the budget, and gives back what it spent. *)

Require Import VST.floyd.proofauto.
From fvzlib.proofs.lib Require Import Ticks TickLogic.

(** The local facts of an invariant.  With ticks, the global variables
    are among them, since the counter is one. *)
Definition locals (ticks : bool) (gv : globals) (l : list localdef)
  : list localdef :=
  if ticks then gvars gv :: l else l.

(** The memory of an invariant.  With ticks, the counter is part of it,
    and holds [x]. *)
Definition counter {cs : compspecs} (ticks : bool) (gv : globals) (x : Z)
    (l : list mpred) : list mpred :=
  if ticks
  then data_at Ews tulong (Vlong (Int64.repr x)) (gv _fvz_ticks) :: l
  else l.

(** A fact that is only asked for with ticks. *)
Definition if_ticks (ticks : bool) (P : Prop) : Prop :=
  if ticks then P else True.

(** An invariant as VST is to see it: the three definitions above are
    computed away, so what is left is an ordinary invariant, with the
    counter or without. *)
Ltac shape inv := eval cbv beta iota delta [locals counter if_ticks] in inv.

Ltac fwd_if inv := let i := shape inv in forward_if i.
Ltac fwd_loop inv brk :=
  let i := shape inv in let b := shape brk in forward_loop i break: b.
Ltac fwd_loop_continue inv cont brk :=
  let i := shape inv in let c := shape cont in let b := shape brk in
  forward_loop i continue: c break: b.

(** Begin the proof.  Without ticks there is no counter, and the
    contract names neither the global variables nor the counter's value.
    The script names both, in every invariant.  So here they are given
    values that are never used: [shape] removes every mention of them. *)
Ltac start_form b :=
  let b := eval cbv in b in
  start_function;
  lazymatch b with
  | true => unfold ticks in *
  | false =>
      pose proof ((fun _ : ident => Vundef) : globals) as gv;
      pose proof 0%Z as t
  end.

(** The step at a tick. *)
Ltac tick_form b :=
  let b := eval cbv in b in
  lazymatch b with true => spend_tick | false => idtac end.

(** The step at a guard.  A guard is a test that jumps to a label that
    does not exist.  VST can prove such a jump only where it cannot be
    reached, so [tac] has to refute the test. *)
Ltac guard_form b tac :=
  let b := eval cbv in b in
  lazymatch b with
  | true => forward_if True; [ exfalso; tac | forward; entailer! | ]
  | false => idtac
  end.

(** The witness for the ticks used. *)
Ltac spent_form b u :=
  let b := eval cbv in b in
  lazymatch b with true => Exists u | false => idtac end.

(** A step that only the cost needs: a fact of arithmetic about the
    bound, or the last step of an entailment about the counter.  Without
    ticks it is not run, so the proof of the plain form does not rest on
    the arithmetic of the cost. *)
Ltac cost_only_form b tac :=
  let b := eval cbv in b in
  lazymatch b with true => tac | false => idtac end.

(** A call of a function that is proven in the same form.  [w] is the
    witness of the plain contract.  With ticks the callee is also given
    the global variables and what is left of the budget, [left], and the
    counter has to be shown to hold that. *)
Ltac call_form b w left :=
  let b := eval cbv in b in
  lazymatch b with
  | true =>
      lazymatch goal with
      | g : globals |- _ => forward_call (w, g, left)
      end;
      [ unfold ticks; rewrite ?sub64_repr; cancel | ]
  | false => forward_call w
  end.

(** What a call gives back: the result [r], and with ticks the number
    [used] that the callee spent.  Without ticks [used] is given a value
    that is never used, so that the script may name it. *)
Ltac result_form b :=
  let b := eval cbv in b in
  lazymatch b with
  | true =>
      let v := fresh "vret" in
      Intros v; destruct v as [r used]; cbn [fst snd] in *
  | false => Intros r; pose proof 0%Z as used
  end.
