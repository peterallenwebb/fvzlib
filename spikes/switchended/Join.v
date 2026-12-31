(** * A program whose [switch] runs off its end, and never goes wrong

    [last.c] is a whole program.  The [switch] of its function [choose]
    has the shape of the one in zlib's [inflate_table]: its last case
    runs off the end with no [break], and VST's rule for a [switch]
    gives no way out of a case that does.  This file shows that the
    theorem of [EndSwitchSound.v] joins what VST can prove to the
    program as it is written.

    In order:

    - [ended_prog] is the program with the [switch] of [choose] ended
      by a [break], and it is what the transformation computes:
      [ended_prog_is_the_transformation].
    - Each function of [ended_prog] is proven against a contract, and
      the whole of it is verified in VST: [ended_verified].
    - So it never goes wrong: [ended_never_goes_wrong], by
      [proofs/lib/Soundness.v].
    - So the program as written never goes wrong:
      [written_never_goes_wrong], by [switches_ended].  And whatever it
      does, the program with the [break] does:
      [written_behaves_as_ended].

    The limits.  One small program of ours.  The statement is that it
    does not get stuck: the values it computes are not in it.  It holds
    under the two hypotheses about external calls that
    [proofs/lib/Soundness.v] takes.  The contract of [choose] asks for a
    value that one of the cases names: for any other, the [switch] is
    left with no case run, and VST's rule gives no way out of that
    either. *)

Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors.
From fvzlib.proofs.lib Require Import Executions Soundness.
Require Import EndSwitch EndSwitchSound.
Require Import last_clight.

(** ** The program with its [switch] ended *)

Definition f_choose_ended : function :=
  ltac:(let r := eval cbv -[_kind _out _base _match tuint tint tptr Int.repr
                             cc_default]
                 in (end_fun f_choose) in
        exact r).

Example written_runs_off_the_end : f_choose_ended <> f_choose.
Proof. discriminate. Qed.

(** [main] has no [switch], and the transformation leaves it as it was. *)
Example main_as_it_was : end_fun f_main = f_main.
Proof. reflexivity. Qed.

Ltac swap_one l :=
  lazymatch l with
  | (?id, Gfun (Internal f_choose)) :: ?rest =>
      let r := swap_one rest in
      constr:((id, Gfun (Internal f_choose_ended)) :: r)
  | ?d :: ?rest => let r := swap_one rest in constr:(d :: r)
  | nil => constr:(@nil (ident * globdef Clight.fundef type))
  end.

Definition ended_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let l := eval unfold global_definitions in global_definitions in
        let r := swap_one l in exact r).

Definition ended_prog : Clight.program :=
  Clightdefs.mkprogram composites ended_definitions public_idents _main
    Logic.I.

Example ended_prog_is_the_transformation :
  end_program [_choose] prog = ended_prog.
Proof. vm_compute. reflexivity. Qed.

(** ** Contracts *)

#[export] Instance CompSpecs : compspecs. make_compspecs ended_prog. Defined.
Definition Vprog : varspecs. mk_varspecs ended_prog. Defined.

Definition base_of (kind : Z) : Z :=
  if Z.eq_dec kind 1 then 1 else if Z.eq_dec kind 2 then 2 else 0.
Definition match_of (kind : Z) : Z :=
  if Z.eq_dec kind 0 then 20 else if Z.eq_dec kind 1 then 257 else 0.

Definition choose_spec : ident * funspec :=
 DECLARE _choose
  WITH kind : Z, out : val, sh : share
  PRE [ tuint, tptr tuint ]
    PROP (0 <= kind <= 2; writable_share sh)
    PARAMS (Vint (Int.repr kind); out)
    SEP (data_at_ sh tuint out)
  POST [ tuint ]
    PROP ()
    RETURN (Vint (Int.repr (base_of kind)))
    SEP (data_at sh tuint (Vint (Int.repr (match_of kind))) out).

Definition main_spec : ident * funspec :=
 DECLARE _main
  WITH gv : globals
  PRE [] main_pre ended_prog tt gv
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).

Definition Gprog : funspecs :=
  ltac:(with_library ended_prog [choose_spec; main_spec]).

Lemma body_choose : semax_body Vprog Gprog f_choose_ended choose_spec.
Proof.
  start_function.
  forward. forward.
  forward_if
    (PROP ()
     LOCAL (temp _base (Vint (Int.repr (base_of kind)));
            temp _match (Vint (Int.repr (match_of kind)));
            temp _out out)
     SEP (data_at_ sh tuint out)).
  - (* case 0 *)
    forward. forward.
    entailer!.
  - (* case 1 *)
    forward. forward. forward.
    entailer!.
  - (* case 2, which the program as written leaves by running off its end *)
    forward. forward.
    entailer!.
  - (* no case *)
    exfalso. rewrite !Int.unsigned_repr in * by rep_lia. lia.
  - forward. forward.
Qed.

Lemma body_main : semax_body Vprog Gprog f_main main_spec.
Proof.
  start_function.
  forward_call (0, v_match, Tsh).
  forward_call (1, v_match, Tsh).
  forward_call (2, v_match, Tsh).
  forward.
  cancel.
Qed.

(** ** The whole program with its [switch] ended *)

#[local] Existing Instance NullExtension.Espec.

Lemma ended_verified : semax_prog ended_prog tt Vprog Gprog.
Proof.
  prove_semax_prog.
  semax_func_cons body_choose.
  semax_func_cons body_main.
Qed.

Lemma ended_starts : exists m, Genv.init_mem ended_prog = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  assert (F : forallb (fun d : ident * globdef Clight.fundef type =>
                         match snd d with Gfun _ => true | Gvar _ => false end)
                (AST.prog_defs ended_prog) = true) by reflexivity.
  rewrite forallb_forall in F. specialize (F _ Hin). discriminate.
Qed.

Theorem ended_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong ended_prog.
Proof.
  intros Jsub det. destruct ended_starts as (m0 & Hm).
  pose proof ended_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong Jsub det ended_prog _ _ m0
            f_main V Hm).
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** The program as written *)

(** The program as clightgen gives it, whose [switch] runs off its end,
    never goes wrong. *)
Theorem written_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong prog.
Proof.
  intros Jsub det.
  apply (switches_ended [_choose]).
  rewrite ended_prog_is_the_transformation.
  exact (ended_never_goes_wrong Jsub det).
Qed.

(** And whatever it does, the program with the [break] does. *)
Theorem written_behaves_as_ended :
  more_permission_same_call -> inline_calls_deterministic ->
  forall beh,
  program_behaves (Clight.semantics2 prog) beh ->
  program_behaves (Clight.semantics2 ended_prog) beh.
Proof.
  intros Jsub det beh B.
  rewrite <- ended_prog_is_the_transformation.
  apply (switches_ended_behaviour [_choose]); [| exact B].
  rewrite ended_prog_is_the_transformation.
  exact (ended_never_goes_wrong Jsub det).
Qed.
