(** * A program with jumps that never goes wrong

    [jump.c] is a whole program.  Two of its functions leave a loop by a
    [goto], so VST can prove no contract for either.  This file shows
    that the theorem of [proofs/lib/JumpsSound.v] joins what VST can
    prove to the program as it is written.

    In order:

    - [removed_prog] is the program with the jumps of the two functions
      removed, and it is what the removal computes:
      [removed_prog_is_the_removal].
    - Each function of [removed_prog] is proven against a contract, and
      the whole of it is verified in VST: [removed_verified].
    - So it never goes wrong: [removed_never_goes_wrong], by
      [proofs/lib/Soundness.v].
    - So the program as written never goes wrong:
      [written_never_goes_wrong], by [jumps_removed].  And whatever it
      does, the program without jumps does: [written_behaves_as_removed].

    The two functions have the label in the two places the removal tells
    apart.  In [count_down] a statement follows the labelled one.  In
    [meet] the labelled statement is the last.

    The limits.  One small program of ours.  The statement is that it
    does not get stuck: the values it computes are not in it.  It holds
    under the two hypotheses about external calls that
    [proofs/lib/Soundness.v] takes. *)

Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors.
From fvzlib.proofs.lib Require Import Jumps Executions Soundness JumpsSound.
Require Import jump_clight.

(** ** The program without jumps *)

Definition f_count_down_removed : function :=
  ltac:(let r := eval cbv -[_n _stop _out _steps tuint tint tptr Int.repr
                             cc_default]
                 in (remove_jumps _leave f_count_down) in
        match r with Some ?f => exact f end).

Definition f_meet_removed : function :=
  ltac:(let r := eval cbv -[_n _stop tuint tint Int.repr cc_default]
                 in (remove_jumps _found f_meet) in
        match r with Some ?f => exact f end).

(** Each of the two as written has a jump, and neither has one after. *)
Example written_have_jumps :
  goto_free (fn_body f_count_down) = false /\ goto_free (fn_body f_meet) = false.
Proof. split; reflexivity. Qed.

Example removed_have_none :
  goto_free (fn_body f_count_down_removed) = true /\
  goto_free (fn_body f_meet_removed) = true.
Proof. split; reflexivity. Qed.

(** The label is in the two places the removal tells apart. *)
Example label_then_more :
  match label_parts _leave (fn_body f_count_down) with
  | Some (_, Some _) => True
  | _ => False
  end.
Proof. exact I. Qed.

Example label_last :
  match label_parts _found (fn_body f_meet) with
  | Some (_, None) => True
  | _ => False
  end.
Proof. exact I. Qed.

Ltac swap_two l :=
  lazymatch l with
  | (?id, Gfun (Internal f_count_down)) :: ?rest =>
      let r := swap_two rest in
      constr:((id, Gfun (Internal f_count_down_removed)) :: r)
  | (?id, Gfun (Internal f_meet)) :: ?rest =>
      let r := swap_two rest in
      constr:((id, Gfun (Internal f_meet_removed)) :: r)
  | ?d :: ?rest => let r := swap_two rest in constr:(d :: r)
  | nil => constr:(@nil (ident * globdef Clight.fundef type))
  end.

Definition removed_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let l := eval unfold global_definitions in global_definitions in
        let r := swap_two l in exact r).

Definition removed_prog : Clight.program :=
  Clightdefs.mkprogram composites removed_definitions public_idents _main
    Logic.I.

(** The functions whose jumps are removed, each with its label. *)
Definition which : list (ident * label) :=
  [(_count_down, _leave); (_meet, _found)].

Example removed_prog_is_the_removal :
  remove_jumps_program which prog = Some removed_prog.
Proof. vm_compute. reflexivity. Qed.

(** ** Contracts *)

#[export] Instance CompSpecs : compspecs. make_compspecs removed_prog. Defined.
Definition Vprog : varspecs. mk_varspecs removed_prog. Defined.

(** The value at which the count stops: [stop] if the count meets it on
    the way down from [n0], and 0 otherwise. *)
Definition stop_at (n0 stop : Z) : Z :=
  if zlt 0 stop then (if zle stop n0 then stop else 0) else 0.

Definition count_down_spec : ident * funspec :=
 DECLARE _count_down
  WITH n0 : Z, stop : Z, out : val, sh : share
  PRE [ tuint, tuint, tptr tuint ]
    PROP (0 <= n0 <= Int.max_unsigned; 0 <= stop <= Int.max_unsigned;
          writable_share sh)
    PARAMS (Vint (Int.repr n0); Vint (Int.repr stop); out)
    SEP (data_at_ sh tuint out)
  POST [ tuint ]
    PROP ()
    RETURN (Vint (Int.repr (stop_at n0 stop)))
    SEP (data_at sh tuint (Vint (Int.repr (n0 - stop_at n0 stop))) out).

Definition meet_spec : ident * funspec :=
 DECLARE _meet
  WITH n0 : Z, stop : Z
  PRE [ tuint, tuint ]
    PROP (0 <= n0 <= Int.max_unsigned; 0 <= stop <= Int.max_unsigned)
    PARAMS (Vint (Int.repr n0); Vint (Int.repr stop))
    SEP ()
  POST [ tuint ]
    PROP ()
    RETURN (Vint (Int.repr (stop_at n0 stop)))
    SEP ().

Definition main_spec : ident * funspec :=
 DECLARE _main
  WITH gv : globals
  PRE [] main_pre removed_prog tt gv
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).

Definition Gprog : funspecs :=
  ltac:(with_library removed_prog [count_down_spec; meet_spec; main_spec]).

Lemma stop_at_hit n0 stop : 0 < stop <= n0 -> stop_at n0 stop = stop.
Proof. intros. unfold stop_at. destruct (zlt 0 stop), (zle stop n0); lia. Qed.

Lemma stop_at_miss n0 stop : stop <= 0 \/ n0 < stop -> stop_at n0 stop = 0.
Proof. intros. unfold stop_at. destruct (zlt 0 stop), (zle stop n0); lia. Qed.

(* Close the arithmetic goals that [entailer!] leaves about integer values. *)
Ltac arith := try solve [do 2 f_equal; lia].

(** ** The three functions *)

Lemma body_count_down :
  semax_body Vprog Gprog f_count_down_removed count_down_spec.
Proof.
  start_function.
  forward.
  forward_loop
    (EX k : Z,
       PROP (0 <= k <= n0; stop <= k \/ n0 < stop)
       LOCAL (temp _n (Vint (Int.repr k));
              temp _steps (Vint (Int.repr (n0 - k)));
              temp _stop (Vint (Int.repr stop)); temp _out out)
       SEP (data_at_ sh tuint out))
    break:
    (PROP (stop <= 0 \/ n0 < stop)
     LOCAL (temp _n (Vint (Int.repr 0));
            temp _steps (Vint (Int.repr n0)); temp _out out)
     SEP (data_at_ sh tuint out)).
  - Exists n0. entailer!; arith.
  - Intros k.
    forward_if (PROP (k <> 0)
       LOCAL (temp _n (Vint (Int.repr k));
              temp _steps (Vint (Int.repr (n0 - k)));
              temp _stop (Vint (Int.repr stop)); temp _out out)
       SEP (data_at_ sh tuint out)).
    + forward; try entailer!.
    + forward; try entailer!; arith.
    + Intros.
      forward_if (PROP (k <> stop)
         LOCAL (temp _n (Vint (Int.repr k));
                temp _steps (Vint (Int.repr (n0 - k)));
                temp _stop (Vint (Int.repr stop)); temp _out out)
         SEP (data_at_ sh tuint out)).
      * (* where the jump was: the copy of the code at the label *)
        forward. forward.
        rewrite stop_at_hit by lia. entailer!; arith.
      * forward; try entailer!.
      * Intros. forward. forward.
        Exists (k - 1). entailer!; arith.
  - (* after the loop: the code at the label, where it was *)
    forward. forward.
    rewrite stop_at_miss by lia. rewrite Z.sub_0_r. entailer!; arith.
Qed.

Lemma body_meet : semax_body Vprog Gprog f_meet_removed meet_spec.
Proof.
  start_function.
  forward_loop
    (EX k : Z,
       PROP (0 <= k <= n0; stop <= k \/ n0 < stop)
       LOCAL (temp _n (Vint (Int.repr k));
              temp _stop (Vint (Int.repr stop)))
       SEP ())
    break:
    (PROP (stop <= 0 \/ n0 < stop)
     LOCAL (temp _n (Vint (Int.repr 0)))
     SEP ()).
  - Exists n0. entailer!.
  - Intros k.
    forward_if (PROP (k <> 0)
       LOCAL (temp _n (Vint (Int.repr k));
              temp _stop (Vint (Int.repr stop)))
       SEP ()).
    + forward; try entailer!.
    + forward; try entailer!; arith.
    + Intros.
      forward_if (PROP (k <> stop)
         LOCAL (temp _n (Vint (Int.repr k));
                temp _stop (Vint (Int.repr stop)))
         SEP ()).
      * (* where the jump was *)
        forward.
        rewrite stop_at_hit by lia. entailer!; arith.
      * forward; try entailer!.
      * Intros. forward.
        Exists (k - 1). entailer!; arith.
  - forward.
    rewrite stop_at_miss by lia. entailer!.
Qed.

Lemma body_main : semax_body Vprog Gprog f_main main_spec.
Proof.
  start_function.
  forward_call (10, 4, v_steps, Tsh).
  forward_call (3, 7, v_steps, Tsh).
  forward_call (10, 4).
  forward_call (3, 7).
  forward.
  cancel.
Qed.

(** ** The whole program without jumps *)

#[local] Existing Instance NullExtension.Espec.

Lemma removed_verified : semax_prog removed_prog tt Vprog Gprog.
Proof.
  prove_semax_prog.
  semax_func_cons body_count_down.
  semax_func_cons body_meet.
  semax_func_cons body_main.
Qed.

Lemma removed_starts : exists m, Genv.init_mem removed_prog = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  assert (F : forallb (fun d : ident * globdef Clight.fundef type =>
                         match snd d with Gfun _ => true | Gvar _ => false end)
                (AST.prog_defs removed_prog) = true) by reflexivity.
  rewrite forallb_forall in F. specialize (F _ Hin). discriminate.
Qed.

Theorem removed_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong removed_prog.
Proof.
  intros Jsub det. destruct removed_starts as (m0 & Hm).
  pose proof removed_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong Jsub det removed_prog _ _ m0
            f_main V Hm).
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** The program as written *)

(** The program as clightgen gives it, jumps and all, never goes wrong. *)
Theorem written_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong prog.
Proof.
  intros Jsub det.
  exact (jumps_removed which prog removed_prog removed_prog_is_the_removal
           (removed_never_goes_wrong Jsub det)).
Qed.

(** And whatever it does, the program without jumps does. *)
Theorem written_behaves_as_removed :
  more_permission_same_call -> inline_calls_deterministic ->
  forall beh,
  program_behaves (Clight.semantics2 prog) beh ->
  program_behaves (Clight.semantics2 removed_prog) beh.
Proof.
  intros Jsub det.
  exact (jumps_removed_behaviour which prog removed_prog
           removed_prog_is_the_removal (removed_never_goes_wrong Jsub det)).
Qed.
