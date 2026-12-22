(** * A program that copies structures, and never goes wrong

    [copy.c] is a whole program.  Its function [pass] copies a structure
    three times, and VST refuses a function that does.  This file shows
    that the theorem of [proofs/lib/CopiesSound.v] joins what VST can
    prove to the program as it is written.

    In order:

    - [split_prog] is the program with the copies of [pass] split, and
      it is what the split computes: [split_prog_is_the_split].
    - Each function of [split_prog] is proven against a contract, and
      the whole of it is verified in VST: [split_verified].
    - So it never goes wrong: [split_never_goes_wrong], by
      [proofs/lib/Soundness.v].
    - So the program as written never goes wrong:
      [written_never_goes_wrong], by [copies_split_checked].

    The three copies are the three kinds zlib has: from a place given by
    a pointer to a variable, from a variable to a variable, and from a
    variable to a place given by a pointer.

    The limits.  One small program of ours.  The statement is that it
    does not get stuck: the values it computes are not in it.  It holds
    under the two hypotheses about external calls that
    [proofs/lib/Soundness.v] takes, and a third, that no outside function
    makes a block larger than a pointer can reach.  This program calls no
    outside function, and the third is asked of it all the same: the
    lemma that gives the premise about memory is about any program. *)

Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Copies Reach CopiesSound.
Require Import copy_clight.

(** ** The program with the copies split *)

(** The three temporaries that carry the fields. *)
Definition _copy_op : ident := ident_of_string "copy_op"%string.
Definition _copy_bits : ident := ident_of_string "copy_bits"%string.
Definition _copy_val : ident := ident_of_string "copy_val"%string.

Definition code_shape : Copies.shape :=
  {| Copies.sh_struct := _code;
     Copies.sh_f1 := _op; Copies.sh_f2 := _bits; Copies.sh_f3 := _val;
     Copies.sh_t1 := _copy_op; Copies.sh_t2 := _copy_bits;
     Copies.sh_t3 := _copy_val |}.

Definition tcode : type := Tstruct _code noattr.

(** One copy, as the split writes it. *)
Definition sp (lhs rhs : expr) : statement :=
  Ssequence (Sset _copy_op (Efield rhs _op tuchar))
  (Ssequence (Sset _copy_bits (Efield rhs _bits tuchar))
  (Ssequence (Sset _copy_val (Efield rhs _val tushort))
  (Ssequence (Sassign (Efield lhs _op tuchar) (Etempvar _copy_op tuchar))
  (Ssequence (Sassign (Efield lhs _bits tuchar) (Etempvar _copy_bits tuchar))
             (Sassign (Efield lhs _val tushort) (Etempvar _copy_val tushort)))))).

Definition f_pass_split : function :=
  ltac:(let b := eval cbv beta delta [sp] in
    {| fn_return := tushort;
       fn_callconv := cc_default;
       fn_params := ((_src, (tptr (Tstruct _code noattr))) ::
                     (_dst, (tptr (Tstruct _code noattr))) :: nil);
       fn_vars := ((_here, (Tstruct _code noattr)) ::
                   (_last, (Tstruct _code noattr)) :: nil);
       fn_temps := ((_t'1, tushort) :: (_copy_op, tuchar) ::
                    (_copy_bits, tuchar) :: (_copy_val, tushort) :: nil);
       fn_body :=
         (Ssequence
           (sp (Evar _here (Tstruct _code noattr))
               (Ederef (Etempvar _src (tptr (Tstruct _code noattr)))
                  (Tstruct _code noattr)))
           (Ssequence
             (sp (Evar _last (Tstruct _code noattr))
                 (Evar _here (Tstruct _code noattr)))
             (Ssequence
               (sp (Ederef (Etempvar _dst (tptr (Tstruct _code noattr)))
                      (Tstruct _code noattr))
                   (Evar _last (Tstruct _code noattr)))
               (Ssequence
                 (Sset _t'1
                    (Efield (Evar _last (Tstruct _code noattr)) _val tushort))
                 (Sreturn (Some (Etempvar _t'1 tushort))))))) |} in exact b).

Example pass_is_split :
  Copies.split_function code_shape f_pass = Some f_pass_split.
Proof. vm_compute. reflexivity. Qed.

Ltac swap_pass l :=
  lazymatch l with
  | (?id, Gfun (Internal f_pass)) :: ?rest =>
      constr:((id, Gfun (Internal f_pass_split)) :: rest)
  | ?d :: ?rest => let r := swap_pass rest in constr:(d :: r)
  end.

Definition split_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let l := eval unfold global_definitions in global_definitions in
        let r := swap_pass l in exact r).

Definition split_prog : Clight.program :=
  Clightdefs.mkprogram composites split_definitions public_idents _main
    Logic.I.

Example split_prog_is_the_split :
  Copies.split_program code_shape [_pass] prog = Some split_prog.
Proof. vm_compute. reflexivity. Qed.

(** Every variable of it is within the reach of a pointer. *)
Example split_prog_small : Reach.variables_within_reach split_prog = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Contracts *)

#[export] Instance CompSpecs : compspecs. make_compspecs split_prog. Defined.
Definition Vprog : varspecs. mk_varspecs split_prog. Defined.

Definition entry (o b v : Z) : reptype tcode :=
  (Vint (Int.repr o), (Vint (Int.repr b), Vint (Int.repr v))).

Definition pass_spec : ident * funspec :=
 DECLARE _pass
  WITH src : val, dst : val, o : Z, b : Z, v : Z, shs : share, shd : share
  PRE [ tptr tcode, tptr tcode ]
    PROP (readable_share shs; writable_share shd;
          0 <= o <= 255; 0 <= b <= 255; 0 <= v <= 65535)
    PARAMS (src; dst)
    SEP (data_at shs tcode (entry o b v) src; data_at_ shd tcode dst)
  POST [ tushort ]
    PROP ()
    RETURN (Vint (Int.repr v))
    SEP (data_at shs tcode (entry o b v) src;
         data_at shd tcode (entry o b v) dst).

Definition main_spec : ident * funspec :=
 DECLARE _main
  WITH gv : globals
  PRE [] main_pre split_prog tt gv
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).

Definition Gprog : funspecs :=
  ltac:(with_library split_prog [pass_spec; main_spec]).

(** ** The two functions *)

Lemma body_pass : semax_body Vprog Gprog f_pass_split pass_spec.
Proof.
  start_function.
  forward. { unfold entry. entailer!. rep_lia. }
  forward. { unfold entry. entailer!. rep_lia. }
  forward. { unfold entry. entailer!. rep_lia. }
  forward. forward. forward.
  unfold entry. simpl.
  rewrite ! zero_ext_inrange
    by (rewrite Int.unsigned_repr by rep_lia; simpl; rep_lia).
  (* last = here *)
  forward. forward. forward.
  forward. forward. forward.
  rewrite ! zero_ext_inrange
    by (rewrite Int.unsigned_repr by rep_lia; simpl; rep_lia).
  (* *dst = last *)
  forward. forward. forward.
  forward. forward. forward.
  rewrite ! zero_ext_inrange
    by (rewrite Int.unsigned_repr by rep_lia; simpl; rep_lia).
  forward. forward.
  unfold entry. cancel.
Qed.

Lemma body_main : semax_body Vprog Gprog f_main main_spec.
Proof.
  start_function.
  forward. forward. forward.
  forward_call (v_a, v_b, 1, 2, 3, Tsh, Tsh).
  forward.
  unfold entry. cancel.
Qed.

(** ** The whole program with the copies split *)

#[local] Existing Instance NullExtension.Espec.

Lemma split_verified : semax_prog split_prog tt Vprog Gprog.
Proof.
  prove_semax_prog.
  semax_func_cons body_pass.
  semax_func_cons body_main.
Qed.

Lemma split_starts : exists m, Genv.init_mem split_prog = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  assert (F : forallb (fun d : ident * globdef Clight.fundef type =>
                         match snd d with Gfun _ => true | Gvar _ => false end)
                (AST.prog_defs split_prog) = true) by reflexivity.
  rewrite forallb_forall in F. specialize (F _ Hin). discriminate.
Qed.

Theorem split_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong split_prog.
Proof.
  intros Jsub det. destruct split_starts as (m0 & Hm).
  pose proof split_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong Jsub det split_prog _ _ m0
            f_main V Hm).
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** The program as written *)

(** The program as clightgen gives it, with its three copies, never goes
    wrong. *)
Theorem written_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  Reach.outside_calls_within_reach ->
  never_goes_wrong prog.
Proof.
  intros Jsub det Out.
  exact (proj1 (CopiesSound.copies_split_checked code_shape [_pass] prog
                  split_prog split_prog_is_the_split
                  (split_never_goes_wrong Jsub det) split_prog_small Out)).
Qed.

(** And whatever it does, the program with the copies split does. *)
Theorem written_behaves_as_split :
  more_permission_same_call -> inline_calls_deterministic ->
  Reach.outside_calls_within_reach ->
  forall beh,
  program_behaves (Clight.semantics2 prog) beh ->
  program_behaves (Clight.semantics2 split_prog) beh.
Proof.
  intros Jsub det Out.
  exact (proj2 (CopiesSound.copies_split_checked code_shape [_pass] prog
                  split_prog split_prog_is_the_split
                  (split_never_goes_wrong Jsub det) split_prog_small Out)).
Qed.
