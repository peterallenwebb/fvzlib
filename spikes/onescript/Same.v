(** * What the script proves is what was proven by hand

    For each form that [proofs/adler32] has a proof of, the lemma that the
    script gives has the same statement, to the letter, as the lemma
    written by hand.  This file does not compile otherwise.

    The form with a guard and with ticks has no proof by hand.  Its
    statement is written out below. *)

Require Import VST.floyd.proofauto.
From fvzlib.proofs.adler32 Require Import adler32_clight Spec Ticked
  CostContract Verif VerifTicked Combine CombineTicked CombineGuarded.
Require CBothForm made_ZPlain made_ZTicked made_CPlain made_CTicked
  made_CGuarded made_CBoth made_EPlain made_ETicked.

(** Fails unless the two lemmas have the same statement. *)
Ltac same a b :=
  let ta := type of a in let tb := type of b in constr_eq ta tb.

Example the_same_statements : True.
Proof.
  same made_ZPlain.body_adler32_z_buffer Verif.body_adler32_z_buffer.
  same made_ZTicked.body_adler32_z_buffer
       VerifTicked.body_adler32_z_buffer_ticked.
  same made_CPlain.body_combine_internal Combine.body_combine_internal.
  same made_CTicked.body_combine_internal
       CombineTicked.body_combine_internal_ticked.
  same made_CGuarded.body_combine_internal
       CombineGuarded.body_combine_internal_guarded.
  same made_EPlain.body_adler32_combine Combine.body_adler32_combine.
  same made_ETicked.body_adler32_combine
       CombineTicked.body_adler32_combine_ticked.
  exact I.
Qed.

(** The check above can fail: two lemmas with different statements are
    not the same. *)
Example the_check_can_fail : True.
Proof.
  assert_fails (same made_ZPlain.body_adler32_z_buffer
                     made_ZTicked.body_adler32_z_buffer).
  exact I.
Qed.

(** The form with a guard and with ticks: the function is the guarded
    one with ticks added, and the contract is the one with a cost bound. *)
Example both_forms_at_once :
  semax_body Vprog_ticks [] CBothForm.f_adler32_combine__both
             combine_internal_ticked_spec.
Proof. exact made_CBoth.body_combine_internal. Qed.
