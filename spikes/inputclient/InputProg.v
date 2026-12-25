(** * The whole program with ticks, verified with [next] assumed *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.extcall_lemmas.
From fvzlib.proofs.lib Require Import Executions Soundness Ticks TickLogic
  TickStatements.
From fvzlib.proofs.adler32 Require Import Spec Contract Combine Ticked
  CostContract WholeFile.
Require Import input_clight InputTicked.

(** The specification of outside functions, made from the contracts.
    Against it [next] has [next_spec], with nothing proven of what it
    does. *)
Definition Espec : OracleKind :=
  add_funspecs NullExtension.Espec (ext_link_prog ticked_prog) TickedGprog.
#[local] Existing Instance Espec.

Lemma fed_ticked_verified : semax_prog ticked_prog tt TickedVprog TickedGprog.
Proof.
  prove_semax_prog.
  semax_func_cons ticked_body_adler32_z.
  semax_func_cons ticked_body_adler32.
  semax_func_cons ticked_body_combine_internal.
  semax_func_cons ticked_body_adler32_combine.
  semax_func_cons ticked_body_adler32_combine64.
  semax_func_cons_ext.
  { destruct ret; unfold make_ext_rval; simpl.
    - Intros c.
      unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      entailer!.
      match goal with
      | H : Vint _ = eval_id ret_temp _ |- _ =>
          unfold eval_id in H; simpl in H; unfold Map.get, Map.set in H;
          simpl in H; rewrite <- H
      end.
      exact I.
    - Intros c.
      unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      entailer!. }
  semax_func_cons ticked_body_take.
  semax_func_cons ticked_body_main.
Qed.
