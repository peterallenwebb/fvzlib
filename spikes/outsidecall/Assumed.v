(** * The whole program, verified against a specification made from
      the contracts

    VST makes a specification of outside functions from a list of
    contracts: [add_funspecs].  Against it an outside function has the
    contract it was given, by VST's lemma [semax_ext], with nothing to
    prove about what the function does.  That is where the contract of
    [memcpy] is assumed.

    [assumed_verified] is a statement in VST's logic.  What it comes to
    for executions is in [Carried.v]. *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.extcall_lemmas.
Require Import outside_clight Contracts.

Definition Espec : OracleKind :=
  add_funspecs NullExtension.Espec (ext_link_prog prog) Gprog.
#[local] Existing Instance Espec.

Lemma assumed_verified : semax_prog prog tt Vprog Gprog.
Proof.
  prove_semax_prog.
  (* memcpy, with its contract: what it returns is a pointer *)
  semax_func_cons_ext.
  { destruct ret; unfold make_ext_rval; simpl.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      entailer!.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      exfalso. apply N. subst. reflexivity. }
  (* never, by hand: VST's tactic does not end on it *)
  eapply semax_func_cons_ext;
    [ reflexivity | reflexivity | left; reflexivity
    | | LookupID | LookupB
    | eapply semax_ext;
        [ apply from_elements_In; reflexivity
        | apply compute_funspecs_norepeat_e; reflexivity
        | reflexivity ]
    | ].
  { intros. unfold PROPx; simpl. normalize. }
  semax_func_cons body_refused.
  semax_func_cons body_main.
Qed.
