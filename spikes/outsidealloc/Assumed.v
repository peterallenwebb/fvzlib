(** * The whole program, verified against a specification made from
      the contracts

    As [spikes/outsidecall/Assumed.v], for a program whose outside
    functions make memory and take it back.  Each of the three has the
    contract it was given, by VST's lemma for outside functions, with
    nothing to prove about what the function does.

    [assumed_verified] holds for any token. *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.extcall_lemmas.
Require Import alloc_clight Contracts.

Section TOKEN.
Variable token : val -> Z -> mpred.

Definition Espec : OracleKind :=
  add_funspecs NullExtension.Espec (ext_link_prog prog) (Gprog token).
#[local] Existing Instance Espec.

Lemma assumed_verified : semax_prog prog tt Vprog (Gprog token).
Proof.
  prove_semax_prog.
  (* zcalloc, with its contract: what it returns is a pointer or null *)
  semax_func_cons_ext.
  { rewrite exp_unfold. apply exp_left; intro p.
    destruct ret; unfold make_ext_rval; simpl.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      assert (p = v0) as -> by exact E. clear E.
      destruct (EqDec_val v0 nullval) as [Z | NZ].
      + apply prop_right. rewrite Z. hnf. reflexivity.
      + rewrite sepcon_emp. apply derives_extract_prop. intro MC.
        apply prop_right.
        destruct v0; try contradiction. exact I.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      exfalso. apply N. subst. reflexivity. }
  (* zcfree, with its contract *)
  semax_func_cons_ext.
  (* memset, with its contract: what it returns is a pointer *)
  semax_func_cons_ext.
  { destruct ret; unfold make_ext_rval; simpl.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      entailer!.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      exfalso. apply N. subst. reflexivity. }
  semax_func_cons (body_main token).
Qed.
End TOKEN.
