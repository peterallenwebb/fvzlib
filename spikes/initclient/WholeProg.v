(** * The whole client, verified in VST

    [whole_verified] is VST's statement for the client with its jumps
    removed and its copies split, for any token.

    - [memcpy], [memset], [zcalloc] and [zcfree] have their contracts by
      VST's lemma for outside functions, with nothing to prove about
      what they do.  That is where the four are assumed.
    - Eight functions are proven: [inflateStateCheck],
      [inflateResetKeep], [inflateReset], [inflateReset2],
      [inflateInit2_], [inflate], [inflateEnd] and [main].
    - The other fourteen functions of [inflate.c], and the other
      outside functions, have a contract that can never be used.
      Nothing is proven about them, and VST's statement says that this
      program never calls them. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.extcall_lemmas.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces.
Require client_clight Whole.
Require Import InitContracts StateWhole Ptrs InitResets InitMake InitClient.
Require Import HState HJoin EndProof MainProof.

(** A function of the program that was given no contract. *)
Ltac vac :=
  eapply semax_func_cons_int_vacuous;
  [ reflexivity | reflexivity | LookupID | LookupB
  | repeat apply Forall_cons; try apply Forall_nil; reflexivity
  | apply compute_list_norepet_e; reflexivity
  | apply compute_list_norepet_e; reflexivity
  | unfold var_sizes_ok; repeat constructor; try (simpl; rep_lia)
  | ].

Ltac next :=
  match goal with
  | |- semax_func _ _ _ ((?id, _) :: _) _ => idtac "next:" id
  | |- semax_func _ _ _ nil _ => idtac "next: none"
  | |- ?g => idtac "next: other goal" g
  end.

Opaque f_inflate_split client_clight.f_inflateStateCheck client_clight.f_inflateResetKeep client_clight.f_inflateReset client_clight.f_inflateReset2 client_clight.f_inflateInit2_ client_clight.f_inflateInit_ client_clight.f_inflatePrime client_clight.f_updatewindow client_clight.f_inflate client_clight.f_inflateEnd client_clight.f_inflateGetDictionary client_clight.f_inflateSetDictionary client_clight.f_inflateGetHeader client_clight.f_syncsearch client_clight.f_inflateSync client_clight.f_inflateSyncPoint client_clight.f_inflateCopy client_clight.f_inflateUndermine client_clight.f_inflateValidate client_clight.f_inflateMark client_clight.f_inflateCodesUsed client_clight.f_main.

Section TOKEN.
Variable token : val -> Z -> mpred.
#[local] Instance Es : OracleKind := InitClient.Espec token.

Lemma whole_verified : semax_prog split_prog tt Vprog (Ginit token).
Proof.
  prove_semax_prog.
  (* memcpy and memset, with their contracts: each returns a pointer *)
  semax_func_cons_ext.
  { destruct ret; unfold make_ext_rval; simpl.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      entailer!.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      exfalso. apply N. subst. reflexivity. }
  semax_func_cons_ext.
  { destruct ret; unfold make_ext_rval; simpl.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      entailer!.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      exfalso. apply N. subst. reflexivity. }
  (* zcalloc, with its contract: what it returns is a pointer or null *)
  semax_func_cons_ext.
  { rewrite exp_unfold. apply exp_left; intro p.
    destruct ret as [rv |]; unfold make_ext_rval; simpl.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      assert (p = rv) as -> by exact E. clear E.
      destruct (EqDec_val rv nullval) as [Z | NZ].
      + apply prop_right. rewrite Z. hnf. reflexivity.
      + rewrite sepcon_emp. apply derives_extract_prop. intro MC.
        apply prop_right.
        destruct rv; try contradiction. exact I.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      exfalso. apply N. subst. reflexivity. }
  (* zcfree, with its contract *)
  semax_func_cons_ext.
  (* the functions of the init side, each by its proof *)
  semax_func_cons (body_inflateStateCheck_shares token).
  semax_func_cons (body_inflateResetKeep token).
  semax_func_cons (body_inflateReset token).
  semax_func_cons (body_inflateReset2 token).
  semax_func_cons (body_inflateInit2_ token).
  do 3 vac.
  semax_func_cons body_inflate_raw_stored.
  semax_func_cons (body_inflateEnd token).
  do 11 vac.
  semax_func_cons (body_main token).
Qed.
End TOKEN.
