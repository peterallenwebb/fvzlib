(** * The whole program, verified in VST

    [whole_verified] is VST's statement for the client with its jumps
    removed and its copies split.

    - [inflate] is proven by the lemma of [spikes/pieces], which was
      proven against two contracts only.  VST carries it to the whole
      list.
    - [inflateStateCheck], [main] and the two functions for memory are
      proven.
    - [memcpy] has its contract by VST's lemma for outside functions,
      with nothing to prove about what it does.  That is where it is
      assumed.
    - The other nineteen functions of [inflate.c], and the other outside
      functions, have a contract that can never be used.  Nothing is
      proven about them, and VST's statement says that this program
      never calls them. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.extcall_lemmas.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks StoredBlocks.
Require Import inflate_clight.
Require Import Pieces State JoinBlocks.
Require client_clight Whole.
Require Import Client ClientMain.

(** ** The whole program *)
Definition Espec : OracleKind :=
  add_funspecs NullExtension.Espec (ext_link_prog split_prog) Gwhole.
#[local] Existing Instance Espec.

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
  | |- ?g => idtac "next: other goal"
  end.

(* The bodies of the functions are kept closed while VST sets the
   program up: its tactic would otherwise write each of them out in full. *)
Opaque f_inflate_split client_clight.f_inflateStateCheck client_clight.f_inflateResetKeep client_clight.f_inflateReset client_clight.f_inflateReset2 client_clight.f_inflateInit2_ client_clight.f_inflateInit_ client_clight.f_inflatePrime client_clight.f_updatewindow client_clight.f_inflate client_clight.f_inflateEnd client_clight.f_inflateGetDictionary client_clight.f_inflateSetDictionary client_clight.f_inflateGetHeader client_clight.f_syncsearch client_clight.f_inflateSync client_clight.f_inflateSyncPoint client_clight.f_inflateCopy client_clight.f_inflateUndermine client_clight.f_inflateValidate client_clight.f_inflateMark client_clight.f_inflateCodesUsed client_clight.f_no_alloc client_clight.f_no_free client_clight.f_main.

Lemma whole_verified : semax_prog split_prog tt Vwhole Gwhole.
Proof.
  prove_semax_prog.
  semax_func_cons_ext.
  { destruct ret; unfold make_ext_rval; simpl.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      entailer!.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      exfalso. apply N. subst. reflexivity. }
  semax_func_cons body_inflateStateCheck.
  do 7 vac.
  semax_func_cons body_inflate_stored_blocks_by_places.
  do 12 vac.
  semax_func_cons body_no_alloc.
  semax_func_cons body_no_free.
  semax_func_cons body_main.
Qed.
