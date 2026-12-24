(** * A model of the two memory functions meets their contracts

    The statement about executions takes as a hypothesis that the
    outside functions meet their contracts.  It is about CompCert's
    relation for an outside function, which has no definition, so it
    cannot be proven.  What can be asked is whether any function could
    meet the contracts drafted for [zcalloc] and [zcfree].  If none
    could, the statement would be about nothing.

    Here is one that does.

    - **The token** is what is left of the block when the share the
      contract hands out is taken away: [model_token].
    - **[zcalloc]** answers null and changes nothing, or makes a new
      block as CompCert's [Mem.alloc] does and answers its start:
      [model_zcalloc].
    - **[zcfree]** frees the bytes of the block as CompCert's
      [Mem.free] does.

    [model_zcalloc_meets] and [model_zcfree_meets] say of each what the
    hypothesis asks: wherever VST's precondition holds, the model has a
    result; the change of memory is one VST allows; and VST's
    postcondition holds in every memory VST can build over what the
    model left.

    This is a model.  It is not CompCert's own [malloc], which keeps the
    size of a block in a header before it, and it is not the C
    library's.  Nothing is shown of [memset]. *)

Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.veric.SequentialClight VST.veric.res_predicates.
Require Import VST.sepcomp.extspec.
Require Import VST.msl.age_to.
Require Import VST.veric.juicy_mem_lemmas VST.veric.Memory.
Require Import alloc_clight Contracts Assumed Rebuilt Ghost Split.
From fvzlib.proofs.lib Require Import OutsideSound.

Definition zcalloc_ef : external_function :=
  EF_external "zcalloc"
    (mksignature (AST.Xptr :: AST.Xint :: AST.Xint :: nil) AST.Xptr cc_default).

(** A token that an allocator can give: what is left of the block when
    the share the contract hands out is taken away. *)
Definition model_token (p : val) (n : Z) : mpred :=
  memory_block (Share.comp Ews) n p.

Lemma alloc_mem_evolve m lo hi m' b :
  Mem.alloc m lo hi = (m', b) -> mem_evolve m m'.
Proof.
  intros A loc.
  destruct (adr_range_dec (b, lo) (hi - lo) loc) as [In | Out].
  - destruct (juicy_mem.alloc_dry_updated_on _ _ _ _ _ loc A In) as [E _].
    rewrite E. destruct loc as (b', ofs). destruct In as [<- _].
    pose proof (Mem.alloc_result _ _ _ _ _ A) as Eb.
    assert (N : access_at m (b, ofs) Cur = None).
    { unfold access_at. simpl. subst b. apply Mem.nextblock_noaccess.
      apply Plt_strict. }
    rewrite N. exact I.
  - destruct (juicy_mem.alloc_dry_unchanged_on _ _ loc _ _ _ A Out) as [E _].
    rewrite <- E.
    destruct (access_at m loc Cur) as [[] |]; auto.
Qed.

(** What a model of [zcalloc] does: it answers null and changes nothing,
    or it makes a new block of as many bytes as were asked for, as
    CompCert's [Mem.alloc] makes one, and answers its start. *)
Definition model_zcalloc (args : list val) (m : mem) (v : val) (m' : mem) : Prop :=
  exists opaque i s, args = [opaque; Vint i; Vint s] /\
    ((v = nullval /\ m' = m) \/
     (exists b, Mem.alloc m 0 (Int.unsigned i * Int.unsigned s) = (m', b)
                /\ v = Vptr b Ptrofs.zero)).

(** The model meets the contract drafted for [zcalloc], with the token
    above: wherever VST's precondition holds, what the model does is a
    change of memory VST allows, and VST's postcondition holds in every
    memory VST can build over what it left. *)
Theorem model_zcalloc_meets :
  forall (w : ext_spec_type (@OK_spec (Espec model_token)) zcalloc_ef)
         ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec (Espec model_token))) zcalloc_ef w
      ge_s tys args z jm0 ->
    (exists v m', model_zcalloc args (m_dry jm0) v m') /\
    forall v m', model_zcalloc args (m_dry jm0) v m' ->
      mem_evolve (m_dry jm0) m' /\
      forall jm, @rebuilt (Espec model_token) jm0 jm z -> m_dry jm = m' ->
        ext_spec_post (@JE_spec _ (@OK_spec (Espec model_token))) zcalloc_ef w
          ge_s AST.Xptr (Some v) z jm.
Proof.
  intros w ge_s tys args z jm0.
  unfold Espec, add_funspecs in *. simpl in w |- *.
  revert w. unfold funspec2pre, funspec2post. simpl.
  if_tac; [| intros; exfalso; apply H; reflexivity].
  intros w (Hty & phi0 & phi1 & J & HP & Nec & EC).
  destruct w as (fr & ts & ((op & items) & size)). simpl in HP, Nec |- *.
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1 in HP.
  simpl in HP. unfold_lift in HP. simpl in HP.
  destruct HP as [(B1 & B2 & B3 & _) [Eargs [_ Hemp]]].
  assert (Ea : args = [op; Vint (Int.repr items); Vint (Int.repr size)])
    by exact Eargs.
  clear Eargs. subst args.
  split.
  { exists nullval, (m_dry jm0), op, (Int.repr items), (Int.repr size).
    split; [reflexivity | left; split; reflexivity]. }
  intros v m' (opaque & i & s & Eq & Model).
  inversion Eq; subst opaque i s. clear Eq.
  rewrite !Int.unsigned_repr in Model by lia.
  assert (I0 : forall l, sepalg.identity (compcert_rmaps.RML.R.resource_at phi0 l)).
  { assert (X : predicates_hered.app_pred
                  (predicates_hered.allp (fun l => noat l)) phi0)
      by (rewrite <- emp_no; exact Hemp).
    exact X. }
  destruct Model as [[-> ->] | (b & A & ->)].
  - (* null: nothing is changed *)
    split; [reflexivity |].
    intros jm RB E.
    destruct (rebuilt_after_nothing jm0 jm z phi0 phi1 RB E J EC) as (q0 & Jq & Rq0).
    exists q0, (age_to (ageable.level jm) phi1).
    split; [exact Jq |].
    split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
    exists nullval.
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
    split; [exact I |].
    split; [split; [split; [reflexivity | discriminate] | exact I] |].
    rewrite sepcon_emp.
    assert (X : predicates_hered.app_pred
                  (predicates_hered.allp (fun l => noat l)) q0).
    { intro l. hnf. rewrite Rq0. apply fmap_identity. apply I0. }
    rewrite <- emp_no in X. exact X.
  - (* a new block *)
    split; [eapply alloc_mem_evolve; exact A |].
    intros jm RB <-.
    assert (N : 0 <= items * size < Ptrofs.modulus).
    { split; [apply Z.mul_nonneg_nonneg; lia | rep_lia]. }
    destruct (rebuilt_after_alloc jm0 jm z _ b phi0 phi1 RB A J I0 EC N)
      as (q0 & Jq & MB).
    exists q0, (age_to (ageable.level jm) phi1).
    split; [exact Jq |].
    split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
    exists (Vptr b Ptrofs.zero).
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
    split; [exact I |].
    split; [split; [split; [reflexivity | discriminate] | exact I] |].
    rewrite sepcon_emp.
    split.
    + rewrite Ptrofs.unsigned_zero. split; [apply Z.divide_0_r | lia].
    + unfold model_token.
      rewrite (memory_block_share_join (Share.comp Ews) Ews Tsh)
        by (apply sepalg.join_comm, join_comp_Tsh).
      exact MB.
Qed.
Definition zcfree_ef : external_function :=
  EF_external "zcfree"
    (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid cc_default).

Lemma free_mem_evolve m b lo hi m' :
  Mem.free m b lo hi = Some m' -> mem_evolve m m'.
Proof.
  intros F (b', ofs).
  destruct (adr_range_dec (b, lo) (hi - lo) (b', ofs)) as [In | Out].
  - destruct In as [<- In].
    destruct (free_access _ _ _ _ _ F ofs) as (Cu & Mx); [lia |].
    rewrite Cu.
    pose proof (Mem.access_max m' b ofs) as AM.
    change (Mem.perm_order'' (access_at m' (b, ofs) Max)
              (access_at m' (b, ofs) Cur)) in AM.
    rewrite Mx in AM.
    destruct (access_at m' (b, ofs) Cur); [contradiction | exact I].
  - destruct (juicy_mem.free_nadr_range_eq _ _ _ _ _ _ _ Out F) as (E & _).
    rewrite <- E.
    destruct (access_at m (b', ofs) Cur) as [[] |]; auto.
Qed.

(** The model of [zcfree]: it frees the bytes of the block, as
    CompCert's [Mem.free] does.  How many bytes that is, is what the
    token says.  The model meets the contract drafted for [zcfree]:
    wherever VST's precondition holds there is such a number of bytes;
    the block can be freed; and when it is, the change of memory is one
    VST allows, and VST's postcondition holds in every memory VST can
    build over what is left. *)
Theorem model_zcfree_meets :
  forall (w : ext_spec_type (@OK_spec (Espec model_token)) zcfree_ef)
         ge_s tys args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec (Espec model_token))) zcfree_ef w
      ge_s tys args z jm0 ->
    exists opaque b ofs n,
      args = [opaque; Vptr b ofs] /\ 0 <= n /\
      (exists m', Mem.free (m_dry jm0) b (Ptrofs.unsigned ofs)
                    (Ptrofs.unsigned ofs + n) = Some m') /\
      forall m', Mem.free (m_dry jm0) b (Ptrofs.unsigned ofs)
                   (Ptrofs.unsigned ofs + n) = Some m' ->
        mem_evolve (m_dry jm0) m' /\
        forall v jm, @rebuilt (Espec model_token) jm0 jm z -> m_dry jm = m' ->
          ext_spec_post (@JE_spec _ (@OK_spec (Espec model_token))) zcfree_ef w
            ge_s AST.Xvoid (Some v) z jm.
Proof.
  intros w ge_s tys args z jm0.
  unfold Espec, add_funspecs in *. simpl in w |- *.
  revert w. unfold funspec2pre, funspec2post. simpl.
  if_tac; [exfalso; discriminate H |].
  simpl. unfold funspec2pre, funspec2post. simpl.
  if_tac; [| intros; exfalso; apply H0; reflexivity].
  intros w (Hty & phi0 & phi1 & J & HP & Nec & EC).
  destruct w as (fr & ts & ((op & p) & n)). simpl in HP, Nec |- *.
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1 in HP.
  simpl in HP. unfold_lift in HP. simpl in HP.
  destruct HP as [_ [Eargs [_ HS]]].
  assert (Ea : args = [op; p]) by exact Eargs. clear Eargs. subst args.
  rewrite sepcon_emp in HS. unfold model_token in HS.
  rewrite (memory_block_share_join (Share.comp Ews) Ews Tsh) in HS
    by (apply sepalg.join_comm, join_comp_Tsh).
  destruct p as [| | | | | b ofs]; try contradiction HS.
  destruct HS as [Hbound HB].
  assert (Hb : Ptrofs.unsigned ofs + n < Ptrofs.modulus) by exact Hbound.
  pose proof (Ptrofs.unsigned_range ofs) as Ro.
  set (n' := Z.of_nat (Z.to_nat n)).
  assert (HV : predicates_hered.app_pred
                 (VALspec_range n' Share.top (b, Ptrofs.unsigned ofs)) phi0).
  { rewrite mapsto_memory_block.memory_block'_eq in HB by (unfold n' in *; lia).
    unfold mapsto_memory_block.memory_block'_alt in HB.
    rewrite if_true in HB by apply readable_share_top. exact HB. }
  exists op, b, ofs, n'.
  split; [reflexivity |]. split; [apply Nat2Z.is_nonneg |].
  pose proof (owned_whole _ _ _ _ _ _ J HV) as Own.
  split.
  - destruct (Mem.range_perm_free (m_dry jm0) b (Ptrofs.unsigned ofs)
                (Ptrofs.unsigned ofs + n')) as [m' F]; [| eauto].
    intros ofs' Hofs'. destruct (Own ofs' Hofs') as ((rsh & v & pp & E0) & _).
    pose proof (juicy_mem_access jm0 (b, ofs')) as AC. rewrite E0 in AC.
    unfold Mem.perm. unfold access_at in AC. simpl in AC. rewrite AC.
    unfold perm_of_res. simpl. change Share.top with fullshare.
    rewrite perm_of_sh_fullshare. constructor.
  - intros m' F. split; [eapply free_mem_evolve; exact F |].
    intros v jm RB <-.
    destruct (rebuilt_after_free jm0 jm z b _ n' phi0 phi1 RB F J HV EC)
      as (q0 & Jq & Iq).
    exists q0, (age_to (ageable.level jm) phi1).
    split; [exact Jq |].
    split; [| eapply ageable.necR_trans; [exact Nec | apply age_to_necR]].
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl. unfold_lift. simpl.
    split; [exact I |]. split; [exact I |].
    assert (X : predicates_hered.app_pred
                  (predicates_hered.allp (fun l => noat l)) q0)
      by (intro l; exact (Iq l)).
    rewrite <- emp_no in X. exact X.
Qed.
