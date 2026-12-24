(** * What VST's memory holds after an outside call, place by place

    After a call of an outside function VST builds its own view of
    memory again, from its view before the call and the bytes the call
    left: [rebuilt], which is VST's condition word for word and is
    defined in [OutsideSound.v].

    - [rebuilt_fresh]: a block the function has just made, as
      CompCert's [Mem.alloc] makes one, is owned whole.
    - [rebuilt_where_same]: where the function changed neither the
      permission nor the bytes, VST's view is what it was, aged.
    - [rebuilt_other]: so it is everywhere but in a block the function
      made.

    These are statements in the lowest layer of VST, about its
    resource maps.  VST's own lemmas about [Mem.alloc] do the work. *)

Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas.
Require Import VST.veric.res_predicates VST.veric.shares.
Require Import VST.veric.age_to_resource_at.
Require Import VST.msl.age_to.
From fvzlib.proofs.lib Require Import OutsideSound.

Require Import VST.veric.juicy_mem_ops VST.veric.juicy_extspec.

(** A block that an outside function has just made is owned whole in the
    memory VST builds after the call. *)
Lemma rebuilt_fresh {Espec : OracleKind} jm0 jm z n b :
  rebuilt jm0 jm z -> Mem.alloc (m_dry jm0) 0 n = (m_dry jm, b) ->
  forall ofs, 0 <= ofs < n ->
  m_phi jm @ (b, ofs)
  = YES Tsh (writable_readable writable_share_top)
        (VAL (contents_at (m_dry jm) (b, ofs))) NoneP.
Proof.
  intros (Lv & R & G) A ofs Hofs.
  rewrite R. unfold compose, rebuild_juicy_mem_fmap.
  rewrite (JuicyMemOps.juicy_mem_alloc_aux1 _ _ _ _ _ A ofs).
  destruct (alloc_dry_updated_on _ _ _ _ _ (b, ofs) A) as (Acc & _).
  { split; [reflexivity | lia]. }
  rewrite Acc. simpl.
  try rewrite preds_fmap_NoneP. reflexivity.
Qed.

(** Where the outside function changed nothing, that memory is the memory
    before the call, aged. *)
Lemma rebuilt_where_same {Espec : OracleKind} jm0 jm z loc :
  rebuilt jm0 jm z ->
  access_at (m_dry jm0) loc = access_at (m_dry jm) loc ->
  (access_at (m_dry jm0) loc Cur <> None ->
   contents_at (m_dry jm0) loc = contents_at (m_dry jm) loc) ->
  m_phi jm @ loc
  = resource_fmap (approx (level jm)) (approx (level jm)) (m_phi jm0 @ loc).
Proof.
  intros (Lv & R & G) Acc Con.
  rewrite R. unfold compose, rebuild_juicy_mem_fmap. f_equal.
  pose proof (juicy_mem_access jm0 loc) as AC.
  pose proof (juicy_mem_contents jm0) as CC.
  rewrite <- Acc.
  destruct (m_phi jm0 @ loc) as [sh nsh | sh rsh k pp | k pp] eqn:E.
  - (* nothing readable was owned, and nothing is now *)
    rewrite AC. simpl.
    destruct (eq_dec sh Share.bot); reflexivity.
  - destruct k; try reflexivity.
    destruct (CC _ _ _ _ _ E) as (Cv & ->).
    assert (RP : perm_order'' (access_at (m_dry jm0) loc Cur) (Some Readable)).
    { rewrite AC. simpl. unfold perm_of_sh.
      destruct (writable0_share_dec sh);
        [destruct (eq_dec sh Share.top); constructor |].
      destruct (readable_share_dec sh); [constructor | contradiction]. }
    destruct (readable_perm (access_at (m_dry jm0) loc Cur)); [| contradiction].
    rewrite <- Con, Cv; [reflexivity |].
    intro N. rewrite N in RP. exact RP.
  - reflexivity.
Qed.

(** So it is everywhere but in a block the function made. *)
Lemma rebuilt_other {Espec : OracleKind} jm0 jm z n b :
  rebuilt jm0 jm z -> Mem.alloc (m_dry jm0) 0 n = (m_dry jm, b) ->
  forall loc, ~ adr_range (b, 0) n loc ->
  m_phi jm @ loc
  = resource_fmap (approx (level jm)) (approx (level jm)) (m_phi jm0 @ loc).
Proof.
  intros RB A loc Hloc.
  destruct (alloc_dry_unchanged_on _ _ loc _ _ _ A) as (Acc & Con).
  { replace (n - 0) with n by lia. exact Hloc. }
  apply (rebuilt_where_same _ _ _ _ RB Acc Con).
Qed.
