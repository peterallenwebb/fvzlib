(** * After a call that changed the outside world's state

    After a call that changed the state of the outside world: the
    frame, and a part that holds the new state.  The three lemmas are
    those of [spikes/outsidealloc/Split.v] with the state changed; the
    four small lemmas before them are copied from that file word for
    word. *)
Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas VST.veric.juicy_mem_ops.
Require Import VST.veric.res_predicates VST.veric.shares VST.veric.juicy_extspec.
Require Import VST.veric.semax.
Require Import VST.veric.age_to_resource_at.
Require Import VST.msl.age_to.
Require Import VST.veric.mapsto_memory_block.
Require Import VST.veric.ghosts VST.veric.ghost_PCM VST.veric.own.
Require Import Rebuilt.
From fvzlib.proofs.lib Require Import OutsideSound.
Require Import GhostNext SplitNext.

Lemma fmap_identity k (r : resource) :
  identity r -> identity (resource_fmap (approx k) (approx k) r).
Proof.
  intro I. destruct r as [sh nsh | sh rsh kd pp | kd pp]; simpl.
  - exact I.
  - exfalso. eapply YES_not_identity; eauto.
  - apply PURE_identity.
Qed.

Lemma aged_join {Espec : OracleKind} jm0 jm (z : OK_ty) phi0 phi1 l :
  rebuilt jm0 jm z -> join phi0 phi1 (m_phi jm0) ->
  join (age_to (level jm) phi1 @ l)
       (resource_fmap (approx (level jm)) (approx (level jm)) (phi0 @ l))
       (resource_fmap (approx (level jm)) (approx (level jm)) (m_phi jm0 @ l)).
Proof.
  intros (Lv & _ & _) J.
  rewrite <- !age_to_resource_at.
  apply resource_at_join. apply join_comm. apply age_to_join_eq; [exact J |].
  rewrite <- level_juice_level_phi. exact Lv.
Qed.

Lemma top_join_bot (sh2 sh3 : share) : join Share.top sh2 sh3 -> sh2 = Share.bot.
Proof.
  intros [G _]. rewrite Share.glb_commute, Share.glb_top in G. exact G.
Qed.

Lemma owned_whole phi0 phi1 phi n b lo :
  join phi0 phi1 phi ->
  app_pred (VALspec_range n Share.top (b, lo)) phi0 ->
  forall ofs, lo <= ofs < lo + n ->
    (exists rsh v pp, phi @ (b, ofs) = YES Share.top rsh (VAL v) pp)
    /\ phi1 @ (b, ofs) = NO Share.bot bot_unreadable.
Proof.
  intros J V ofs Hofs.
  specialize (V (b, ofs)). hnf in V.
  rewrite if_true in V by (split; [reflexivity | lia]).
  destruct V as (v & rsh & V). hnf in V.
  pose proof (resource_at_join _ _ _ (b, ofs) J) as Jl. rewrite V in Jl.
  inv Jl.
  - match goal with H : join Share.top _ _ |- _ =>
      pose proof (top_join_bot _ _ H); pose proof (join_top _ _ H) end.
    subst. split; [eauto |]. f_equal. apply proof_irr.
  - match goal with H : join Share.top _ _ |- _ =>
      pose proof (top_join_bot _ _ H) end.
    subst. exfalso. eapply bot_unreadable; eauto.
Qed.

Lemma rebuilt_after_nothing_next {Espec : OracleKind} jm0 jm (z z' k : OK_ty) phi0 phi1 :
  rebuilt jm0 jm z' ->
  m_dry jm = m_dry jm0 ->
  join phi0 phi1 (m_phi jm0) ->
  ext_compat z (m_phi jm0) ->
  app_pred (has_ext k) phi0 ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\
             app_pred (has_ext z') q0.
Proof.
  intros RB E J EC H.
  destruct (has_ext_ghost _ _ H) as (I0 & vk & Hk).
  set (k' := level jm).
  destruct (rebuilt_split_next jm0 jm z z' k vk phi0 phi1
              (fun l => resource_fmap (approx k') (approx k') (phi0 @ l)) RB J EC Hk)
    as (q0 & Jq & Rq0 & Lq & Gq).
  { intro l.
    rewrite (rebuilt_where_same _ _ _ l RB) by (rewrite E; auto).
    apply (aged_join _ _ _ _ _ _ RB J). }
  { extensionality l. unfold compose.
    rewrite resource_fmap_fmap, !approx_oo_approx. reflexivity. }
  exists q0. split; [exact Jq |].
  eapply has_ext_of_ghost; [| rewrite Lq; exact Gq].
  intro l. rewrite Rq0. apply fmap_identity. apply I0.
Qed.


Lemma rebuilt_after_alloc_next {Espec : OracleKind} jm0 jm (z z' k0 : OK_ty) n b phi0 phi1 :
  rebuilt jm0 jm z' ->
  Mem.alloc (m_dry jm0) 0 n = (m_dry jm, b) ->
  join phi0 phi1 (m_phi jm0) ->
  app_pred (has_ext k0) phi0 ->
  ext_compat z (m_phi jm0) ->
  0 <= n < Ptrofs.modulus ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\
             app_pred (has_ext z' * memory_block Share.top n (Vptr b Ptrofs.zero))%pred q0.
Proof.
  intros RB A J H EC N.
  destruct (has_ext_ghost _ _ H) as (I0 & vk & Hk).
  set (k := level jm).
  pose (f := fun l => if adr_range_dec (b, 0) n l then m_phi jm @ l
                      else resource_fmap (approx k) (approx k) (phi0 @ l)).
  destruct (rebuilt_split_next jm0 jm z z' k0 vk phi0 phi1 f RB J EC Hk)
    as (q0 & Jq & Rq0 & Lq & Gq).
  { intro l. unfold f.
    destruct (adr_range_dec (b, 0) n l) as [In | Out].
    - pose proof (resource_at_join _ _ _ l J) as Jl.
      rewrite age_to_resource_at.
      destruct l as (b', ofs). destruct In as [<- In].
      rewrite (JuicyMemOps.juicy_mem_alloc_aux1 _ _ _ _ _ A ofs) in Jl.
      apply (I0 (b, ofs)) in Jl. rewrite Jl. simpl.
      rewrite (rebuilt_fresh _ _ _ _ _ RB A ofs) by lia.
      constructor. apply bot_join_eq.
    - rewrite (rebuilt_other _ _ _ _ _ RB A l Out).
      apply (aged_join _ _ _ _ _ _ RB J). }
  { extensionality l. unfold compose, f.
    destruct (adr_range_dec (b, 0) n l).
    - unfold k. rewrite level_juice_level_phi. apply resource_at_approx.
    - rewrite resource_fmap_fmap, !approx_oo_approx. reflexivity. }
  exists q0. split; [exact Jq |].
  destruct (split_ghost q0) as (qa & qb & Jab & La & Ia & Ga & Rb).
  exists qa, qb. split; [exact Jab |]. split.
  { eapply has_ext_of_ghost; [exact Ia |]. rewrite Ga, La, Lq. exact Gq. }
  (* the part with the memory is the block, owned whole *)
  unfold memory_block. rewrite Ptrofs.unsigned_zero.
  split; [change (0 + n < Ptrofs.modulus); lia |].
  rewrite memory_block'_eq by (try rewrite Z2Nat.id by lia; lia).
  unfold memory_block'_alt. rewrite if_true by apply readable_share_top.
  rewrite Z2Nat.id by lia.
  intro l. hnf.
  destruct (adr_range_dec (b, 0) n l) as [In | Out].
  - destruct l as (b', ofs). destruct In as [<- In].
    exists (contents_at (m_dry jm) (b, ofs)).
    exists (writable_readable writable_share_top).
    hnf. rewrite Rb, Rq0. unfold f.
    rewrite if_true by (split; [reflexivity | lia]).
    rewrite (rebuilt_fresh _ _ _ _ _ RB A ofs) by lia.
    rewrite preds_fmap_NoneP. reflexivity.
  - hnf. rewrite Rb, Rq0. unfold f. rewrite if_false by exact Out.
    apply fmap_identity. apply I0.
Qed.

Lemma rebuilt_after_free_next {Espec : OracleKind} jm0 jm (z z' k0 : OK_ty) b lo n
    phi0 phi1 phia phib :
  rebuilt jm0 jm z' ->
  Mem.free (m_dry jm0) b lo (lo + n) = Some (m_dry jm) ->
  join phi0 phi1 (m_phi jm0) ->
  join phia phib phi0 ->
  app_pred (has_ext k0) phia ->
  app_pred (VALspec_range n Share.top (b, lo)) phib ->
  ext_compat z (m_phi jm0) ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\
             app_pred (has_ext z') q0.
Proof.
  intros RB F J Jab Ha Vb EC.
  destruct (has_ext_ghost _ _ Ha) as (Ia & vk & Hk).
  assert (Hk0 : join_sub
            (Some (existT (fun g : Ghost => {a : @G g | @valid g a}) (ext_PCM OK_ty)
                     (exist (fun a : @G (ext_PCM OK_ty) => @valid (ext_PCM OK_ty) a)
                        (Some (Tsh, Some k0), None) vk), NoneP) :: nil) (ghost_of phi0)).
  { eapply join_sub_trans; [exact Hk |]. eexists. apply ghost_of_join. exact Jab. }
  assert (Req : resource_at phi0 = resource_at phib).
  { extensionality l. pose proof (resource_at_join _ _ _ l Jab) as Jl.
    apply Ia in Jl. symmetry. exact Jl. }
  assert (V : app_pred (VALspec_range n Share.top (b, lo)) phi0).
  { intro l. specialize (Vb l). hnf in Vb |- *.
    destruct (adr_range_dec (b, lo) n l).
    - destruct Vb as (v & rsh & Ev). exists v, rsh. hnf in Ev |- *.
      rewrite Req. exact Ev.
    - hnf in Vb |- *. rewrite Req. exact Vb. }
  set (k := level jm).
  pose (f := fun l => if adr_range_dec (b, lo) n l then NO Share.bot bot_unreadable
                      else resource_fmap (approx k) (approx k) (phi0 @ l)).
  destruct (rebuilt_split_next jm0 jm z z' k0 vk phi0 phi1 f RB J EC Hk0)
    as (q0 & Jq & Rq0 & Lq & Gq).
  { intro l. unfold f.
    destruct (adr_range_dec (b, lo) n l) as [In | Out].
    - destruct l as (b', ofs). destruct In as [<- In].
      destruct (owned_whole _ _ _ _ _ _ J V ofs In) as ((rsh & v & pp & E0) & E1).
      rewrite age_to_resource_at, E1. simpl.
      destruct RB as (_ & R & _). rewrite R.
      unfold compose, rebuild_juicy_mem_fmap. rewrite E0.
      destruct (free_access _ _ _ _ _ F ofs In) as (_ & Mx).
      assert (Cu : access_at (m_dry jm) (b, ofs) Cur = None).
      { pose proof (Mem.access_max (m_dry jm) b ofs) as AM.
        change (perm_order'' (access_at (m_dry jm) (b, ofs) Max)
                  (access_at (m_dry jm) (b, ofs) Cur)) in AM.
        rewrite Mx in AM.
        destruct (access_at (m_dry jm) (b, ofs) Cur); [contradiction | reflexivity]. }
      rewrite Cu. simpl. constructor. apply bot_join_eq.
    - destruct l as (b', ofs).
      assert (Out' : ~ adr_range (b, lo) (lo + n - lo) (b', ofs))
        by (replace (lo + n - lo) with n by lia; exact Out).
      destruct (free_nadr_range_eq _ _ _ _ _ _ _ Out' F) as (Acc & Con).
      rewrite (rebuilt_where_same _ _ _ (b', ofs) RB Acc (fun _ => Con)).
      apply (aged_join _ _ _ _ _ _ RB J). }
  { extensionality l. unfold compose, f.
    destruct (adr_range_dec (b, lo) n l).
    - reflexivity.
    - rewrite resource_fmap_fmap, !approx_oo_approx. reflexivity. }
  exists q0. split; [exact Jq |].
  eapply has_ext_of_ghost; [| rewrite Lq; exact Gq].
  intro l. rewrite Rq0. unfold f.
  destruct (adr_range_dec (b, lo) n l) as [In | Out].
  - apply NO_identity.
  - apply fmap_identity. specialize (V l). hnf in V.
    rewrite if_false in V by exact Out. exact V.
Qed.
