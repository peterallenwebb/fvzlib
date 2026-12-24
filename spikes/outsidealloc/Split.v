(** * VST's memory after an outside call, as the frame and one more part

    VST's postcondition for an outside function asks that the memory
    after the call is the frame of the call and a part in which the
    postcondition holds.

    - [rebuilt_split]: the memory after the call is the frame, aged, and
      one more part, whenever what that part is to hold fits beside the
      frame at each place.  The part takes whatever ghost state is
      missing.
    - [rebuilt_after_alloc]: after the function has made a block, the
      part is that block, owned whole.
    - [rebuilt_after_nothing]: after a function that changed no memory,
      the part holds what the precondition's part held.
    - [rebuilt_after_free]: after the function has freed a block that
      the precondition's part owned whole, the part holds nothing. *)

Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas VST.veric.juicy_mem_ops.
Require Import VST.veric.res_predicates VST.veric.shares VST.veric.juicy_extspec.
Require Import VST.veric.semax.
Require Import VST.veric.age_to_resource_at.
Require Import VST.msl.age_to.
Require Import VST.veric.mapsto_memory_block.
Require Import Rebuilt Ghost.
From fvzlib.proofs.lib Require Import OutsideSound.

Lemma fmap_identity k (r : resource) :
  identity r -> identity (resource_fmap (approx k) (approx k) r).
Proof.
  intro I. destruct r as [sh nsh | sh rsh kd pp | kd pp]; simpl.
  - exact I.
  - exfalso. eapply YES_not_identity; eauto.
  - apply PURE_identity.
Qed.

(** The memory VST builds after a call is the caller's frame, aged, and
    one more part.  What the part holds at each place is [f], which has
    to fit beside the frame. *)
Lemma rebuilt_split {Espec : OracleKind} jm0 jm (z : OK_ty) phi0 phi1
    (f : address -> resource) :
  rebuilt jm0 jm z ->
  join phi0 phi1 (m_phi jm0) ->
  ext_compat z (m_phi jm0) ->
  (forall l, join (age_to (level jm) phi1 @ l) (f l) (m_phi jm @ l)) ->
  resource_fmap (approx (level jm)) (approx (level jm)) oo f = f ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\ resource_at q0 = f.
Proof.
  intros RB J EC Hj Hf.
  pose proof RB as (Lv & R & G).
  set (k := level jm) in *.
  set (q1 := age_to k phi1) in *.
  assert (Lq1 : level q1 = k).
  { apply level_age_to. apply join_level in J. destruct J as [_ ->].
    rewrite <- level_juice_level_phi. exact Lv. }
  (* the ghost state the new part must hold *)
  assert (Hg : exists a, ghost_fmap (approx k) (approx k) a = a /\
                         join (ghost_of q1) a (ghost_of (m_phi jm))).
  { pose proof (ghost_of_join _ _ _ J) as Jg.
    apply join_comm in Jg.
    destruct (ext_compat_join_sub z _ EC) as [x2 J2].
    destruct (join_assoc Jg J2) as (r & _ & Jr).
    exists (ghost_fmap (approx k) (approx k) r). split.
    - rewrite ghost_fmap_fmap, !approx_oo_approx. reflexivity.
    - unfold q1. rewrite age_to_ghost_of, G.
      apply (ghost_fmap_join _ _ _ (approx k) (approx k)) in Jr.
      change (ghost_fmap (approx k) (approx k)
                (Some (ghost_PCM.ext_ghost z, NoneP) :: tl (ghost_of (m_phi jm0))))
        with (Some (ghost_PCM.ext_ghost z, preds_fmap (approx k) (approx k) NoneP)
              :: ghost_fmap (approx k) (approx k) (tl (ghost_of (m_phi jm0))))
        in Jr.
      rewrite preds_fmap_NoneP in Jr. exact Jr. }
  destruct Hg as (a & Ha & Jga).
  destruct (allocate q1 f a) as (q0 & phi2 & Jq & Rq0 & Gq0).
  { rewrite Lq1. exact Hf. }
  { intro l. exists (m_phi jm @ l). apply Hj. }
  { rewrite Lq1. exact Ha. }
  { exists (ghost_of (m_phi jm)). exact Jga. }
  assert (phi2 = m_phi jm) as ->.
  { apply rmap_ext.
    - apply join_level in Jq. destruct Jq as [Lq _].
      rewrite <- Lq, Lq1. apply level_juice_level_phi.
    - intro l. pose proof (resource_at_join _ _ _ l Jq) as Jl.
      rewrite Rq0 in Jl. eapply join_eq; [exact Jl | apply Hj].
    - pose proof (ghost_of_join _ _ _ Jq) as Jg2. rewrite Gq0 in Jg2.
      eapply join_eq; [exact Jg2 | exact Jga]. }
  exists q0. split; [apply join_comm; exact Jq | exact Rq0].
Qed.

(** What the frame holds at a place, aged, beside what the other part
    held, aged, is what the whole held, aged. *)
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

(** After an outside function has made a block: the frame, and a part
    that is the block, owned whole. *)
Lemma rebuilt_after_alloc {Espec : OracleKind} jm0 jm (z : OK_ty) n b phi0 phi1 :
  rebuilt jm0 jm z ->
  Mem.alloc (m_dry jm0) 0 n = (m_dry jm, b) ->
  join phi0 phi1 (m_phi jm0) ->
  (forall l, identity (phi0 @ l)) ->
  ext_compat z (m_phi jm0) ->
  0 <= n < Ptrofs.modulus ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\
             app_pred (memory_block Share.top n (Vptr b Ptrofs.zero)) q0.
Proof.
  intros RB A J I0 EC N.
  set (k := level jm).
  pose (f := fun l => if adr_range_dec (b, 0) n l then m_phi jm @ l
                      else resource_fmap (approx k) (approx k) (phi0 @ l)).
  destruct (rebuilt_split jm0 jm z phi0 phi1 f RB J EC) as (q0 & Jq & Rq0).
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
  (* the new part is the block, owned whole *)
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
    hnf. rewrite Rq0. unfold f.
    rewrite if_true by (split; [reflexivity | lia]).
    rewrite (rebuilt_fresh _ _ _ _ _ RB A ofs) by lia.
    rewrite preds_fmap_NoneP. reflexivity.
  - hnf. rewrite Rq0. unfold f. rewrite if_false by exact Out.
    apply fmap_identity. apply I0.
Qed.

(** After an outside function that changed no memory: the frame, and a
    part that holds what the other part held. *)
Lemma rebuilt_after_nothing {Espec : OracleKind} jm0 jm (z : OK_ty) phi0 phi1 :
  rebuilt jm0 jm z ->
  m_dry jm = m_dry jm0 ->
  join phi0 phi1 (m_phi jm0) ->
  ext_compat z (m_phi jm0) ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\
             forall l, q0 @ l
                       = resource_fmap (approx (level jm)) (approx (level jm)) (phi0 @ l).
Proof.
  intros RB E J EC.
  set (k := level jm).
  destruct (rebuilt_split jm0 jm z phi0 phi1
              (fun l => resource_fmap (approx k) (approx k) (phi0 @ l)) RB J EC)
    as (q0 & Jq & Rq0).
  { intro l.
    rewrite (rebuilt_where_same _ _ _ l RB) by (rewrite E; auto).
    apply (aged_join _ _ _ _ _ _ RB J). }
  { extensionality l. unfold compose.
    rewrite resource_fmap_fmap, !approx_oo_approx. reflexivity. }
  exists q0. split; [exact Jq |]. intro l. rewrite Rq0. reflexivity.
Qed.
Lemma top_join_bot (sh2 sh3 : share) : join Share.top sh2 sh3 -> sh2 = Share.bot.
Proof.
  intros [G _]. rewrite Share.glb_commute, Share.glb_top in G. exact G.
Qed.

(** A block that one part owns whole: the whole memory has it whole, and
    the other part has nothing of it. *)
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

(** After an outside function has taken back a block that one part
    owned whole: the frame, and a part that holds nothing. *)
Lemma rebuilt_after_free {Espec : OracleKind} jm0 jm (z : OK_ty) b lo n phi0 phi1 :
  rebuilt jm0 jm z ->
  Mem.free (m_dry jm0) b lo (lo + n) = Some (m_dry jm) ->
  join phi0 phi1 (m_phi jm0) ->
  app_pred (VALspec_range n Share.top (b, lo)) phi0 ->
  ext_compat z (m_phi jm0) ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\
             forall l, identity (q0 @ l).
Proof.
  intros RB F J V EC.
  set (k := level jm).
  pose (f := fun l => if adr_range_dec (b, lo) n l then NO Share.bot bot_unreadable
                      else resource_fmap (approx k) (approx k) (phi0 @ l)).
  destruct (rebuilt_split jm0 jm z phi0 phi1 f RB J EC) as (q0 & Jq & Rq0).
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
  intro l. rewrite Rq0. unfold f.
  destruct (adr_range_dec (b, lo) n l) as [In | Out].
  - apply NO_identity.
  - apply fmap_identity. specialize (V l). hnf in V.
    rewrite if_false in V by exact Out. exact V.
Qed.
