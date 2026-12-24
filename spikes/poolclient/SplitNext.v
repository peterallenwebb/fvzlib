(** * The memory VST builds after a call that changed the outside world's state

    The memory VST builds after a call that changed the state of the
    outside world.

    [spikes/outsidealloc/Split.v] splits that memory into the caller's
    frame and one more part, when the state is as before the call.
    Here the state after the call is [z'], and the part of memory that
    met the precondition held the state before, [k].  The new part then
    holds [z']. *)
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
Require Import GhostNext.

(** A part of memory that holds the whole state [z'] of the outside
    world and no memory satisfies [has_ext z']. *)
Lemma has_ext_of_ghost {Z} (z' : Z) (q : rmap) t :
  (forall l, identity (q @ l)) ->
  ghost_of q = ghost_fmap (approx (level q)) (approx (level q))
                 (Some (ext_ghost z', NoneP) :: t) ->
  app_pred (has_ext z') q.
Proof.
  intros I0 Gq.
  exists (valid_ext z'). split.
  - intro l. apply I0.
  - simpl. rewrite Gq.
    exists (None :: ghost_fmap (approx (level q)) (approx (level q)) t).
    constructor; constructor.
Qed.

(** What holds [has_ext k] holds, as its first piece of ghost state,
    at least the whole state [k]. *)
Lemma has_ext_ghost {Z} (k : Z) (phi : rmap) :
  app_pred (has_ext k) phi ->
  (forall l, identity (phi @ l)) /\
  exists v, join_sub
    (Some (existT (fun g : Ghost => {a : @G g | @valid g a}) (ext_PCM Z)
             (exist (fun a : @G (ext_PCM Z) => @valid (ext_PCM Z) a)
                (Some (Tsh, Some k), None) v), NoneP) :: nil) (ghost_of phi).
Proof.
  intros H. unfold has_ext, own in H. destruct H as (v & No & Gi).
  split; [intro l; apply No |]. exists v. simpl in Gi. exact Gi.
Qed.

(** Any memory is a part with its ghost state and no memory, and a part
    with its memory and no ghost state. *)
Lemma split_ghost (q0 : rmap) :
  exists qa qb, join qa qb q0 /\ level qa = level q0 /\
    (forall l, identity (qa @ l)) /\ ghost_of qa = ghost_of q0 /\
    resource_at qb = resource_at q0.
Proof.
  destruct (make_rmap (resource_at (core q0)) (ghost_of q0) (level q0))
    as (qa & La & Ra & Ga).
  { extensionality l. unfold compose. rewrite <- (level_core q0).
    apply resource_at_approx. }
  { apply ghost_of_approx. }
  destruct (make_rmap (resource_at q0) nil (level q0)) as (qb & Lb & Rb & Gb).
  { extensionality l. unfold compose. apply resource_at_approx. }
  { reflexivity. }
  exists qa, qb. split; [| split; [| split; [| split]]]; auto.
  - apply resource_at_join2; try congruence.
    + intro l. rewrite Ra, Rb. apply resource_at_join. apply core_unit.
    + rewrite Ga, Gb. constructor.
  - intro l. rewrite Ra. apply resource_at_core_identity.
Qed.

(** [rebuilt_split], with the state changed.  [phi0] held the whole of
    the state before the call. *)
Lemma rebuilt_split_next {Espec : OracleKind} jm0 jm (z z' : OK_ty) k vk phi0 phi1
    (f : address -> resource) :
  rebuilt jm0 jm z' ->
  join phi0 phi1 (m_phi jm0) ->
  ext_compat z (m_phi jm0) ->
  join_sub
    (Some (existT (fun g : Ghost => {a : @G g | @valid g a}) (ext_PCM OK_ty)
             (exist (fun a : @G (ext_PCM OK_ty) => @valid (ext_PCM OK_ty) a)
                (Some (Tsh, Some k), None) vk), NoneP) :: nil) (ghost_of phi0) ->
  (forall l, join (age_to (level jm) phi1 @ l) (f l) (m_phi jm @ l)) ->
  resource_fmap (approx (level jm)) (approx (level jm)) oo f = f ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\ resource_at q0 = f /\
    level q0 = level jm /\
    ghost_of q0 = ghost_fmap (approx (level jm)) (approx (level jm))
                    (Some (ext_ghost z', NoneP) :: tl (ghost_of phi0)).
Proof.
  intros RB J EC Hk Hj Hf.
  pose proof RB as (Lv & R & G).
  set (k' := level jm) in *.
  set (q1 := age_to k' phi1) in *.
  assert (Lq1 : level q1 = k').
  { apply level_age_to. apply join_level in J. destruct J as [_ ->].
    rewrite <- level_juice_level_phi. exact Lv. }
  set (a := ghost_fmap (approx k') (approx k')
              (Some (ext_ghost z', NoneP) :: tl (ghost_of phi0))).
  assert (Ha : ghost_fmap (approx k') (approx k') a = a).
  { unfold a. rewrite ghost_fmap_fmap, !approx_oo_approx. reflexivity. }
  assert (Jga : join (ghost_of q1) a (ghost_of (m_phi jm))).
  { pose proof (ghost_of_join _ _ _ J) as Jg.
    pose proof (ghost_update k z z' vk _ _ _ Jg Hk EC) as Ju.
    apply join_comm in Ju.
    apply (ghost_fmap_join _ _ _ (approx k') (approx k')) in Ju.
    unfold q1, a. rewrite age_to_ghost_of, G.
    change (ghost_fmap (approx k') (approx k')
              (Some (ghost_PCM.ext_ghost z', NoneP) :: tl (ghost_of (m_phi jm0))))
      with (Some (ghost_PCM.ext_ghost z', preds_fmap (approx k') (approx k') NoneP)
            :: ghost_fmap (approx k') (approx k') (tl (ghost_of (m_phi jm0))))
      in Ju.
    rewrite preds_fmap_NoneP in Ju. exact Ju. }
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
  exists q0. split; [apply join_comm; exact Jq |].
  split; [exact Rq0 |]. split; [| exact Gq0].
  apply join_level in Jq. destruct Jq as [_ Lq].
  rewrite Lq. apply level_juice_level_phi.
Qed.
