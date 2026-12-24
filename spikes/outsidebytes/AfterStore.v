(** * VST's memory after an outside function has stored bytes

    [rebuilt_after_store]: after the function has stored bytes, as
    CompCert's [Mem.storebytes] stores them, in a range that the
    precondition's part owned with a share that can be written, the
    memory is the frame and a part that owns the same range with the
    same share and holds the bytes that are now there. *)
Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas VST.veric.juicy_mem_ops.
Require Import VST.veric.res_predicates VST.veric.shares VST.veric.juicy_extspec.
Require Import VST.veric.semax.
Require Import VST.veric.age_to_resource_at.
Require Import VST.msl.age_to.
Require Import VST.veric.mapsto_memory_block.
Require Import Rebuilt Ghost AfterCall BytesAt.
From fvzlib.proofs.lib Require Import OutsideSound.

(** A range that one part may write: the other part cannot read any of
    it, and the whole memory holds it. *)
Lemma written_range phi0 phi1 phi sh n b lo :
  join phi0 phi1 phi -> writable_share sh ->
  app_pred (VALspec_range n sh (b, lo)) phi0 ->
  forall ofs, lo <= ofs < lo + n ->
    exists sh1 nsh1 sh3 rsh3 v pp,
      phi1 @ (b, ofs) = NO sh1 nsh1 /\
      phi @ (b, ofs) = YES sh3 rsh3 (VAL v) pp /\
      join sh sh1 sh3.
Proof.
  intros J W V ofs Hofs.
  specialize (V (b, ofs)). hnf in V.
  rewrite if_true in V by (split; [reflexivity | lia]).
  destruct V as (v & rsh & V). hnf in V.
  pose proof (resource_at_join _ _ _ (b, ofs) J) as Jl. rewrite V in Jl.
  inv Jl.
  - do 6 eexists. split; [reflexivity |]. split; [reflexivity |]. eassumption.
  - exfalso. eapply join_writable_readable; eauto.
Qed.

(** What a store leaves as it was. *)
Lemma storebytes_other m b lo bytes m' :
  Mem.storebytes m b lo bytes = Some m' ->
  (forall loc, access_at m loc = access_at m' loc) /\
  (forall loc, ~ adr_range (b, lo) (Zlength bytes) loc ->
               contents_at m loc = contents_at m' loc).
Proof.
  intro S. split.
  - intro loc. unfold access_at.
    rewrite (Mem.storebytes_access _ _ _ _ _ S). reflexivity.
  - intros (b', o') Out. unfold contents_at. simpl.
    rewrite (Mem.storebytes_mem_contents _ _ _ _ _ S).
    destruct (peq b' b) as [-> | N]; [| rewrite Maps.PMap.gso by auto; reflexivity].
    rewrite Maps.PMap.gss. rewrite Mem.setN_outside; [reflexivity |].
    rewrite <- Zlength_correct.
    assert (~ (lo <= o' < lo + Zlength bytes))
      by (intro; apply Out; split; auto).
    lia.
Qed.

Lemma rebuilt_after_store {Espec : OracleKind} jm0 jm (z : OK_ty) b lo
    (bytes : list memval) sh phi0 phi1 :
  rebuilt jm0 jm z ->
  Mem.storebytes (m_dry jm0) b lo bytes = Some (m_dry jm) ->
  join phi0 phi1 (m_phi jm0) ->
  writable_share sh ->
  app_pred (VALspec_range (Zlength bytes) sh (b, lo)) phi0 ->
  ext_compat z (m_phi jm0) ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\
             app_pred (bytes_at sh (contents_at (m_dry jm)) (Zlength bytes) (b, lo)) q0.
Proof.
  intros RB S J W V EC.
  destruct (storebytes_other _ _ _ _ _ S) as (Acc & Con).
  set (k := level jm).
  pose (f := fun l => if adr_range_dec (b, lo) (Zlength bytes) l
                      then YES sh (writable_readable W)
                             (VAL (contents_at (m_dry jm) l)) NoneP
                      else resource_fmap (approx k) (approx k) (phi0 @ l)).
  destruct (rebuilt_split jm0 jm z phi0 phi1 f RB J EC) as (q0 & Jq & Rq0).
  { intro l. unfold f.
    destruct (adr_range_dec (b, lo) (Zlength bytes) l) as [In | Out].
    - destruct l as (b', ofs). destruct In as [<- In].
      destruct (written_range _ _ _ _ _ _ _ J W V ofs In)
        as (sh1 & nsh1 & sh3 & rsh3 & v & pp & E1 & E3 & Jsh).
      rewrite age_to_resource_at, E1. simpl.
      pose proof RB as (_ & R & _). rewrite R.
      unfold compose, rebuild_juicy_mem_fmap. rewrite E3.
      pose proof (juicy_mem_access jm0 (b, ofs)) as AC. rewrite E3 in AC.
      assert (RP : perm_order'' (access_at (m_dry jm) (b, ofs) Cur) (Some Readable)).
      { rewrite <- (Acc (b, ofs)). rewrite AC. simpl. unfold perm_of_sh.
        destruct (writable0_share_dec sh3);
          [destruct (eq_dec sh3 Share.top); constructor |].
        destruct (readable_share_dec sh3); [constructor | contradiction]. }
      destruct (readable_perm (access_at (m_dry jm) (b, ofs) Cur)); [| contradiction].
      simpl. rewrite ?preds_fmap_NoneP.
      constructor. apply join_comm. exact Jsh.
    - rewrite (rebuilt_where_same _ _ _ l RB (Acc l) (fun _ => Con l Out)).
      apply (aged_join _ _ _ _ _ _ RB J). }
  { extensionality l. unfold compose, f.
    destruct (adr_range_dec (b, lo) (Zlength bytes) l).
    - unfold resource_fmap. rewrite preds_fmap_NoneP. reflexivity.
    - rewrite resource_fmap_fmap, !approx_oo_approx. reflexivity. }
  exists q0. split; [exact Jq |].
  intro l. hnf.
  destruct (adr_range_dec (b, lo) (Zlength bytes) l) as [In | Out].
  - exists (writable_readable W). hnf. rewrite Rq0. unfold f.
    rewrite if_true by exact In. rewrite preds_fmap_NoneP. reflexivity.
  - hnf. rewrite Rq0. unfold f. rewrite if_false by exact Out.
    apply fmap_identity. specialize (V l). hnf in V.
    rewrite if_false in V by exact Out. exact V.
Qed.
