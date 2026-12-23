(** * Bytes loaded and stored, in CompCert's memory and in VST's

    Small facts for the model of [memcpy]: what [Mem.setN] leaves at
    each place, what [Mem.getN] reads, and that a part of the memory
    that holds a byte says what the whole memory holds there. *)
Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas VST.veric.juicy_mem_ops.
Require Import VST.veric.res_predicates VST.veric.shares VST.veric.juicy_extspec.
Require Import VST.veric.semax.
Require Import VST.veric.age_to_resource_at.
Require Import VST.msl.age_to.
Require Import VST.veric.mapsto_memory_block.
Require Import BytesAt.

(** What a part holds of a byte, the whole holds. *)
Lemma yes_val_join (a x c : rmap) l sh rsh mv pp :
  join a x c -> a @ l = YES sh rsh (VAL mv) pp ->
  exists sh' rsh' pp', c @ l = YES sh' rsh' (VAL mv) pp'.
Proof.
  intros J E. pose proof (resource_at_join _ _ _ l J) as Jl. rewrite E in Jl.
  inv Jl; eauto.
Qed.

(** A part that holds known bytes: the memory holds them there, and
    they can be read. *)
Lemma known_bytes_in_memory (jm : juicy_mem) (a x : rmap) sh v n b lo :
  join a x (m_phi jm) ->
  app_pred (bytes_at sh v n (b, lo)) a ->
  forall ofs, lo <= ofs < lo + n ->
    contents_at (m_dry jm) (b, ofs) = v (b, ofs) /\
    Mem.perm (m_dry jm) b ofs Cur Readable.
Proof.
  intros J B ofs Hofs.
  specialize (B (b, ofs)). hnf in B.
  rewrite if_true in B by (split; [reflexivity | lia]).
  destruct B as (rsh & B). hnf in B.
  destruct (yes_val_join _ _ _ _ _ _ _ _ J B) as (sh' & rsh' & pp' & E).
  split.
  - apply (juicy_mem_contents jm _ _ _ _ _ E).
  - pose proof (juicy_mem_access jm (b, ofs)) as AC. rewrite E in AC.
    unfold Mem.perm. unfold access_at in AC. simpl in AC. rewrite AC.
    unfold perm_of_sh.
    destruct (writable0_share_dec sh');
      [destruct (eq_dec sh' Share.top); constructor |].
    destruct (readable_share_dec sh'); [constructor | contradiction].
Qed.

(** Bytes that one part may read and bytes that another part may write
    are not the same bytes. *)
Lemma written_not_read (a c x : rmap) sh1 sh2 v n1 n2 b lo1 lo2 :
  join a c x -> readable_share sh1 -> writable_share sh2 ->
  app_pred (bytes_at sh1 v n1 (b, lo1)) a ->
  app_pred (VALspec_range n2 sh2 (b, lo2)) c ->
  forall o, lo1 <= o < lo1 + n1 -> lo2 <= o < lo2 + n2 -> False.
Proof.
  intros J R W B V o H1 H2.
  specialize (B (b, o)). hnf in B.
  rewrite if_true in B by (split; [reflexivity | lia]).
  destruct B as (rsh1 & B). hnf in B.
  specialize (V (b, o)). hnf in V.
  rewrite if_true in V by (split; [reflexivity | lia]).
  destruct V as (v2 & rsh2 & V). hnf in V.
  pose proof (resource_at_join _ _ _ (b, o) J) as Jl.
  rewrite B, V in Jl. inv Jl.
  eapply join_writable_readable; [apply join_comm; eassumption | exact W | exact R].
Qed.
