(** * VST's memory after an outside function has made a block and
      written in it

    [rebuilt_after_fresh]: after the function has made a block, in
    whatever way, and has left all else as it was, the memory is the
    frame and a part that owns the block whole and holds the bytes that
    are now there.  The function may have written in the block.

    [bytes_at_chunk]: known bytes that are the bytes of a value are that
    value, stored.  [bytes_at_range]: known bytes are a range of bytes. *)
Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas VST.veric.juicy_mem_ops.
Require Import VST.veric.res_predicates VST.veric.shares VST.veric.juicy_extspec.
Require Import VST.veric.semax.
Require Import VST.veric.age_to_resource_at.
Require Import VST.msl.age_to.
Require Import VST.veric.mapsto_memory_block.
Require Import Rebuilt Ghost AfterCall BytesAt.
From fvzlib.proofs.lib Require Import OutsideSound.

Lemma rebuilt_after_fresh {Espec : OracleKind} jm0 jm (z : OK_ty) b lo n phi0 phi1 :
  rebuilt jm0 jm z ->
  (forall ofs, m_phi jm0 @ (b, ofs) = NO Share.bot bot_unreadable) ->
  (forall ofs, lo <= ofs < lo + n ->
     access_at (m_dry jm) (b, ofs) Cur = Some Freeable) ->
  (forall loc, ~ adr_range (b, lo) n loc ->
     access_at (m_dry jm0) loc = access_at (m_dry jm) loc /\
     (access_at (m_dry jm0) loc Cur <> None ->
      contents_at (m_dry jm0) loc = contents_at (m_dry jm) loc)) ->
  join phi0 phi1 (m_phi jm0) ->
  (forall l, identity (phi0 @ l)) ->
  ext_compat z (m_phi jm0) ->
  exists q0, join q0 (age_to (level jm) phi1) (m_phi jm) /\
             app_pred (bytes_at Share.top (contents_at (m_dry jm)) n (b, lo)) q0.
Proof.
  intros RB Fresh Acc Same J I0 EC.
  set (k := level jm).
  assert (Fr : forall ofs, lo <= ofs < lo + n ->
            m_phi jm @ (b, ofs)
            = YES Tsh (writable_readable writable_share_top)
                (VAL (contents_at (m_dry jm) (b, ofs))) NoneP).
  { intros ofs Hofs. destruct RB as (Lv & R & G). rewrite R.
    unfold compose, rebuild_juicy_mem_fmap. rewrite Fresh.
    rewrite (Acc ofs Hofs). simpl.
    try rewrite preds_fmap_NoneP. reflexivity. }
  pose (f := fun l => if adr_range_dec (b, lo) n l then m_phi jm @ l
                      else resource_fmap (approx k) (approx k) (phi0 @ l)).
  destruct (rebuilt_split jm0 jm z phi0 phi1 f RB J EC) as (q0 & Jq & Rq0).
  { intro l. unfold f.
    destruct (adr_range_dec (b, lo) n l) as [In | Out].
    - pose proof (resource_at_join _ _ _ l J) as Jl.
      rewrite age_to_resource_at.
      destruct l as (b', ofs). destruct In as [<- In].
      rewrite Fresh in Jl.
      apply (I0 (b, ofs)) in Jl. rewrite Jl. simpl.
      rewrite (Fr ofs In).
      constructor. apply bot_join_eq.
    - destruct (Same l Out) as (A1 & A2).
      rewrite (rebuilt_where_same _ _ _ l RB A1 A2).
      apply (aged_join _ _ _ _ _ _ RB J). }
  { extensionality l. unfold compose, f.
    destruct (adr_range_dec (b, lo) n l).
    - unfold k. rewrite level_juice_level_phi. apply resource_at_approx.
    - rewrite resource_fmap_fmap, !approx_oo_approx. reflexivity. }
  exists q0. split; [exact Jq |].
  intro l. hnf.
  destruct (adr_range_dec (b, lo) n l) as [In | Out].
  - destruct l as (b', ofs). destruct In as [<- In].
    exists (writable_readable writable_share_top).
    hnf. rewrite Rq0. unfold f.
    rewrite if_true by (split; [reflexivity | lia]).
    rewrite (Fr ofs In).
    rewrite preds_fmap_NoneP. reflexivity.
  - hnf. rewrite Rq0. unfold f. rewrite if_false by exact Out.
    apply fmap_identity. apply I0.
Qed.

(** Known bytes that are the bytes of a value are that value, stored. *)
Lemma bytes_at_chunk sh v ch b ofs bl :
  length bl = size_chunk_nat ch ->
  ofs + size_chunk ch <= Ptrofs.modulus ->
  (align_chunk ch | ofs) ->
  (forall o, ofs <= o < ofs + size_chunk ch ->
     v (b, o) = nth (Z.to_nat (o - ofs)) bl Undef) ->
  bytes_at sh v (size_chunk ch) (b, ofs)
  |-- address_mapsto ch (decode_val ch bl) sh (b, ofs).
Proof.
  intros Hlen Hmod Hal Hv w W.
  exists bl. split; [split; [exact Hlen | split; [reflexivity | split; [exact Hmod | exact Hal]]] |].
  intro loc. specialize (W loc). hnf in W |- *.
  destruct (adr_range_dec (b, ofs) (size_chunk ch) loc) as [In | Out]; [| exact W].
  destruct loc as (b', o'). destruct In as [<- Hr].
  simpl snd. rewrite <- (Hv o' Hr). exact W.
Qed.

(** Known bytes are a range of bytes. *)
Lemma bytes_at_range sh v n a :
  bytes_at sh v n a |-- VALspec_range n sh a.
Proof.
  intros w W loc. specialize (W loc). hnf in W |- *.
  destruct (adr_range_dec a n loc) as [In | Out]; [| exact W].
  exists (v loc). exact W.
Qed.
