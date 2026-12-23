(** * An array of bytes that VST's memory holds can be loaded from
      CompCert's

    [array_in_memory]: where a part of VST's memory is an array of
    bytes with known contents, CompCert's memory holds those bytes
    there, and [Mem.loadbytes] reads them. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas.
Require Import VST.veric.res_predicates.
Require Import BytesAt BytesData MemBytes SetGet.

Section CS.
Context {cs : compspecs}.

Lemma array_in_memory (jm : juicy_mem) (phi0 phi1 : compcert_rmaps.RML.R.rmap)
    sh (contents : list int) p :
  sepalg.join phi0 phi1 (m_phi jm) -> readable_share sh ->
  predicates_hered.app_pred
    (data_at sh (tarray tuchar (Zlength contents)) (map Vint contents) p) phi0 ->
  exists b ofs bts,
    p = Vptr b ofs /\ Zlength bts = Zlength contents /\
    map Vubyte bts = map Vint contents /\
    Mem.loadbytes (m_dry jm) b (Ptrofs.unsigned ofs) (Zlength contents)
    = Some (map Byte bts).
Proof.
  intros J Rq HSrc.
  assert (FCq : field_compatible (tarray tuchar (Zlength contents)) [] p).
  { destruct (data_at_local_facts sh (tarray tuchar (Zlength contents))
                (map Vint contents) p) as [D].
    pose proof (D _ HSrc) as X. destruct X as [FC _]. exact FC. }
  destruct p as [| | | | | bq oq]; try (destruct FCq as [X _]; contradiction X).
  pose proof (Zlength_nonneg contents) as Ln.
  assert (Hbq : Ptrofs.unsigned oq + Zlength contents < Ptrofs.modulus).
  { destruct FCq as (_ & _ & SZ & _). simpl in SZ.
    rewrite Z.max_r in SZ by lia. lia. }
  pose proof (Ptrofs.unsigned_range oq) as Roq.
  rewrite <- (Ptrofs.repr_unsigned oq) in HSrc.
  destruct (data_at_bytes sh contents bq (Ptrofs.unsigned oq) Rq
              ltac:(lia) ltac:(lia)) as [DB].
  apply DB in HSrc. destruct HSrc as (bts & (Lbts & Mbts) & BS).
  pose proof (known_bytes_in_memory jm phi0 phi1 sh _ _ bq _ J BS) as KB.
  exists bq, oq, bts.
  split; [reflexivity |]. split; [exact Lbts |]. split; [exact Mbts |].
  destruct (Mem.range_perm_loadbytes (m_dry jm) bq (Ptrofs.unsigned oq)
              (Zlength contents)) as [bytes LD].
  { intros o Ho. apply (KB o Ho). }
  rewrite LD. f_equal.
  destruct (VST.sepcomp.mem_lemmas.loadbytes_D _ _ _ _ _ LD) as (_ & ->).
  rewrite <- Lbts, Zlength_correct, Nat2Z.id.
  apply getN_bytes. intros i Hi.
  destruct (KB (Ptrofs.unsigned oq + i) ltac:(lia)) as (C & _).
  unfold contents_at in C. simpl in C. rewrite C.
  unfold bytes_fun. simpl. f_equal. f_equal. lia.
Qed.
End CS.

Lemma zero_bytes : forall n bts,
  map Vubyte bts = map Vint (repeat Int.zero n) ->
  map Byte bts = repeat (Byte Byte.zero) n.
Proof.
  induction n; intros [| b bts] H; simpl in *; try discriminate H;
    [reflexivity |].
  inversion H as [[Hb Ht]]. f_equal; [| apply IHn; exact Ht].
  f_equal. unfold Vubyte in H.
  assert (E : Int.repr (Byte.unsigned b) = Int.zero) by congruence.
  apply (f_equal Int.unsigned) in E.
  rewrite Int.unsigned_repr in E by rep_lia.
  rewrite <- (Byte.repr_unsigned b), E. reflexivity.
Qed.
