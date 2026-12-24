(** * An unsigned int that VST's memory holds can be loaded from CompCert's

    An unsigned int that VST's memory holds can be loaded from
    CompCert's.

    [uint_in_memory]: where a part of VST's memory is an unsigned int
    with a known value, [Mem.load] reads that value from CompCert's
    memory there.  It is the like of [array_in_memory] in
    [spikes/outsidereport], for four bytes read as a number, and it is
    by two lemmas of VST's. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas.
Require Import VST.veric.res_predicates VST.veric.assert_lemmas.

Section CS.
Context {cs : compspecs}.

Lemma uint_in_memory (jm : juicy_mem) (phi0 phi1 : compcert_rmaps.RML.R.rmap)
    sh (x : int) p :
  sepalg.join phi0 phi1 (m_phi jm) -> readable_share sh ->
  predicates_hered.app_pred (data_at sh tuint (Vint x) p) phi0 ->
  exists b ofs,
    p = Vptr b ofs /\
    Mem.load Mint32 (m_dry jm) b (Ptrofs.unsigned ofs) = Some (Vint x).
Proof.
  intros J Rsh H.
  assert (FC : field_compatible tuint [] p).
  { destruct (data_at_local_facts sh tuint (Vint x) p) as [D].
    destruct (D _ H) as [FC _]. exact FC. }
  destruct p as [| | | | | b ofs]; try (destruct FC as [X _]; contradiction X).
  exists b, ofs. split; [reflexivity |].
  unfold data_at, field_at, at_offset in H. simpl in H.
  destruct H as [_ H].
  rewrite by_value_data_at_rec_nonvolatile in H by reflexivity.
  unfold mapsto in H. simpl in H.
  rewrite if_true in H by exact Rsh.
  rewrite Ptrofs.add_zero in H.
  destruct H as [[_ H] | [E _]]; [| discriminate E].
  apply core_load_load'.
  apply mapsto_core_load with (sh := sh).
  exists phi0, phi1. split; [exact J |]. split; [exact H | exact I].
Qed.
End CS.
