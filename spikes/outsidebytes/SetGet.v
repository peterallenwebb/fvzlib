(** * What [Mem.setN] leaves at each place, and what [Mem.getN] reads *)
Require Import VST.floyd.proofauto.

#[export] Instance Inhabitant_memval : Inhabitant memval := Undef.

Lemma get_setN_at (vl : list memval) : forall p c i,
  0 <= i < Zlength vl ->
  Maps.ZMap.get (p + i) (Mem.setN vl p c) = Znth i vl.
Proof.
  induction vl as [| v vl IH]; intros p c i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. simpl.
    destruct (Z.eq_dec i 0) as [-> | N].
    + rewrite Z.add_0_r, Znth_0_cons.
      rewrite Mem.setN_outside by lia. apply Maps.ZMap.gss.
    + rewrite Znth_pos_cons by lia.
      replace (p + i) with (p + 1 + (i - 1)) by lia.
      apply IH. lia.
Qed.

Lemma getN_bytes (bts : list byte) : forall p c,
  (forall i, 0 <= i < Zlength bts -> Maps.ZMap.get (p + i) c = Byte (Znth i bts)) ->
  Mem.getN (length bts) p c = map Byte bts.
Proof.
  induction bts as [| bt bts IH]; intros p c H; [reflexivity |].
  simpl. rewrite Zlength_cons in H. pose proof (Zlength_nonneg bts).
  f_equal.
  - specialize (H 0 ltac:(lia)). rewrite Z.add_0_r, Znth_0_cons in H. exact H.
  - apply IH. intros i Hi. specialize (H (i + 1) ltac:(lia)).
    rewrite Znth_pos_cons in H by lia.
    replace (p + (i + 1)) with (p + 1 + i) in H by lia.
    replace (i + 1 - 1) with i in H by lia. exact H.
Qed.
