(** * Known bytes in memory are an array of bytes that hold them

    [bytes_data_at]: where the memory holds the bytes [bts] from a
    place on, VST's predicate for an array of unsigned characters with
    those values holds there.  It is how what an outside function left
    in CompCert's memory becomes what a contract says in VST's words. *)
Require Import VST.floyd.proofauto.
Require Import BytesAt.

Lemma decode_one bt : decode_val Mint8unsigned [Byte bt] = Vubyte bt.
Proof.
  unfold decode_val, Vubyte. simpl. rewrite decode_int_single. f_equal.
  rewrite <- (Int.repr_unsigned (Int.zero_ext 8 _)).
  pose proof (Byte.unsigned_range bt) as R. change Byte.modulus with 256 in R.
  rewrite Int.zero_ext_mod by (compute; split; congruence).
  rewrite Int.unsigned_repr by rep_lia.
  change (two_p 8) with 256. rewrite Z.mod_small by lia. reflexivity.
Qed.

Section CS.
Context {cs : compspecs}.

Lemma one_byte_data sh b ofs (v : address -> memval) bt :
  readable_share sh ->
  v (b, Ptrofs.unsigned ofs) = Byte bt ->
  Ptrofs.unsigned ofs + 1 < Ptrofs.modulus ->
  bytes_at sh v 1 (b, Ptrofs.unsigned ofs)
  |-- data_at sh tuchar (Vubyte bt) (Vptr b ofs).
Proof.
  intros Rsh Hv Hsz.
  eapply derives_trans; [constructor; apply bytes_at_one; lia |].
  rewrite Hv, decode_one.
  rewrite <- (mapsto_data_at' sh tuchar (Vubyte bt) (Vubyte bt) (Vptr b ofs)).
  - unfold mapsto. simpl. rewrite if_true by assumption.
    apply orp_right1. apply andp_right; [| apply derives_refl].
    apply prop_right.
    pose proof (Byte.unsigned_range_2 bt) as R.
    rewrite Int.unsigned_repr by rep_lia. lia.
  - reflexivity.
  - reflexivity.
  - unfold field_compatible. repeat split; auto.
    eapply align_compatible_rec_by_value; [reflexivity | apply Z.divide_1_l].
  - apply JMeq_refl.
Qed.

(** Where an array of [n] bytes may be. *)
Lemma fc_bytes b ofs n :
  0 <= ofs -> 0 <= n -> ofs + n < Ptrofs.modulus ->
  field_compatible (tarray tuchar n) [] (Vptr b (Ptrofs.repr ofs)).
Proof.
  intros. unfold field_compatible. repeat split; auto.
  - simpl. rewrite Ptrofs.unsigned_repr by rep_lia. rewrite Z.max_r by lia. lia.
  - apply align_compatible_rec_Tarray. intros.
    eapply align_compatible_rec_by_value; [reflexivity | apply Z.divide_1_l].
Qed.

(** An array of bytes is its first byte and the rest. *)
Lemma data_at_bytes_cons sh n (x : val) (xs : list val) p :
  Zlength xs = n -> field_compatible (tarray tuchar (Z.succ n)) [] p ->
  data_at sh (tarray tuchar (Z.succ n)) (x :: xs) p
  = (data_at sh tuchar x p * data_at sh (tarray tuchar n) xs (offset_val 1 p))%logic.
Proof.
  intros L FC.
  pose proof (Zlength_nonneg xs).
  unfold tarray.
  rewrite (split2_data_at_Tarray_tuchar sh (Z.succ n) 1) by list_solve.
  fold (tarray tuchar (Z.succ n)).
  rewrite field_address0_offset by auto with field_compatible.
  replace (Z.succ n - 1) with n by lia.
  rewrite (sublist_one 0 1) by list_solve. rewrite Znth_0_cons.
  rewrite sublist_1_cons, sublist_same by list_solve.
  fold (tarray tuchar 1).
  rewrite (data_at_singleton_array_eq sh tuchar x [x] p) by reflexivity.
  reflexivity.
Qed.

Lemma bytes_data_at sh (bts : list byte) :
  forall b ofs (v : address -> memval),
  readable_share sh ->
  0 <= ofs -> ofs + Zlength bts < Ptrofs.modulus ->
  (forall i, 0 <= i < Zlength bts -> v (b, ofs + i) = Byte (Znth i bts)) ->
  bytes_at sh v (Zlength bts) (b, ofs)
  |-- data_at sh (tarray tuchar (Zlength bts)) (map Vubyte bts)
        (Vptr b (Ptrofs.repr ofs)).
Proof.
  induction bts as [| bt bts IH]; intros b ofs v Rsh O1 O2 Hv.
  - rewrite Zlength_nil, bytes_at_none. simpl map.
    rewrite data_at_zero_array_eq; auto; [apply derives_refl | exact I].
  - rewrite Zlength_cons in *.
    pose proof (Zlength_nonneg bts) as L.
    rewrite (bytes_at_split sh v 1 (Zlength bts) (Z.succ (Zlength bts)) b ofs)
      by lia.
    simpl map.
    rewrite (data_at_bytes_cons sh (Zlength bts))
      by (rewrite ?Zlength_map; auto; apply fc_bytes; lia).
    match goal with |- ?L |-- ?R =>
      match L with predicates_sl.sepcon ?A ?B => change ((A * B)%logic |-- R) end
    end.
    apply sepcon_derives.
    + pose proof (one_byte_data sh b (Ptrofs.repr ofs) v bt Rsh) as O.
      rewrite Ptrofs.unsigned_repr in O by rep_lia.
      apply O; [| lia].
      specialize (Hv 0 ltac:(lia)). rewrite Z.add_0_r, Znth_0_cons in Hv. exact Hv.
    + simpl offset_val. rewrite Ptrofs.add_unsigned.
      rewrite Ptrofs.unsigned_repr by rep_lia.
      change (Ptrofs.unsigned (Ptrofs.repr 1)) with 1.
      apply IH; auto; try lia.
      intros i Hi. specialize (Hv (i + 1) ltac:(lia)).
      rewrite Znth_pos_cons in Hv by lia.
      replace (ofs + (i + 1)) with (ofs + 1 + i) in Hv by lia.
      replace (i + 1 - 1) with i in Hv by lia. exact Hv.
Qed.

(** ** And back: an array of bytes with known values is known bytes *)

Lemma byte_of_decode mv x :
  decode_val Mint8unsigned [mv] = Vint x ->
  exists bt, mv = Byte bt /\ Vubyte bt = Vint x.
Proof.
  destruct mv; intro H; try discriminate H.
  eexists. split; [reflexivity |]. rewrite <- decode_one. exact H.
Qed.

Lemma one_byte_back sh b ofs x :
  readable_share sh ->
  data_at sh tuchar (Vint x) (Vptr b ofs)
  |-- EX bt : byte, !! (Vubyte bt = Vint x)
      && bytes_at sh (fun _ => Byte bt) 1 (b, Ptrofs.unsigned ofs).
Proof.
  intro Rsh.
  eapply derives_trans;
    [apply andp_right; [apply data_at_local_facts | apply derives_refl] |].
  apply derives_extract_prop. intros [FC _].
  rewrite <- (mapsto_data_at' sh tuchar (Vint x) (Vint x) (Vptr b ofs))
    by (auto; apply JMeq_refl).
  unfold mapsto. simpl. rewrite if_true by assumption.
  apply orp_left.
  - apply derives_extract_prop. intro TC.
    eapply derives_trans; [constructor; apply bytes_at_one_back |].
    constructor. intros w (mv & Hd & HB).
    destruct (byte_of_decode mv x Hd) as (bt & -> & Hv).
    exists bt. split; [exact Hv | exact HB].
  - apply derives_extract_prop. intro E. discriminate E.
Qed.

(** The bytes of a list, as a function of the place. *)
Definition bytes_fun (ofs : Z) (bts : list byte) (l : address) : memval :=
  Byte (Znth (snd l - ofs) bts).

Lemma data_at_bytes sh :
  forall (contents : list int) b ofs,
  readable_share sh ->
  0 <= ofs -> ofs + Zlength contents < Ptrofs.modulus ->
  data_at sh (tarray tuchar (Zlength contents)) (map Vint contents)
    (Vptr b (Ptrofs.repr ofs))
  |-- EX bts : list byte,
      !! (Zlength bts = Zlength contents /\ map Vubyte bts = map Vint contents)
      && bytes_at sh (bytes_fun ofs bts) (Zlength contents) (b, ofs).
Proof.
  induction contents as [| x xs IH]; intros b ofs Rsh O1 O2.
  - Exists (@nil byte). rewrite Zlength_nil, bytes_at_none. simpl map.
    rewrite data_at_zero_array_eq; auto; [| exact I].
    apply andp_right; [apply prop_right; split; reflexivity | apply derives_refl].
  - rewrite Zlength_cons in *.
    pose proof (Zlength_nonneg xs) as L.
    simpl map.
    rewrite (data_at_bytes_cons sh (Zlength xs))
      by (rewrite ?Zlength_map; auto; apply fc_bytes; lia).
    eapply derives_trans;
      [apply sepcon_derives; [apply (one_byte_back sh b _ x Rsh) | ] |].
    { simpl offset_val. rewrite Ptrofs.add_unsigned.
      rewrite Ptrofs.unsigned_repr by rep_lia.
      change (Ptrofs.unsigned (Ptrofs.repr 1)) with 1.
      apply (IH b (ofs + 1) Rsh); lia. }
    rewrite Ptrofs.unsigned_repr by rep_lia.
    constructor.
    intros w (w1 & w2 & Jw & (bt & Hbt & B1) & (bts & (Lb & Mb) & B2)).
    exists (bt :: bts). split.
    + split; [rewrite Zlength_cons; lia |].
      simpl map. rewrite Hbt, Mb. reflexivity.
    + rewrite (bytes_at_split sh _ 1 (Zlength xs) (Z.succ (Zlength xs)) b ofs)
        by lia.
      exists w1, w2. split; [exact Jw |]. split.
      * rewrite (bytes_at_ext sh _ (fun _ => Byte bt)); [exact B1 |].
        intros (b', o') [_ Hr]. unfold bytes_fun. simpl.
        replace (o' - ofs) with 0 by lia. rewrite Znth_0_cons. reflexivity.
      * rewrite (bytes_at_ext sh _ (bytes_fun (ofs + 1) bts)); [exact B2 |].
        intros (b', o') [_ Hr]. unfold bytes_fun. simpl.
        rewrite Znth_pos_cons by lia. f_equal. f_equal. lia.
Qed.
End CS.
