(** * The hypotheses about bytes can hold

    [ClientBytes.behaves_as] asks that CompCert's relation for an
    outside function does what a model does.  CompCert assumes ten
    properties of that relation, whatever the function is:
    [extcall_properties].  If no relation had the ten properties and
    did what the model does, the hypothesis would ask the impossible,
    and a theorem under it would say nothing.

    Here, for [zcalloc] and for [zcfree], is a relation that has the ten
    properties and does what the model does.  It is CompCert's own
    relation for [malloc], and for [free], with the arguments of the
    zlib function: CompCert proves the ten properties of those two, and
    they carry over.

    - [malloc_is], [free_is]: the model is CompCert's [malloc] and
      [free], said with [Mem.alloc], [Mem.store], [Mem.load] and
      [Mem.free].
    - [zcalloc_sem_ok], [zcfree_sem_ok]: the ten properties.
    - [zcalloc_sem_behaves], [zcfree_sem_behaves]: the relation does
      what the model does.

    For [memset] and [memcpy] the relation is the model, and the ten
    properties are proven here.  Last, [a_semantics_exists]: one choice
    of what all outside functions do, of which every hypothesis about
    them holds. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Events.
Require Import SizedModel MemsetModel MemcpyModel.

(** A relation does what a model does: wherever the model has a result,
    the relation has one, and every result of the relation is one of
    the model's. *)
Definition does_as (sem : extcall_sem)
    (model : list val -> mem -> val -> mem -> Prop) : Prop :=
  forall (ge : Senv.t) args m,
    (exists v m', model args m v m') ->
    (exists t v m', sem ge args m t v m') /\
    (forall t v m', sem ge args m t v m' -> model args m v m').

Lemma vptrofs_long (x : ptrofs) : Vptrofs x = Vlong (Ptrofs.to_int64 x).
Proof. reflexivity. Qed.

Lemma vptrofs_inj (x y : ptrofs) : Vptrofs x = Vptrofs y -> x = y.
Proof.
  rewrite !vptrofs_long. intro H.
  assert (E : Ptrofs.to_int64 x = Ptrofs.to_int64 y) by congruence.
  rewrite <- (Ptrofs.of_int64_to_int64 (eq_refl : Archi.ptr64 = true) x),
          <- (Ptrofs.of_int64_to_int64 (eq_refl : Archi.ptr64 = true) y).
  rewrite E. reflexivity.
Qed.

(** CompCert's [malloc], said with [Mem.alloc] and [Mem.store]. *)
Lemma malloc_is (ge : Senv.t) N m v m' :
  0 <= N <= Ptrofs.max_unsigned ->
  extcall_malloc_sem ge [Vptrofs (Ptrofs.repr N)] m E0 v m' <->
  exists b m1, Mem.alloc m (-8) N = (m1, b) /\
               Mem.store Mint64 m1 b (-8) (Vlong (Int64.repr N)) = Some m' /\
               v = Vptr b Ptrofs.zero.
Proof.
  intro HN.
  assert (EV : Vptrofs (Ptrofs.repr N) = Vlong (Int64.repr N)).
  { rewrite vptrofs_long. unfold Ptrofs.to_int64.
    rewrite Ptrofs.unsigned_repr by lia. reflexivity. }
  split.
  - intro H. remember [Vptrofs (Ptrofs.repr N)] as args eqn:Ea.
    destruct H as [sz m m1 b m2 A S].
    assert (E1 : Vptrofs sz = Vptrofs (Ptrofs.repr N)) by congruence.
    clear Ea. apply vptrofs_inj in E1. subst sz.
    rewrite Ptrofs.unsigned_repr in A by lia.
    rewrite EV in S.
    exists b, m1. split; [exact A |]. split; [exact S | reflexivity].
  - intros (b & m1 & A & S & ->).
    apply extcall_malloc_sem_intro with (m' := m1).
    + rewrite Ptrofs.unsigned_repr by lia. exact A.
    + rewrite EV. exact S.
Qed.

(** CompCert's [free] of a block, said with [Mem.load] and [Mem.free]. *)
Lemma free_is (ge : Senv.t) b m m' :
  extcall_free_sem ge [Vptr b Ptrofs.zero] m E0 Vundef m' <->
  exists sz, Mem.load Mint64 m b (-8) = Some (Vlong sz) /\
             Mem.free m b (-8) (Int64.unsigned sz) = Some m'.
Proof.
  split.
  - intro H. inversion H as [b0 sz m0 m1 L F | ]; subst.
    exists (Ptrofs.to_int64 sz). split; [exact L |].
    unfold Ptrofs.to_int64. rewrite Int64.unsigned_repr; [exact F |].
    pose proof (Ptrofs.unsigned_range_2 sz). rep_lia.
  - intros (sz & L & F).
    apply extcall_free_sem_ptr with (sz := Ptrofs.of_int64 sz).
    + rewrite vptrofs_long.
      rewrite (Ptrofs.to_int64_of_int64 (eq_refl : Archi.ptr64 = true)).
      exact L.
    + unfold Ptrofs.of_int64. rewrite Ptrofs.unsigned_repr; [exact F |].
      pose proof (Int64.unsigned_range_2 sz). rep_lia.
Qed.

(** CompCert's [malloc] with the arguments of [zcalloc], and its [free]
    with those of [zcfree]. *)
Definition zcalloc_sem (ge : Senv.t) (args : list val) (m : mem) (t : trace)
    (v : val) (m' : mem) : Prop :=
  exists opaque i s, args = [opaque; Vint i; Vint s] /\
    extcall_malloc_sem ge
      [Vptrofs (Ptrofs.repr (Int.unsigned i * Int.unsigned s))] m t v m'.

Definition zcfree_sem (ge : Senv.t) (args : list val) (m : mem) (t : trace)
    (v : val) (m' : mem) : Prop :=
  exists opaque b, args = [opaque; Vptr b Ptrofs.zero] /\
    extcall_free_sem ge [Vptr b Ptrofs.zero] m t v m'.

Lemma free_sem_ptr_zero (ge : Senv.t) b ofs m t v m' :
  extcall_free_sem ge [Vptr b ofs] m t v m' -> ofs = Ptrofs.zero.
Proof. intro H. inversion H; subst; try reflexivity; try discriminate. Qed.

Lemma zcalloc_sem_ok : extcall_properties zcalloc_sem (ef_sig zcalloc_ef).
Proof.
  pose proof extcall_malloc_ok as M.
  constructor.
  - intros ge vargs m1 t vres m2 (op & i & s & -> & H).
    eapply (ec_well_typed M); eauto.
  - intros ge1 ge2 vargs m1 t vres m2 E (op & i & s & -> & H).
    exists op, i, s. split; [reflexivity |].
    eapply (ec_symbols_preserved M); eauto.
  - intros ge vargs m1 t vres m2 b (op & i & s & -> & H).
    eapply (ec_valid_block M); eauto.
  - intros ge vargs m1 t vres m2 b ofs p (op & i & s & -> & H).
    eapply (ec_max_perm M); eauto.
  - intros ge vargs m1 t vres m2 b ofs n bytes (op & i & s & -> & H).
    eapply (ec_readonly M); eauto.
  - intros ge vargs m1 t vres m2 m1' vargs' (op & i & s & -> & H) EXT LD.
    inversion LD as [| a1 a2 l1 l2 L1 LD2]; subst.
    inversion LD2 as [| b1 b2 l3 l4 L2 LD3]; subst.
    inversion LD3 as [| c1 c2 l5 l6 L3 LD4]; subst.
    inversion LD4; subst. inversion L2; subst. inversion L3; subst.
    pose proof (ec_mem_extends M) as X.
    destruct (X _ _ _ _ _ _ m1' _ H EXT (Val.lessdef_list_cons _ _ _ _ (Val.lessdef_refl _) (Val.lessdef_list_nil)))
      as (vres' & m2' & A & B & C & D).
    exists vres', m2'. split; [| auto].
    exists a2, i, s. split; [reflexivity | exact A].
  - intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI (op & i & s & -> & H) MI VI.
    inversion VI as [| a1 a2 l1 l2 L1 VI2]; subst.
    inversion VI2 as [| b1 b2 l3 l4 L2 VI3]; subst.
    inversion VI3 as [| c1 c2 l5 l6 L3 VI4]; subst.
    inversion VI4; subst. inversion L2; subst. inversion L3; subst.
    pose proof (ec_mem_inject M) as X.
    destruct (X ge1 ge2 _ _ _ _ _ f m1'
                [Vptrofs (Ptrofs.repr (Int.unsigned i * Int.unsigned s))]
                SI H MI)
      as (f' & vres' & m2' & A & B).
    { constructor; [rewrite vptrofs_long; constructor | constructor]. }
    exists f', vres', m2'. split; [| exact B].
    exists a2, i, s. split; [reflexivity | exact A].
  - intros ge vargs m t vres m' (op & i & s & -> & H).
    eapply (ec_trace_length M); eauto.
  - intros ge vargs m t1 vres1 m1 t2 (op & i & s & -> & H) MT.
    pose proof (ec_receptive M) as X.
    destruct (X _ _ _ _ _ _ _ H MT) as (vres2 & m2 & H2).
    exists vres2, m2, op, i, s. split; [reflexivity | exact H2].
  - intros ge vargs m t1 vres1 m1 t2 vres2 m2 (op & i & s & -> & H1)
      (op' & i' & s' & E & H2).
    inversion E; subst.
    eapply (ec_determ M); eauto.
Qed.

Lemma zcfree_sem_ok : extcall_properties zcfree_sem (ef_sig zcfree_ef).
Proof.
  pose proof extcall_free_ok as M.
  constructor.
  - intros ge vargs m1 t vres m2 (op & b & -> & H).
    eapply (ec_well_typed M); eauto.
  - intros ge1 ge2 vargs m1 t vres m2 E (op & b & -> & H).
    exists op, b. split; [reflexivity |].
    eapply (ec_symbols_preserved M); eauto.
  - intros ge vargs m1 t vres m2 b0 (op & b & -> & H).
    eapply (ec_valid_block M); eauto.
  - intros ge vargs m1 t vres m2 b0 ofs p (op & b & -> & H).
    eapply (ec_max_perm M); eauto.
  - intros ge vargs m1 t vres m2 b0 ofs n bytes (op & b & -> & H).
    eapply (ec_readonly M); eauto.
  - intros ge vargs m1 t vres m2 m1' vargs' (op & b & -> & H) EXT LD.
    inversion LD as [| a1 a2 l1 l2 L1 LD2]; subst.
    inversion LD2 as [| b1 b2 l3 l4 L2 LD3]; subst.
    inversion LD3; subst. inversion L2; subst.
    pose proof (ec_mem_extends M) as X.
    destruct (X _ _ _ _ _ _ m1' _ H EXT (Val.lessdef_list_cons _ _ _ _ (Val.lessdef_refl _) (Val.lessdef_list_nil)))
      as (vres' & m2' & A & B).
    exists vres', m2'. split; [| exact B].
    exists a2, b. split; [reflexivity | exact A].
  - intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI (op & b & -> & H) MI VI.
    inversion VI as [| a1 a2 l1 l2 L1 VI2]; subst.
    inversion VI2 as [| b1 b2 l3 l4 L2 VI3]; subst.
    inversion VI3; subst.
    pose proof (ec_mem_inject M) as X.
    destruct (X ge1 ge2 _ _ _ _ _ f m1' [b2] SI H MI)
      as (f' & vres' & m2' & A & B).
    { constructor; [exact L2 | constructor]. }
    exists f', vres', m2'. split; [| exact B].
    assert (exists b' ofs', b2 = Vptr b' ofs') as (b' & ofs' & ->)
      by (inversion L2; eauto).
    pose proof (free_sem_ptr_zero _ _ _ _ _ _ _ A) as ->.
    exists a2, b'. split; [reflexivity | exact A].
  - intros ge vargs m t vres m' (op & b & -> & H).
    eapply (ec_trace_length M); eauto.
  - intros ge vargs m t1 vres1 m1 t2 (op & b & -> & H) MT.
    pose proof (ec_receptive M) as X.
    destruct (X _ _ _ _ _ _ _ H MT) as (vres2 & m2 & H2).
    exists vres2, m2, op, b. split; [reflexivity | exact H2].
  - intros ge vargs m t1 vres1 m1 t2 vres2 m2 (op & b & -> & H1)
      (op' & b' & E & H2).
    inversion E; subst.
    eapply (ec_determ M); eauto.
Qed.

(** The two relations do what the models do. *)
Lemma zcalloc_sem_behaves : does_as zcalloc_sem sized_zcalloc.
Proof.
  intros ge args m.
  intros (v0 & m0 & op & i & s & -> & Bd & _).
  set (N := Int.unsigned i * Int.unsigned s) in *.
  assert (HN : 0 <= N <= Ptrofs.max_unsigned).
  { pose proof (Int.unsigned_range_2 i). pose proof (Int.unsigned_range_2 s).
    unfold N. split; [apply Z.mul_nonneg_nonneg; lia |].
    assert (Int.unsigned i * Int.unsigned s <= Int.max_unsigned * Int.max_unsigned)
      by (apply Z.mul_le_mono_nonneg; lia).
    rep_lia. }
  split.
  - destruct (Mem.alloc m (-8) N) as [m1 b] eqn:A.
    destruct (Mem.valid_access_store m1 Mint64 b (-8) (Vlong (Int64.repr N)))
      as [m' S].
    { apply Mem.valid_access_implies with Freeable; [| constructor].
      eapply Mem.valid_access_alloc_same; [exact A | lia | simpl; lia |].
      exists (-1). reflexivity. }
    exists E0, (Vptr b Ptrofs.zero), m', op, i, s. split; [reflexivity |].
    apply (malloc_is ge N m _ m' HN). exists b, m1. auto.
  - intros t v m' (op' & i' & s' & E & H). inversion E; subst op' i' s'.
    assert (t = E0) by (inversion H; reflexivity). subst t.
    apply (malloc_is ge N m v m' HN) in H. destruct H as (b & m1 & A & S & ->).
    exists op, i, s. split; [reflexivity |]. split; [exact Bd |].
    right. exists b, m1. auto.
Qed.

Lemma zcfree_sem_behaves : does_as zcfree_sem sized_zcfree.
Proof.
  intros ge args m.
  intros (v0 & m0 & op & b & sz & -> & L & F).
  split.
  - exists E0, Vundef, m0, op, b. split; [reflexivity |].
    apply (free_is ge b m m0). exists sz. auto.
  - intros t v m' (op' & b' & E & H). inversion E; subst op' b'.
    assert (t = E0 /\ v = Vundef) as [-> ->] by (inversion H; auto).
    apply (free_is ge b m m') in H. destruct H as (sz' & L' & F').
    exists op, b, sz'. auto.
Qed.

(** ** [memset] and [memcpy]

    For these two the relation is the model itself, with no event.  The
    ten properties are proven as CompCert proves them of its own
    [memcpy]. *)
Definition memset_sem (ge : Senv.t) (args : list val) (m : mem) (t : trace)
    (v : val) (m' : mem) : Prop :=
  t = E0 /\ model_memset args m v m'.

Definition memcpy_sem (ge : Senv.t) (args : list val) (m : mem) (t : trace)
    (v : val) (m' : mem) : Prop :=
  t = E0 /\ model_memcpy args m v m'.

Lemma bytes_inject f (x : byte) k :
  list_forall2 (memval_inject f) (repeat (Byte x) k) (repeat (Byte x) k).
Proof. induction k; simpl; constructor; [constructor | assumption]. Qed.

Lemma bytes_lessdef (x : byte) k :
  list_forall2 memval_lessdef (repeat (Byte x) k) (repeat (Byte x) k).
Proof. induction k; simpl; constructor; [constructor | assumption]. Qed.

Lemma memset_sem_ok : extcall_properties memset_sem (ef_sig memset_ef).
Proof.
  constructor.
  - (* return type *)
    intros ge vargs m1 t vres m2 (-> & b & ofs & c & n & -> & S & ->). exact I.
  - (* change of globalenv *)
    intros ge1 ge2 vargs m1 t vres m2 _ H. exact H.
  - (* valid blocks *)
    intros ge vargs m1 t vres m2 b0 (-> & b & ofs & c & n & -> & S & ->) V.
    eapply Mem.storebytes_valid_block_1; eauto.
  - (* perms *)
    intros ge vargs m1 t vres m2 b0 ofs0 p (-> & b & ofs & c & n & -> & S & ->) V P.
    eapply Mem.perm_storebytes_2; eauto.
  - (* readonly *)
    intros ge vargs m1 t vres m2 b0 ofs0 n0 bytes
      (-> & b & ofs & c & n & -> & S & ->) V L NW.
    eapply unchanged_on_readonly; eauto.
    eapply Mem.storebytes_unchanged_on; eauto.
    intros i Hi NP. apply NP.
    apply Mem.perm_cur_max. eapply Mem.storebytes_range_perm; eauto.
  - (* extensions *)
    intros ge vargs m1 t vres m2 m1' vargs'
      (-> & b & ofs & c & n & -> & S & ->) EXT LD.
    inversion LD as [| a1 a2 l1 l2 L1 LD2]; subst.
    inversion LD2 as [| b1 b2 l3 l4 L2 LD3]; subst.
    inversion LD3 as [| c1 c2 l5 l6 L3 LD4]; subst.
    inversion LD4; subst. inversion L1; subst. inversion L2; subst.
    inversion L3; subst.
    destruct (Mem.storebytes_within_extends _ _ _ _ _ _ _ EXT S (bytes_lessdef _ _))
      as (m2' & C & D).
    exists (Vptr b ofs), m2'.
    split; [split; [reflexivity |]; exists b, ofs, c, n; auto |].
    split; [constructor |]. split; [exact D |].
    eapply Mem.storebytes_unchanged_on; eauto.
    unfold loc_out_of_bounds. intros i Hi NP. apply NP.
    apply Mem.perm_cur_max. apply Mem.perm_implies with Writable; [| constructor].
    eapply Mem.storebytes_range_perm; eauto.
  - (* injections *)
    intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI
      (-> & b & ofs & c & n & -> & S & ->) MI VI.
    inversion VI as [| a1 a2 l1 l2 L1 VI2]; subst.
    inversion VI2 as [| b1 b2 l3 l4 L2 VI3]; subst.
    inversion VI3 as [| c1 c2 l5 l6 L3 VI4]; subst.
    inversion VI4; subst. inversion L2; subst. inversion L3; subst.
    inversion L1 as [| | | | b0 ofs0 b' ofs' delta FB EO |]; subst.
    set (bytes := repeat (Byte (Byte.repr (Int.unsigned c)))
                    (Z.to_nat (Int64.unsigned n))) in *.
    assert (Inj : Val.inject f (Vptr b ofs)
                    (Vptr b' (Ptrofs.add ofs (Ptrofs.repr delta))))
      by (econstructor; eauto).
    destruct (zeq (Int64.unsigned n) 0) as [Z0 | NZ].
    + (* no bytes *)
      assert (bytes = nil) by (unfold bytes; rewrite Z0; reflexivity).
      destruct (Mem.range_perm_storebytes m1' b'
                  (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) nil)
        as [m2' SB].
      { simpl. intros i Hi. lia. }
      exists f, (Vptr b' (Ptrofs.add ofs (Ptrofs.repr delta))), m2'.
      split.
      { split; [reflexivity |]. do 4 eexists. split; [reflexivity |].
        split; [| reflexivity]. fold bytes. rewrite H. exact SB. }
      split; [exact Inj |].
      rewrite H in S.
      split; [eapply Mem.storebytes_empty_inject; eauto |].
      split; [eapply Mem.storebytes_unchanged_on; eauto;
              simpl; intros; lia |].
      split; [eapply Mem.storebytes_unchanged_on; eauto;
              simpl; intros; lia |].
      split; [apply inject_incr_refl | red; intros; congruence].
    + (* some bytes *)
      pose proof (Int64.unsigned_range n) as Rn.
      assert (Len : Z.of_nat (length bytes) = Int64.unsigned n)
        by (unfold bytes; rewrite repeat_length, Z2Nat.id; lia).
      assert (P : Mem.perm m1 b (Ptrofs.unsigned ofs) Cur Nonempty).
      { apply Mem.perm_implies with Writable; [| constructor].
        eapply Mem.storebytes_range_perm; eauto. lia. }
      pose proof (Mem.address_inject _ _ _ _ _ _ _ _ MI P FB) as EQ.
      destruct (Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ MI S FB
                  (bytes_inject f _ _)) as (m2' & C & D).
      exists f, (Vptr b' (Ptrofs.add ofs (Ptrofs.repr delta))), m2'.
      split.
      { split; [reflexivity |]. do 4 eexists. split; [reflexivity |].
        split; [| reflexivity]. rewrite EQ. exact C. }
      split; [exact Inj |]. split; [exact D |].
      split.
      { eapply Mem.storebytes_unchanged_on; eauto.
        unfold loc_unmapped. intros; congruence. }
      split.
      { eapply Mem.storebytes_unchanged_on; eauto.
        unfold loc_out_of_reach. intros i Hi OR.
        apply (OR b delta FB).
        apply Mem.perm_cur_max. apply Mem.perm_implies with Writable; [| constructor].
        eapply Mem.storebytes_range_perm; eauto.
        fold bytes in Hi. lia. }
      split; [apply inject_incr_refl | red; intros; congruence].
  - (* trace length *)
    intros ge vargs m t vres m' (-> & _). simpl. lia.
  - (* receptive *)
    intros ge vargs m t1 vres1 m1 t2 (-> & H) MT.
    inversion MT; subst. exists vres1, m1. split; [reflexivity | exact H].
  - (* determ *)
    intros ge vargs m t1 vres1 m1 t2 vres2 m2
      (-> & b & ofs & c & n & -> & S & ->)
      (-> & b' & ofs' & c' & n' & E & S' & ->).
    inversion E; subst.
    split; [constructor |]. intros _. split; congruence.
Qed.

Lemma memset_sem_behaves : does_as memset_sem model_memset.
Proof.
  intros ge args m.
  intros (v & m' & H). split.
  - exists E0, v, m'. split; [reflexivity | exact H].
  - intros t v1 m1 (_ & H1). exact H1.
Qed.

(** Two ranges that do not overlap do not overlap after an injection. *)
Lemma disjoint_inject f m m' b1 b1' d1 b2 b2' d2 o1 o2 sz :
  Mem.inject f m m' ->
  f b1 = Some (b1', d1) -> f b2 = Some (b2', d2) ->
  Mem.range_perm m b1 o1 (o1 + sz) Max Nonempty ->
  Mem.range_perm m b2 o2 (o2 + sz) Max Nonempty ->
  sz > 0 ->
  b1 <> b2 \/ o1 + sz <= o2 \/ o2 + sz <= o1 ->
  b1' <> b2' \/ o1 + d1 + sz <= o2 + d2 \/ o2 + d2 + sz <= o1 + d1.
Proof.
  intros MI F1 F2 R1 R2 SZ D.
  destruct (eq_block b1 b2) as [E | N].
  - subst b2. rewrite F1 in F2. inversion F2; subst.
    destruct D as [D | D]; [contradiction | right; lia].
  - destruct (eq_block b1' b2') as [E' | N']; [| left; exact N'].
    subst b2'. right.
    destruct (zle (o1 + d1 + sz) (o2 + d2)) as [L1 | G1]; [left; exact L1 |].
    destruct (zle (o2 + d2 + sz) (o1 + d1)) as [L2 | G2]; [right; exact L2 |].
    exfalso.
    set (x := Z.max (o1 + d1) (o2 + d2)).
    destruct (Mem.mi_no_overlap _ _ _ MI b1 b1' d1 b2 b1' d2 (x - d1) (x - d2)
                N F1 F2) as [X | X].
    + apply R1. unfold x. lia.
    + apply R2. unfold x. lia.
    + apply X. reflexivity.
    + apply X. lia.
Qed.

Lemma memcpy_sem_ok : extcall_properties memcpy_sem (ef_sig memcpy_ef).
Proof.
  constructor.
  - (* return type *)
    intros ge vargs m1 t vres m2
      (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->). exact I.
  - (* change of globalenv *)
    intros ge1 ge2 vargs m1 t vres m2 _ H. exact H.
  - (* valid blocks *)
    intros ge vargs m1 t vres m2 b0
      (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->) V.
    eapply Mem.storebytes_valid_block_1; eauto.
  - (* perms *)
    intros ge vargs m1 t vres m2 b0 ofs0 p
      (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->) V P.
    eapply Mem.perm_storebytes_2; eauto.
  - (* readonly *)
    intros ge vargs m1 t vres m2 b0 ofs0 n0 bytes0
      (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->) V L0 NW.
    eapply unchanged_on_readonly; eauto.
    eapply Mem.storebytes_unchanged_on; eauto.
    intros i Hi NP. apply NP.
    apply Mem.perm_cur_max. eapply Mem.storebytes_range_perm; eauto.
  - (* extensions *)
    intros ge vargs m1 t vres m2 m1' vargs'
      (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->) EXT LD.
    inversion LD as [| a1 a2 l1 l2 L1 LD2]; subst.
    inversion LD2 as [| b1 b2 l3 l4 L2 LD3]; subst.
    inversion LD3 as [| c1 c2 l5 l6 L3 LD4]; subst.
    inversion LD4; subst. inversion L1; subst. inversion L2; subst.
    inversion L3; subst.
    destruct (Mem.loadbytes_extends _ _ _ _ _ _ EXT L) as (bytes2 & A & B).
    destruct (Mem.storebytes_within_extends _ _ _ _ _ _ _ EXT S B) as (m2' & C & E).
    exists (Vptr bp op), m2'.
    split.
    { split; [reflexivity |]. exists bp, op, bq, oq, n, bytes2. auto. }
    split; [constructor |]. split; [exact E |].
    eapply Mem.storebytes_unchanged_on; eauto.
    unfold loc_out_of_bounds. intros i Hi NP. apply NP.
    apply Mem.perm_cur_max. apply Mem.perm_implies with Writable; [| constructor].
    eapply Mem.storebytes_range_perm; eauto.
    erewrite list_forall2_length; eauto.
  - (* injections *)
    intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI
      (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->) MI VI.
    inversion VI as [| a1 a2 l1 l2 L1 VI2]; subst.
    inversion VI2 as [| b1 b2 l3 l4 L2 VI3]; subst.
    inversion VI3 as [| c1 c2 l5 l6 L3 VI4]; subst.
    inversion VI4; subst. inversion L3; subst.
    inversion L1 as [| | | | b0 ofs0 bp' ofs' dp FP EO |]; subst.
    inversion L2 as [| | | | b0 ofs0 bq' ofs' dq FQ EO |]; subst.
    set (sz := Int64.unsigned n) in *.
    assert (Inj : Val.inject f (Vptr bp op)
                    (Vptr bp' (Ptrofs.add op (Ptrofs.repr dp))))
      by (econstructor; eauto).
    destruct (zeq sz 0) as [Z0 | NZ].
    + (* no bytes *)
      assert (bytes = nil).
      { pose proof (Mem.loadbytes_empty m1 bq (Ptrofs.unsigned oq) sz ltac:(lia)).
        congruence. }
      subst bytes.
      destruct (Mem.range_perm_storebytes m1' bp'
                  (Ptrofs.unsigned (Ptrofs.add op (Ptrofs.repr dp))) nil)
        as [m2' SB].
      { simpl. intros i Hi. lia. }
      exists f, (Vptr bp' (Ptrofs.add op (Ptrofs.repr dp))), m2'.
      split.
      { split; [reflexivity |].
        exists bp', (Ptrofs.add op (Ptrofs.repr dp)), bq',
          (Ptrofs.add oq (Ptrofs.repr dq)), n, nil.
        split; [reflexivity |]. fold sz. rewrite Z0.
        split; [right; lia |].
        split; [apply Mem.loadbytes_empty; lia |].
        split; [exact SB | reflexivity]. }
      split; [exact Inj |].
      split; [eapply Mem.storebytes_empty_inject; eauto |].
      split; [eapply Mem.storebytes_unchanged_on; eauto;
              simpl; intros; lia |].
      split; [eapply Mem.storebytes_unchanged_on; eauto;
              simpl; intros; lia |].
      split; [apply inject_incr_refl | red; intros; congruence].
    + (* some bytes *)
      pose proof (Int64.unsigned_range n) as Rn. fold sz in Rn.
      pose proof (Mem.loadbytes_length _ _ _ _ _ L) as LEN.
      assert (RPSRC : Mem.range_perm m1 bq (Ptrofs.unsigned oq)
                        (Ptrofs.unsigned oq + sz) Cur Nonempty).
      { eapply Mem.range_perm_implies;
          [eapply Mem.loadbytes_range_perm; eauto | constructor]. }
      assert (RPDST : Mem.range_perm m1 bp (Ptrofs.unsigned op)
                        (Ptrofs.unsigned op + sz) Cur Nonempty).
      { replace sz with (Z.of_nat (length bytes))
          by (rewrite LEN; apply Z2Nat.id; lia).
        eapply Mem.range_perm_implies;
          [eapply Mem.storebytes_range_perm; eauto | constructor]. }
      assert (PSRC : Mem.perm m1 bq (Ptrofs.unsigned oq) Cur Nonempty)
        by (apply RPSRC; lia).
      assert (PDST : Mem.perm m1 bp (Ptrofs.unsigned op) Cur Nonempty)
        by (apply RPDST; lia).
      pose proof (Mem.address_inject _ _ _ _ _ _ _ _ MI PSRC FQ) as EQ1.
      pose proof (Mem.address_inject _ _ _ _ _ _ _ _ MI PDST FP) as EQ2.
      destruct (Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ MI L FQ) as (bytes2 & A & B).
      destruct (Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ MI S FP B)
        as (m2' & C & E).
      exists f, (Vptr bp' (Ptrofs.add op (Ptrofs.repr dp))), m2'.
      split.
      { split; [reflexivity |].
        exists bp', (Ptrofs.add op (Ptrofs.repr dp)), bq',
          (Ptrofs.add oq (Ptrofs.repr dq)), n, bytes2.
        split; [reflexivity |]. fold sz. rewrite EQ1, EQ2.
        split.
        { eapply (disjoint_inject f m1 m1' bq bq' dq bp bp' dp); eauto.
          - apply Mem.range_perm_max with Cur; exact RPSRC.
          - apply Mem.range_perm_max with Cur; exact RPDST.
          - lia. }
        split; [exact A |]. split; [exact C | reflexivity]. }
      split; [exact Inj |]. split; [exact E |].
      split.
      { eapply Mem.storebytes_unchanged_on; eauto.
        unfold loc_unmapped. intros; congruence. }
      split.
      { eapply Mem.storebytes_unchanged_on; eauto.
        unfold loc_out_of_reach. intros i Hi OR.
        apply (OR bp dp FP).
        apply Mem.perm_cur_max. apply Mem.perm_implies with Writable; [| constructor].
        eapply Mem.storebytes_range_perm; eauto.
        erewrite list_forall2_length; eauto. lia. }
      split; [apply inject_incr_refl | red; intros; congruence].
  - (* trace length *)
    intros ge vargs m t vres m' (-> & _). simpl. lia.
  - (* receptive *)
    intros ge vargs m t1 vres1 m1 t2 (-> & H) MT.
    inversion MT; subst. exists vres1, m1. split; [reflexivity | exact H].
  - (* determ *)
    intros ge vargs m t1 vres1 m1 t2 vres2 m2
      (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->)
      (-> & bp' & op' & bq' & oq' & n' & bytes' & E & D' & L' & S' & ->).
    inversion E; subst.
    split; [constructor |]. intros _. split; congruence.
Qed.

Lemma memcpy_sem_behaves : does_as memcpy_sem model_memcpy.
Proof.
  intros ge args m.
  intros (v & m' & H). split.
  - exists E0, v, m'. split; [reflexivity | exact H].
  - intros t v1 m1 (_ & H1). exact H1.
Qed.

(** ** One choice of what all outside functions do

    CompCert leaves open what a function outside the program does: a
    parameter, [external_functions_sem], of which it assumes the ten
    properties, [external_functions_properties].  Here is a value the
    parameter could have: the four relations above for the four
    functions, and for every other function a relation with no result.

    Of that value the ten properties hold, the four hypotheses about
    bytes hold, no call makes a block out of a pointer's reach, and
    every call has one result.  So what the client's two statements
    assume of functions outside the program, and of builtins CompCert
    does not know, which are the same relation, does not ask the
    impossible. *)
Require fvzlib.proofs.lib.Reach.

Definition keeps_reach (sem : extcall_sem) : Prop :=
  forall (ge : Senv.t) args m t v m',
    sem ge args m t v m' -> Reach.within_reach m -> Reach.within_reach m'.

(** A call has one result. *)
Definition one_result (sem : extcall_sem) : Prop :=
  forall (ge : Senv.t) args m t1 t2 v1 v2 m1 m2,
    sem ge args m t1 v1 m1 -> sem ge args m t2 v2 m2 -> (v1, m1) = (v2, m2).

Lemma memcpy_sem_one : one_result memcpy_sem.
Proof.
  intros ge args m t1 t2 v1 v2 m1 m2
    (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->)
    (-> & bp' & op' & bq' & oq' & n' & bytes' & E & D' & L' & S' & ->).
  inversion E; subst. congruence.
Qed.

Lemma memset_sem_one : one_result memset_sem.
Proof.
  intros ge args m t1 t2 v1 v2 m1 m2
    (-> & b & ofs & c & n & -> & S & ->)
    (-> & b' & ofs' & c' & n' & E & S' & ->).
  inversion E; subst. congruence.
Qed.

Lemma zcalloc_sem_one : one_result zcalloc_sem.
Proof.
  intros ge args m t1 t2 v1 v2 m1 m2 H1 H2.
  assert (T1 : t1 = E0)
    by (destruct H1 as (? & ? & ? & _ & X); inversion X; reflexivity).
  assert (T2 : t2 = E0)
    by (destruct H2 as (? & ? & ? & _ & X); inversion X; reflexivity).
  subst t1 t2.
  destruct (ec_determ zcalloc_sem_ok _ _ _ _ _ _ _ _ _ H1 H2) as (_ & X).
  destruct (X eq_refl) as (-> & ->). reflexivity.
Qed.

Lemma zcfree_sem_one : one_result zcfree_sem.
Proof.
  intros ge args m t1 t2 v1 v2 m1 m2 H1 H2.
  assert (T1 : t1 = E0)
    by (destruct H1 as (? & ? & _ & X); inversion X; reflexivity).
  assert (T2 : t2 = E0)
    by (destruct H2 as (? & ? & _ & X); inversion X; reflexivity).
  subst t1 t2.
  destruct (ec_determ zcfree_sem_ok _ _ _ _ _ _ _ _ _ H1 H2) as (_ & X).
  destruct (X eq_refl) as (-> & ->). reflexivity.
Qed.

Definition none_sem : extcall_sem := fun _ _ _ _ _ _ => False.

Lemma none_sem_ok sg : extcall_properties none_sem sg.
Proof. constructor; unfold none_sem; intros; contradiction. Qed.

Definition a_semantics (name : String.string) (sg : signature) : extcall_sem :=
  if external_function_eq (EF_external name sg) memcpy_ef then memcpy_sem
  else if external_function_eq (EF_external name sg) memset_ef then memset_sem
  else if external_function_eq (EF_external name sg) zcalloc_ef then zcalloc_sem
  else if external_function_eq (EF_external name sg) zcfree_ef then zcfree_sem
  else none_sem.

Lemma storebytes_reach m b ofs bytes m' :
  Mem.storebytes m b ofs bytes = Some m' ->
  Reach.within_reach m -> Reach.within_reach m'.
Proof.
  intros S W b0 ofs0 k p P. eapply W. eapply Mem.perm_storebytes_2; eauto.
Qed.

Lemma free_reach m b lo hi m' :
  Mem.free m b lo hi = Some m' ->
  Reach.within_reach m -> Reach.within_reach m'.
Proof.
  intros F W b0 ofs0 k p P. eapply W. eapply Mem.perm_free_3; eauto.
Qed.

Lemma memcpy_sem_reach : keeps_reach memcpy_sem.
Proof.
  intros ge args m t v m'
    (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->).
  eapply storebytes_reach; eauto.
Qed.

Lemma memset_sem_reach : keeps_reach memset_sem.
Proof.
  intros ge args m t v m' (-> & b & ofs & c & n & -> & S & ->).
  eapply storebytes_reach; eauto.
Qed.

Lemma zcalloc_sem_reach : keeps_reach zcalloc_sem.
Proof.
  intros ge args m t v m' (op & i & s & -> & H) W.
  set (N := Int.unsigned i * Int.unsigned s) in *.
  assert (HN : 0 <= N <= Ptrofs.max_unsigned).
  { pose proof (Int.unsigned_range_2 i). pose proof (Int.unsigned_range_2 s).
    unfold N. split; [apply Z.mul_nonneg_nonneg; lia |].
    assert (Int.unsigned i * Int.unsigned s <= Int.max_unsigned * Int.max_unsigned)
      by (apply Z.mul_le_mono_nonneg; lia).
    rep_lia. }
  assert (t = E0) by (inversion H; reflexivity). subst t.
  apply (malloc_is ge N m v m' HN) in H. destruct H as (b & m1 & A & S & ->).
  eapply Reach.store_reach; [exact S |].
  eapply Reach.alloc_reach; [exact A | lia | exact W].
Qed.

Lemma zcfree_sem_reach : keeps_reach zcfree_sem.
Proof.
  intros ge args m t v m' (op & b & -> & H) W.
  assert (t = E0 /\ v = Vundef) as [-> ->] by (inversion H; auto).
  apply (free_is ge b m m') in H. destruct H as (sz & L & F).
  eapply free_reach; eauto.
Qed.

Theorem a_semantics_exists :
  exists sems : String.string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (sems name sg) sg) /\
    (forall name sg, keeps_reach (sems name sg)) /\
    (forall name sg, one_result (sems name sg)) /\
    does_as (sems "memcpy"%string (ef_sig memcpy_ef)) model_memcpy /\
    does_as (sems "memset"%string (ef_sig memset_ef)) model_memset /\
    does_as (sems "zcalloc"%string (ef_sig zcalloc_ef)) sized_zcalloc /\
    does_as (sems "zcfree"%string (ef_sig zcfree_ef)) sized_zcfree.
Proof.
  exists a_semantics.
  split.
  { intros name sg. unfold a_semantics.
    destruct (external_function_eq (EF_external name sg) memcpy_ef) as [E | _];
      [inversion E; apply memcpy_sem_ok |].
    destruct (external_function_eq (EF_external name sg) memset_ef) as [E | _];
      [inversion E; apply memset_sem_ok |].
    destruct (external_function_eq (EF_external name sg) zcalloc_ef) as [E | _];
      [inversion E; apply zcalloc_sem_ok |].
    destruct (external_function_eq (EF_external name sg) zcfree_ef) as [E | _];
      [inversion E; apply zcfree_sem_ok |].
    apply none_sem_ok. }
  split.
  { intros name sg. unfold a_semantics.
    destruct (external_function_eq (EF_external name sg) memcpy_ef);
      [apply memcpy_sem_reach |].
    destruct (external_function_eq (EF_external name sg) memset_ef);
      [apply memset_sem_reach |].
    destruct (external_function_eq (EF_external name sg) zcalloc_ef);
      [apply zcalloc_sem_reach |].
    destruct (external_function_eq (EF_external name sg) zcfree_ef);
      [apply zcfree_sem_reach |].
    intros ge args m t v m' []. }
  split.
  { intros name sg. unfold a_semantics.
    destruct (external_function_eq (EF_external name sg) memcpy_ef);
      [apply memcpy_sem_one |].
    destruct (external_function_eq (EF_external name sg) memset_ef);
      [apply memset_sem_one |].
    destruct (external_function_eq (EF_external name sg) zcalloc_ef);
      [apply zcalloc_sem_one |].
    destruct (external_function_eq (EF_external name sg) zcfree_ef);
      [apply zcfree_sem_one |].
    intros ge args m t1 t2 v1 v2 m1 m2 []. }
  unfold a_semantics, does_as.
  split; [| split; [| split]]; intros ge args m H;
    repeat match goal with
    | |- context [external_function_eq ?a ?b] =>
        destruct (external_function_eq a b) as [E | N];
        [try discriminate E | try (exfalso; apply N; reflexivity)]
    end.
  - apply memcpy_sem_behaves; exact H.
  - apply memset_sem_behaves; exact H.
  - apply zcalloc_sem_behaves; exact H.
  - apply zcfree_sem_behaves; exact H.
Qed.
