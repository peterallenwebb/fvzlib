(** * The hypothesis about what [report] emits can hold

    CompCert assumes ten properties of its relation for every outside
    function.  One of them: if the function can emit an event with one
    answer from the outside world, it can emit it with any other answer
    of the same type.  A hypothesis that fixed the answer would ask the
    impossible, and the first form of [Seen.report_emits] did.

    [report_sem] is a relation that reads the bytes it is handed, emits
    them in one event with whatever integer the world answers, and
    changes nothing.  [report_sem_ok]: it has the ten properties.
    [report_sem_emits]: it does what [Seen.report_emits] asks. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Events.
Require Import Carried Seen.

Definition report_sem (ge : Senv.t) (args : list val) (m : mem) (t : trace)
    (v : val) (m' : mem) : Prop :=
  exists b ofs n bts r,
    args = [Vptr b ofs; Vlong n] /\
    Mem.loadbytes m b (Ptrofs.unsigned ofs) (Int64.unsigned n)
    = Some (map Byte bts) /\
    t = [report_event (map Byte bts) (EVint r)] /\
    v = Vundef /\ m' = m.

Lemma bytes_lessdef_same bts : forall l,
  list_forall2 memval_lessdef (map Byte bts) l -> l = map Byte bts.
Proof.
  induction bts as [| x bts IH]; intros l H; simpl in H.
  - inversion H. reflexivity.
  - inversion H as [| a1 al b1 bl H1 H2]; subst. simpl.
    f_equal; [| apply IH; exact H2].
    inversion H1; reflexivity.
Qed.

Lemma bytes_inject_same f bts : forall l,
  list_forall2 (memval_inject f) (map Byte bts) l -> l = map Byte bts.
Proof.
  induction bts as [| x bts IH]; intros l H; simpl in H.
  - inversion H. reflexivity.
  - inversion H as [| a1 al b1 bl H1 H2]; subst. simpl.
    f_equal; [| apply IH; exact H2].
    inversion H1; reflexivity.
Qed.

Lemma map_Byte_inj : forall a b : list byte, map Byte a = map Byte b -> a = b.
Proof.
  induction a as [| x a IH]; intros [| y b] H; simpl in H; try discriminate H;
    [reflexivity |].
  inversion H. f_equal. apply IH. assumption.
Qed.

Lemma report_sem_ok : extcall_properties report_sem (ef_sig report_ef).
Proof.
  constructor.
  - (* return type *)
    intros ge vargs m1 t vres m2 (b & ofs & n & bts & r & -> & L & -> & -> & ->).
    exact I.
  - (* change of globalenv *)
    intros ge1 ge2 vargs m1 t vres m2 _ H. exact H.
  - (* valid blocks *)
    intros ge vargs m1 t vres m2 b0 (b & ofs & n & bts & r & -> & L & -> & -> & ->) V.
    exact V.
  - (* perms *)
    intros ge vargs m1 t vres m2 b0 ofs0 p
      (b & ofs & n & bts & r & -> & L & -> & -> & ->) V P. exact P.
  - (* readonly *)
    intros ge vargs m1 t vres m2 b0 ofs0 n0 bytes
      (b & ofs & n & bts & r & -> & L & -> & -> & ->) V L0 NW. exact L0.
  - (* extensions *)
    intros ge vargs m1 t vres m2 m1' vargs'
      (b & ofs & n & bts & r & -> & L & -> & -> & ->) EXT LD.
    inversion LD as [| a1 a2 l1 l2 L1 LD2]; subst.
    inversion LD2 as [| b1 b2 l3 l4 L2 LD3]; subst.
    inversion LD3; subst. inversion L1; subst. inversion L2; subst.
    destruct (Mem.loadbytes_extends _ _ _ _ _ _ EXT L) as (bytes2 & A & B).
    apply bytes_lessdef_same in B. subst bytes2.
    exists Vundef, m1'.
    split; [exists b, ofs, n, bts, r; auto |].
    split; [constructor |]. split; [exact EXT |].
    apply Mem.unchanged_on_refl.
  - (* injections *)
    intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' SI
      (b & ofs & n & bts & r & -> & L & -> & -> & ->) MI VI.
    inversion VI as [| a1 a2 l1 l2 L1 VI2]; subst.
    inversion VI2 as [| b1 b2 l3 l4 L2 VI3]; subst.
    inversion VI3; subst. inversion L2; subst.
    inversion L1 as [| | | | b0 ofs0 b' ofs' delta FB EO |]; subst.
    assert (L' : Mem.loadbytes m1' b'
                   (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)))
                   (Int64.unsigned n) = Some (map Byte bts)).
    { destruct (zeq (Int64.unsigned n) 0) as [Z0 | NZ].
      - rewrite Z0 in L |- *.
        rewrite (Mem.loadbytes_empty m1 b (Ptrofs.unsigned ofs) 0) in L by lia.
        rewrite Mem.loadbytes_empty by lia. exact L.
      - pose proof (Int64.unsigned_range n) as Rn.
        assert (P : Mem.perm m1 b (Ptrofs.unsigned ofs) Cur Nonempty).
        { apply Mem.perm_implies with Readable; [| constructor].
          eapply Mem.loadbytes_range_perm; eauto. lia. }
        rewrite (Mem.address_inject _ _ _ _ _ _ _ _ MI P FB).
        destruct (Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ MI L FB)
          as (bytes2 & A & B).
        apply bytes_inject_same in B. subst bytes2. exact A. }
    exists f, Vundef, m1'.
    split.
    { exists b', (Ptrofs.add ofs (Ptrofs.repr delta)), n, bts, r. auto. }
    split; [constructor |]. split; [exact MI |].
    split; [apply Mem.unchanged_on_refl |].
    split; [apply Mem.unchanged_on_refl |].
    split; [apply inject_incr_refl | red; intros; congruence].
  - (* trace length *)
    intros ge vargs m t vres m' (b & ofs & n & bts & r & -> & L & -> & -> & ->).
    simpl. lia.
  - (* receptive *)
    intros ge vargs m t1 vres1 m1 t2
      (b & ofs & n & bts & r & -> & L & -> & -> & ->) MT.
    inversion MT as [| id args res1 res2 V1 V2 Ty | | |]; subst.
    destruct res2; simpl in Ty; try discriminate Ty.
    exists Vundef, m. exists b, ofs, n, bts, i. auto.
  - (* determ *)
    intros ge vargs m t1 vres1 m1 t2 vres2 m2
      (b & ofs & n & bts & r & -> & L & -> & -> & ->)
      (b' & ofs' & n' & bts' & r' & E & L' & -> & -> & ->).
    inversion E; subst b' ofs' n'. clear E.
    assert (bts' = bts) by (apply map_Byte_inj; congruence). subst bts'.
    split.
    + apply match_traces_syscall; simpl; auto.
    + intros _. split; reflexivity.
Qed.

Lemma report_sem_emits :
  forall (ge : Senv.t) b ofs m t v m' bytes,
    report_sem ge [Vptr b ofs; Vlong (Int64.repr 16)] m t v m' ->
    Mem.loadbytes m b (Ptrofs.unsigned ofs) 16 = Some bytes ->
    exists res, t = [report_event bytes res].
Proof.
  intros ge b ofs m t v m' bytes
    (b' & ofs' & n & bts & r & E & L & -> & -> & ->) LB.
  inversion E; subst b' ofs' n. clear E.
  change (Int64.unsigned (Int64.repr 16)) with 16 in L.
  assert (bytes = map Byte bts) by congruence. subst bytes.
  exists (EVint r). reflexivity.
Qed.

(** ** The first form of the hypothesis about builtins contradicted
       [report_emits]

    It said that no builtin CompCert does not know emits an event that
    names [report].  CompCert gives such a builtin the relation of the
    outside function of the same name, and [report] is such a name.  So
    wherever [report] is called and returns, the two hypotheses cannot
    both hold. *)
Lemma first_form_contradicts :
  (forall name sg, Builtins.lookup_builtin_function name sg = None ->
   forall (ge : Senv.t) args m t v m',
     external_functions_sem name sg ge args m t v m' -> no_report_events t) ->
  report_emits ->
  forall (ge : Senv.t) b ofs m t v m' bytes,
    external_call report_ef ge [Vptr b ofs; Vlong (Int64.repr 16)] m t v m' ->
    Mem.loadbytes m b (Ptrofs.unsigned ofs) 16 = Some bytes ->
    False.
Proof.
  intros U RE ge b ofs m t v m' bytes EC LB.
  destruct (RE _ _ _ _ _ _ _ _ EC LB) as (res & ->).
  refine (U "report"%string _ eq_refl ge _ _ _ _ _ EC _ (or_introl eq_refl) _).
  eexists; eexists; reflexivity.
Qed.
