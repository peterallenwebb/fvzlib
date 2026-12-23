(** * What VST's own hypothesis asks of an outside function

    [Soundness.more_permission_same_call] is the hypothesis of VST's
    theorem.  It is asked of every call CompCert may expand inline, a
    builtin among them.  CompCert gives a builtin of a name it does not
    know the relation of the function outside the program of that
    name.  So the hypothesis speaks of every outside function, as
    [Soundness.inline_calls_deterministic] does.

    It asks two things of a call that can be made on a memory, when
    another memory has the same contents and more permission.  That
    is VST's [mem_sub], which asks too that the two have as many
    blocks.

    - The call can be made on the other memory, with the same events
      and the same result, and what it leaves has again the same
      contents and more permission.
    - The list of memory events that VST's axiom
      [inline_external_call_mem_events] gives is the same for both.

    The second compares two outputs of an axiom of which nothing is
    known but that each list, carried out, gives the memory after.  So
    there is nothing to prove it from, for a relation that has a
    result.  [more_permission_same] is what is left that can be
    proven: the first, and that one list of memory events does for
    both calls.

    - [more_permission_asks]: the hypothesis asks it of the relation
      of every name CompCert does not know as a builtin.
    - [four_more_permission_same]: the four relations of [CanHold.v]
      have it.  [a_semantics_more_permission]: so has the whole choice
      of that file.
    - [picky_not]: a relation that does not have it.

    Not shown: that one choice of lists does for all calls at once,
    which is what the hypothesis needs of VST's axiom. *)
Require Import VST.floyd.proofauto.
Require Import compcert.common.Events.
Require Import VST.sepcomp.event_semantics VST.veric.juicy_mem
  VST.veric.Clight_evsem.
From compcert Require Import Builtins.
From fvzlib.proofs.lib Require Import Soundness.
Require Import SizedModel MemsetModel MemcpyModel CanHold.

Definition more_permission_same (sem : extcall_sem) : Prop :=
  forall (ge : Senv.t) args m t v m' m1,
    sem ge args m t v m' -> mem_sub m m1 ->
    exists m1', sem ge args m1 t v m1' /\ mem_sub m' m1' /\
      exists T, ev_elim m T m' /\ ev_elim m1 T m1'.

(** The hypothesis asks it of the relation of every name CompCert does
    not know as a builtin.  The list of memory events is the one VST's
    axiom gives. *)
Lemma more_permission_asks :
  more_permission_same_call ->
  forall name sg, lookup_builtin_function name sg = None ->
  more_permission_same (external_functions_sem name sg).
Proof.
  intros J name sg U ge args m t v m' m1 S Sub.
  assert (EFC : external_call (EF_builtin name sg) ge args m t v m').
  { simpl. unfold builtin_or_external_sem. rewrite U. exact S. }
  destruct (J (EF_builtin name sg) ge args m t v m' eq_refl m1 EFC Sub)
    as (m1' & EFC1 & Sub' & E).
  exists m1'. split.
  { pose proof EFC1 as S1. simpl in S1.
    unfold builtin_or_external_sem in S1. rewrite U in S1. exact S1. }
  split; [exact Sub' |].
  match type of E with
  | proj1_sig ?X1 = proj1_sig ?X =>
      exists (proj1_sig X); split;
      [exact (proj2_sig X) | rewrite <- E; exact (proj2_sig X1)]
  end.
Qed.

(** A call is explained by a list of memory events, and any memory on
    which the list can be carried out has the same call. *)
Definition explained (sem : extcall_sem) : Prop :=
  forall (ge : Senv.t) args m t v m', sem ge args m t v m' ->
  exists T, ev_elim m T m' /\
    forall m1 m1', ev_elim m1 T m1' -> sem ge args m1 t v m1'.

Lemma explained_more sem : explained sem -> more_permission_same sem.
Proof.
  intros E ge args m t v m' m1 S Sub.
  destruct (E _ _ _ _ _ _ S) as (T & ET & Any).
  destruct (ev_elim_sub _ _ _ _ ET Sub) as (m1' & Sub' & ET1).
  exists m1'. split; [apply Any; exact ET1 |].
  split; [exact Sub' |]. exists T. auto.
Qed.

Lemma memset_explained : explained memset_sem.
Proof.
  intros ge args m t v m' (-> & b & ofs & c & n & -> & S & ->).
  eexists [Write b (Ptrofs.unsigned ofs) _].
  split.
  - simpl. exists m'. split; [exact S | reflexivity].
  - intros m1 m1' (m'' & S1 & ->). split; auto. exists b, ofs, c, n. auto.
Qed.

Lemma memcpy_explained : explained memcpy_sem.
Proof.
  intros ge args m t v m'
    (-> & bp & op & bq & oq & n & bytes & -> & D & L & S & ->).
  exists [Read bq (Ptrofs.unsigned oq) (Int64.unsigned n) bytes;
          Write bp (Ptrofs.unsigned op) bytes].
  split.
  - simpl. split; [exact L |]. exists m'. auto.
  - intros m1 m1' (L1 & m'' & S1 & ->). split; auto.
    exists bp, op, bq, oq, n, bytes. auto.
Qed.

Lemma zcalloc_explained : explained zcalloc_sem.
Proof.
  intros ge args m t v m' (opaque & i & s & -> & M).
  remember [Vptrofs (Ptrofs.repr (Int.unsigned i * Int.unsigned s))] as a.
  destruct M as [sz m ma b m'' A St].
  exists [Alloc b (- size_chunk Mptr) (Ptrofs.unsigned sz);
          Write b (- size_chunk Mptr) (encode_val Mptr (Vptrofs sz))].
  split.
  - cbn [ev_elim]. exists ma. split; [exact A |]. exists m''.
    split; [| reflexivity]. apply Mem.store_storebytes. exact St.
  - intros m1 m1' (ma1 & A1 & mb & S1 & ->).
    exists opaque, i, s. split; auto. rewrite <- Heqa.
    econstructor; [exact A1 |].
    apply Mem.storebytes_store; [exact S1 |].
    apply Mem.store_valid_access_3 in St. apply St.
Qed.

Lemma zcfree_explained : explained zcfree_sem.
Proof.
  intros ge args m t v m' (opaque & b & -> & F).
  inv F.
  match goal with
  | L : Mem.load Mptr m b ?lo = Some (Vptrofs ?sz),
    Fr : Mem.free m b ?lo ?hi = Some m' |- _ =>
      pose proof (Mem.load_valid_access _ _ _ _ _ L) as (_ & Al);
      destruct (Mem.load_loadbytes _ _ _ _ _ L) as (bytes & LB & Ev);
      exists [Read b lo (size_chunk Mptr) bytes; Free [(b, lo, hi)]];
      split;
      [ cbn [ev_elim]; split; [exact LB |]; exists m';
        split; [| reflexivity]; cbn [Mem.free_list]; rewrite Fr; reflexivity
      | intros m1 m1' (LB1 & mf & F1 & ->);
        exists opaque, b; split; auto;
        cbn [Mem.free_list] in F1;
        destruct (Mem.free m1 b lo hi) as [mf' |] eqn:Fr1; [| discriminate];
        inv F1;
        pose proof (Mem.loadbytes_load Mptr _ _ _ _ LB1 Al) as L1;
        rewrite <- Ev in L1;
        eapply extcall_free_sem_ptr; [exact L1 | .. | exact Fr1] ]
  end.
Qed.

(** What the hypothesis asks, that can be proven of a relation, holds
    of the four relations of [CanHold.v]. *)
Theorem four_more_permission_same :
  more_permission_same memcpy_sem /\ more_permission_same memset_sem /\
  more_permission_same zcalloc_sem /\ more_permission_same zcfree_sem.
Proof.
  repeat split; apply explained_more.
  - apply memcpy_explained.
  - apply memset_explained.
  - apply zcalloc_explained.
  - apply zcfree_explained.
Qed.

(** The relation of every other name in [CanHold.a_semantics] has no
    result, so the same holds of the whole choice. *)
Theorem a_semantics_more_permission :
  forall name sg, more_permission_same (a_semantics name sg).
Proof.
  intros name sg. unfold a_semantics.
  destruct (external_function_eq _ _) as [_ | _];
    [apply explained_more, memcpy_explained |].
  destruct (external_function_eq _ _) as [_ | _];
    [apply explained_more, memset_explained |].
  destruct (external_function_eq _ _) as [_ | _];
    [apply explained_more, zcalloc_explained |].
  destruct (external_function_eq _ _) as [_ | _];
    [apply explained_more, zcfree_explained |].
  intros ge args m t v m' m1 [].
Qed.

(** ** It can fail

    A relation that has a result only where one place of memory has no
    permission.  A memory with more permission has the place, so the
    call is not the same there. *)
Definition picky_sem : extcall_sem := fun _ _ m t v m' =>
  t = E0 /\ v = Vundef /\ m' = m /\ ~ Mem.perm m 1%positive 0 Cur Nonempty.

Lemma picky_not (ge : Senv.t) : ~ more_permission_same picky_sem.
Proof.
  intros H.
  destruct (Mem.alloc Mem.empty 0 1) as (m1 & b) eqn:A.
  assert (Eb : b = 1%positive) by (apply Mem.alloc_result in A; exact A).
  destruct (Mem.range_perm_free m1 b 0 1) as (m & F).
  { intros o Ho. eapply Mem.perm_alloc_2; eauto. }
  assert (Sub : mem_sub m m1).
  { split; [| split].
    - apply Mem.free_result in F. subst m. reflexivity.
    - eapply Mem.nextblock_free; eauto.
    - intros b0 ofs k p Q. eapply Mem.perm_free_3; eauto. }
  assert (P : picky_sem ge nil m E0 Vundef m).
  { repeat split; auto. rewrite <- Eb. intro Q.
    eapply Mem.perm_free_2 in Q; eauto. lia. }
  destruct (H ge nil m E0 Vundef m m1 P Sub) as (m1' & (_ & _ & _ & N) & _).
  apply N. rewrite <- Eb.
  eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; eauto; lia | constructor].
Qed.
