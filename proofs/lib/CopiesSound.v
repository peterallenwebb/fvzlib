(** * Splitting a copy of a structure: the theorem

    [Copies.v] writes a copy of a structure as loads of its three fields
    and stores of them.  This file proves that the program behaves as
    before.  It is the obligation recorded in the ledger as T0004.

    Let [tp] be [p] with the copies of some functions split, and let
    every memory [tp] reaches be within the reach of a pointer.

    - [copies_split]: if [tp] never goes wrong, [p] never goes wrong.
    - [copies_split_behaviour]: if [tp] never goes wrong, every behaviour
      of [p] is a behaviour of [tp].
    - [copies_split_checked]: the same two, with the premise about memory
      had from a computed check on [tp] and a hypothesis about outside
      functions.  See [Reach.v].

    A VST proof is about [tp], and these carry what it shows to [p], the
    program that is compiled.

    The split is not the copy.  Three things make them differ, and each
    is ruled out by a check of [Copies.v] or by the premise.

    - A copy of a structure onto a place that overlaps it in part has no
      step in Clight, and its split runs.  So one side of every copy has
      to be a variable of the function, whole.  The block of such a
      variable is as large as the structure and no larger, so that
      another place of that size in it is the same place:
      [apart_from_local].
    - The split finds the destination three times, once before each
      store, and the copy once.  So where the destination is reached
      through a pointer, finding it must read no memory:
      [place_stable].
    - The address of a field is computed in the arithmetic of pointers,
      which wraps round.  The copy reads as many bytes as the structure
      has from where it starts, and does not wrap.  So no byte of memory
      may be at the last offset a pointer can hold: [within_reach].

    A fourth is not ruled out and need not be: the split is stuck on a
    field that holds no defined value, and the copy is not.  The theorem
    is about a split program that never goes wrong, and in such a
    program the fields that are copied hold values.

    How the proof goes.  It is a backward simulation, in CompCert's
    sense, from [tp] to [p].

    - [simulation]: each step of [p] is one or more steps of [tp].  For
      a copy, [tp] runs the six statements of its split.  That they run
      is taken from [tp] never going wrong: [block_runs] follows them one
      by one.  That they leave the memory the copy leaves is
      [three_stores_are_a_copy]: three fields that were loaded, stored
      back, are the bytes that were there.
    - [progress]: where [tp] can step, [p] can.  For a copy this is where
      the three things above are needed: [progress_copy].

    Nothing is said of what [p] does where [tp] does go wrong.

    The proof needs CompCert only, not VST.  It uses CompCert's axioms
    about external calls and its proof irrelevance, and excluded middle
    through CompCert's theory of behaviours. *)

From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Memdata Events Globalenvs Smallstep Behaviors Clight Maps Linking Errors.
From Stdlib Require Import List ZArith Lia Bool.
From fvzlib.proofs.lib Require Import Copies Executions ClightDeterminate
  Reach.
From fvzlib.proofs.lib Require GuardSound.
Import ListNotations.
Local Open Scope Z_scope.

Scheme stmt_ind2 := Induction for statement Sort Prop
  with cases_ind2 := Induction for labeled_statements Sort Prop.
Combined Scheme stmt_both_ind from stmt_ind2, cases_ind2.

(** ** Bytes: three fields that were loaded, stored back *)

Lemma byte_small b : 0 <= Byte.unsigned b <= Int.max_unsigned.
Proof.
  pose proof (Byte.unsigned_range b).
  assert (Byte.modulus <= Int.max_unsigned) by (vm_compute; discriminate).
  lia.
Qed.

Lemma word_small a b :
  0 <= Byte.unsigned a + Byte.unsigned b * 256 <= Int.max_unsigned.
Proof.
  pose proof (Byte.unsigned_range a). pose proof (Byte.unsigned_range b).
  assert (M : Byte.modulus = 256) by reflexivity. rewrite M in *.
  assert (65535 <= Int.max_unsigned) by (vm_compute; discriminate).
  lia.
Qed.

Lemma back8 mv i :
  decode_val Mint8unsigned [mv] = Vint i ->
  encode_val Mint8unsigned (Vint (Int.zero_ext 8 i)) = [mv].
Proof.
  intros H. unfold decode_val in H. destruct mv; simpl in H; try discriminate.
  inv H. rewrite ! encode_val_int8_zero_ext.
  unfold encode_val, decode_int, encode_int, rev_if_be.
  destruct Archi.big_endian; simpl; rewrite Z.add_0_r;
    rewrite Int.unsigned_repr by apply byte_small;
    rewrite Byte.repr_unsigned; reflexivity.
Qed.

Lemma two_bytes a b :
  Byte.repr (Byte.unsigned a + Byte.unsigned b * 256) = a /\
  Byte.repr ((Byte.unsigned a + Byte.unsigned b * 256) / 256) = b.
Proof.
  pose proof (Byte.unsigned_range a) as Ra.
  assert (M : Byte.modulus = 256) by reflexivity. rewrite M in Ra.
  split.
  - rewrite <- (Byte.repr_unsigned a) at 2. apply Byte.eqm_samerepr.
    exists (Byte.unsigned b). rewrite M. lia.
  - rewrite Z.div_add by lia. rewrite Z.div_small by lia. simpl.
    apply Byte.repr_unsigned.
Qed.

Lemma back16 mv0 mv1 i :
  decode_val Mint16unsigned [mv0; mv1] = Vint i ->
  encode_val Mint16unsigned (Vint (Int.zero_ext 16 i)) = [mv0; mv1].
Proof.
  intros H. unfold decode_val in H.
  destruct mv0; simpl in H; try discriminate.
  destruct mv1; simpl in H; try discriminate.
  inv H. rewrite ! encode_val_int16_zero_ext.
  unfold encode_val, decode_int, encode_int, rev_if_be.
  destruct Archi.big_endian; simpl; rewrite Z.add_0_r;
    rewrite Int.unsigned_repr by apply word_small;
    match goal with
    | |- context [Byte.unsigned ?a + Byte.unsigned ?b * 256] =>
        destruct (two_bytes a b) as (-> & ->)
    end; reflexivity.
Qed.

(** Three fields that were loaded, stored back: the bytes that were
    there. *)
Lemma three_stores_are_a_copy m b o b' o' i1 i2 i3 m1 m2 m3 :
  Mem.load Mint8unsigned m b' o' = Some (Vint i1) ->
  Mem.load Mint8unsigned m b' (o' + 1) = Some (Vint i2) ->
  Mem.load Mint16unsigned m b' (o' + 2) = Some (Vint i3) ->
  Mem.store Mint8unsigned m b o (Vint (Int.zero_ext 8 i1)) = Some m1 ->
  Mem.store Mint8unsigned m1 b (o + 1) (Vint (Int.zero_ext 8 i2)) = Some m2 ->
  Mem.store Mint16unsigned m2 b (o + 2) (Vint (Int.zero_ext 16 i3)) = Some m3 ->
  exists bytes,
    Mem.loadbytes m b' o' 4 = Some bytes /\
    Mem.storebytes m b o bytes = Some m3.
Proof.
  intros L1 L2 L3 S1 S2 S3.
  destruct (Mem.load_loadbytes _ _ _ _ _ L1) as (x1 & B1 & D1).
  destruct (Mem.load_loadbytes _ _ _ _ _ L2) as (x2 & B2 & D2).
  destruct (Mem.load_loadbytes _ _ _ _ _ L3) as (x3 & B3 & D3).
  pose proof (Mem.loadbytes_length _ _ _ _ _ B1) as N1.
  pose proof (Mem.loadbytes_length _ _ _ _ _ B2) as N2.
  pose proof (Mem.loadbytes_length _ _ _ _ _ B3) as N3.
  simpl in B1, B2, B3, N1, N2, N3.
  destruct x1 as [| a1 [|]]; try discriminate.
  destruct x2 as [| a2 [|]]; try discriminate.
  destruct x3 as [| a3 [| a4 [|]]]; try discriminate.
  symmetry in D1, D2, D3.
  apply back8 in D1. apply back8 in D2. apply back16 in D3.
  exists ([a1] ++ [a2] ++ [a3; a4]). split.
  - change 4 with (1 + (1 + 2)).
    apply Mem.loadbytes_concat; try lia; [exact B1 |].
    apply Mem.loadbytes_concat; try lia; [exact B2 |].
    replace (o' + 1 + 1) with (o' + 2) by lia. exact B3.
  - apply Mem.store_storebytes in S1. apply Mem.store_storebytes in S2.
    apply Mem.store_storebytes in S3.
    rewrite D1 in S1. rewrite D2 in S2. rewrite D3 in S3.
    eapply Mem.storebytes_concat; [exact S1 |].
    eapply Mem.storebytes_concat; [exact S2 |].
    simpl. replace (o + 1 + 1) with (o + 2) by lia. exact S3.
Qed.

(** ** An expression that reads no memory has the same value in two
    memories with the same valid pointers *)

Lemma lessdef_both v v' : Val.lessdef v v' -> Val.lessdef v' v -> v = v'.
Proof. intros A B. inv A; auto. inv B; auto. Qed.

Section SAME_POINTERS.
Variables m m' : mem.
Hypothesis same :
  forall b ofs, Mem.valid_pointer m b ofs = Mem.valid_pointer m' b ofs.

Let weak_same b ofs :
  Mem.weak_valid_pointer m b ofs = Mem.weak_valid_pointer m' b ofs.
Proof. unfold Mem.weak_valid_pointer. rewrite ! same. reflexivity. Qed.

Lemma inj1 :
  forall b1 ofs b2 delta,
  inject_id b1 = Some (b2, delta) ->
  Mem.valid_pointer m b1 (Ptrofs.unsigned ofs) = true ->
  Mem.valid_pointer m' b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true.
Proof.
  unfold inject_id. intros. inv H. rewrite Ptrofs.add_zero. rewrite <- same. auto.
Qed.

Lemma inj2 :
  forall b1 ofs b2 delta,
  inject_id b1 = Some (b2, delta) ->
  Mem.weak_valid_pointer m b1 (Ptrofs.unsigned ofs) = true ->
  Mem.weak_valid_pointer m' b2 (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta))) = true.
Proof.
  unfold inject_id. intros. inv H. rewrite Ptrofs.add_zero. rewrite <- weak_same. auto.
Qed.

Lemma inj3 :
  forall b1 ofs b2 delta,
  inject_id b1 = Some (b2, delta) ->
  Mem.weak_valid_pointer m b1 (Ptrofs.unsigned ofs) = true ->
  0 <= Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) <= Ptrofs.max_unsigned.
Proof.
  unfold inject_id. intros. inv H.
  change (Ptrofs.repr 0) with Ptrofs.zero. rewrite Ptrofs.unsigned_zero.
  pose proof (Ptrofs.unsigned_range_2 ofs). lia.
Qed.

Lemma inj4 :
  forall b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
  b1 <> b2 ->
  Mem.valid_pointer m b1 (Ptrofs.unsigned ofs1) = true ->
  Mem.valid_pointer m b2 (Ptrofs.unsigned ofs2) = true ->
  inject_id b1 = Some (b1', delta1) ->
  inject_id b2 = Some (b2', delta2) ->
  b1' <> b2' \/
  Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1))
  <> Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2)).
Proof. unfold inject_id. intros. inv H2. inv H3. left. assumption. Qed.

Lemma quiet_lessdef ge e le a :
  quiet a = true ->
  forall v, eval_expr ge e le m a v ->
  exists v', eval_expr ge e le m' a v' /\ Val.lessdef v v'.
Proof.
  induction a; simpl; intros Q v H; try discriminate.
  all: try (inv H;
            [ eexists; split; [constructor; eauto | auto]
            | match goal with
              | X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X
              end ]; fail).
  - (* a unary operation *)
    inv H; [| match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end].
    match goal with
    | X : eval_expr _ _ _ _ a _ |- _ => destruct (IHa Q _ X) as (v1' & E1 & L1)
    end.
    apply val_inject_id in L1.
    match goal with
    | U : sem_unary_operation ?op ?v1 ?ty m = Some ?v |- _ =>
        assert (X : exists tv, sem_unary_operation op v1' ty m' = Some tv /\
                               Val.inject inject_id v tv)
          by (eapply sem_unary_operation_inj; eauto using inj1, inj2, inj3, inj4)
    end.
    destruct X as (tv & U' & I).
    exists tv. split; [econstructor; eauto | apply val_inject_id; auto].
  - (* a binary operation *)
    apply andb_prop in Q. destruct Q as (Q1 & Q2).
    inv H; [| match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end].
    match goal with
    | X : eval_expr _ _ _ _ a1 _ |- _ => destruct (IHa1 Q1 _ X) as (v1' & E1 & L1)
    end.
    match goal with
    | X : eval_expr _ _ _ _ a2 _ |- _ => destruct (IHa2 Q2 _ X) as (v2' & E2 & L2)
    end.
    apply val_inject_id in L1. apply val_inject_id in L2.
    match goal with
    | U : sem_binary_operation ?ce ?op ?v1 ?t1 ?v2 ?t2 m = Some ?v |- _ =>
        assert (X : exists tv,
                   sem_binary_operation ce op v1' t1 v2' t2 m' = Some tv /\
                   Val.inject inject_id v tv)
          by (eapply sem_binary_operation_inj;
              eauto using inj1, inj2, inj3, inj4)
    end.
    destruct X as (tv & U' & I).
    exists tv. split; [econstructor; eauto | apply val_inject_id; auto].
  - (* a cast *)
    inv H; [| match goal with X : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv X end].
    match goal with
    | X : eval_expr _ _ _ _ a _ |- _ => destruct (IHa Q _ X) as (v1' & E1 & L1)
    end.
    apply val_inject_id in L1.
    match goal with
    | U : sem_cast ?v1 ?t1 ?t2 m = Some ?v |- _ =>
        assert (X : exists tv, sem_cast v1' t1 t2 m' = Some tv /\
                               Val.inject inject_id v tv)
          by (eapply sem_cast_inj; eauto using inj1, inj2, inj3, inj4)
    end.
    destruct X as (tv & U' & I).
    exists tv. split; [econstructor; eauto | apply val_inject_id; auto].
Qed.

End SAME_POINTERS.

Lemma quiet_same ge e le m m' a v :
  (forall b ofs, Mem.valid_pointer m b ofs = Mem.valid_pointer m' b ofs) ->
  quiet a = true ->
  eval_expr ge e le m a v -> eval_expr ge e le m' a v.
Proof.
  intros Same Q H.
  destruct (quiet_lessdef m m' Same ge e le a Q v H) as (v' & H' & L).
  assert (Same' : forall b ofs,
            Mem.valid_pointer m' b ofs = Mem.valid_pointer m b ofs)
    by (intros; symmetry; apply Same).
  destruct (quiet_lessdef m' m Same' ge e le a Q v' H') as (v'' & H'' & L').
  assert (v'' = v) by (eapply eval_expr_determ; eassumption). subst v''.
  rewrite (lessdef_both _ _ L L'). assumption.
Qed.

(** A store keeps the valid pointers. *)
Lemma store_same_pointers chunk m b ofs v m' :
  Mem.store chunk m b ofs v = Some m' ->
  forall b0 ofs0, Mem.valid_pointer m b0 ofs0 = Mem.valid_pointer m' b0 ofs0.
Proof.
  intros S b0 ofs0.
  destruct (Mem.valid_pointer m b0 ofs0) eqn:A;
    destruct (Mem.valid_pointer m' b0 ofs0) eqn:B; auto.
  - apply Mem.valid_pointer_nonempty_perm in A.
    eapply Mem.perm_store_1 in A; eauto.
    apply Mem.valid_pointer_nonempty_perm in A. congruence.
  - apply Mem.valid_pointer_nonempty_perm in B.
    eapply Mem.perm_store_2 in B; eauto.
    apply Mem.valid_pointer_nonempty_perm in B. congruence.
Qed.

(** ** Temporaries

    An expression has the same value under two sets of temporaries that
    agree on those it reads. *)
Lemma eval_agree ge e le le2 m :
  (forall a v, eval_expr ge e le m a v ->
     (forall x, reads x a = true -> le ! x = le2 ! x) ->
     eval_expr ge e le2 m a v) /\
  (forall a b o bf, eval_lvalue ge e le m a b o bf ->
     (forall x, reads x a = true -> le ! x = le2 ! x) ->
     eval_lvalue ge e le2 m a b o bf).
Proof.
  apply eval_expr_lvalue_ind; intros.
  all: try (econstructor; eauto; fail).
  - (* a temporary *)
    constructor. rewrite <- H0; [assumption |]. simpl. apply Pos.eqb_refl.
  - (* a binary operation *)
    econstructor; [apply H0 | apply H2 | eassumption].
    + intros x R. apply H4. simpl. rewrite R. reflexivity.
    + intros x R. apply H4. simpl. rewrite R. apply orb_true_r.
Qed.

(** ** Memory that only loses

    Every step of Clight leaves the blocks that exist in place, and adds
    no permission to any of them. *)
Definition mem_le (m m' : mem) : Prop :=
  (forall b, Mem.valid_block m b -> Mem.valid_block m' b) /\
  (forall b ofs p, Mem.valid_block m b ->
     Mem.perm m' b ofs Max p -> Mem.perm m b ofs Max p).

Lemma mem_le_refl m : mem_le m m.
Proof. split; auto. Qed.

Lemma mem_le_trans m1 m2 m3 : mem_le m1 m2 -> mem_le m2 m3 -> mem_le m1 m3.
Proof. intros (A1 & B1) (A2 & B2). split; eauto. Qed.

Lemma store_le chunk m b ofs v m' :
  Mem.store chunk m b ofs v = Some m' -> mem_le m m'.
Proof.
  intros S. split; intros.
  - eapply Mem.store_valid_block_1; eauto.
  - eapply Mem.perm_store_2; eauto.
Qed.

Lemma storebytes_le m b ofs bytes m' :
  Mem.storebytes m b ofs bytes = Some m' -> mem_le m m'.
Proof.
  intros S. split; intros.
  - eapply Mem.storebytes_valid_block_1; eauto.
  - eapply Mem.perm_storebytes_2; eauto.
Qed.

Lemma loadv_load chunk m b ofs v :
  Mem.loadv chunk m (Vptr b ofs) = Some v ->
  Mem.load chunk m b (Ptrofs.unsigned ofs) = Some v.
Proof.
  simpl. destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus);
    [auto | discriminate].
Qed.

Lemma storev_store chunk m b ofs v m' :
  Mem.storev chunk m (Vptr b ofs) v = Some m' ->
  Mem.store chunk m b (Ptrofs.unsigned ofs) v = Some m'.
Proof.
  simpl. destruct (zle (Ptrofs.unsigned ofs + size_chunk chunk) Ptrofs.modulus);
    [auto | discriminate].
Qed.

Lemma assign_loc_le ce ty m b ofs bf v m' :
  assign_loc ce ty m b ofs bf v m' -> mem_le m m'.
Proof.
  intros H. inv H.
  - eapply store_le. eapply storev_store. eassumption.
  - eapply storebytes_le. eassumption.
  - match goal with X : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv X end.
    eapply store_le. eapply storev_store. eassumption.
Qed.

Lemma alloc_le m lo hi m' b : Mem.alloc m lo hi = (m', b) -> mem_le m m'.
Proof.
  intros A. split; intros.
  - eapply Mem.valid_block_alloc; eauto.
  - eapply Mem.perm_alloc_4; eauto.
    intros E. subst. eapply Mem.fresh_block_alloc; eauto.
Qed.

Lemma free_list_le l : forall m m', Mem.free_list m l = Some m' -> mem_le m m'.
Proof.
  induction l as [| [[b lo] hi] l IH]; simpl; intros m m' F.
  - inv F. apply mem_le_refl.
  - destruct (Mem.free m b lo hi) as [m1 |] eqn:E; [| discriminate].
    eapply mem_le_trans; [| eapply IH; eassumption].
    split; intros.
    + eapply Mem.valid_block_free_1; eauto.
    + eapply Mem.perm_free_3; eauto.
Qed.

Lemma external_le ef (ge : Senv.t) vargs m t vres m' :
  external_call ef ge vargs m t vres m' -> mem_le m m'.
Proof.
  intros H. split; intros.
  - eapply external_call_valid_block; eauto.
  - eapply external_call_max_perm; eauto.
Qed.

(** ** The variables of a function

    The block of a variable exists, and has no byte outside the size of
    the variable's type. *)
Definition env_bounds (ce : composite_env) (m : mem) (e : env) : Prop :=
  forall x b ty, e ! x = Some (b, ty) ->
    Mem.valid_block m b /\
    forall ofs p, Mem.perm m b ofs Max p -> 0 <= ofs < sizeof ce ty.

(** Every variable the function declares is bound. *)
Definition env_decl (f : function) (e : env) : Prop :=
  forall x ty, In (x, ty) (fn_vars f) -> e ! x <> None.

Lemma env_bounds_le ce m m' e :
  mem_le m m' -> env_bounds ce m e -> env_bounds ce m' e.
Proof.
  intros (A & B) H x b ty E. destruct (H x b ty E) as (V & P).
  split; [auto |]. intros ofs p Q. eapply P. eapply B; eauto.
Qed.

Lemma alloc_variables_facts ge e m vars e' m' :
  alloc_variables ge e m vars e' m' ->
  mem_le m m' /\
  (env_bounds ge m e -> env_bounds ge m' e') /\
  (forall x b ty, e' ! x = Some (b, ty) ->
     e ! x = Some (b, ty) \/ In (x, ty) vars) /\
  (forall x, (e ! x <> None \/ In x (map fst vars)) -> e' ! x <> None).
Proof.
  induction 1.
  - split; [apply mem_le_refl |]. split; [auto |]. split; [auto |].
    intros x [A | []]. assumption.
  - destruct IHalloc_variables as (L & B & D & N).
    pose proof (alloc_le _ _ _ _ _ H) as L1.
    split; [eapply mem_le_trans; eassumption |].
    split; [| split].
    + intros Bo. apply B. intros x b ty0 E.
      destruct (peq x id) as [-> | Ne].
      * rewrite PTree.gss in E. inv E. split.
        -- eapply Mem.valid_new_block; eauto.
        -- intros ofs p P. eapply Mem.perm_alloc_3; eauto.
      * rewrite PTree.gso in E by assumption.
        exact (env_bounds_le _ _ _ _ L1 Bo x b ty0 E).
    + intros x b ty0 E. destruct (D x b ty0 E) as [A | A]; [| right; right; auto].
      destruct (peq x id) as [-> | Ne].
      * rewrite PTree.gss in A. inv A. right. left. reflexivity.
      * rewrite PTree.gso in A by assumption. left. assumption.
    + intros x [A | A]; apply N.
      * left. destruct (peq x id) as [-> | Ne];
          [rewrite PTree.gss; discriminate | rewrite PTree.gso by assumption; auto].
      * simpl in A. destruct A as [<- | A]; [left; rewrite PTree.gss; discriminate | right; auto].
Qed.

Section SOUND.
Variable S : shape.

Local Abbreviation t1 := (sh_t1 S).
Local Abbreviation t2 := (sh_t2 S).
Local Abbreviation t3 := (sh_t3 S).
Local Abbreviation tr := (split_copies S).
Local Abbreviation trc := (split_cases S).

(** ** The split, statement by statement *)

Lemma tr_seq_of on ls :
  tr on (seq_of_labeled_statement ls) = seq_of_labeled_statement (trc on ls).
Proof. induction ls; simpl; [reflexivity | rewrite IHls; reflexivity]. Qed.

Lemma trc_default on ls :
  trc on (select_switch_default ls) = select_switch_default (trc on ls).
Proof. induction ls; simpl; auto. destruct o; simpl; auto. Qed.

Lemma trc_case on n ls :
  select_switch_case n (trc on ls) = option_map (trc on) (select_switch_case n ls).
Proof.
  induction ls; simpl; auto. destruct o; auto. destruct (zeq z n); auto.
Qed.

Lemma trc_select on n ls :
  trc on (select_switch n ls) = select_switch n (trc on ls).
Proof.
  unfold select_switch. rewrite trc_case.
  destruct (select_switch_case n ls); simpl; auto. apply trc_default.
Qed.

Lemma tr_off :
  (forall s, tr false s = s) /\ (forall ls, trc false ls = ls).
Proof. apply stmt_both_ind; simpl; intros; congruence. Qed.

(** ** What is asked of a statement of a function that is split *)

Definition unread (a : expr) : Prop :=
  reads t1 a = false /\ reads t2 a = false /\ reads t3 a = false.

Definition unread_list (l : list expr) : Prop :=
  reads_list t1 l = false /\ reads_list t2 l = false /\ reads_list t3 l = false.

(** [sok on f s]: in a function that is split, no expression of [s]
    reads a carrier, and every copy in [s] may be split. *)
Definition sok (on : bool) (f : function) (s : statement) : Prop :=
  on = true -> carriers_unread S s = true /\ copies_ok S f s = true.

Definition cok (on : bool) (f : function) (ls : labeled_statements) : Prop :=
  on = true ->
  (reads_cases t1 ls = false /\ reads_cases t2 ls = false /\
   reads_cases t3 ls = false) /\ copies_cases_ok S f ls = true.

Ltac bools :=
  repeat match goal with
  | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : _ || _ = false |- _ => apply orb_false_elim in H; destruct H
  | H : _ /\ _ |- _ => destruct H
  end.

Ltac open_sok :=
  repeat match goal with
  | H : sok ?on _ _ |- _ =>
      let E := fresh in
      destruct on;
      [ specialize (H eq_refl); unfold carriers_unread in H; simpl in H
      | clear H ]
  end; bools.

Lemma sok_off f s : sok false f s.
Proof. intros E. discriminate. Qed.

Lemma sok_seq on f a b : sok on f (Ssequence a b) -> sok on f a /\ sok on f b.
Proof.
  intros H. destruct on; [| split; apply sok_off].
  specialize (H eq_refl). unfold carriers_unread in H. simpl in H. bools.
  split; intros _; unfold carriers_unread; split; auto;
    repeat (apply andb_true_intro; split); apply negb_true_iff; assumption.
Qed.

Lemma sok_loop on f a b : sok on f (Sloop a b) -> sok on f a /\ sok on f b.
Proof.
  intros H. destruct on; [| split; apply sok_off].
  specialize (H eq_refl). unfold carriers_unread in H. simpl in H. bools.
  split; intros _; unfold carriers_unread; split; auto;
    repeat (apply andb_true_intro; split); apply negb_true_iff; assumption.
Qed.

Lemma sok_if on f c a b :
  sok on f (Sifthenelse c a b) ->
  (on = true -> unread c) /\ sok on f a /\ sok on f b.
Proof.
  intros H. destruct on; [| split; [discriminate | split; apply sok_off]].
  specialize (H eq_refl). unfold carriers_unread in H. simpl in H. bools.
  split; [intros _; repeat split; assumption |].
  split; intros _; unfold carriers_unread; split; auto;
    repeat (apply andb_true_intro; split); apply negb_true_iff; assumption.
Qed.

Lemma sok_label on f l a : sok on f (Slabel l a) -> sok on f a.
Proof.
  intros H E. specialize (H E). exact H.
Qed.

Lemma cok_seq_of on f ls : cok on f ls -> sok on f (seq_of_labeled_statement ls).
Proof.
  intros H E. specialize (H E). clear E. revert H.
  induction ls; simpl; intros H.
  - split; reflexivity.
  - bools. destruct IHls as (U & C); [repeat split; assumption |].
    unfold carriers_unread in *. simpl. bools.
    split; [| apply andb_true_intro; split; assumption].
    repeat (apply andb_true_intro; split); apply negb_true_iff;
      apply orb_false_intro; assumption.
Qed.

Lemma cok_default on f ls : cok on f ls -> cok on f (select_switch_default ls).
Proof.
  intros H E. specialize (H E). clear E. revert H.
  induction ls; simpl; intros H; [exact H |].
  destruct o; [| exact H]. apply IHls. bools. repeat split; assumption.
Qed.

Lemma cok_case on f n ls ls' :
  select_switch_case n ls = Some ls' -> cok on f ls -> cok on f ls'.
Proof.
  intros Sel H E. specialize (H E). clear E. revert ls' Sel H.
  induction ls; simpl; intros ls' Sel H; [discriminate |].
  destruct o.
  - destruct (zeq z n).
    + inv Sel. exact H.
    + apply IHls; [assumption |]. bools. repeat split; assumption.
  - apply IHls; [assumption |]. bools. repeat split; assumption.
Qed.

Lemma cok_select on f n ls : cok on f ls -> cok on f (select_switch n ls).
Proof.
  intros H. unfold select_switch.
  destruct (select_switch_case n ls) eqn:E.
  - eapply cok_case; eassumption.
  - apply cok_default. assumption.
Qed.

Lemma sok_switch on f c ls :
  sok on f (Sswitch c ls) -> (on = true -> unread c) /\ cok on f ls.
Proof.
  intros H. split; intros E; specialize (H E);
    unfold carriers_unread in H; simpl in H; bools; repeat split; assumption.
Qed.

(** ** Functions *)

(** [f'] is [f] with its copies split, or is [f]. *)
Definition fun_rel (on : bool) (f f' : function) : Prop :=
  if on then split_function S f = Some f' else f' = f.

Lemma fun_rel_fields on f f' :
  fun_rel on f f' ->
  fn_return f' = fn_return f /\ fn_callconv f' = fn_callconv f /\
  fn_params f' = fn_params f /\ fn_vars f' = fn_vars f /\
  fn_body f' = tr on (fn_body f) /\
  fn_temps f' = fn_temps f ++ (if on then carrier_temps S else []) /\
  sok on f (fn_body f) /\
  (on = true -> carriers_distinct S = true /\ carriers_not_params S f = true).
Proof.
  unfold fun_rel, split_function. destruct on.
  - destruct (function_ok S f) eqn:Ok; [| discriminate].
    intros H. inv H. simpl. unfold function_ok in Ok.
    repeat (apply andb_prop in Ok; destruct Ok as [Ok ?]).
    repeat split; auto; try (intros _; split; assumption).
    unfold carriers_distinct.
    repeat match goal with X : negb _ = true |- _ => rewrite X; clear X end.
    reflexivity.
  - intros ->.
    repeat split; auto; try discriminate; try apply sok_off;
      try (symmetry; apply tr_off); try (rewrite app_nil_r; reflexivity).
Qed.

Inductive fundef_rel : Clight.fundef -> Clight.fundef -> Prop :=
| fdr_internal on f f' :
    fun_rel on f f' -> fundef_rel (Internal f) (Internal f')
| fdr_external ef targs tres cc :
    fundef_rel (External ef targs tres cc) (External ef targs tres cc).

(** ** Temporaries of the two programs

    In a function that is split, the two agree on every temporary but
    the three carriers.  In a function left as it is they are the
    same. *)
Definition agree (on : bool) (le le' : temp_env) : Prop :=
  if on
  then forall x, x <> t1 -> x <> t2 -> x <> t3 -> le ! x = le' ! x
  else le = le'.

Lemma agree_refl on le : agree on le le.
Proof. destruct on; simpl; auto. Qed.

Lemma agree_set on le le' x v :
  agree on le le' -> agree on (PTree.set x v le) (PTree.set x v le').
Proof.
  destruct on; simpl; intros H.
  - intros y N1 N2 N3. rewrite ! PTree.gsspec. destruct (peq y x); auto.
  - congruence.
Qed.

Lemma agree_opt on le le' o v :
  agree on le le' -> agree on (set_opttemp o v le) (set_opttemp o v le').
Proof. destruct o; simpl; auto. apply agree_set. Qed.

Lemma agree_reads on le le' a :
  agree on le le' -> (on = true -> unread a) ->
  forall x, reads x a = true -> le ! x = le' ! x.
Proof.
  destruct on; simpl; intros A U x R.
  - destruct (U eq_refl) as (U1 & U2 & U3).
    apply A; intros E; subst; congruence.
  - subst. reflexivity.
Qed.

Lemma agree_reads_back on le le' a :
  agree on le le' -> (on = true -> unread a) ->
  forall x, reads x a = true -> le' ! x = le ! x.
Proof. intros A U x R. symmetry. eapply agree_reads; eauto. Qed.

(** ** Continuations, and the variables of the functions that wait *)

Inductive match_cont : bool -> function -> cont -> cont -> Prop :=
| mc_stop on f : match_cont on f Kstop Kstop
| mc_seq on f s k k' :
    sok on f s -> match_cont on f k k' ->
    match_cont on f (Kseq s k) (Kseq (tr on s) k')
| mc_loop1 on f a b k k' :
    sok on f a -> sok on f b -> match_cont on f k k' ->
    match_cont on f (Kloop1 a b k) (Kloop1 (tr on a) (tr on b) k')
| mc_loop2 on f a b k k' :
    sok on f a -> sok on f b -> match_cont on f k k' ->
    match_cont on f (Kloop2 a b k) (Kloop2 (tr on a) (tr on b) k')
| mc_switch on f k k' :
    match_cont on f k k' -> match_cont on f (Kswitch k) (Kswitch k')
| mc_call on f on0 f0 f0' optid e le le' k k' :
    fun_rel on0 f0 f0' -> agree on0 le le' -> match_cont on0 f0 k k' ->
    match_cont on f (Kcall optid f0 e le k) (Kcall optid f0' e le' k').

Lemma mc_call_cont on f k k' :
  match_cont on f k k' ->
  forall on2 f2, match_cont on2 f2 (call_cont k) (call_cont k').
Proof.
  induction 1; simpl; intros; auto.
  - constructor.
  - econstructor; eauto.
Qed.

Lemma mc_is_call_cont on f k k' :
  match_cont on f k k' -> (is_call_cont k <-> is_call_cont k').
Proof. destruct 1; simpl; tauto. Qed.

Fixpoint frames_ok (ce : composite_env) (m : mem) (k : cont) : Prop :=
  match k with
  | Kstop => True
  | Kseq _ k | Kloop1 _ _ k | Kloop2 _ _ k | Kswitch k => frames_ok ce m k
  | Kcall _ f e _ k => env_decl f e /\ env_bounds ce m e /\ frames_ok ce m k
  end.

Lemma frames_le ce m m' k :
  mem_le m m' -> frames_ok ce m k -> frames_ok ce m' k.
Proof.
  intros L. induction k; simpl; auto.
  intros (D & B & F). split; [auto |]. split; [| auto].
  eapply env_bounds_le; eauto.
Qed.

Lemma frames_call_cont ce m k : frames_ok ce m k -> frames_ok ce m (call_cont k).
Proof. induction k; simpl; auto. Qed.

(** ** The shape of the structure *)

Lemma is_at_ok r z : is_at r z = true -> r = OK (z, Full).
Proof.
  destruct r as [[d []] |]; simpl; intros H; try discriminate.
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Lemma shape_facts ce :
  shape_ok S ce = true ->
  exists co,
    ce ! (sh_struct S) = Some co /\
    field_offset ce (sh_f1 S) (co_members co) = OK (0, Full) /\
    field_offset ce (sh_f2 S) (co_members co) = OK (1, Full) /\
    field_offset ce (sh_f3 S) (co_members co) = OK (2, Full) /\
    sizeof ce (tstruct S) = 4 /\
    alignof_blockcopy ce (tstruct S) = 2.
Proof.
  unfold shape_ok. destruct (ce ! (sh_struct S)) as [co |]; [| discriminate].
  intros H. repeat (apply andb_prop in H; destruct H as [H ?]).
  exists co. repeat split; auto using is_at_ok; apply Z.eqb_eq; assumption.
Qed.

(** ** Reading and writing a field *)

Lemma field_lv_inv g e le m a fld ty loc ofs bf co d :
  eval_lvalue g e le m (Efield a fld ty) loc ofs bf ->
  typeof a = tstruct S ->
  (genv_cenv g) ! (sh_struct S) = Some co ->
  field_offset g fld (co_members co) = OK (d, Full) ->
  exists o, eval_expr g e le m a (Vptr loc o) /\
            ofs = Ptrofs.add o (Ptrofs.repr d) /\ bf = Full.
Proof.
  intros H T C F. inv H.
  - match goal with X : typeof a = Tstruct _ _ |- _ => rewrite T in X; inv X end.
    match goal with X : _ ! _ = Some _ |- _ => rewrite C in X; inv X end.
    match goal with X : field_offset _ _ _ = OK _ |- _ => rewrite F in X; inv X end.
    eauto.
  - match goal with X : typeof a = Tunion _ _ |- _ => rewrite T in X; discriminate end.
Qed.

Lemma field_load_inv g e le m a fld ty v co d chunk :
  eval_expr g e le m (Efield a fld ty) v ->
  typeof a = tstruct S ->
  (genv_cenv g) ! (sh_struct S) = Some co ->
  field_offset g fld (co_members co) = OK (d, Full) ->
  access_mode ty = By_value chunk ->
  exists b o, eval_expr g e le m a (Vptr b o) /\
    Mem.load chunk m b (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) = Some v.
Proof.
  intros H T C F A. inv H.
  destruct (field_lv_inv _ _ _ _ _ _ _ _ _ _ _ _ H0 T C F) as (o & E & -> & ->).
  simpl in H1. inv H1; try congruence.
  exists loc, o. split; [assumption |]. apply loadv_load. congruence.
Qed.

Lemma store_inv ce ty m b ofs v m' chunk :
  assign_loc ce ty m b ofs Full v m' ->
  access_mode ty = By_value chunk ->
  Mem.store chunk m b (Ptrofs.unsigned ofs) v = Some m'.
Proof.
  intros H A. inv H; try congruence. apply storev_store. congruence.
Qed.

Lemma cast_uchar v v' m :
  sem_cast v (tuchar) (tuchar) m = Some v' ->
  exists i, v = Vint i /\ v' = Vint (Int.zero_ext 8 i).
Proof.
  unfold sem_cast. simpl. destruct v; intros H; inv H. eauto.
Qed.

Lemma cast_ushort v v' m :
  sem_cast v (tushort) (tushort) m = Some v' ->
  exists i, v = Vint i /\ v' = Vint (Int.zero_ext 16 i).
Proof.
  unfold sem_cast. simpl. destruct v; intros H; inv H. eauto.
Qed.

(** A place of the structure's type, evaluated for its value, gives its
    address. *)
Lemma struct_place g e le m a b o :
  eval_expr g e le m a (Vptr b o) ->
  typeof a = tstruct S ->
  (exists x ty, a = Evar x ty) \/ (exists a0 ty, a = Ederef a0 ty) ->
  eval_lvalue g e le m a b o Full.
Proof.
  intros H T Shape.
  assert (L : exists loc ofs bf, eval_lvalue g e le m a loc ofs bf /\
                deref_loc (typeof a) m loc ofs bf (Vptr b o)).
  { destruct Shape as [(x & ty & ->) | (a0 & ty & ->)]; inv H; eauto. }
  destruct L as (loc & ofs & bf & L & D).
  rewrite T in D. inv D; try discriminate.
  - assumption.
  - match goal with X : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv X end.
Qed.

Lemma eval_off g e le le2 m a v :
  (forall x, x <> t1 -> x <> t2 -> x <> t3 -> le ! x = le2 ! x) ->
  unread a ->
  eval_expr g e le m a v -> eval_expr g e le2 m a v.
Proof.
  intros A (U1 & U2 & U3) H.
  eapply (proj1 (eval_agree g e le le2 m)); [exact H |].
  intros x R. apply A; intros E; subst; congruence.
Qed.

(** ** The two programs *)

Section SIM.
Variables p tp : Clight.program.
Let ge := globalenv p.
Let tge := globalenv tp.
Let L := semantics2 p.
Let L' := semantics2 tp.

Hypothesis cenv_same : genv_cenv tge = genv_cenv ge.
Hypothesis symbols_same :
  forall id, Genv.find_symbol tge id = Genv.find_symbol ge id.

Lemma cenv_back : genv_cenv ge = genv_cenv tge.
Proof. symmetry. exact cenv_same. Qed.

Lemma symbols_back id : Genv.find_symbol ge id = Genv.find_symbol tge id.
Proof. symmetry. apply symbols_same. Qed.

(** Take one step of the program that is split, which cannot be stuck,
    and keep the run so far. *)
Ltac step_on Run Sf :=
  let Hs := fresh "Hs" in
  let Hk := fresh "Hk" in
  let Hf := fresh "Hf" in
  destruct (Sf _ (star_refl _ _ _)) as [(? & Hf) | (? & ? & Hs)]; [inv Hf |];
  pose proof Hs as Hk; simpl in Hs; inv Hs;
  try (match goal with X : _ = Sskip \/ _ = _ |- _ => destruct X; discriminate end);
  try contradiction;
  lazymatch type of Hk with
  | ?R ?g ?sa ?tr0 ?sb =>
      let Sf2 := fresh "Sf" in
      let Run2 := fresh "Run" in
      assert (Sf2 : safe L' sb)
        by (eapply star_safe; [apply star_one; exact Hk | exact Sf]);
      assert (Run2 : Star L' _ E0 sb)
        by (eapply star_right; [exact Run | exact Hk | reflexivity]);
      clear Sf Run Hk; rename Sf2 into Sf; rename Run2 into Run
  end.

Lemma block_runs f' lhs rhs k' e le' m co :
  safe L' (State f' (split S lhs rhs) k' e le' m) ->
  typeof lhs = tstruct S -> typeof rhs = tstruct S ->
  (genv_cenv tge) ! (sh_struct S) = Some co ->
  field_offset tge (sh_f1 S) (co_members co) = OK (0, Full) ->
  field_offset tge (sh_f2 S) (co_members co) = OK (1, Full) ->
  field_offset tge (sh_f3 S) (co_members co) = OK (2, Full) ->
  carriers_distinct S = true ->
  unread lhs -> unread rhs ->
  exists bs os b1 o1 b2 o2 b3 o3 i1 i2 i3 m1 m2 m3 le3,
    eval_expr tge e le' m rhs (Vptr bs os) /\
    Mem.load Mint8unsigned m bs
      (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 0))) = Some (Vint i1) /\
    Mem.load Mint8unsigned m bs
      (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 1))) = Some (Vint i2) /\
    Mem.load Mint16unsigned m bs
      (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 2))) = Some (Vint i3) /\
    eval_expr tge e le' m lhs (Vptr b1 o1) /\
    eval_expr tge e le' m1 lhs (Vptr b2 o2) /\
    eval_expr tge e le' m2 lhs (Vptr b3 o3) /\
    Mem.store Mint8unsigned m b1
      (Ptrofs.unsigned (Ptrofs.add o1 (Ptrofs.repr 0)))
      (Vint (Int.zero_ext 8 i1)) = Some m1 /\
    Mem.store Mint8unsigned m1 b2
      (Ptrofs.unsigned (Ptrofs.add o2 (Ptrofs.repr 1)))
      (Vint (Int.zero_ext 8 i2)) = Some m2 /\
    Mem.store Mint16unsigned m2 b3
      (Ptrofs.unsigned (Ptrofs.add o3 (Ptrofs.repr 2)))
      (Vint (Int.zero_ext 16 i3)) = Some m3 /\
    Star L' (State f' (split S lhs rhs) k' e le' m) E0
            (State f' Sskip k' e le3 m3) /\
    (forall x, x <> t1 -> x <> t2 -> x <> t3 -> le3 ! x = le' ! x).
Proof.
  intros Sf Tl Tr Hco F1 F2 F3 Dist Ul Ur.
  unfold carriers_distinct in Dist.
  repeat (apply andb_prop in Dist; destruct Dist as [Dist ?]).
  repeat match goal with
         | X : negb (Pos.eqb _ _) = true |- _ =>
             apply negb_true_iff in X; apply Pos.eqb_neq in X
         end.
  assert (Run : Star L' (State f' (split S lhs rhs) k' e le' m) E0
                        (State f' (split S lhs rhs) k' e le' m))
    by apply star_refl.
  unfold split in Sf, Run at 2.
  assert (Same : forall b o b' o', Vptr b o = Vptr b' o' -> b = b' /\ o = o')
    by (intros ? ? ? ? E; inv E; auto).
  (* the first load *)
  step_on Run Sf. step_on Run Sf.
  match goal with
  | X : eval_expr _ _ _ _ (Efield rhs _ _) ?v |- _ =>
      destruct (field_load_inv _ _ _ _ _ _ _ _ _ _ _ X Tr Hco F1 eq_refl)
        as (bs & os & Er & Ld1); clear X; rename v into v1
  end.
  step_on Run Sf.
  (* the second *)
  step_on Run Sf. step_on Run Sf.
  match goal with
  | X : eval_expr _ _ _ _ (Efield rhs _ _) ?v |- _ =>
      destruct (field_load_inv _ _ _ _ _ _ _ _ _ _ _ X Tr Hco F2 eq_refl)
        as (bs2 & os2 & Er2 & Ld2); clear X; rename v into v2
  end.
  apply (eval_off _ _ _ le') in Er2;
    [| intros x N1 N2 N3; rewrite PTree.gso by assumption; reflexivity
     | exact Ur].
  destruct (Same _ _ _ _ (eval_expr_determ _ _ _ _ _ _ _ Er Er2)) as (<- & <-).
  clear Er2.
  step_on Run Sf.
  (* the third *)
  step_on Run Sf. step_on Run Sf.
  match goal with
  | X : eval_expr _ _ _ _ (Efield rhs _ _) ?v |- _ =>
      destruct (field_load_inv _ _ _ _ _ _ _ _ _ _ _ X Tr Hco F3 eq_refl)
        as (bs3 & os3 & Er3 & Ld3); clear X; rename v into v3
  end.
  apply (eval_off _ _ _ le') in Er3;
    [| intros x N1 N2 N3; rewrite ! PTree.gso by assumption; reflexivity
     | exact Ur].
  destruct (Same _ _ _ _ (eval_expr_determ _ _ _ _ _ _ _ Er Er3)) as (<- & <-).
  clear Er3.
  step_on Run Sf.
  set (le3 := PTree.set t3 v3 (PTree.set t2 v2 (PTree.set t1 v1 le'))) in *.
  assert (A3 : forall x, x <> t1 -> x <> t2 -> x <> t3 -> le3 ! x = le' ! x)
    by (intros x N1 N2 N3; unfold le3; rewrite ! PTree.gso by assumption;
        reflexivity).
  assert (G1 : le3 ! t1 = Some v1)
    by (unfold le3; rewrite ! PTree.gso by assumption; apply PTree.gss).
  assert (G2 : le3 ! t2 = Some v2)
    by (unfold le3; rewrite PTree.gso by assumption; apply PTree.gss).
  assert (G3 : le3 ! t3 = Some v3) by (unfold le3; apply PTree.gss).
  (* the first store *)
  step_on Run Sf. step_on Run Sf.
  match goal with
  | Lv : eval_lvalue _ _ _ _ (Efield lhs _ _) _ _ _,
    Ev : eval_expr _ _ _ _ (Etempvar _ _) _,
    Ca : sem_cast _ _ _ _ = Some _,
    As : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      destruct (field_lv_inv _ _ _ _ _ _ _ _ _ _ _ _ Lv Tl Hco F1)
        as (o1 & El1 & -> & ->);
      inv Ev;
      [| match goal with
         | X : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv X
         end];
      match goal with
      | X : le3 ! _ = Some _ |- _ => rewrite G1 in X; inv X
      end;
      simpl in Ca; destruct (cast_uchar _ _ _ Ca) as (i1 & Ei1 & ->);
      pose proof (store_inv _ _ _ _ _ _ _ _ As eq_refl) as St1;
      clear Lv Ca As
  end.
  apply (eval_off _ _ _ le') in El1; [| exact A3 | exact Ul].
  step_on Run Sf.
  (* the second *)
  step_on Run Sf. step_on Run Sf.
  match goal with
  | Lv : eval_lvalue _ _ _ _ (Efield lhs _ _) _ _ _,
    Ev : eval_expr _ _ _ _ (Etempvar _ _) _,
    Ca : sem_cast _ _ _ _ = Some _,
    As : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      destruct (field_lv_inv _ _ _ _ _ _ _ _ _ _ _ _ Lv Tl Hco F2)
        as (o2 & El2 & -> & ->);
      inv Ev;
      [| match goal with
         | X : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv X
         end];
      match goal with
      | X : le3 ! _ = Some _ |- _ => rewrite G2 in X; inv X
      end;
      simpl in Ca; destruct (cast_uchar _ _ _ Ca) as (i2 & Ei2 & ->);
      pose proof (store_inv _ _ _ _ _ _ _ _ As eq_refl) as St2;
      clear Lv Ca As
  end.
  apply (eval_off _ _ _ le') in El2; [| exact A3 | exact Ul].
  step_on Run Sf.
  (* the third *)
  step_on Run Sf.
  match goal with
  | Lv : eval_lvalue _ _ _ _ (Efield lhs _ _) _ _ _,
    Ev : eval_expr _ _ _ _ (Etempvar _ _) _,
    Ca : sem_cast _ _ _ _ = Some _,
    As : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      destruct (field_lv_inv _ _ _ _ _ _ _ _ _ _ _ _ Lv Tl Hco F3)
        as (o3 & El3 & -> & ->);
      inv Ev;
      [| match goal with
         | X : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv X
         end];
      match goal with
      | X : le3 ! _ = Some _ |- _ => rewrite G3 in X; inv X
      end;
      simpl in Ca; destruct (cast_ushort _ _ _ Ca) as (i3 & Ei3 & ->);
      pose proof (store_inv _ _ _ _ _ _ _ _ As eq_refl) as St3;
      clear Lv Ca As
  end.
  apply (eval_off _ _ _ le') in El3; [| exact A3 | exact Ul].
  subst.
  do 15 eexists.
  split; [exact Er |]. split; [exact Ld1 |]. split; [exact Ld2 |].
  split; [exact Ld3 |]. split; [exact El1 |]. split; [exact El2 |].
  split; [exact El3 |]. split; [exact St1 |]. split; [exact St2 |].
  split; [exact St3 |]. split; [exact Run | exact A3].
Qed.

(** ** Memory within the reach of a pointer

    [within_reach] is in [Reach.v]: no byte of memory is at the last
    offset a pointer can hold, or past it.  Then the three fields of a
    structure that can be reached are at three offsets that follow each
    other, with no wrapping round. *)

Lemma field_ofs o d :
  0 <= d -> Ptrofs.unsigned o + d < Ptrofs.modulus ->
  Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d.
Proof.
  intros D B. pose proof (Ptrofs.unsigned_range o) as R.
  unfold Ptrofs.add.
  rewrite (Ptrofs.unsigned_repr d) by (unfold Ptrofs.max_unsigned; lia).
  apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned. lia.
Qed.

Lemma reach_loads m b o v1 v2 v3 :
  within_reach m ->
  Mem.load Mint8unsigned m b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 0))) = Some v1 ->
  Mem.load Mint8unsigned m b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 1))) = Some v2 ->
  Mem.load Mint16unsigned m b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 2))) = Some v3 ->
  Mem.load Mint8unsigned m b (Ptrofs.unsigned o) = Some v1 /\
  Mem.load Mint8unsigned m b (Ptrofs.unsigned o + 1) = Some v2 /\
  Mem.load Mint16unsigned m b (Ptrofs.unsigned o + 2) = Some v3 /\
  (2 | Ptrofs.unsigned o) /\
  Mem.range_perm m b (Ptrofs.unsigned o) (Ptrofs.unsigned o + 4) Cur Readable.
Proof.
  intros W L1 L2 L3.
  assert (M : Ptrofs.max_unsigned = Ptrofs.modulus - 1) by reflexivity.
  rewrite field_ofs in L1 by (pose proof (Ptrofs.unsigned_range o); lia).
  rewrite Z.add_0_r in L1.
  pose proof (Mem.load_valid_access _ _ _ _ _ L1) as (P1 & _). simpl in P1.
  pose proof (W _ _ _ _ (P1 (Ptrofs.unsigned o) ltac:(lia))) as B1.
  rewrite field_ofs in L2 by lia.
  pose proof (Mem.load_valid_access _ _ _ _ _ L2) as (P2 & _). simpl in P2.
  pose proof (W _ _ _ _ (P2 (Ptrofs.unsigned o + 1) ltac:(lia))) as B2.
  rewrite field_ofs in L3 by lia.
  pose proof (Mem.load_valid_access _ _ _ _ _ L3) as (P3 & A3). simpl in P3, A3.
  split; [exact L1 |]. split; [exact L2 |]. split; [exact L3 |]. split.
  - destruct A3 as (z & E). exists (z - 1). lia.
  - intros x R.
    destruct (zlt x (Ptrofs.unsigned o + 1)); [apply P1; lia |].
    destruct (zlt x (Ptrofs.unsigned o + 2)); [apply P2; lia | apply P3; lia].
Qed.

Lemma reach_stores m b o v1 v2 v3 m1 m2 m3 :
  within_reach m ->
  Mem.store Mint8unsigned m b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 0))) v1 = Some m1 ->
  Mem.store Mint8unsigned m1 b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 1))) v2 = Some m2 ->
  Mem.store Mint16unsigned m2 b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 2))) v3 = Some m3 ->
  Mem.store Mint8unsigned m b (Ptrofs.unsigned o) v1 = Some m1 /\
  Mem.store Mint8unsigned m1 b (Ptrofs.unsigned o + 1) v2 = Some m2 /\
  Mem.store Mint16unsigned m2 b (Ptrofs.unsigned o + 2) v3 = Some m3 /\
  (2 | Ptrofs.unsigned o) /\
  Mem.range_perm m b (Ptrofs.unsigned o) (Ptrofs.unsigned o + 4) Cur Writable.
Proof.
  intros W S1 S2 S3.
  assert (M : Ptrofs.max_unsigned = Ptrofs.modulus - 1) by reflexivity.
  rewrite field_ofs in S1 by (pose proof (Ptrofs.unsigned_range o); lia).
  rewrite Z.add_0_r in S1.
  pose proof (Mem.store_valid_access_3 _ _ _ _ _ _ S1) as (P1 & _). simpl in P1.
  pose proof (W _ _ _ _ (P1 (Ptrofs.unsigned o) ltac:(lia))) as B1.
  rewrite field_ofs in S2 by lia.
  pose proof (Mem.store_valid_access_3 _ _ _ _ _ _ S2) as (P2 & _). simpl in P2.
  assert (P2' : forall x, Ptrofs.unsigned o + 1 <= x < Ptrofs.unsigned o + 1 + 1 ->
                Mem.perm m b x Cur Writable)
    by (intros x R; eapply Mem.perm_store_2; [exact S1 | apply P2; exact R]).
  pose proof (W _ _ _ _ (P2' (Ptrofs.unsigned o + 1) ltac:(lia))) as B2.
  rewrite field_ofs in S3 by lia.
  pose proof (Mem.store_valid_access_3 _ _ _ _ _ _ S3) as (P3 & A3).
  simpl in P3, A3.
  assert (P3' : forall x, Ptrofs.unsigned o + 2 <= x < Ptrofs.unsigned o + 2 + 2 ->
                Mem.perm m b x Cur Writable).
  { intros x R. eapply Mem.perm_store_2; [exact S1 |].
    eapply Mem.perm_store_2; [exact S2 |]. apply P3. exact R. }
  split; [exact S1 |]. split; [exact S2 |]. split; [exact S3 |]. split.
  - destruct A3 as (z & E). exists (z - 1). lia.
  - intros x R.
    destruct (zlt x (Ptrofs.unsigned o + 1)); [apply P1; lia |].
    destruct (zlt x (Ptrofs.unsigned o + 2)); [apply P2'; lia | apply P3'; lia].
Qed.

(** ** One copy, from the steps of its split *)

(** The copy has a result, which is the memory the split left. *)
Lemma copy_exists ce m bs os b o i1 i2 i3 m1 m2 m3 :
  within_reach m ->
  sizeof ce (tstruct S) = 4 -> alignof_blockcopy ce (tstruct S) = 2 ->
  Mem.load Mint8unsigned m bs
    (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 0))) = Some (Vint i1) ->
  Mem.load Mint8unsigned m bs
    (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 1))) = Some (Vint i2) ->
  Mem.load Mint16unsigned m bs
    (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 2))) = Some (Vint i3) ->
  Mem.store Mint8unsigned m b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 0)))
    (Vint (Int.zero_ext 8 i1)) = Some m1 ->
  Mem.store Mint8unsigned m1 b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 1)))
    (Vint (Int.zero_ext 8 i2)) = Some m2 ->
  Mem.store Mint16unsigned m2 b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 2)))
    (Vint (Int.zero_ext 16 i3)) = Some m3 ->
  (bs <> b \/ Ptrofs.unsigned os = Ptrofs.unsigned o
   \/ Ptrofs.unsigned os + 4 <= Ptrofs.unsigned o
   \/ Ptrofs.unsigned o + 4 <= Ptrofs.unsigned os) ->
  assign_loc ce (tstruct S) m b o Full (Vptr bs os) m3.
Proof.
  intros W Sz Al L1 L2 L3 S1 S2 S3 Apart.
  destruct (reach_loads _ _ _ _ _ _ W L1 L2 L3) as (L1' & L2' & L3' & A' & _).
  destruct (reach_stores _ _ _ _ _ _ _ _ _ W S1 S2 S3) as (S1' & S2' & S3' & A & _).
  destruct (three_stores_are_a_copy _ _ _ _ _ _ _ _ _ _ _ L1' L2' L3' S1' S2' S3')
    as (bytes & LB & SB).
  eapply assign_loc_copy.
  - reflexivity.
  - intros _. rewrite Al. exact A'.
  - intros _. rewrite Al. exact A.
  - rewrite Sz. exact Apart.
  - rewrite Sz. exact LB.
  - exact SB.
Qed.

(** Whatever result the copy has is the memory the split left. *)
Lemma copy_same ce m bs os b o i1 i2 i3 m1 m2 m3 mp :
  within_reach m ->
  sizeof ce (tstruct S) = 4 ->
  Mem.load Mint8unsigned m bs
    (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 0))) = Some (Vint i1) ->
  Mem.load Mint8unsigned m bs
    (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 1))) = Some (Vint i2) ->
  Mem.load Mint16unsigned m bs
    (Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr 2))) = Some (Vint i3) ->
  Mem.store Mint8unsigned m b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 0)))
    (Vint (Int.zero_ext 8 i1)) = Some m1 ->
  Mem.store Mint8unsigned m1 b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 1)))
    (Vint (Int.zero_ext 8 i2)) = Some m2 ->
  Mem.store Mint16unsigned m2 b
    (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr 2)))
    (Vint (Int.zero_ext 16 i3)) = Some m3 ->
  assign_loc ce (tstruct S) m b o Full (Vptr bs os) mp ->
  mp = m3.
Proof.
  intros W Sz L1 L2 L3 S1 S2 S3 A.
  destruct (reach_loads _ _ _ _ _ _ W L1 L2 L3) as (L1' & L2' & L3' & _).
  destruct (reach_stores _ _ _ _ _ _ _ _ _ W S1 S2 S3) as (S1' & S2' & S3' & _).
  destruct (three_stores_are_a_copy _ _ _ _ _ _ _ _ _ _ _ L1' L2' L3' S1' S2' S3')
    as (bytes & LB & SB).
  inv A; [discriminate |]. rewrite Sz in *. congruence.
Qed.

(** ** The destination is the same place at each store *)

Lemma place_stable g f e le m ma lhs b o b2 o2 :
  is_local S f lhs || is_quiet_place S lhs = true ->
  typeof lhs = tstruct S ->
  (forall b ofs, Mem.valid_pointer m b ofs = Mem.valid_pointer ma b ofs) ->
  eval_expr g e le m lhs (Vptr b o) ->
  eval_expr g e le ma lhs (Vptr b2 o2) ->
  b = b2 /\ o = o2.
Proof.
  intros Shape T Same H H2.
  destruct lhs; simpl in Shape; try discriminate.
  - (* a variable *)
    apply struct_place in H; [| exact T | left; eauto].
    apply struct_place in H2; [| exact T | left; eauto].
    inv H; inv H2; split; congruence.
  - (* through a pointer that reads no memory *)
    apply andb_prop in Shape. destruct Shape as (_ & Q).
    apply struct_place in H; [| exact T | right; eauto].
    apply struct_place in H2; [| exact T | right; eauto].
    inv H. inv H2.
    match goal with
    | X : eval_expr _ _ _ ma lhs _ |- _ =>
        apply (quiet_same _ _ _ ma m) in X;
          [| intros; symmetry; apply Same | exact Q]
    end.
    match goal with
    | X : eval_expr _ _ _ m lhs ?v, Y : eval_expr _ _ _ m lhs ?w |- _ =>
        pose proof (eval_expr_determ _ _ _ _ _ _ _ X Y) as E; inv E
    end.
    auto.
Qed.

Lemma cast_struct v v' m :
  sem_cast v (tstruct S) (tstruct S) m = Some v' ->
  exists b o, v = Vptr b o /\ v' = v.
Proof.
  unfold sem_cast, tstruct. simpl.
  destruct v; try discriminate.
  destruct (ident_eq (sh_struct S) (sh_struct S)); intros H; inv H. eauto.
Qed.

(** ** A variable of the function is apart from any other place, or is
    that place *)

Lemma local_whole (g : genv) f e le m a b o :
  is_local S f a = true ->
  env_decl f e -> env_bounds g m e ->
  eval_expr g e le m a (Vptr b o) ->
  o = Ptrofs.zero /\
  forall ofs p, Mem.perm m b ofs Max p -> 0 <= ofs < sizeof g (tstruct S).
Proof.
  intros Loc D Bo H.
  destruct a; simpl in Loc; try discriminate.
  apply andb_prop in Loc. destruct Loc as (Ty & Ex).
  destruct (type_eq t (tstruct S)); [| discriminate]. subst t.
  apply struct_place in H; [| reflexivity | left; eauto].
  inv H.
  - split; [reflexivity |].
    match goal with X : e ! i = Some _ |- _ => destruct (Bo _ _ _ X) as (_ & P) end.
    exact P.
  - apply existsb_exists in Ex. destruct Ex as ((x & ty) & In & E).
    simpl in E. apply Pos.eqb_eq in E. subst x.
    elim (D _ _ In). assumption.
Qed.

Lemma apart_from_local (g : genv) f e le m lhs rhs b o bs os :
  copy_ok S f lhs rhs = true ->
  env_decl f e -> env_bounds g m e ->
  sizeof g (tstruct S) = 4 ->
  eval_expr g e le m lhs (Vptr b o) ->
  eval_expr g e le m rhs (Vptr bs os) ->
  Mem.range_perm m bs (Ptrofs.unsigned os) (Ptrofs.unsigned os + 4) Cur Readable ->
  Mem.range_perm m b (Ptrofs.unsigned o) (Ptrofs.unsigned o + 4) Cur Writable ->
  bs <> b \/ Ptrofs.unsigned os = Ptrofs.unsigned o
  \/ Ptrofs.unsigned os + 4 <= Ptrofs.unsigned o
  \/ Ptrofs.unsigned o + 4 <= Ptrofs.unsigned os.
Proof.
  intros Ok D Bo Sz El Er Rs Rd.
  unfold copy_ok in Ok. apply andb_prop in Ok. destruct Ok as (_ & Ok).
  destruct (eq_block bs b) as [-> | N]; [right; left | left; exact N].
  apply orb_true_iff in Ok. destruct Ok as [Loc | Loc].
  - destruct (local_whole _ _ _ _ _ _ _ _ Loc D Bo El) as (-> & P).
    rewrite Sz in P. rewrite Ptrofs.unsigned_zero.
    pose proof (P _ _ (Mem.perm_cur_max _ _ _ _ (Rs (Ptrofs.unsigned os) ltac:(lia)))).
    pose proof (P _ _ (Mem.perm_cur_max _ _ _ _ (Rs (Ptrofs.unsigned os + 3) ltac:(lia)))).
    lia.
  - apply andb_prop in Loc. destruct Loc as (_ & Loc).
    destruct (local_whole _ _ _ _ _ _ _ _ Loc D Bo Er) as (-> & P).
    rewrite Sz in P. rewrite Ptrofs.unsigned_zero.
    pose proof (P _ _ (Mem.perm_cur_max _ _ _ _ (Rd (Ptrofs.unsigned o) ltac:(lia)))).
    pose proof (P _ _ (Mem.perm_cur_max _ _ _ _ (Rd (Ptrofs.unsigned o + 3) ltac:(lia)))).
    lia.
Qed.

(** ** A label is found at the same place *)

Lemma cok_cons on f o s ls :
  cok on f (LScons o s ls) -> sok on f s /\ cok on f ls.
Proof.
  intros H. split; intros E; specialize (H E); simpl in H; bools.
  - unfold carriers_unread. split; [| assumption].
    repeat (apply andb_true_intro; split); apply negb_true_iff; assumption.
  - repeat split; assumption.
Qed.

Lemma find_assign on lbl a b k : find_label lbl (tr on (Sassign a b)) k = None.
Proof.
  change (tr on (Sassign a b))
    with (if on && is_copy S (Sassign a b) then split S a b else Sassign a b).
  destruct (on && is_copy S (Sassign a b)); reflexivity.
Qed.

Definition found (on : bool) (f : function)
    (x x' : option (statement * cont)) : Prop :=
  match x, x' with
  | Some (s, k), Some (s', k') =>
      s' = tr on s /\ sok on f s /\ match_cont on f k k'
  | None, None => True
  | _, _ => False
  end.

Lemma find_label_tr on f lbl :
  (forall s k k', sok on f s -> match_cont on f k k' ->
     found on f (find_label lbl s k) (find_label lbl (tr on s) k')) /\
  (forall ls k k', cok on f ls -> match_cont on f k k' ->
     found on f (find_label_ls lbl ls k) (find_label_ls lbl (trc on ls) k')).
Proof.
  apply stmt_both_ind; intros.
  2: { unfold found. rewrite find_assign. simpl. exact I. }
  all: simpl; try exact I.
  - destruct (sok_seq _ _ _ _ H1) as (Sa & Sb).
    assert (C : match_cont on f (Kseq s0 k) (Kseq (tr on s0) k'))
      by (constructor; assumption).
    specialize (H _ _ Sa C). specialize (H0 _ _ Sb H2). unfold found in *.
    destruct (find_label lbl s (Kseq s0 k)) as [[] |],
             (find_label lbl (tr on s) (Kseq (tr on s0) k')) as [[] |];
      try contradiction; auto.
  - destruct (sok_if _ _ _ _ _ H1) as (_ & Sa & Sb).
    specialize (H _ _ Sa H2). specialize (H0 _ _ Sb H2). unfold found in *.
    destruct (find_label lbl s k) as [[] |],
             (find_label lbl (tr on s) k') as [[] |]; try contradiction; auto.
  - destruct (sok_loop _ _ _ _ H1) as (Sa & Sb).
    assert (C1 : match_cont on f (Kloop1 s s0 k) (Kloop1 (tr on s) (tr on s0) k'))
      by (constructor; assumption).
    assert (C2 : match_cont on f (Kloop2 s s0 k) (Kloop2 (tr on s) (tr on s0) k'))
      by (constructor; assumption).
    specialize (H _ _ Sa C1). specialize (H0 _ _ Sb C2). unfold found in *.
    destruct (find_label lbl s (Kloop1 s s0 k)) as [[] |],
             (find_label lbl (tr on s) (Kloop1 (tr on s) (tr on s0) k')) as [[] |];
      try contradiction; auto.
  - destruct (sok_switch _ _ _ _ H0) as (_ & C).
    apply H; [exact C | constructor; assumption].
  - pose proof (sok_label _ _ _ _ H0) as Sa.
    destruct (ident_eq lbl l).
    + split; [reflexivity | split; assumption].
    + apply H; assumption.
  - destruct (cok_cons _ _ _ _ _ H1) as (Sa & Cb).
    assert (C : match_cont on f (Kseq (seq_of_labeled_statement l) k)
                  (Kseq (seq_of_labeled_statement (trc on l)) k')).
    { rewrite <- tr_seq_of. constructor; [apply cok_seq_of; assumption | assumption]. }
    specialize (H _ _ Sa C). specialize (H0 _ _ Cb H2). unfold found in *.
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)) as [[] |],
             (find_label lbl (tr on s)
                (Kseq (seq_of_labeled_statement (trc on l)) k')) as [[] |];
      try contradiction; auto.
Qed.

(** ** Entering a function *)

Lemma bind_agree (P : ident -> Prop) params :
  forall args le0 le0' le,
  bind_parameter_temps params args le0 = Some le ->
  (forall x, P x -> le0 ! x = le0' ! x) ->
  exists le', bind_parameter_temps params args le0' = Some le' /\
              (forall x, P x -> le ! x = le' ! x).
Proof.
  induction params as [| [id ty] params IH]; intros args le0 le0' le B A.
  - destruct args; inv B. exists le0'. split; [reflexivity | exact A].
  - destruct args as [| v args]; [discriminate |]. simpl in B. simpl.
    eapply IH; [exact B |].
    intros x Px. rewrite ! PTree.gsspec. destruct (peq x id); auto.
Qed.

Lemma undef_none l x :
  ~ In x (map fst l) -> (create_undef_temps l) ! x = None.
Proof.
  induction l as [| [id ty] l IH]; simpl; intros N.
  - apply PTree.gempty.
  - rewrite PTree.gso by (intros E; apply N; auto). apply IH. tauto.
Qed.

Lemma undef_app l extra x :
  ~ In x (map fst extra) ->
  (create_undef_temps (l ++ extra)) ! x = (create_undef_temps l) ! x.
Proof.
  intros N. induction l as [| [id ty] l IH]; simpl.
  - rewrite undef_none by assumption. symmetry. apply PTree.gempty.
  - rewrite ! PTree.gsspec. destruct (peq x id); auto.
Qed.

Lemma not_param f y :
  carriers_not_params S f = true ->
  In y [t1; t2; t3] -> ~ In y (var_names (fn_params f)).
Proof.
  unfold carriers_not_params. intros H I N.
  rewrite forallb_forall in H. specialize (H _ I).
  apply negb_true_iff in H.
  assert (existsb (Pos.eqb y) (var_names (fn_params f)) = true)
    by (apply existsb_exists; exists y; split; [exact N | apply Pos.eqb_refl]).
  congruence.
Qed.

Lemma entry_to_tp on f f' vargs m e le m1 :
  fun_rel on f f' ->
  function_entry2 ge f vargs m e le m1 ->
  exists le', function_entry2 tge f' vargs m e le' m1 /\ agree on le le'.
Proof.
  intros R H.
  destruct (fun_rel_fields _ _ _ R) as (_ & _ & Ep & Ev & _ & Et & _ & Ok).
  inv H.
  destruct on.
  - destruct (Ok eq_refl) as (_ & Np).
    destruct (bind_agree (fun x => x <> t1 /\ x <> t2 /\ x <> t3)
                _ _ _ (create_undef_temps (fn_temps f')) _ H4)
      as (le' & B & A).
    { intros x (N1 & N2 & N3). rewrite Et. symmetry. apply undef_app.
      simpl. intuition congruence. }
    exists le'. split.
    + constructor.
      * rewrite Ev. assumption.
      * rewrite Ep. assumption.
      * rewrite Ep, Et. unfold var_names. rewrite map_app.
        intros x y Ix Iy. apply in_app_or in Iy. destruct Iy as [Iy | Iy].
        -- apply H2; assumption.
        -- intros E. subst y. eapply not_param; [exact Np | exact Iy | exact Ix].
      * rewrite Ev.
        eapply GuardSound.alloc_variables_same; [exact cenv_same | eassumption].
      * rewrite Ep. exact B.
    + simpl. intros x N1 N2 N3. apply A. auto.
  - simpl in R. subst f'. exists le. split; [| reflexivity].
    constructor; auto.
    eapply GuardSound.alloc_variables_same; [exact cenv_same | eassumption].
Qed.

Lemma entry_to_p on f f' vargs m e le' m1 :
  fun_rel on f f' ->
  function_entry2 tge f' vargs m e le' m1 ->
  exists le, function_entry2 ge f vargs m e le m1.
Proof.
  intros R H.
  destruct (fun_rel_fields _ _ _ R) as (_ & _ & Ep & Ev & _ & Et & _ & _).
  inv H. rewrite Ep, Ev, Et in *.
  destruct (bind_agree (fun _ => False) _ _ _
              (create_undef_temps (fn_temps f)) _ H4) as (le & B & _);
    [intros x [] |].
  exists le. constructor; auto.
  - unfold var_names in *. rewrite map_app in H2.
    intros x y Ix Iy. apply H2; [exact Ix | apply in_or_app; auto].
  - eapply GuardSound.alloc_variables_same; [exact cenv_back | eassumption].
Qed.

(** ** What the proof takes of the two programs *)

Hypothesis senv_same : Senv.equiv ge tge.
Hypothesis funct_to_tp :
  forall v fd, Genv.find_funct ge v = Some fd ->
  exists fd', Genv.find_funct tge v = Some fd' /\ fundef_rel fd fd'.
Hypothesis funct_to_p :
  forall v fd', Genv.find_funct tge v = Some fd' ->
  exists fd, Genv.find_funct ge v = Some fd /\ fundef_rel fd fd'.
Hypothesis shape : shape_ok S (genv_cenv ge) = true.

(** Every memory the split program reaches is within the reach of a
    pointer. *)
Hypothesis reach : forall s, reachable tp s -> within_reach (mem_of s).

(** *** Expressions, from one program to the other *)

Lemma to_tp on e le le' m a v :
  agree on le le' -> (on = true -> unread a) ->
  eval_expr ge e le m a v -> eval_expr tge e le' m a v.
Proof.
  intros A U H.
  apply (GuardSound.eval_expr_same ge tge cenv_same symbols_same).
  eapply (proj1 (eval_agree ge e le le' m)); [exact H |].
  eapply agree_reads; eauto.
Qed.

Lemma to_tp_lv on e le le' m a b o bf :
  agree on le le' -> (on = true -> unread a) ->
  eval_lvalue ge e le m a b o bf -> eval_lvalue tge e le' m a b o bf.
Proof.
  intros A U H.
  apply (GuardSound.eval_lvalue_same ge tge cenv_same symbols_same).
  eapply (proj2 (eval_agree ge e le le' m)); [exact H |].
  eapply agree_reads; eauto.
Qed.

Lemma to_p on e le le' m a v :
  agree on le le' -> (on = true -> unread a) ->
  eval_expr tge e le' m a v -> eval_expr ge e le m a v.
Proof.
  intros A U H.
  apply (GuardSound.eval_expr_same tge ge cenv_back symbols_back).
  eapply (proj1 (eval_agree tge e le' le m)); [exact H |].
  eapply agree_reads_back; eauto.
Qed.

Lemma to_p_lv on e le le' m a b o bf :
  agree on le le' -> (on = true -> unread a) ->
  eval_lvalue tge e le' m a b o bf -> eval_lvalue ge e le m a b o bf.
Proof.
  intros A U H.
  apply (GuardSound.eval_lvalue_same tge ge cenv_back symbols_back).
  eapply (proj2 (eval_agree tge e le' le m)); [exact H |].
  eapply agree_reads_back; eauto.
Qed.

Lemma unread_cons a l : unread_list (a :: l) -> unread a /\ unread_list l.
Proof.
  unfold unread_list, unread. simpl. intros (A & B & C).
  apply orb_false_elim in A. apply orb_false_elim in B.
  apply orb_false_elim in C. tauto.
Qed.

Lemma to_tp_list on e le le' m al tys vl :
  agree on le le' -> (on = true -> unread_list al) ->
  eval_exprlist ge e le m al tys vl -> eval_exprlist tge e le' m al tys vl.
Proof.
  intros A U H. induction H; [constructor |].
  econstructor; [| eassumption |].
  - eapply to_tp; [exact A | | eassumption].
    intros E. exact (proj1 (unread_cons _ _ (U E))).
  - apply IHeval_exprlist. intros E. exact (proj2 (unread_cons _ _ (U E))).
Qed.

Lemma to_p_list on e le le' m al tys vl :
  agree on le le' -> (on = true -> unread_list al) ->
  eval_exprlist tge e le' m al tys vl -> eval_exprlist ge e le m al tys vl.
Proof.
  intros A U H. induction H; [constructor |].
  econstructor; [| eassumption |].
  - eapply to_p; [exact A | | eassumption].
    intros E. exact (proj1 (unread_cons _ _ (U E))).
  - apply IHeval_exprlist. intros E. exact (proj2 (unread_cons _ _ (U E))).
Qed.

Lemma type_of_related fd fd' :
  fundef_rel fd fd' -> type_of_fundef fd' = type_of_fundef fd.
Proof.
  destruct 1 as [on f f' R |]; [| reflexivity].
  destruct (fun_rel_fields _ _ _ R) as (Er & Ec & Ep & _).
  simpl. unfold type_of_function. congruence.
Qed.

Lemma blocks_same e : blocks_of_env tge e = blocks_of_env ge e.
Proof. apply GuardSound.blocks_of_env_same. exact cenv_same. Qed.

(** *** What a statement that is not split asks of its expressions *)

Lemma sok_skip on f : sok on f Sskip.
Proof. intros _. split; reflexivity. Qed.

Lemma sok_assign on f a b :
  sok on f (Sassign a b) -> on = true -> unread a /\ unread b.
Proof.
  intros H E. destruct (H E) as (U & _). unfold carriers_unread in U.
  simpl in U. bools. repeat split; assumption.
Qed.

Lemma sok_copy on f a b :
  sok on f (Sassign a b) -> on && is_copy S (Sassign a b) = true ->
  on = true /\ copy_ok S f a b = true.
Proof.
  intros H E. apply andb_prop in E. destruct E as (-> & C).
  destruct (H eq_refl) as (_ & K).
  change (copies_ok S f (Sassign a b))
    with (if is_copy S (Sassign a b) then copy_ok S f a b else true) in K.
  rewrite C in K. auto.
Qed.

Lemma sok_set on f x a : sok on f (Sset x a) -> on = true -> unread a.
Proof.
  intros H E. destruct (H E) as (U & _). unfold carriers_unread in U.
  simpl in U. bools. repeat split; assumption.
Qed.

Lemma sok_call on f o a l :
  sok on f (Scall o a l) -> on = true -> unread a /\ unread_list l.
Proof.
  intros H E. destruct (H E) as (U & _). unfold carriers_unread in U.
  simpl in U. bools. repeat split; assumption.
Qed.

Lemma sok_builtin on f o ef tys l :
  sok on f (Sbuiltin o ef tys l) -> on = true -> unread_list l.
Proof.
  intros H E. destruct (H E) as (U & _). unfold carriers_unread in U.
  simpl in U. bools. repeat split; assumption.
Qed.

Lemma sok_return on f a : sok on f (Sreturn (Some a)) -> on = true -> unread a.
Proof.
  intros H E. destruct (H E) as (U & _). unfold carriers_unread in U.
  simpl in U. bools. repeat split; assumption.
Qed.

(** *** States *)

Inductive match_states : state -> state -> Prop :=
| ms_state on f f' s k k' e le le' m :
    fun_rel on f f' -> sok on f s -> match_cont on f k k' ->
    agree on le le' -> env_decl f e -> env_bounds ge m e ->
    frames_ok ge m k ->
    reachable tp (State f' (tr on s) k' e le' m) ->
    match_states (State f' (tr on s) k' e le' m) (State f s k e le m)
| ms_call fd fd' args k k' m :
    fundef_rel fd fd' -> (forall on f, match_cont on f k k') ->
    frames_ok ge m k -> reachable tp (Callstate fd' args k' m) ->
    match_states (Callstate fd' args k' m) (Callstate fd args k m)
| ms_return v k k' m :
    (forall on f, match_cont on f k k') -> frames_ok ge m k ->
    reachable tp (Returnstate v k' m) ->
    match_states (Returnstate v k' m) (Returnstate v k m).

Lemma finish s1 t s1' s2' :
  Plus L' s1 t s1' -> reachable tp s1 ->
  (reachable tp s1' -> match_states s1' s2') ->
  exists s1'', Plus L' s1 t s1'' /\ match_states s1'' s2'.
Proof.
  intros P R M. exists s1'. split; [exact P |]. apply M.
  eapply reachable_step; [exact R | apply plus_star; exact P].
Qed.

Lemma mc_any on f k k' :
  is_call_cont k -> match_cont on f k k' ->
  forall on2 f2, match_cont on2 f2 k k'.
Proof.
  intros C H on2 f2. inv H; simpl in C; try contradiction.
  - constructor.
  - econstructor; eauto.
Qed.

(** *** A few more facts about statements *)

Lemma sok_break on f : sok on f Sbreak.
Proof. intros _. split; reflexivity. Qed.

Lemma sok_continue on f : sok on f Scontinue.
Proof. intros _. split; reflexivity. Qed.

Lemma sok_loop_back on f a b : sok on f a -> sok on f b -> sok on f (Sloop a b).
Proof.
  intros A B E. destruct (A E) as (Ua & Ca). destruct (B E) as (Ub & Cb).
  unfold carriers_unread in *. simpl. bools.
  split; [| apply andb_true_intro; split; assumption].
  repeat (apply andb_true_intro; split); apply negb_true_iff;
    apply orb_false_intro; assumption.
Qed.

Lemma copy_ok_facts f lhs rhs :
  copy_ok S f lhs rhs = true ->
  typeof lhs = tstruct S /\ typeof rhs = tstruct S /\
  is_local S f lhs || is_quiet_place S lhs = true /\
  ((exists x ty, lhs = Evar x ty) \/ (exists a0 ty, lhs = Ederef a0 ty)).
Proof.
  unfold copy_ok. intros H.
  apply andb_prop in H. destruct H as (H & Sh).
  apply andb_prop in H. destruct H as (Tl & Tr).
  destruct (type_eq (typeof lhs) (tstruct S)); [| discriminate].
  destruct (type_eq (typeof rhs) (tstruct S)); [| discriminate].
  split; [assumption |]. split; [assumption |].
  apply orb_true_iff in Sh. destruct Sh as [Loc | Q].
  - split; [rewrite Loc; reflexivity |].
    destruct lhs; simpl in Loc; try discriminate. left. eauto.
  - apply andb_prop in Q. destruct Q as (Q & _).
    split; [rewrite Q; apply orb_true_r |].
    destruct lhs; simpl in Q; try discriminate. right. eauto.
Qed.

(** *** One step of the program as written, taken by the split program *)

Ltac inv_ms M :=
  inversion M as
    [ on_ f_ f'_ s_ k_ k'_ e_ le_ le'_ m_ FR SK MC AG ED EB FK RE
    | fd_ fd'_ args_ k_ k'_ m_ FD MC FK RE
    | v_ k_ k'_ m_ MC FK RE ];
  subst; clear M.

Ltac inv_mc :=
  match goal with
  | X : match_cont _ _ (Kseq _ _) _ |- _ => inv X
  | X : match_cont _ _ (Kloop1 _ _ _) _ |- _ => inv X
  | X : match_cont _ _ (Kloop2 _ _ _) _ |- _ => inv X
  | X : match_cont _ _ (Kswitch _) _ |- _ => inv X
  end.

(** The copy, where the split program runs its six statements. *)
Lemma simulate_copy f f' a1 a2 k' e le le' m loc ofs bf v2 v m' :
  fun_rel true f f' -> sok true f (Sassign a1 a2) ->
  is_copy S (Sassign a1 a2) = true ->
  agree true le le' ->
  reachable tp (State f' (split S a1 a2) k' e le' m) ->
  safe L' (State f' (split S a1 a2) k' e le' m) ->
  eval_lvalue ge e le m a1 loc ofs bf ->
  eval_expr ge e le m a2 v2 ->
  sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
  assign_loc ge (typeof a1) m loc ofs bf v m' ->
  exists le3,
    Plus L' (State f' (split S a1 a2) k' e le' m) E0
            (State f' Sskip k' e le3 m') /\
    agree true le le3.
Proof.
  intros FR SK Copy AG RE Sf Hlv Hrv Hc Ha.
  destruct (sok_copy _ _ _ _ SK ltac:(simpl; exact Copy)) as (_ & Ok).
  destruct (sok_assign _ _ _ _ SK eq_refl) as (Ul & Ur).
  destruct (fun_rel_fields _ _ _ FR) as (_ & _ & _ & _ & _ & _ & _ & Dc).
  destruct (Dc eq_refl) as (Dist & _).
  assert (shape' : shape_ok S (genv_cenv tge) = true)
    by (rewrite cenv_same; exact shape).
  destruct (shape_facts _ shape') as (co & Hco & F1 & F2 & F3 & _ & _).
  destruct (shape_facts _ shape) as (_ & _ & _ & _ & _ & Sz & _).
  destruct (copy_ok_facts _ _ _ Ok) as (Tl & Tr & Sh & Form).
  destruct (block_runs _ _ _ _ _ _ _ _ Sf Tl Tr Hco F1 F2 F3 Dist Ul Ur)
    as (bs & os & b1 & o1 & b2 & o2 & b3 & o3 & i1 & i2 & i3 & m1 & m2 & m3
        & le3 & Er & L1 & L2 & L3 & El1 & El2 & El3 & S1 & S2 & S3 & Run & A3).
  rewrite Tl, Tr in *.
  destruct (cast_struct _ _ _ Hc) as (bq & oq & -> & ->).
  (* the source is the same place in both programs *)
  pose proof (to_p true _ _ _ _ _ _ AG (fun _ => Ur) Er) as Er'.
  pose proof (eval_expr_determ _ _ _ _ _ _ _ Hrv Er') as E. inv E.
  (* and the destination, at each store *)
  destruct (place_stable _ _ _ _ _ _ _ _ _ _ _ Sh Tl
              (store_same_pointers _ _ _ _ _ _ S1) El1 El2) as (<- & <-).
  assert (Same2 : forall b ofs,
            Mem.valid_pointer m b ofs = Mem.valid_pointer m2 b ofs).
  { intros. rewrite (store_same_pointers _ _ _ _ _ _ S1).
    apply (store_same_pointers _ _ _ _ _ _ S2). }
  destruct (place_stable _ _ _ _ _ _ _ _ _ _ _ Sh Tl Same2 El1 El3) as (<- & <-).
  pose proof (to_p true _ _ _ _ _ _ AG (fun _ => Ul) El1) as El'.
  apply struct_place in El'; [| exact Tl | exact Form].
  destruct (eval_lvalue_determ _ _ _ _ _ _ _ _ _ _ _ Hlv El') as (-> & -> & ->).
  (* so the copy leaves what the three stores left *)
  pose proof (reach _ RE) as W. simpl in W.
  pose proof (copy_same _ _ _ _ _ _ _ _ _ _ _ _ _ W Sz L1 L2 L3 S1 S2 S3 Ha) as E.
  subst m'.
  exists le3. split.
  - destruct (star_inv Run) as [(E & _) | P]; [| exact P].
    unfold split in E. discriminate.
  - simpl. intros x N1 N2 N3. rewrite A3 by assumption. apply AG; assumption.
Qed.

Lemma find_label_frames ce m lbl :
  (forall s k s' k', find_label lbl s k = Some (s', k') ->
     frames_ok ce m k -> frames_ok ce m k') /\
  (forall ls k s' k', find_label_ls lbl ls k = Some (s', k') ->
     frames_ok ce m k -> frames_ok ce m k').
Proof.
  apply stmt_both_ind; simpl; intros; try discriminate.
  - destruct (find_label lbl s (Kseq s0 k)) eqn:E.
    + inv H1. eapply H; [exact E | exact H2].
    + eapply H0; eassumption.
  - destruct (find_label lbl s k) eqn:E.
    + inv H1. eapply H; eassumption.
    + eapply H0; eassumption.
  - destruct (find_label lbl s (Kloop1 s s0 k)) eqn:E.
    + inv H1. eapply H; [exact E | exact H2].
    + eapply H0; [exact H1 | exact H2].
  - eapply H; [exact H0 | exact H1].
  - destruct (ident_eq lbl l).
    + inv H0. assumption.
    + eapply H; eassumption.
  - destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)) eqn:E.
    + inv H1. eapply H; [exact E | exact H2].
    + eapply H0; eassumption.
Qed.

(** Close what is asked of the new pair of states. *)
Ltac close :=
  auto;
  try apply sok_skip; try apply sok_break; try apply sok_continue;
  try (apply agree_set; assumption); try (apply agree_opt; assumption);
  try (eapply env_bounds_le; eassumption);
  try (eapply frames_le; eassumption);
  try (constructor; assumption).

Lemma simulation s2 t s2' :
  Step L s2 t s2' ->
  forall s1, match_states s1 s2 -> safe L' s1 ->
  exists s1', Plus L' s1 t s1' /\ match_states s1' s2'.
Proof.
  intros St s1 M Sf. simpl in St. inv St; inv_ms M.
  - (* assign *)
    change (tr on_ (Sassign a1 a2))
      with (if on_ && is_copy S (Sassign a1 a2)
            then split S a1 a2 else Sassign a1 a2) in *.
    destruct (on_ && is_copy S (Sassign a1 a2)) eqn:Copy.
    + (* a copy that is split *)
      apply andb_prop in Copy. destruct Copy as (-> & Copy).
      destruct (simulate_copy _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR SK Copy AG RE Sf
                  H H0 H1 H2) as (le3 & P & A3).
      pose proof (assign_loc_le _ _ _ _ _ _ _ _ H2) as Le.
      eapply finish; [exact P | exact RE |].
      intros R'. apply (ms_state true f f'_ Sskip k k'_ e le le3 m'); close.
    + (* any other assignment *)
      assert (U : on_ = true -> unread a1 /\ unread a2)
        by (apply sok_assign with f; assumption).
      pose proof (assign_loc_le _ _ _ _ _ _ _ _ H2) as Le.
      eapply finish; [apply plus_one | exact RE |].
      * eapply step_assign.
        -- eapply to_tp_lv; [exact AG | intros E; apply U; exact E | eassumption].
        -- eapply to_tp; [exact AG | intros E; apply U; exact E | eassumption].
        -- eassumption.
        -- eapply GuardSound.assign_loc_same; [exact cenv_same | eassumption].
      * intros R'. apply (ms_state on_ f f'_ Sskip k k'_ e le le'_ m'); close.
  - (* set *)
    eapply finish; [apply plus_one | exact RE |].
    + eapply step_set.
      eapply to_tp; [exact AG | eapply sok_set; eassumption | eassumption].
    + intros R'.
      apply (ms_state on_ f f'_ Sskip k k'_ e (PTree.set id v le)
               (PTree.set id v le'_) m); close.
  - (* call *)
    assert (U : on_ = true -> unread a /\ unread_list al)
      by (intros E; eapply sok_call; eassumption).
    match goal with
    | X : Genv.find_funct _ _ = Some _ |- _ =>
        destruct (funct_to_tp _ _ X) as (fd' & F' & Rf)
    end.
    eapply finish; [apply plus_one | exact RE |].
    + eapply step_call.
      * eassumption.
      * eapply to_tp; [exact AG | intros E; apply U; exact E | eassumption].
      * eapply to_tp_list; [exact AG | intros E; apply U; exact E | eassumption].
      * exact F'.
      * rewrite (type_of_related _ _ Rf). assumption.
    + intros R'. apply ms_call; auto.
      * intros on2 f2. econstructor; eassumption.
      * simpl. auto.
  - (* builtin *)
    assert (U : on_ = true -> unread_list al)
      by (intros E; eapply sok_builtin; eassumption).
    match goal with
    | X : external_call _ _ _ _ _ _ _ |- _ =>
        pose proof (external_le _ _ _ _ _ _ _ X) as Le
    end.
    eapply finish; [apply plus_one | exact RE |].
    + eapply step_builtin.
      * eapply to_tp_list; [exact AG | exact U | eassumption].
      * eapply external_call_symbols_preserved; [exact senv_same | eassumption].
    + intros R'.
      apply (ms_state on_ f f'_ Sskip k k'_ e (set_opttemp optid vres le)
               (set_opttemp optid vres le'_) m'); close.
  - (* seq *)
    destruct (sok_seq _ _ _ _ SK) as (Sa & Sb).
    eapply finish; [apply plus_one; apply step_seq | exact RE |].
    intros R'.
    apply (ms_state on_ f f'_ _ (Kseq _ k) (Kseq _ k'_) e le le'_ m); close.
  - (* skip seq *)
    inv_mc.
    eapply finish; [apply plus_one; apply step_skip_seq | exact RE |].
    intros R'. apply (ms_state on_ f f'_ _ k _ e le le'_ m); close.
  - (* continue seq *)
    inv_mc.
    eapply finish; [apply plus_one; apply step_continue_seq | exact RE |].
    intros R'. apply (ms_state on_ f f'_ Scontinue k _ e le le'_ m); close.
  - (* break seq *)
    inv_mc.
    eapply finish; [apply plus_one; apply step_break_seq | exact RE |].
    intros R'. apply (ms_state on_ f f'_ Sbreak k _ e le le'_ m); close.
  - (* if *)
    destruct (sok_if _ _ _ _ _ SK) as (U & Sa & Sb).
    eapply finish; [apply plus_one | exact RE |].
    + eapply step_ifthenelse; [| eassumption].
      eapply to_tp; [exact AG | exact U | eassumption].
    + intros R'.
      destruct b; apply (ms_state on_ f f'_ _ k k'_ e le le'_ m); close.
  - (* loop *)
    destruct (sok_loop _ _ _ _ SK) as (Sa & Sb).
    eapply finish; [apply plus_one; apply step_loop | exact RE |].
    intros R'.
    apply (ms_state on_ f f'_ _ (Kloop1 _ _ k) (Kloop1 _ _ k'_) e le le'_ m);
      close.
  - (* skip or continue loop1 *)
    inv_mc.
    eapply finish; [apply plus_one | exact RE |].
    + apply step_skip_or_continue_loop1.
      match goal with X : _ \/ _ |- _ => destruct X; subst; auto end.
    + intros R'.
      apply (ms_state on_ f f'_ _ (Kloop2 _ _ k) (Kloop2 _ _ _) e le le'_ m);
        close.
  - (* break loop1 *)
    inv_mc.
    eapply finish; [apply plus_one; apply step_break_loop1 | exact RE |].
    intros R'. apply (ms_state on_ f f'_ Sskip k _ e le le'_ m); close.
  - (* skip loop2 *)
    inv_mc.
    eapply finish; [apply plus_one; apply step_skip_loop2 | exact RE |].
    intros R'. apply (ms_state on_ f f'_ (Sloop _ _) k _ e le le'_ m); close.
    apply sok_loop_back; assumption.
  - (* break loop2 *)
    inv_mc.
    eapply finish; [apply plus_one; apply step_break_loop2 | exact RE |].
    intros R'. apply (ms_state on_ f f'_ Sskip k _ e le le'_ m); close.
  - (* return *)
    match goal with
    | X : Mem.free_list _ _ = Some _ |- _ => pose proof (free_list_le _ _ _ X) as Le
    end.
    eapply finish; [apply plus_one | exact RE |].
    + apply step_return_0. rewrite blocks_same. eassumption.
    + intros R'. apply ms_return; auto.
      * intros. eapply mc_call_cont. eassumption.
      * apply frames_call_cont. eapply frames_le; eassumption.
  - (* return a value *)
    match goal with
    | X : Mem.free_list _ _ = Some _ |- _ => pose proof (free_list_le _ _ _ X) as Le
    end.
    destruct (fun_rel_fields _ _ _ FR) as (Er & _).
    eapply finish; [apply plus_one | exact RE |].
    + eapply step_return_1.
      * eapply to_tp; [exact AG | eapply sok_return; eassumption | eassumption].
      * rewrite Er. eassumption.
      * rewrite blocks_same. eassumption.
    + intros R'. apply ms_return; auto.
      * intros. eapply mc_call_cont. eassumption.
      * apply frames_call_cont. eapply frames_le; eassumption.
  - (* fall off the end *)
    match goal with
    | X : Mem.free_list _ _ = Some _ |- _ => pose proof (free_list_le _ _ _ X) as Le
    end.
    eapply finish; [apply plus_one | exact RE |].
    + apply step_skip_call.
      * apply (mc_is_call_cont _ _ _ _ MC). assumption.
      * rewrite blocks_same. eassumption.
    + intros R'. apply ms_return; auto.
      * intros. eapply mc_any; eassumption.
      * eapply frames_le; eassumption.
  - (* switch *)
    destruct (sok_switch _ _ _ _ SK) as (U & C).
    eapply finish; [apply plus_one | exact RE |].
    + eapply step_switch; [| eassumption].
      eapply to_tp; [exact AG | exact U | eassumption].
    + rewrite <- trc_select, <- tr_seq_of. intros R'.
      apply (ms_state on_ f f'_ (seq_of_labeled_statement (select_switch n sl))
               (Kswitch k) (Kswitch k'_) e le le'_ m); close.
      apply cok_seq_of. apply cok_select. assumption.
  - (* skip or break switch *)
    inv_mc.
    eapply finish; [apply plus_one | exact RE |].
    + apply step_skip_break_switch.
      match goal with X : _ \/ _ |- _ => destruct X; subst; auto end.
    + intros R'. apply (ms_state on_ f f'_ Sskip k _ e le le'_ m); close.
  - (* continue switch *)
    inv_mc.
    eapply finish; [apply plus_one; apply step_continue_switch | exact RE |].
    intros R'. apply (ms_state on_ f f'_ Scontinue k _ e le le'_ m); close.
  - (* label *)
    pose proof (sok_label _ _ _ _ SK) as Sa.
    eapply finish; [apply plus_one; apply step_label | exact RE |].
    intros R'. apply (ms_state on_ f f'_ _ k k'_ e le le'_ m); close.
  - (* goto *)
    destruct (fun_rel_fields _ _ _ FR) as (_ & _ & _ & _ & Eb & _ & Sbody & _).
    pose proof (proj1 (find_label_tr on_ f lbl) (fn_body f) (call_cont k)
                  (call_cont k'_) Sbody (mc_call_cont _ _ _ _ MC on_ f)) as F.
    match goal with X : find_label _ _ _ = Some _ |- _ => rewrite X in F end.
    unfold found in F.
    destruct (find_label lbl (tr on_ (fn_body f)) (call_cont k'_))
      as [[s1' k1'] |] eqn:E; [| contradiction].
    destruct F as (-> & S1 & M1).
    eapply finish; [apply plus_one | exact RE |].
    + apply step_goto. rewrite Eb. exact E.
    + intros R'. apply (ms_state on_ f f'_ _ _ k1' e le le'_ m); close.
      match goal with
      | X : find_label _ _ _ = Some _ |- _ =>
          eapply (proj1 (find_label_frames _ _ _)); [exact X |]
      end.
      apply frames_call_cont. assumption.
  - (* enter a function *)
    inv FD.
    match goal with
    | X : function_entry2 _ _ _ _ _ _ _, Y : fun_rel _ _ _ |- _ =>
        destruct (entry_to_tp _ _ _ _ _ _ _ _ Y X) as (le' & En & Ag);
        destruct (fun_rel_fields _ _ _ Y) as (_ & _ & _ & _ & Eb & _ & Sbody & _);
        inversion X as [? ? ? Al ?]
    end.
    destruct (alloc_variables_facts _ _ _ _ _ _ Al) as (Le & Bo & _ & Nn).
    eapply finish; [apply plus_one | exact RE |].
    + apply step_internal_function. exact En.
    + intros R'. rewrite Eb in *.
      apply (ms_state _ f _ (fn_body f) k k'_ e le le' m1); close.
      * intros x ty In. apply Nn. right.
        change x with (fst (x, ty)). apply in_map. exact In.
      * apply Bo. intros x b ty E. rewrite PTree.gempty in E. discriminate.
  - (* external function *)
    inv FD.
    match goal with
    | X : external_call _ _ _ _ _ _ _ |- _ =>
        pose proof (external_le _ _ _ _ _ _ _ X) as Le
    end.
    eapply finish; [apply plus_one | exact RE |].
    + apply step_external_function.
      eapply external_call_symbols_preserved; [exact senv_same | eassumption].
    + intros R'. apply ms_return; auto. eapply frames_le; eassumption.
  - (* return to the caller *)
    pose proof (MC false f) as M0. inv M0.
    simpl in FK. destruct FK as (D & B & F).
    eapply finish; [apply plus_one; apply step_returnstate | exact RE |].
    intros R'.
    match goal with
    | X : fun_rel ?on0 f ?f0', Y : agree ?on0 le ?le0,
      Z : match_cont ?on0 f k ?k0 |- _ =>
        apply (ms_state on0 f f0' Sskip k k0 e (set_opttemp optid v le)
                 (set_opttemp optid v le0) m); close
    end.
Qed.

(** *** The program as written is not stuck where the split program
    steps *)

Lemma senv_back : Senv.equiv tge ge.
Proof.
  destruct senv_same as (A & B & C).
  split; [| split]; intros; symmetry; auto.
Qed.

(** The copy has a step.  This is where the conditions on a copy are
    used: that one side is a variable of the function, and that memory
    is within the reach of a pointer. *)
Lemma progress_copy f f' a1 a2 k k' e le le' m :
  fun_rel true f f' -> sok true f (Sassign a1 a2) ->
  is_copy S (Sassign a1 a2) = true ->
  agree true le le' -> env_decl f e -> env_bounds ge m e ->
  reachable tp (State f' (split S a1 a2) k' e le' m) ->
  safe L' (State f' (split S a1 a2) k' e le' m) ->
  exists t s2', Step L (State f (Sassign a1 a2) k e le m) t s2'.
Proof.
  intros FR SK Copy AG ED EB RE Sf.
  destruct (sok_copy _ _ _ _ SK ltac:(simpl; exact Copy)) as (_ & Ok).
  destruct (sok_assign _ _ _ _ SK eq_refl) as (Ul & Ur).
  destruct (fun_rel_fields _ _ _ FR) as (_ & _ & _ & _ & _ & _ & _ & Dc).
  destruct (Dc eq_refl) as (Dist & _).
  assert (shape' : shape_ok S (genv_cenv tge) = true)
    by (rewrite cenv_same; exact shape).
  destruct (shape_facts _ shape') as (co & Hco & F1 & F2 & F3 & _ & _).
  destruct (shape_facts _ shape) as (_ & _ & _ & _ & _ & Sz & Al).
  destruct (copy_ok_facts _ _ _ Ok) as (Tl & Tr & Sh & Form).
  destruct (block_runs _ _ _ _ _ _ _ _ Sf Tl Tr Hco F1 F2 F3 Dist Ul Ur)
    as (bs & os & b1 & o1 & b2 & o2 & b3 & o3 & i1 & i2 & i3 & m1 & m2 & m3
        & le3 & Er & L1 & L2 & L3 & El1 & El2 & El3 & S1 & S2 & S3 & Run & A3).
  destruct (place_stable _ _ _ _ _ _ _ _ _ _ _ Sh Tl
              (store_same_pointers _ _ _ _ _ _ S1) El1 El2) as (<- & <-).
  assert (Same2 : forall b ofs,
            Mem.valid_pointer m b ofs = Mem.valid_pointer m2 b ofs).
  { intros. rewrite (store_same_pointers _ _ _ _ _ _ S1).
    apply (store_same_pointers _ _ _ _ _ _ S2). }
  destruct (place_stable _ _ _ _ _ _ _ _ _ _ _ Sh Tl Same2 El1 El3) as (<- & <-).
  pose proof (to_p true _ _ _ _ _ _ AG (fun _ => Ur) Er) as Er'.
  pose proof (to_p true _ _ _ _ _ _ AG (fun _ => Ul) El1) as El'.
  pose proof (reach _ RE) as W. simpl in W.
  destruct (reach_loads _ _ _ _ _ _ W L1 L2 L3) as (_ & _ & _ & _ & Rs).
  destruct (reach_stores _ _ _ _ _ _ _ _ _ W S1 S2 S3) as (_ & _ & _ & _ & Rd).
  pose proof (apart_from_local ge _ _ _ _ _ _ _ _ _ _ Ok ED EB Sz El' Er' Rs Rd)
    as Apart.
  pose proof (copy_exists (genv_cenv ge) _ _ _ _ _ _ _ _ _ _ _ W Sz Al
                L1 L2 L3 S1 S2 S3 Apart) as Cp.
  exists E0, (State f Sskip k e le m3).
  eapply step_assign.
  - apply struct_place; [exact El' | exact Tl | exact Form].
  - exact Er'.
  - rewrite Tl, Tr. unfold sem_cast, tstruct. simpl.
    destruct (ident_eq (sh_struct S) (sh_struct S)); [reflexivity | contradiction].
  - rewrite Tl. exact Cp.
Qed.

Ltac inv_mc' :=
  match goal with
  | X : match_cont _ _ _ (Kseq _ _) |- _ => inv X
  | X : match_cont _ _ _ (Kloop1 _ _ _) |- _ => inv X
  | X : match_cont _ _ _ (Kloop2 _ _ _) |- _ => inv X
  | X : match_cont _ _ _ (Kswitch _) |- _ => inv X
  end.

Definition any_function : function :=
  {| fn_return := Tvoid; fn_callconv := cc_default; fn_params := nil;
     fn_vars := nil; fn_temps := nil; fn_body := Sskip |}.

Ltac inv_step St :=
  inv St;
  try (match goal with X : _ = _ \/ _ = _ |- _ => destruct X; discriminate end).

Lemma progress s1 s2 :
  match_states s1 s2 -> safe L' s1 ->
  (exists r, final_state s2 r) \/ (exists t s2', Step L s2 t s2').
Proof.
  intros M Sf.
  destruct (Sf _ (star_refl _ _ _)) as [(r & F) | (t & s1' & St)].
  - left. inv F. inv_ms M.
    pose proof (MC false any_function) as M0. inv M0.
    exists r. constructor.
  - right. simpl in St. inv_ms M.
    + (* a statement *)
      destruct s_ as [ | a1 a2 | id a | optid a al | optid ef tys al | sa sb
                     | c sa sb | sa sb | | | o | c ls | lbl sa | lbl ].
      * (* skip *)
        simpl in St. inv St; try inv_mc';
          try (do 2 eexists;
               first [ apply step_skip_seq
                     | apply step_skip_or_continue_loop1; auto; fail
                     | apply step_skip_loop2
                     | apply step_skip_break_switch; auto; fail ]; fail).
        do 2 eexists. apply step_skip_call.
        -- apply (mc_is_call_cont _ _ _ _ MC). assumption.
        -- rewrite <- blocks_same. eassumption.
      * (* assign *)
        change (tr on_ (Sassign a1 a2))
          with (if on_ && is_copy S (Sassign a1 a2)
                then split S a1 a2 else Sassign a1 a2) in *.
        destruct (on_ && is_copy S (Sassign a1 a2)) eqn:Copy.
        -- apply andb_prop in Copy. destruct Copy as (-> & Copy).
           eapply progress_copy; eassumption.
        -- assert (U : on_ = true -> unread a1 /\ unread a2)
             by (apply sok_assign with f_; assumption).
           inv_step St. do 2 eexists. eapply step_assign.
           ++ eapply to_p_lv; [exact AG | intros E; apply U; exact E | eassumption].
           ++ eapply to_p; [exact AG | intros E; apply U; exact E | eassumption].
           ++ eassumption.
           ++ eapply GuardSound.assign_loc_same; [exact cenv_back | eassumption].
      * (* set *)
        simpl in St. inv_step St. do 2 eexists. eapply step_set.
        eapply to_p; [exact AG | eapply sok_set; eassumption | eassumption].
      * (* call *)
        assert (U : on_ = true -> unread a /\ unread_list al)
          by (intros E; eapply sok_call; eassumption).
        simpl in St. inv_step St.
        match goal with
        | X : Genv.find_funct _ _ = Some _ |- _ =>
            destruct (funct_to_p _ _ X) as (fd0 & F0 & Rf)
        end.
        do 2 eexists. eapply step_call.
        -- eassumption.
        -- eapply to_p; [exact AG | intros E; apply U; exact E | eassumption].
        -- eapply to_p_list; [exact AG | intros E; apply U; exact E | eassumption].
        -- exact F0.
        -- rewrite <- (type_of_related _ _ Rf). assumption.
      * (* builtin *)
        simpl in St. inv_step St. do 2 eexists. eapply step_builtin.
        -- eapply to_p_list; [exact AG | eapply sok_builtin; eassumption | eassumption].
        -- eapply external_call_symbols_preserved; [exact senv_back | eassumption].
      * (* seq *) do 2 eexists. apply step_seq.
      * (* if *)
        destruct (sok_if _ _ _ _ _ SK) as (U & _).
        simpl in St. inv_step St. do 2 eexists. eapply step_ifthenelse; [| eassumption].
        eapply to_p; [exact AG | exact U | eassumption].
      * (* loop *) do 2 eexists. apply step_loop.
      * (* break *)
        simpl in St. inv St; try inv_mc';
          try (match goal with X : _ = Sskip \/ _ = _ |- _ => destruct X; discriminate end);
          do 2 eexists;
          first [ apply step_break_seq | apply step_break_loop1
                | apply step_break_loop2
                | apply step_skip_break_switch; auto; fail ].
      * (* continue *)
        simpl in St. inv St; try inv_mc';
          try (match goal with X : _ = Sskip \/ _ = _ |- _ => destruct X; discriminate end);
          do 2 eexists;
          first [ apply step_continue_seq
                | apply step_skip_or_continue_loop1; auto; fail
                | apply step_continue_switch ].
      * (* return *)
        simpl in St. inv_step St.
        -- do 2 eexists. apply step_return_0. rewrite <- blocks_same. eassumption.
        -- destruct (fun_rel_fields _ _ _ FR) as (Er & _).
           do 2 eexists. eapply step_return_1.
           ++ eapply to_p; [exact AG | eapply sok_return; eassumption | eassumption].
           ++ rewrite <- Er. eassumption.
           ++ rewrite <- blocks_same. eassumption.
      * (* switch *)
        destruct (sok_switch _ _ _ _ SK) as (U & _).
        simpl in St. inv_step St. do 2 eexists. eapply step_switch; [| eassumption].
        eapply to_p; [exact AG | exact U | eassumption].
      * (* label *) do 2 eexists. apply step_label.
      * (* goto *)
        simpl in St. inv_step St.
        destruct (fun_rel_fields _ _ _ FR) as (_ & _ & _ & _ & Eb & _ & Sbody & _).
        pose proof (proj1 (find_label_tr on_ f_ lbl) (fn_body f_) (call_cont k_)
                      (call_cont k'_) Sbody (mc_call_cont _ _ _ _ MC on_ f_)) as F.
        rewrite Eb in *.
        match goal with X : find_label _ _ _ = Some _ |- _ => rewrite X in F end.
        unfold found in F.
        destruct (find_label lbl (fn_body f_) (call_cont k_)) as [[s0 k0] |] eqn:E;
          [| contradiction].
        do 2 eexists. apply step_goto. exact E.
    + (* a call *)
      inv FD.
      * inv St.
        match goal with
        | X : function_entry2 _ _ _ _ _ _ _, Y : fun_rel _ _ _ |- _ =>
            destruct (entry_to_p _ _ _ _ _ _ _ _ Y X) as (le0 & En)
        end.
        do 2 eexists. apply step_internal_function. exact En.
      * inv St. do 2 eexists. apply step_external_function.
        eapply external_call_symbols_preserved; [exact senv_back | eassumption].
    + (* a return *)
      inv St. pose proof (MC false any_function) as M0. inv M0.
      do 2 eexists. apply step_returnstate.
Qed.

(** *** Whole executions *)

Hypothesis main_same : prog_main tp = prog_main p.
Hypothesis init_mem_to_tp :
  forall m, Genv.init_mem p = Some m -> Genv.init_mem tp = Some m.
Hypothesis init_mem_to_p :
  forall m, Genv.init_mem tp = Some m -> Genv.init_mem p = Some m.

Lemma initial_exists s1 :
  initial_state tp s1 -> exists s2, initial_state p s2.
Proof.
  intros H. inv H.
  assert (F : Genv.find_funct tge (Vptr b Ptrofs.zero) = Some f)
    by (rewrite Genv.find_funct_find_funct_ptr; assumption).
  destruct (funct_to_p _ _ F) as (fd & F0 & R).
  rewrite Genv.find_funct_find_funct_ptr in F0.
  exists (Callstate fd nil Kstop m0). econstructor.
  - apply init_mem_to_p. eassumption.
  - rewrite <- main_same. fold ge. rewrite symbols_back. eassumption.
  - exact F0.
  - rewrite <- (type_of_related _ _ R). assumption.
Qed.

Lemma initial_match s1 s2 :
  initial_state tp s1 -> initial_state p s2 ->
  exists s1', initial_state tp s1' /\ match_states s1' s2.
Proof.
  intros _ H. inv H.
  assert (F : Genv.find_funct ge (Vptr b Ptrofs.zero) = Some f)
    by (rewrite Genv.find_funct_find_funct_ptr; assumption).
  destruct (funct_to_tp _ _ F) as (fd' & F' & R).
  rewrite Genv.find_funct_find_funct_ptr in F'.
  assert (I : initial_state tp (Callstate fd' nil Kstop m0)).
  { econstructor.
    - apply init_mem_to_tp. eassumption.
    - rewrite main_same. fold tge. rewrite symbols_same. eassumption.
    - exact F'.
    - rewrite (type_of_related _ _ R). assumption. }
  exists (Callstate fd' nil Kstop m0). split; [exact I |].
  apply ms_call.
  - exact R.
  - intros. constructor.
  - exact Logic.I.
  - exists (Callstate fd' nil Kstop m0), E0. split; [exact I | apply star_refl].
Qed.

Lemma final_match s1 s2 r :
  match_states s1 s2 -> final_state s2 r -> final_state s1 r.
Proof.
  intros M F. inv F. inv_ms M.
  pose proof (MC false any_function) as M0. inv M0. constructor.
Qed.

Theorem split_backward : backward_simulation L' L.
Proof.
  apply backward_simulation_plus with (match_states := match_states).
  - intros id. exact (proj1 (proj2 senv_back) id).
  - exact initial_exists.
  - exact initial_match.
  - exact final_match.
  - exact progress.
  - exact simulation.
Qed.

End SIM.

(** ** Programs *)

Lemma split_globdefs_rel which
    (ctx ctx' : AST.program Clight.fundef type) :
  forall l defs,
  split_globdefs S which l = Some defs ->
  list_forall2
    (match_ident_globdef (fun _ fd fd' => fundef_rel fd fd') eq ctx) l defs /\
  list_forall2
    (match_ident_globdef (fun _ fd' fd => fundef_rel fd fd') eq ctx') defs l.
Proof.
  assert (Same : forall fd, fundef_rel fd fd).
  { intros [f | ef targs tres cc]; [| constructor].
    apply (fdr_internal false). reflexivity. }
  assert (Var : forall v : globvar type, match_globvar eq v v)
    by (intros []; constructor; reflexivity).
  assert (Keep : forall d : ident * globdef Clight.fundef type,
            match_ident_globdef (fun _ fd fd' => fundef_rel fd fd') eq ctx d d /\
            match_ident_globdef (fun _ fd' fd => fundef_rel fd fd') eq ctx' d d).
  { intros [id [fd | v]]; split; split; try reflexivity; simpl.
    - eapply match_globdef_fun; [apply linkorder_refl | apply Same].
    - eapply match_globdef_fun; [apply linkorder_refl | apply Same].
    - constructor. apply Var.
    - constructor. apply Var. }
  induction l as [| d rest IH]; simpl; intros defs D.
  - inv D. split; constructor.
  - destruct (split_globdef S which d) as [d' |] eqn:Dd; [| discriminate].
    destruct (split_globdefs S which rest) as [rest' |] eqn:Dr; [| discriminate].
    inv D. destruct (IH _ eq_refl) as (A & B).
    assert (Here :
      match_ident_globdef (fun _ fd fd' => fundef_rel fd fd') eq ctx d d' /\
      match_ident_globdef (fun _ fd' fd => fundef_rel fd fd') eq ctx' d' d).
    { destruct d as [id [[f | ef targs tres cc] | v]]; simpl in Dd.
      - destruct (existsb (Pos.eqb id) which).
        + destruct (split_function S f) as [f' |] eqn:Sf; [| discriminate].
          inv Dd. split; split; try reflexivity; simpl;
            (eapply match_globdef_fun; [apply linkorder_refl |]);
            apply (fdr_internal true); exact Sf.
        + inv Dd. apply Keep.
      - inv Dd. apply Keep.
      - inv Dd. apply Keep. }
    destruct Here. split; constructor; assumption.
Qed.

(** If the split program never goes wrong, and every memory it reaches
    is within the reach of a pointer, then whatever the program as
    written does, the split program does. *)
Theorem copies_split_behaviour which p tp :
  split_program S which p = Some tp ->
  never_goes_wrong tp ->
  (forall s, reachable tp s -> within_reach (mem_of s)) ->
  forall beh,
  program_behaves (semantics2 p) beh -> program_behaves (semantics2 tp) beh.
Proof.
  unfold split_program. intros H N W.
  destruct (shape_ok S (prog_comp_env p)) eqn:Shape; [| discriminate].
  destruct (split_globdefs S which (prog_defs p)) as [defs |] eqn:D;
    [| discriminate].
  inv H.
  set (tp := {| prog_defs := defs; prog_public := prog_public p;
                prog_main := prog_main p; prog_types := prog_types p;
                prog_comp_env := prog_comp_env p;
                prog_comp_env_eq := prog_comp_env_eq p |}) in *.
  destruct (split_globdefs_rel which (program_of_program p)
              (program_of_program tp) _ _ D) as (A & B).
  assert (MP : match_program_gen (fun _ fd fd' => fundef_rel fd fd') eq
                 (program_of_program p) p tp)
    by (split; [exact A | split; reflexivity]).
  assert (MP' : match_program_gen (fun _ fd' fd => fundef_rel fd fd') eq
                  (program_of_program tp) tp p)
    by (split; [exact B | split; reflexivity]).
  apply backward_simulation_same_safe_behavior; [| exact N].
  apply split_backward.
  - reflexivity.
  - intros id. exact (Genv.find_symbol_match MP id).
  - exact (Genv.senv_match MP).
  - intros v fd F.
    destruct (Genv.find_funct_match MP _ F) as (cu & fd' & F' & R & _). eauto.
  - intros v fd' F.
    destruct (Genv.find_funct_match MP' _ F) as (cu & fd & F' & R & _). eauto.
  - exact Shape.
  - exact W.
  - reflexivity.
  - intros m. apply (Genv.init_mem_match MP).
  - intros m. apply (Genv.init_mem_match MP').
Qed.

(** And then the program as written never goes wrong. *)
Theorem copies_split which p tp :
  split_program S which p = Some tp ->
  never_goes_wrong tp ->
  (forall s, reachable tp s -> within_reach (mem_of s)) ->
  never_goes_wrong p.
Proof.
  intros H N W beh B. apply N. eapply copies_split_behaviour; eassumption.
Qed.

(** The same, with the premise about memory had from a check on the
    split program and a hypothesis about outside functions: see
    [Reach.v]. *)
Theorem copies_split_checked which p tp :
  split_program S which p = Some tp ->
  never_goes_wrong tp ->
  variables_within_reach tp = true ->
  outside_calls_within_reach ->
  never_goes_wrong p /\
  forall beh,
  program_behaves (semantics2 p) beh -> program_behaves (semantics2 tp) beh.
Proof.
  intros H N V O.
  assert (W : forall s, reachable tp s -> within_reach (mem_of s))
    by (apply reachable_within_reach; assumption).
  split.
  - eapply copies_split; eassumption.
  - eapply copies_split_behaviour; eassumption.
Qed.

End SOUND.
