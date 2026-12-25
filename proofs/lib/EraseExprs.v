(** * Erasing the ticks: expressions, loads and stores

    Part of the proof that erasing the ticks keeps behavior.  See
    [EraseGlobals.v].

    An expression that names neither the counter nor the tick's temporary
    has matching values in the two programs, under an injection that
    leaves the counter out.  So have what it loads and what it stores.

    - [env_erased], [temps_erased]: local variables and temporaries of
      the two programs.  The tick's own temporary is left out.
    - [clean]: an expression that names neither.
    - [expr_erased], [lvalue_erased], [exprlist_erased]: evaluation.
    - [assign_loc_erased]: a store.

    Needs CompCert only. *)

From compcert Require Import Coqlib Maps Integers Floats AST Ctypes Cop Values
  Memory Events Globalenvs Clight.
From Stdlib Require Import List Lia.
From fvzlib.proofs.lib Require Import Ticks TickStatements.
From fvzlib.proofs.lib Require Import EraseGlobals.
Import ListNotations.

(** Local variables: the same names and types, in blocks that are mapped. *)
Definition env_erased (j : meminj) (e te : env) : Prop :=
  forall id,
    match e ! id with
    | Some (b, ty) => exists b', te ! id = Some (b', ty) /\ j b = Some (b', 0)
    | None => te ! id = None
    end.

(** Temporaries: every one but the tick's own has a matching value. *)
Definition temps_erased (j : meminj) (le tle : temp_env) : Prop :=
  forall id v, id <> _fvz_t -> le ! id = Some v ->
               exists v', tle ! id = Some v' /\ Val.inject j v v'.

(** An expression that names neither the counter nor the tick's temporary. *)
Definition clean (a : expr) : Prop :=
  expr_uses _fvz_ticks a = false /\ expr_uses _fvz_t a = false.

Lemma clean_binop op a1 a2 ty :
  clean (Ebinop op a1 a2 ty) -> clean a1 /\ clean a2.
Proof.
  intros [A B]. simpl in A, B.
  apply orb_false_elim in A. apply orb_false_elim in B. unfold clean. tauto.
Qed.

Section EXPR.

Variable budget : int64.
Variable p : Clight.program.

Let tp : Clight.program := instrument_program budget p.
Let ge : genv := Clight.globalenv tp.
Let oge : genv := Clight.globalenv p.

Variables (j : meminj) (e te : env) (le tle : temp_env) (m m' : mem).
Hypothesis Kj : globals_kept budget p j.
Hypothesis Hm : Mem.inject j m m'.
Hypothesis He : env_erased j e te.
Hypothesis Hle : temps_erased j le tle.

Lemma deref_loc_erased ty b ofs bf v b' ofs' :
  deref_loc ty m b ofs bf v -> Val.inject j (Vptr b ofs) (Vptr b' ofs') ->
  exists v', deref_loc ty m' b' ofs' bf v' /\ Val.inject j v v'.
Proof.
  intros D Hp. inv D.
  - match goal with L : Mem.loadv _ _ _ = Some _ |- _ =>
      destruct (Mem.loadv_inject _ _ _ _ _ _ _ Hm L Hp) as (v' & L' & I) end.
    exists v'. split; [eapply deref_loc_value; eauto | exact I].
  - exists (Vptr b' ofs'). split; [apply deref_loc_reference; auto | exact Hp].
  - exists (Vptr b' ofs'). split; [apply deref_loc_copy; auto | exact Hp].
  - match goal with B : load_bitfield _ _ _ _ _ _ _ _ |- _ => inv B end.
    match goal with L : Mem.loadv _ _ _ = Some _ |- _ =>
      destruct (Mem.loadv_inject _ _ _ _ _ _ _ Hm L Hp) as (v' & L' & I) end.
    inv I. eexists. split; [| constructor].
    apply deref_loc_bitfield. econstructor; eauto.
Qed.

Lemma exprs_erased :
  (forall a v, eval_expr ge e le m a v -> clean a ->
     exists v', eval_expr oge te tle m' a v' /\ Val.inject j v v') /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf -> clean a ->
     exists b' ofs', eval_lvalue oge te tle m' a b' ofs' bf /\
                     Val.inject j (Vptr b ofs) (Vptr b' ofs')).
Proof.
  apply eval_expr_lvalue_ind.
  - intros. eexists. split; constructor.
  - intros. eexists. split; constructor.
  - intros. eexists. split; constructor.
  - intros. eexists. split; constructor.
  - intros id ty v H [_ C].
    change (Pos.eqb id _fvz_t = false) in C. apply Pos.eqb_neq in C.
    destruct (Hle id v C H) as (v' & T & I).
    exists v'. split; [constructor; exact T | exact I].
  - intros a ty loc ofs _ IH C. destruct (IH C) as (b' & ofs' & E & I).
    exists (Vptr b' ofs'). split; [constructor; exact E | exact I].
  - intros op a ty v1 v _ IH S C. destruct (IH C) as (v1' & E & I).
    destruct (sem_unary_operation_inject _ _ _ _ _ _ _ _ S I Hm)
      as (v' & S' & I').
    exists v'. split; [econstructor; eauto | exact I'].
  - intros op a1 a2 ty v1 v2 v _ IH1 _ IH2 S C.
    destruct (clean_binop _ _ _ _ C) as [C1 C2].
    destruct (IH1 C1) as (v1' & E1 & I1). destruct (IH2 C2) as (v2' & E2 & I2).
    destruct (sem_binary_operation_inject _ _ _ _ _ _ _ _ _ _ _ _ S I1 I2 Hm)
      as (v' & S' & I').
    exists v'. split; [econstructor; eauto | exact I'].
  - intros a ty v1 v _ IH S C. destruct (IH C) as (v1' & E & I).
    destruct (sem_cast_inject _ _ _ _ _ _ _ _ S I Hm) as (v' & S' & I').
    exists v'. split; [econstructor; eauto | exact I'].
  - intros ty1 ty C. eexists. split; [apply eval_Esizeof |].
    unfold Vptrofs. destruct Archi.ptr64; constructor.
  - intros ty1 ty C. eexists. split; [apply eval_Ealignof |].
    unfold Vptrofs. destruct Archi.ptr64; constructor.
  - intros a loc ofs bf v _ IH D C. destruct (IH C) as (b' & ofs' & E & I).
    destruct (deref_loc_erased _ _ _ _ _ _ _ D I) as (v' & D' & I').
    exists v'. split; [eapply eval_Elvalue; eauto | exact I'].
  - intros id l ty H C. pose proof (He id) as X. rewrite H in X.
    destruct X as (b' & T & J).
    exists b', Ptrofs.zero. split; [apply eval_Evar_local; exact T |].
    eapply Val.inject_ptr; [exact J | symmetry; apply Ptrofs.add_zero].
  - intros id l ty H S [C _].
    change (Pos.eqb id _fvz_ticks = false) in C. apply Pos.eqb_neq in C.
    destruct (gk_symbol _ _ _ Kj id l C S) as (b' & S' & J).
    pose proof (He id) as X. rewrite H in X.
    exists b', Ptrofs.zero. split; [apply eval_Evar_global; assumption |].
    eapply Val.inject_ptr; [exact J | symmetry; apply Ptrofs.add_zero].
  - intros a ty l ofs _ IH C. destruct (IH C) as (v' & E & I). inv I.
    eexists _, _. split; [apply eval_Ederef; exact E | econstructor; eauto].
  - intros a i ty l ofs id co att delta bf _ IH Ht Hco Hf C.
    destruct (IH C) as (v' & E & I).
    pose proof (Val.offset_ptr_inject j _ _ (Ptrofs.repr delta) I) as I2.
    inv I. simpl in I2.
    eexists _, _. split; [eapply eval_Efield_struct; eauto | exact I2].
  - intros a i ty l ofs id co att delta bf _ IH Ht Hco Hf C.
    destruct (IH C) as (v' & E & I).
    pose proof (Val.offset_ptr_inject j _ _ (Ptrofs.repr delta) I) as I2.
    inv I. simpl in I2.
    eexists _, _. split; [eapply eval_Efield_union; eauto | exact I2].
Qed.

Lemma expr_erased a v :
  eval_expr ge e le m a v -> clean a ->
  exists v', eval_expr oge te tle m' a v' /\ Val.inject j v v'.
Proof. exact (proj1 exprs_erased a v). Qed.

Lemma lvalue_erased a b ofs bf :
  eval_lvalue ge e le m a b ofs bf -> clean a ->
  exists b' ofs', eval_lvalue oge te tle m' a b' ofs' bf /\
                  Val.inject j (Vptr b ofs) (Vptr b' ofs').
Proof. exact (proj2 exprs_erased a b ofs bf). Qed.

Lemma exprlist_erased al tys vs :
  eval_exprlist ge e le m al tys vs -> Forall clean al ->
  exists vs', eval_exprlist oge te tle m' al tys vs' /\
              Val.inject_list j vs vs'.
Proof.
  induction 1; intros C.
  - exists nil. split; constructor.
  - apply Forall_cons_iff in C. destruct C as [Ca Cl].
    destruct (expr_erased _ _ H Ca) as (v1' & E & I).
    destruct (sem_cast_inject _ _ _ _ _ _ _ _ H0 I Hm) as (v2' & S & I2).
    destruct (IHeval_exprlist Cl) as (vs' & El & Il).
    exists (v2' :: vs'). split; [econstructor; eauto | constructor; auto].
Qed.

(** ** Stores *)

Lemma copy_erased ce ty bs os bs' ds b ofs b' dd bytes m2 :
  j bs = Some (bs', ds) -> j b = Some (b', dd) ->
  access_mode ty = By_copy ->
  (sizeof ce ty > 0 -> (alignof_blockcopy ce ty | Ptrofs.unsigned os)) ->
  (sizeof ce ty > 0 -> (alignof_blockcopy ce ty | Ptrofs.unsigned ofs)) ->
  bs <> b \/ Ptrofs.unsigned os = Ptrofs.unsigned ofs
          \/ Ptrofs.unsigned os + sizeof ce ty <= Ptrofs.unsigned ofs
          \/ Ptrofs.unsigned ofs + sizeof ce ty <= Ptrofs.unsigned os ->
  Mem.loadbytes m bs (Ptrofs.unsigned os) (sizeof ce ty) = Some bytes ->
  Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = Some m2 ->
  exists m2',
    assign_loc ce ty m' b' (Ptrofs.add ofs (Ptrofs.repr dd)) Full
      (Vptr bs' (Ptrofs.add os (Ptrofs.repr ds))) m2' /\
    Mem.inject j m2 m2'.
Proof.
  intros Js Jd Hacc Als Ald Hdisj LB SB.
  destruct (zeq (sizeof ce ty) 0) as [Z | NZ].
  - assert (bytes = nil).
    { rewrite Z in LB. rewrite Mem.loadbytes_empty in LB by lia. congruence. }
    subst bytes.
    destruct (Mem.range_perm_storebytes m' b'
                (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr dd))) nil)
      as (m2' & SB').
    { intros x Hx. simpl in Hx. lia. }
    exists m2'. split.
    + eapply assign_loc_copy with (bytes := nil).
      * exact Hacc.
      * intros. lia.
      * intros. lia.
      * right. rewrite Z. lia.
      * rewrite Z. apply Mem.loadbytes_empty. lia.
      * exact SB'.
    + eapply Mem.storebytes_empty_inject; eauto.
  - assert (Pos : sizeof ce ty > 0) by (pose proof (sizeof_pos ce ty); lia).
    pose proof (Mem.loadbytes_length _ _ _ _ _ LB) as Len.
    assert (Rs : Mem.range_perm m bs (Ptrofs.unsigned os)
                   (Ptrofs.unsigned os + sizeof ce ty) Cur Nonempty).
    { eapply Mem.range_perm_implies;
        [eapply Mem.loadbytes_range_perm; eauto | constructor]. }
    assert (Rd : Mem.range_perm m b (Ptrofs.unsigned ofs)
                   (Ptrofs.unsigned ofs + sizeof ce ty) Cur Nonempty).
    { replace (sizeof ce ty) with (Z.of_nat (length bytes))
        by (rewrite Len; apply Z2Nat.id; lia).
      eapply Mem.range_perm_implies;
        [eapply Mem.storebytes_range_perm; eauto | constructor]. }
    assert (Es : Ptrofs.unsigned (Ptrofs.add os (Ptrofs.repr ds))
                 = Ptrofs.unsigned os + ds).
    { eapply Mem.address_inject; [exact Hm | apply Rs; lia | exact Js]. }
    assert (Ed : Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr dd))
                 = Ptrofs.unsigned ofs + dd).
    { eapply Mem.address_inject; [exact Hm | apply Rd; lia | exact Jd]. }
    destruct (Mem.loadbytes_inject _ _ _ _ _ _ _ _ _ Hm LB Js)
      as (bytes' & LB' & Ib).
    destruct (Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ Hm SB Jd Ib)
      as (m2' & SB' & I).
    exists m2'. split; [| exact I].
    eapply assign_loc_copy with (bytes := bytes'); rewrite ?Es, ?Ed.
    + exact Hacc.
    + intros _.
      eapply Mem.aligned_area_inject with (ofs := Ptrofs.unsigned os);
        [exact Hm | apply alignof_blockcopy_1248 | exact Pos
         | apply sizeof_alignof_blockcopy_compat | exact Rs | auto | exact Js].
    + intros _.
      eapply Mem.aligned_area_inject with (ofs := Ptrofs.unsigned ofs);
        [exact Hm | apply alignof_blockcopy_1248 | exact Pos
         | apply sizeof_alignof_blockcopy_compat | exact Rd | auto | exact Jd].
    + eapply Mem.disjoint_or_equal_inject with (m := m);
        [exact Hm | exact Js | exact Jd
         | apply Mem.range_perm_max with Cur; exact Rs
         | apply Mem.range_perm_max with Cur; exact Rd | exact Pos | exact Hdisj].
    + exact LB'.
    + exact SB'.
Qed.

Lemma assign_loc_erased ty b ofs bf v m2 b' ofs' v' :
  assign_loc ge ty m b ofs bf v m2 ->
  Val.inject j (Vptr b ofs) (Vptr b' ofs') -> Val.inject j v v' ->
  exists m2', assign_loc oge ty m' b' ofs' bf v' m2' /\ Mem.inject j m2 m2'.
Proof.
  intros A Hp Hv. inv A.
  - match goal with S : Mem.storev _ _ _ _ = Some _ |- _ =>
      destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ Hm S Hp Hv)
        as (m2' & S' & I) end.
    exists m2'. split; [eapply assign_loc_value; eauto | exact I].
  - inv Hp. inv Hv. eapply copy_erased; eauto.
  - match goal with B : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv B end.
    inv Hv.
    match goal with L : Mem.loadv _ _ _ = Some _ |- _ =>
      destruct (Mem.loadv_inject _ _ _ _ _ _ _ Hm L Hp) as (c' & L' & Ic) end.
    inv Ic.
    match goal with S : Mem.storev _ _ _ _ = Some _ |- _ =>
      destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ Hm S Hp
                  (Val.inject_int _ _)) as (m2' & S' & I) end.
    exists m2'. split; [| exact I].
    eapply assign_loc_bitfield. econstructor; eauto.
Qed.

End EXPR.

Lemma storev_nextblock chunk m0 a v m1 :
  Mem.storev chunk m0 a v = Some m1 -> Mem.nextblock m1 = Mem.nextblock m0.
Proof.
  destruct a; simpl; try discriminate.
  destruct zle; [| discriminate]. apply Mem.nextblock_store.
Qed.

Lemma assign_loc_nextblock ce ty m0 b ofs bf v m1 :
  assign_loc ce ty m0 b ofs bf v m1 -> Mem.nextblock m1 = Mem.nextblock m0.
Proof.
  intros A. inv A.
  - eapply storev_nextblock; eauto.
  - eapply Mem.nextblock_storebytes; eauto.
  - match goal with B : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv B end.
    eapply storev_nextblock; eauto.
Qed.
