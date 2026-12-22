(** * The split has steps where the copy has none, a second way

    [Overlap.v] has one state from which a copy of a structure has no
    step and its split runs: the destination overlaps the source in
    part.  This file has another, with no overlap.

    A pointer holds an offset below [Ptrofs.modulus], and the address of
    a field is computed in that arithmetic.  CompCert's memory has no
    such bound.  Where a structure starts two bytes before the modulus,
    its third field is at an offset that wraps round to 0.  The split
    reads that field at 0.  The copy reads four bytes on from where the
    structure starts, past the modulus, and there are none.

    - [wrapped_copy_is_stuck]: from such a state the function [copy] of
      [overlap.c] has no step.
    - [wrapped_split_runs]: its split runs to its end.
    - [such_a_wrapped_state]: there is such a state.

    The block in it has as many bytes as a pointer can address.  No
    program compiled for a real machine has one.  But Clight's semantics
    allows it, and a theorem about all programs has to rule it out:
    [proofs/lib/Reach.v] does, by a premise.

    Needs CompCert only. *)

From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Clight Maps Clightdefs Errors.
From Stdlib Require Import List ZArith Lia.
Require Import Split.
Require Import overlap_clight Overlap.
Import ListNotations.
Local Open Scope Z_scope.

Definition top : Z := Ptrofs.modulus - 2.

(** The source is in a block of [Ptrofs.modulus] bytes, two bytes before
    its end.  The destination is another block, of four bytes. *)
Definition wrapped (m : mem) (b bd : block) : Prop :=
  (exists i, Mem.load Mint8unsigned m b top = Some (Vint i)) /\
  (exists i, Mem.load Mint8unsigned m b (top + 1) = Some (Vint i)) /\
  (exists i, Mem.load Mint16unsigned m b 0 = Some (Vint i)) /\
  (forall k p, ~ Mem.perm m b Ptrofs.modulus k p) /\
  Mem.range_perm m bd 0 4 Cur Writable /\
  bd <> b.

Definition wrapped_temps (b bd : block) : temp_env :=
  PTree.set _p (Vptr bd Ptrofs.zero)
    (PTree.set _q (Vptr b (Ptrofs.repr top)) (PTree.empty val)).

Lemma big_access m0 b chunk ofs :
  Mem.alloc Mem.empty 0 Ptrofs.modulus = (m0, b) ->
  0 <= ofs -> ofs + size_chunk chunk <= Ptrofs.modulus ->
  (align_chunk chunk | ofs) ->
  Mem.valid_access m0 chunk b ofs Writable.
Proof.
  intros A L H D.
  apply Mem.valid_access_implies with Freeable; [| constructor].
  eapply Mem.valid_access_alloc_same; eauto.
Qed.

Theorem such_a_wrapped_state : exists m b bd, wrapped m b bd.
Proof.
  assert (M : Ptrofs.modulus = 18446744073709551616) by reflexivity.
  destruct (Mem.alloc Mem.empty 0 Ptrofs.modulus) as [m0 b] eqn:A.
  destruct (Mem.alloc m0 0 4) as [m1 bd] eqn:A1.
  assert (Nb : bd <> b).
  { intros E. subst bd. eapply Mem.fresh_block_alloc; [exact A1 |].
    eapply Mem.valid_new_block. exact A. }
  assert (V0 : Mem.valid_access m1 Mint8unsigned b top Writable).
  { eapply Mem.valid_access_alloc_other; [exact A1 |].
    apply (big_access _ _ _ _ A);
      [ unfold top; lia
      | unfold top; change (size_chunk Mint8unsigned) with 1; lia
      | apply Z.divide_1_l ]. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr 1)) V0) as [m2 S2].
  assert (V1 : Mem.valid_access m2 Mint8unsigned b (top + 1) Writable).
  { eapply Mem.store_valid_access_1; [exact S2 |].
    eapply Mem.valid_access_alloc_other; [exact A1 |].
    apply (big_access _ _ _ _ A);
      [ unfold top; lia
      | unfold top; change (size_chunk Mint8unsigned) with 1; lia
      | apply Z.divide_1_l ]. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr 2)) V1) as [m3 S3].
  assert (V2 : Mem.valid_access m3 Mint16unsigned b 0 Writable).
  { eapply Mem.store_valid_access_1; [exact S3 |].
    eapply Mem.store_valid_access_1; [exact S2 |].
    eapply Mem.valid_access_alloc_other; [exact A1 |].
    apply (big_access _ _ _ _ A);
      [ lia | change (size_chunk Mint16unsigned) with 2; lia
      | apply Z.divide_0_r ]. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr 7)) V2) as [m4 S4].
  exists m4, b, bd. repeat split.
  - eexists.
    erewrite Mem.load_store_other
      by (eauto; right; right; unfold top;
          change (size_chunk Mint16unsigned) with 2; lia).
    erewrite Mem.load_store_other
      by (eauto; right; left; unfold top;
          change (size_chunk Mint8unsigned) with 1; lia).
    erewrite Mem.load_store_same by eauto. reflexivity.
  - eexists.
    erewrite Mem.load_store_other
      by (eauto; right; right; unfold top;
          change (size_chunk Mint16unsigned) with 2; lia).
    erewrite Mem.load_store_same by eauto. reflexivity.
  - eexists. erewrite Mem.load_store_same by eauto. reflexivity.
  - intros k p P.
    eapply Mem.perm_store_2 in P; [| exact S4].
    eapply Mem.perm_store_2 in P; [| exact S3].
    eapply Mem.perm_store_2 in P; [| exact S2].
    eapply Mem.perm_alloc_4 in P; [| exact A1 | intros E; apply Nb; auto].
    pose proof (Mem.perm_alloc_3 _ _ _ _ _ A _ _ _ P). lia.
  - intros ofs R.
    eapply Mem.perm_store_1; [exact S4 |].
    eapply Mem.perm_store_1; [exact S3 |].
    eapply Mem.perm_store_1; [exact S2 |].
    apply Mem.perm_implies with Freeable; [| constructor].
    eapply Mem.perm_alloc_2; eauto.
  - exact Nb.
Qed.

(** ** The copy is stuck *)

Theorem wrapped_copy_is_stuck m b bd :
  wrapped m b bd ->
  forall t s',
  ~ step2 ge (State f_copy (fn_body f_copy) Kstop empty_env
                (wrapped_temps b bd) m) t s'.
Proof.
  intros (_ & _ & _ & No & _ & _) t s' H. simpl in H. inv H.
  repeat match goal with
  | X : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv X
  | X : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv X
  | X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X
  | X : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv X
  end.
  repeat match goal with
  | X : (wrapped_temps _ _) ! _ = Some _ |- _ => vm_compute in X; inv X
  end.
  match goal with
  | D : deref_loc _ _ _ _ _ _ |- _ => inv D; try discriminate
  end.
  match goal with
  | C : sem_cast _ _ _ _ = Some _ |- _ =>
      unfold sem_cast in C; simpl in C;
      destruct (ident_eq _code _code); [inv C | contradiction]
  end.
  match goal with
  | A : assign_loc _ _ _ _ _ _ _ _ |- _ => inv A; [discriminate |]
  end.
  match goal with
  | X : Mem.loadbytes _ _ _ _ = Some _ |- _ =>
      apply Mem.loadbytes_range_perm in X;
      apply (No Cur Readable); apply X
  end.
  split; [vm_compute; discriminate | vm_compute; reflexivity].
Qed.

(** ** The split runs *)

Lemma loadv_at chunk m b o z v :
  Ptrofs.unsigned o = z -> z + size_chunk chunk <= Ptrofs.modulus ->
  Mem.load chunk m b z = Some v -> Mem.loadv chunk m (Vptr b o) = Some v.
Proof.
  intros <- L H. simpl.
  destruct (zle (Ptrofs.unsigned o + size_chunk chunk) Ptrofs.modulus);
    [exact H | lia].
Qed.

Lemma storev_at chunk m b o z v m' :
  Ptrofs.unsigned o = z -> z + size_chunk chunk <= Ptrofs.modulus ->
  Mem.store chunk m b z v = Some m' ->
  Mem.storev chunk m (Vptr b o) v = Some m'.
Proof.
  intros <- L H. simpl.
  destruct (zle (Ptrofs.unsigned o + size_chunk chunk) Ptrofs.modulus);
    [exact H | lia].
Qed.

Lemma four_writable m b ofs chunk :
  Mem.range_perm m b 0 4 Cur Writable ->
  0 <= ofs -> ofs + size_chunk chunk <= 4 -> (align_chunk chunk | ofs) ->
  Mem.valid_access m chunk b ofs Writable.
Proof. intros P L H D. split; [| exact D]. intros o R. apply P. lia. Qed.

Lemma four_still chunk m b0 ofs v m' b :
  Mem.store chunk m b0 ofs v = Some m' ->
  Mem.range_perm m b 0 4 Cur Writable -> Mem.range_perm m' b 0 4 Cur Writable.
Proof. intros S P o R. eapply Mem.perm_store_1; eauto. Qed.

Theorem wrapped_split_runs m b bd :
  wrapped m b bd ->
  exists le' m',
    star step2 ge
      (State f_split (fn_body f_split) Kstop empty_env (wrapped_temps b bd) m)
      E0 (State f_split Sskip Kstop empty_env le' m').
Proof.
  intros ((i1 & L1) & (i2 & L2) & (i3 & L3) & _ & P & _).
  assert (M : Ptrofs.modulus = 18446744073709551616) by reflexivity.
  assert (C : exists co,
            (genv_cenv ge) ! _code = Some co /\
            field_offset ge _op (co_members co) = OK (0, Full) /\
            field_offset ge _bits (co_members co) = OK (1, Full) /\
            field_offset ge _val (co_members co) = OK (2, Full))
    by (eexists; repeat split; reflexivity).
  destruct C as (co & Hco & Fop & Fbits & Fval).
  (* where the three fields of the source are: the third has wrapped *)
  assert (Q0 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr top) (Ptrofs.repr 0)) = top)
    by (vm_compute; reflexivity).
  assert (Q1 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr top) (Ptrofs.repr 1)) = top + 1)
    by (vm_compute; reflexivity).
  assert (Q2 : Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr top) (Ptrofs.repr 2)) = 0)
    by (vm_compute; reflexivity).
  assert (D0 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0)) = 0)
    by (vm_compute; reflexivity).
  assert (D1 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 1)) = 1)
    by (vm_compute; reflexivity).
  assert (D2 : Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr 2)) = 2)
    by (vm_compute; reflexivity).
  set (v1 := Vint (cast_int_int I8 Unsigned i1)).
  set (v2 := Vint (cast_int_int I8 Unsigned i2)).
  set (v3 := Vint (cast_int_int I16 Unsigned i3)).
  destruct (Mem.valid_access_store m Mint8unsigned bd 0 v1) as [ma Sa].
  { apply four_writable; auto; simpl; try lia. apply Z.divide_0_r. }
  pose proof (four_still _ _ _ _ _ _ _ Sa P) as Pa.
  destruct (Mem.valid_access_store ma Mint8unsigned bd 1 v2) as [mb Sb].
  { apply four_writable; auto; simpl; try lia. apply Z.divide_1_l. }
  pose proof (four_still _ _ _ _ _ _ _ Sb Pa) as Pb.
  destruct (Mem.valid_access_store mb Mint16unsigned bd 2 v3) as [mc Sc].
  { apply four_writable; auto; simpl; try lia. exists 1. reflexivity. }
  rewrite split_body.
  set (le1 := PTree.set _t_op (Vint i1) (wrapped_temps b bd)).
  set (le2 := PTree.set _t_bits (Vint i2) le1).
  set (le3 := PTree.set _t_val (Vint i3) le2).
  exists le3, mc.
  eapply then_star.
  { apply load_step with (v := Vint i1).
    eapply eval_Elvalue.
    - eapply field_place; [reflexivity | exact Hco | exact Fop].
    - eapply deref_loc_value; [reflexivity |].
      eapply loadv_at; [exact Q0 | unfold top; change (size_chunk Mint8unsigned) with 1; lia | exact L1]. }
  eapply then_star.
  { apply load_step with (v := Vint i2).
    eapply eval_Elvalue.
    - eapply field_place; [reflexivity | exact Hco | exact Fbits].
    - eapply deref_loc_value; [reflexivity |].
      eapply loadv_at; [exact Q1 | unfold top; change (size_chunk Mint8unsigned) with 1; lia | exact L2]. }
  eapply then_star.
  { apply load_step with (v := Vint i3).
    eapply eval_Elvalue.
    - eapply field_place; [reflexivity | exact Hco | exact Fval].
    - eapply deref_loc_value; [reflexivity |].
      eapply loadv_at;
        [exact Q2 | change (size_chunk Mint16unsigned) with 2; lia | exact L3]. }
  eapply then_star.
  { eapply store_step with (v := v1) (m' := ma).
    - eapply field_place; [reflexivity | exact Hco | exact Fop].
    - apply eval_Etempvar. reflexivity.
    - reflexivity.
    - eapply assign_loc_value; [reflexivity |].
      eapply storev_at;
        [exact D0 | change (size_chunk Mint8unsigned) with 1; lia | exact Sa]. }
  eapply then_star.
  { eapply store_step with (v := v2) (m' := mb).
    - eapply field_place; [reflexivity | exact Hco | exact Fbits].
    - apply eval_Etempvar. reflexivity.
    - reflexivity.
    - eapply assign_loc_value; [reflexivity |].
      eapply storev_at;
        [exact D1 | change (size_chunk Mint8unsigned) with 1; lia | exact Sb]. }
  apply star_one.
  eapply step_assign with (v := v3) (m' := mc).
  - eapply field_place; [reflexivity | exact Hco | exact Fval].
  - apply eval_Etempvar. reflexivity.
  - reflexivity.
  - eapply assign_loc_value; [reflexivity |].
    eapply storev_at;
      [exact D2 | change (size_chunk Mint16unsigned) with 2; lia | exact Sc].
Qed.
