(** * The split has steps where the copy has none

    [../structcopies/Split.v] replaces a statement that copies a
    structure by loads of its fields and stores of them.  Milestone 3
    asks for a proof that the split keeps behaviour wherever the split
    function does not get stuck.

    This file is the smallest example against that, as stated.

    - [copy_needs_apart]: in CompCert's semantics a copy of a structure
      has a step only if source and destination are in different blocks,
      or at the same place, or do not overlap.
    - [copy_is_stuck]: from a state in which the destination is two
      bytes after the source, the function [copy] of [overlap.c] has no
      step.
    - [split_runs]: from the same state the same function, split, runs
      to its end.
    - [such_a_state]: there is such a state.

    So a program can be stuck as written and run once it is split, and
    "the split program never goes wrong" does not give "the program as
    written never goes wrong".  A condition is missing: that no copy is
    onto a place that overlaps its source in part.

    The split is the one of [../structcopies], applied to [copy] by the
    function that is applied to [inflate].  Its three side conditions
    hold here as they do there.

    What this does not show.  It is one state and not a whole program:
    that state is not shown to be reached by an execution from [main].
    CompCert's interpreter does run the whole of [overlap.c], and the
    Makefile checks what it says, but that is CompCert C and a test, not
    Clight and a proof.  And nothing here is about zlib: whether any of
    its eighteen copies can overlap is in [Shapes.v] and the README.

    Needs CompCert only. *)

From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Clight Maps Clightdefs Errors.
From Stdlib Require Import List ZArith.
Require Import Split.
Require Import overlap_clight.
Import ListNotations.
Local Open Scope Z_scope.

(** ** What CompCert asks of a copy *)

Lemma copy_needs_apart ce ty m b ofs b' ofs' m' :
  access_mode ty = By_copy ->
  assign_loc ce ty m b ofs Full (Vptr b' ofs') m' ->
  b' <> b \/ Ptrofs.unsigned ofs' = Ptrofs.unsigned ofs
  \/ Ptrofs.unsigned ofs' + sizeof ce ty <= Ptrofs.unsigned ofs
  \/ Ptrofs.unsigned ofs + sizeof ce ty <= Ptrofs.unsigned ofs'.
Proof. intros A H. inv H; [congruence | assumption]. Qed.

(** ** The function, and its split *)

Definition tcode : type := Tstruct _code noattr.

Definition _t_op : ident := 1%positive.
Definition _t_bits : ident := 2%positive.
Definition _t_val : ident := 3%positive.

Definition carriers : list carrier :=
  [(_op, tuchar, _t_op); (_bits, tuchar, _t_bits); (_val, tushort, _t_val)].

Definition f_split : function := split_function _code carriers f_copy.

(** The side conditions of the split, as [../structcopies] checks them
    for zlib's three functions. *)
Example side_conditions :
  (temps_fresh carriers f_copy,
   option_map (fun ms => carriers_match ms carriers)
              (members_of _code composites),
   option_map (no_padding (prog_comp_env prog) _code)
              (members_of _code composites),
   sizeof (prog_comp_env prog) tcode)
  = (true, Some true, Some true, 4).
Proof. vm_compute. reflexivity. Qed.

Definition from (x : ident) : expr := Ederef (Etempvar x (tptr tcode)) tcode.

(** One statement becomes six: three loads, then three stores. *)
Example split_body :
  fn_body f_split =
  Ssequence (Sset _t_op (Efield (from _q) _op tuchar))
  (Ssequence (Sset _t_bits (Efield (from _q) _bits tuchar))
  (Ssequence (Sset _t_val (Efield (from _q) _val tushort))
  (Ssequence (Sassign (Efield (from _p) _op tuchar) (Etempvar _t_op tuchar))
  (Ssequence (Sassign (Efield (from _p) _bits tuchar) (Etempvar _t_bits tuchar))
             (Sassign (Efield (from _p) _val tushort) (Etempvar _t_val tushort)))))).
Proof. reflexivity. Qed.

(** ** The state

    One block of six bytes.  The source is at its start and the
    destination two bytes on, so the two structures share two bytes.
    The source holds defined values, and the six bytes can be written. *)

Definition ge : genv := globalenv prog.

Definition ready (m : mem) (b : block) : Prop :=
  (exists i, Mem.load Mint8unsigned m b 0 = Some (Vint i)) /\
  (exists i, Mem.load Mint8unsigned m b 1 = Some (Vint i)) /\
  (exists i, Mem.load Mint16unsigned m b 2 = Some (Vint i)) /\
  Mem.range_perm m b 0 6 Cur Writable.

Definition temps (b : block) : temp_env :=
  PTree.set _p (Vptr b (Ptrofs.repr 2))
    (PTree.set _q (Vptr b Ptrofs.zero) (PTree.empty val)).

Lemma fresh_access m0 b chunk ofs :
  Mem.alloc Mem.empty 0 6 = (m0, b) ->
  0 <= ofs -> ofs + size_chunk chunk <= 6 -> (align_chunk chunk | ofs) ->
  Mem.valid_access m0 chunk b ofs Writable.
Proof.
  intros A L H D.
  apply Mem.valid_access_implies with Freeable; [| constructor].
  eapply Mem.valid_access_alloc_same; eauto.
Qed.

Theorem such_a_state : exists m b, ready m b.
Proof.
  destruct (Mem.alloc Mem.empty 0 6) as [m0 b] eqn:A.
  assert (V0 : Mem.valid_access m0 Mint8unsigned b 0 Writable)
    by (apply fresh_access; auto; simpl; try lia; apply Z.divide_1_l).
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr 1)) V0) as [m1 S1].
  assert (V1 : Mem.valid_access m1 Mint8unsigned b 1 Writable).
  { eapply Mem.store_valid_access_1; eauto.
    apply fresh_access; auto; simpl; try lia. apply Z.divide_1_l. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr 2)) V1) as [m2 S2].
  assert (V2 : Mem.valid_access m2 Mint16unsigned b 2 Writable).
  { eapply Mem.store_valid_access_1; eauto.
    eapply Mem.store_valid_access_1; eauto.
    apply fresh_access; auto; simpl; try lia. exists 1. reflexivity. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr 7)) V2) as [m3 S3].
  exists m3, b. split; [| split; [| split]].
  - eexists.
    erewrite Mem.load_store_other by (eauto; right; left; simpl; lia).
    erewrite Mem.load_store_other by (eauto; right; left; simpl; lia).
    erewrite Mem.load_store_same by eauto. reflexivity.
  - eexists.
    erewrite Mem.load_store_other by (eauto; right; left; simpl; lia).
    erewrite Mem.load_store_same by eauto. reflexivity.
  - eexists. erewrite Mem.load_store_same by eauto. reflexivity.
  - intros ofs R.
    eapply Mem.perm_store_1; eauto. eapply Mem.perm_store_1; eauto.
    eapply Mem.perm_store_1; eauto.
    apply Mem.perm_implies with Freeable; [| constructor].
    eapply Mem.perm_alloc_2; eauto.
Qed.

(** ** The copy is stuck *)

Theorem copy_is_stuck m b :
  ready m b ->
  forall t s',
  ~ step2 ge (State f_copy (fn_body f_copy) Kstop empty_env (temps b) m) t s'.
Proof.
  intros _ t s' H. simpl in H. inv H.
  repeat match goal with
  | X : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inv X
  | X : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inv X
  | X : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv X
  | X : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inv X
  end.
  repeat match goal with
  | X : (temps _) ! _ = Some _ |- _ => vm_compute in X; inv X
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
  | A : assign_loc _ _ _ _ _ _ _ _ |- _ =>
      apply copy_needs_apart in A; [| reflexivity];
      destruct A as [N | [E | [L | L]]]
  end.
  - apply N. reflexivity.
  - vm_compute in E. discriminate.
  - vm_compute in L. apply L. reflexivity.
  - vm_compute in L. apply L. reflexivity.
Qed.

(** ** The split runs *)

Lemma field_place le m x bx ox fld ty co delta :
  le ! x = Some (Vptr bx ox) ->
  (genv_cenv ge) ! _code = Some co ->
  field_offset ge fld (co_members co) = OK (delta, Full) ->
  eval_lvalue ge empty_env le m (Efield (from x) fld ty) bx
    (Ptrofs.add ox (Ptrofs.repr delta)) Full.
Proof.
  intros Hx Hco Hf.
  eapply eval_Efield_struct; [| reflexivity | exact Hco | exact Hf].
  eapply eval_Elvalue.
  - apply eval_Ederef. apply eval_Etempvar. exact Hx.
  - apply deref_loc_copy. reflexivity.
Qed.

Lemma load_step f k rest le m t a v :
  eval_expr ge empty_env le m a v ->
  star step2 ge (State f (Ssequence (Sset t a) rest) k empty_env le m) E0
                (State f rest k empty_env (PTree.set t v le) m).
Proof.
  intros H.
  eapply star_step; [apply step_seq | | reflexivity].
  eapply star_step; [apply step_set; exact H | | reflexivity].
  apply star_one. apply step_skip_seq.
Qed.

Lemma store_step f k rest le m a1 a2 loc ofs v2 v m' :
  eval_lvalue ge empty_env le m a1 loc ofs Full ->
  eval_expr ge empty_env le m a2 v2 ->
  sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
  assign_loc ge (typeof a1) m loc ofs Full v m' ->
  star step2 ge (State f (Ssequence (Sassign a1 a2) rest) k empty_env le m) E0
                (State f rest k empty_env le m').
Proof.
  intros H1 H2 H3 H4.
  eapply star_step; [apply step_seq | | reflexivity].
  eapply star_step; [eapply step_assign; eassumption | | reflexivity].
  apply star_one. apply step_skip_seq.
Qed.

Lemma then_star s1 s2 s3 :
  star step2 ge s1 E0 s2 -> star step2 ge s2 E0 s3 -> star step2 ge s1 E0 s3.
Proof. intros A B. eapply star_trans; [exact A | exact B | reflexivity]. Qed.

Lemma part_writable m b ofs chunk :
  Mem.range_perm m b 0 6 Cur Writable ->
  0 <= ofs -> ofs + size_chunk chunk <= 6 -> (align_chunk chunk | ofs) ->
  Mem.valid_access m chunk b ofs Writable.
Proof.
  intros P L H D. split; [| exact D]. intros o R. apply P. lia.
Qed.

Lemma still_writable chunk m b ofs v m' :
  Mem.store chunk m b ofs v = Some m' ->
  Mem.range_perm m b 0 6 Cur Writable -> Mem.range_perm m' b 0 6 Cur Writable.
Proof. intros S P o R. eapply Mem.perm_store_1; eauto. Qed.

Theorem split_runs m b :
  ready m b ->
  exists le' m',
    star step2 ge
      (State f_split (fn_body f_split) Kstop empty_env (temps b) m) E0
      (State f_split Sskip Kstop empty_env le' m').
Proof.
  intros ((i1 & L1) & (i2 & L2) & (i3 & L3) & P).
  assert (C : exists co,
            (genv_cenv ge) ! _code = Some co /\
            field_offset ge _op (co_members co) = OK (0, Full) /\
            field_offset ge _bits (co_members co) = OK (1, Full) /\
            field_offset ge _val (co_members co) = OK (2, Full))
    by (eexists; repeat split; reflexivity).
  destruct C as (co & Hco & Fop & Fbits & Fval).
  set (v1 := Vint (cast_int_int I8 Unsigned i1)).
  set (v2 := Vint (cast_int_int I8 Unsigned i2)).
  set (v3 := Vint (cast_int_int I16 Unsigned i3)).
  (* the three stores have somewhere to go *)
  destruct (Mem.valid_access_store m Mint8unsigned b 2 v1) as [ma Sa].
  { apply part_writable; auto; simpl; try lia. apply Z.divide_1_l. }
  pose proof (still_writable _ _ _ _ _ _ Sa P) as Pa.
  destruct (Mem.valid_access_store ma Mint8unsigned b 3 v2) as [mb Sb].
  { apply part_writable; auto; simpl; try lia. apply Z.divide_1_l. }
  pose proof (still_writable _ _ _ _ _ _ Sb Pa) as Pb.
  destruct (Mem.valid_access_store mb Mint16unsigned b 4 v3) as [mc Sc].
  { apply part_writable; auto; simpl; try lia. exists 2. reflexivity. }
  rewrite split_body.
  set (le1 := PTree.set _t_op (Vint i1) (temps b)).
  set (le2 := PTree.set _t_bits (Vint i2) le1).
  set (le3 := PTree.set _t_val (Vint i3) le2).
  exists le3, mc.
  (* three loads *)
  eapply then_star.
  { apply load_step with (v := Vint i1).
    eapply eval_Elvalue.
    - eapply field_place; [reflexivity | exact Hco | exact Fop].
    - eapply deref_loc_value; [reflexivity |]. exact L1. }
  eapply then_star.
  { apply load_step with (v := Vint i2).
    eapply eval_Elvalue.
    - eapply field_place; [reflexivity | exact Hco | exact Fbits].
    - eapply deref_loc_value; [reflexivity |]. exact L2. }
  eapply then_star.
  { apply load_step with (v := Vint i3).
    eapply eval_Elvalue.
    - eapply field_place; [reflexivity | exact Hco | exact Fval].
    - eapply deref_loc_value; [reflexivity |]. exact L3. }
  (* three stores *)
  eapply then_star.
  { eapply store_step with (v := v1) (m' := ma).
    - eapply field_place; [reflexivity | exact Hco | exact Fop].
    - apply eval_Etempvar. reflexivity.
    - reflexivity.
    - eapply assign_loc_value; [reflexivity |]. exact Sa. }
  eapply then_star.
  { eapply store_step with (v := v2) (m' := mb).
    - eapply field_place; [reflexivity | exact Hco | exact Fbits].
    - apply eval_Etempvar. reflexivity.
    - reflexivity.
    - eapply assign_loc_value; [reflexivity |]. exact Sb. }
  apply star_one.
  eapply step_assign with (v := v3) (m' := mc).
  - eapply field_place; [reflexivity | exact Hco | exact Fval].
  - apply eval_Etempvar. reflexivity.
  - reflexivity.
  - eapply assign_loc_value; [reflexivity |]. exact Sc.
Qed.

(** ** Where one side is a variable of the function

    A variable of the function that holds one structure has a block of
    its own, of four bytes.  A place of four bytes that can be reached
    in a block of four bytes is the whole block.  So if the other side
    of a copy is in the variable's block, it is the variable itself,
    and CompCert allows a copy onto the same place.

    This is the fact a theorem for the split could stand on.  It is
    about one memory.  That the block of such a variable has only its
    four bytes all the while the function runs is not proven here. *)
Lemma only_four_bytes m bh b o sz :
  (forall ofs k p, Mem.perm m bh ofs k p -> 0 <= ofs < sz) ->
  0 < sz ->
  Mem.range_perm m b o (o + sz) Cur Nonempty ->
  b <> bh \/ o = 0.
Proof.
  intros Bounds Pos R.
  destruct (eq_block b bh) as [-> | N]; [right | left; exact N].
  pose proof (Bounds _ _ _ (R o ltac:(lia))).
  pose proof (Bounds _ _ _ (R (o + sz - 1) ltac:(lia))).
  lia.
Qed.

(** The three loads of the split reach the four bytes of their source,
    and its three stores the four bytes of their destination. *)
Lemma loads_reach m b o v1 v2 v3 :
  Mem.load Mint8unsigned m b o = Some v1 ->
  Mem.load Mint8unsigned m b (o + 1) = Some v2 ->
  Mem.load Mint16unsigned m b (o + 2) = Some v3 ->
  Mem.range_perm m b o (o + 4) Cur Nonempty.
Proof.
  intros L1 L2 L3 x R.
  apply Mem.load_valid_access in L1. apply Mem.load_valid_access in L2.
  apply Mem.load_valid_access in L3.
  destruct L1 as (P1 & _), L2 as (P2 & _), L3 as (P3 & _). simpl in *.
  apply Mem.perm_implies with Readable; [| constructor].
  destruct (zlt x (o + 1)); [apply P1; lia |].
  destruct (zlt x (o + 2)); [apply P2; lia | apply P3; lia].
Qed.

(** So with a variable of the function on the left, CompCert's condition
    holds wherever the split's loads have values. *)
Theorem local_destination_is_apart m bh b o v1 v2 v3 :
  (forall ofs k p, Mem.perm m bh ofs k p -> 0 <= ofs < 4) ->
  Mem.load Mint8unsigned m b o = Some v1 ->
  Mem.load Mint8unsigned m b (o + 1) = Some v2 ->
  Mem.load Mint16unsigned m b (o + 2) = Some v3 ->
  b <> bh \/ o = 0 \/ o + 4 <= 0 \/ 0 + 4 <= o.
Proof.
  intros Bounds L1 L2 L3.
  destruct (only_four_bytes m bh b o 4 Bounds ltac:(lia)
              (loads_reach _ _ _ _ _ _ L1 L2 L3)); auto.
Qed.

