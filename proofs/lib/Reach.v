(** * Memory within the reach of a pointer

    A pointer of the machine holds an offset below [Ptrofs.modulus].
    CompCert's memory has no such bound: a block may have bytes at any
    offset.  Where a block has a byte at the last offset a pointer can
    hold, the fields of a structure near the end of it are at offsets
    that wrap round to the start, and a copy of the structure as a whole
    reads other bytes than its fields do.

    [within_reach m] says that no byte of [m] is at that offset or past
    it.  [CopiesSound.v] takes it as a premise, of every memory the
    program reaches.

    This file shows where that premise can be had from:
    [reachable_within_reach].  It holds of every memory a program
    reaches if

    - every variable of every function, and every global variable, is
      smaller than the reach of a pointer, which a computed check
      decides: [variables_within_reach]; and
    - no call of an outside function makes a block that is not:
      [outside_calls_within_reach].

    The second is a hypothesis about what CompCert leaves open, the
    behaviour of an outside function.  It is not proven here, and for a
    function CompCert gives no definition of it cannot be.

    Needs CompCert only. *)

From compcert Require Import Coqlib Integers AST Ctypes Values Memory Events
  Globalenvs Smallstep Clight Maps.
From Stdlib Require Import List ZArith Lia Bool.
From fvzlib.proofs.lib Require Import Executions.
Import ListNotations.
Local Open Scope Z_scope.

Definition within_reach (m : mem) : Prop :=
  forall b ofs k p, Mem.perm m b ofs k p -> ofs < Ptrofs.max_unsigned.

Definition mem_of (s : state) : mem :=
  match s with
  | State _ _ _ _ _ m | Callstate _ _ _ m | Returnstate _ _ m => m
  end.

(** ** The check on a program *)

Definition def_small (ce : composite_env)
    (d : ident * globdef Clight.fundef type) : bool :=
  match snd d with
  | Gfun (Internal f) =>
      forallb (fun v => Z.leb (sizeof ce (snd v)) Ptrofs.max_unsigned)
              (fn_vars f)
  | Gfun (External _ _ _ _) => true
  | Gvar v => Z.leb (init_data_list_size (gvar_init v)) Ptrofs.max_unsigned
  end.

(** Every variable of every function of the program, and every global
    variable, is no larger than a pointer can reach. *)
Definition variables_within_reach (p : Clight.program) : bool :=
  forallb (def_small (prog_comp_env p)) (prog_defs p).

(** ** The hypothesis about outside functions *)

Definition outside_calls_within_reach : Prop :=
  forall ef (ge : Senv.t) args m t v m',
  external_call ef ge args m t v m' -> within_reach m -> within_reach m'.

(** ** Each step keeps it *)

Lemma store_reach chunk m b ofs v m' :
  Mem.store chunk m b ofs v = Some m' -> within_reach m -> within_reach m'.
Proof.
  intros S W b0 ofs0 k p P. eapply W. eapply Mem.perm_store_2; eauto.
Qed.

Lemma storev_reach chunk m a v m' :
  Mem.storev chunk m a v = Some m' -> within_reach m -> within_reach m'.
Proof.
  destruct a; simpl; try discriminate.
  destruct (zle (Ptrofs.unsigned i + size_chunk chunk) Ptrofs.modulus);
    [| discriminate].
  apply store_reach.
Qed.

Lemma assign_loc_reach ce ty m b ofs bf v m' :
  assign_loc ce ty m b ofs bf v m' -> within_reach m -> within_reach m'.
Proof.
  intros H W. inv H.
  - eapply storev_reach; eassumption.
  - intros b0 ofs0 k p P. eapply W. eapply Mem.perm_storebytes_2; eauto.
  - match goal with X : Cop.store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv X end.
    eapply storev_reach; eassumption.
Qed.

Lemma free_list_reach l :
  forall m m', Mem.free_list m l = Some m' -> within_reach m -> within_reach m'.
Proof.
  induction l as [| [[b lo] hi] l IH]; simpl; intros m m' F W.
  - inv F. assumption.
  - destruct (Mem.free m b lo hi) as [m1 |] eqn:E; [| discriminate].
    eapply IH; [exact F |].
    intros b0 ofs0 k p P. eapply W. eapply Mem.perm_free_3; eauto.
Qed.

Lemma alloc_reach m lo hi m' b :
  Mem.alloc m lo hi = (m', b) -> hi <= Ptrofs.max_unsigned ->
  within_reach m -> within_reach m'.
Proof.
  intros A H W b0 ofs0 k p P.
  pose proof (Mem.perm_alloc_inv _ _ _ _ _ A _ _ _ _ P) as Q.
  destruct (eq_block b0 b); [lia | eapply W; eauto].
Qed.

Lemma alloc_variables_reach ge e m vars e' m' :
  alloc_variables ge e m vars e' m' ->
  (forall v, In v vars -> sizeof ge (snd v) <= Ptrofs.max_unsigned) ->
  within_reach m -> within_reach m'.
Proof.
  induction 1; intros Small W; [assumption |].
  apply IHalloc_variables.
  - intros v I. apply Small. right. assumption.
  - eapply alloc_reach; [eassumption | | exact W].
    exact (Small (id, ty) (or_introl eq_refl)).
Qed.

(** ** The first memory of a program *)

Lemma alloc_global_reach (g : Genv.t Clight.fundef type) m d m' :
  Genv.alloc_global g m d = Some m' ->
  (forall v, snd d = Gvar v ->
     init_data_list_size (gvar_init v) <= Ptrofs.max_unsigned) ->
  within_reach m -> within_reach m'.
Proof.
  assert (One : 1 <= Ptrofs.max_unsigned) by (vm_compute; discriminate).
  unfold Genv.alloc_global. destruct d as [id [f | v]]; intros H Small W.
  - destruct (Mem.alloc m 0 1) as [m1 b] eqn:A.
    intros b0 ofs0 k p P.
    eapply Mem.perm_drop_4 in P; [| exact H].
    exact (alloc_reach _ _ _ _ _ A One W _ _ _ _ P).
  - destruct (Mem.alloc m 0 (init_data_list_size (gvar_init v))) as [m1 b] eqn:A.
    destruct (store_zeros m1 b 0 (init_data_list_size (gvar_init v)))
      as [m2 |] eqn:Z; [| discriminate].
    destruct (Genv.store_init_data_list g m2 b 0 (gvar_init v))
      as [m3 |] eqn:I; [| discriminate].
    intros b0 ofs0 k p P.
    eapply Mem.perm_drop_4 in P; [| exact H].
    assert (P2 : Mem.perm m2 b0 ofs0 k p)
      by (eapply Genv.store_init_data_list_perm; [exact I | exact P]).
    assert (P1 : Mem.perm m1 b0 ofs0 k p)
      by (eapply Genv.store_zeros_perm; [exact Z | exact P2]).
    exact (alloc_reach _ _ _ _ _ A (Small v eq_refl) W _ _ _ _ P1).
Qed.

Lemma alloc_globals_reach (g : Genv.t Clight.fundef type) gl :
  forall m m',
  Genv.alloc_globals g m gl = Some m' ->
  (forall d v, In d gl -> snd d = Gvar v ->
     init_data_list_size (gvar_init v) <= Ptrofs.max_unsigned) ->
  within_reach m -> within_reach m'.
Proof.
  induction gl as [| d gl IH]; simpl; intros m m' H Small W.
  - inv H. assumption.
  - destruct (Genv.alloc_global g m d) as [m1 |] eqn:E; [| discriminate].
    eapply IH; [exact H | |].
    + intros d0 v I. apply Small. right. assumption.
    + eapply alloc_global_reach; [exact E | | exact W].
      intros v. apply Small. left. reflexivity.
Qed.

(** ** Every memory the program reaches *)

Section PROGRAM.
Variable p : Clight.program.
Hypothesis small : variables_within_reach p = true.
Hypothesis outside : outside_calls_within_reach.

Let ge := globalenv p.

(** The variables of a function are small. *)
Definition fd_ok (fd : Clight.fundef) : Prop :=
  match fd with
  | Internal f =>
      forall v, In v (fn_vars f) -> sizeof ge (snd v) <= Ptrofs.max_unsigned
  | External _ _ _ _ => True
  end.

Lemma def_ok id fd : In (id, Gfun fd) (prog_defs p) -> fd_ok fd.
Proof.
  intros I. unfold variables_within_reach in small.
  rewrite forallb_forall in small. specialize (small _ I).
  unfold def_small in small. simpl in small.
  destruct fd as [f |]; simpl; [| exact Logic.I].
  intros v Iv. rewrite forallb_forall in small.
  apply Z.leb_le. exact (small _ Iv).
Qed.

Definition inv (s : state) : Prop :=
  within_reach (mem_of s) /\
  match s with
  | Callstate fd _ _ _ => fd_ok fd
  | _ => True
  end.

Lemma inv_step s t s' : step2 ge s t s' -> inv s -> inv s'.
Proof.
  intros H (W & F). inv H; simpl in *; split; auto.
  - eapply assign_loc_reach; eassumption.
  - match goal with
    | X : Genv.find_funct _ _ = Some _ |- _ =>
        apply Genv.find_funct_inversion in X; destruct X as (id & I)
    end.
    eapply def_ok. exact I.
  - eapply outside; eassumption.
  - eapply free_list_reach; eassumption.
  - eapply free_list_reach; eassumption.
  - eapply free_list_reach; eassumption.
  - match goal with X : function_entry2 _ _ _ _ _ _ _ |- _ => inv X end.
    eapply alloc_variables_reach; eassumption.
  - eapply outside; eassumption.
Qed.

Lemma inv_initial s : initial_state p s -> inv s.
Proof.
  intros H. inv H. simpl. split.
  - unfold Genv.init_mem in H0.
    eapply alloc_globals_reach; [exact H0 | |].
    + intros d v I E. unfold variables_within_reach in small.
      rewrite forallb_forall in small. specialize (small _ I).
      unfold def_small in small. rewrite E in small.
      apply Z.leb_le. exact small.
    + intros b0 ofs0 k pm P. elim (Mem.perm_empty _ _ _ _ P).
  - apply Genv.find_funct_ptr_inversion in H2. destruct H2 as (id & I).
    eapply def_ok. exact I.
Qed.

Theorem reachable_within_reach s :
  reachable p s -> within_reach (mem_of s).
Proof.
  intros (s0 & t & I & St).
  assert (inv s) as (W & _); [| exact W].
  apply inv_initial in I. revert I.
  induction St; intros I; [exact I |].
  apply IHSt. eapply inv_step; eassumption.
Qed.

End PROGRAM.
