(** * A program with no builtin statement calls only what it declares

    CompCert gives a builtin of a name it does not know the same
    relation as a function outside the program of that name.  So a
    hypothesis about "every call CompCert may expand inline" speaks of
    every outside function too, through the builtin of its name.

    To keep such a hypothesis to the builtins a program can call, this
    file shows which those are.  A call is made by a builtin statement,
    or of a function the program declares.

    - [no_builtin_statement p]: a computed check that no function of
      [p] has a builtin statement.
    - [tidy]: a state whose code has no builtin statement, and whose
      call, if it is at one, is of a function the program declares.
    - [tidy_reachable]: every state the program reaches is tidy.

    Needs CompCert only. *)
From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Clight Maps.
From Stdlib Require Import List ZArith Lia Bool.
From fvzlib.proofs.lib Require Import Executions.
Import ListNotations.

Fixpoint nob (s : statement) : bool :=
  match s with
  | Sbuiltin _ _ _ _ => false
  | Ssequence s1 s2 => nob s1 && nob s2
  | Sifthenelse _ s1 s2 => nob s1 && nob s2
  | Sloop s1 s2 => nob s1 && nob s2
  | Sswitch _ sl => nobls sl
  | Slabel _ s => nob s
  | _ => true
  end
with nobls (sl : labeled_statements) : bool :=
  match sl with
  | LSnil => true
  | LScons _ s sl' => nob s && nobls sl'
  end.

Definition def_nob (d : ident * globdef Clight.fundef type) : bool :=
  match snd d with
  | Gfun (Internal f) => nob (fn_body f)
  | _ => true
  end.

(** No function of the program has a builtin statement. *)
Definition no_builtin_statement (p : Clight.program) : bool :=
  forallb def_nob (prog_defs p).

Fixpoint nobk (k : cont) : Prop :=
  match k with
  | Kstop => True
  | Kseq s k => nob s = true /\ nobk k
  | Kloop1 s1 s2 k => nob s1 = true /\ nob s2 = true /\ nobk k
  | Kloop2 s1 s2 k => nob s1 = true /\ nob s2 = true /\ nobk k
  | Kswitch k => nobk k
  | Kcall _ f _ _ k => nob (fn_body f) = true /\ nobk k
  end.

Lemma nobk_call_cont k : nobk k -> nobk (call_cont k).
Proof. induction k; simpl; intros; tauto. Qed.

Lemma nob_seq_ls sl : nobls sl = true -> nob (seq_of_labeled_statement sl) = true.
Proof.
  induction sl; simpl; intro H; [reflexivity |].
  apply andb_true_iff in H. destruct H as [H1 H2].
  rewrite H1. simpl. auto.
Qed.

Lemma nobls_default sl : nobls sl = true -> nobls (select_switch_default sl) = true.
Proof.
  induction sl as [| [c |] s sl IH]; simpl; intro H; auto.
  apply andb_true_iff in H. tauto.
Qed.

Lemma nobls_case n sl sl' :
  select_switch_case n sl = Some sl' -> nobls sl = true -> nobls sl' = true.
Proof.
  induction sl as [| [c |] s sl IH]; simpl; intros E H; try discriminate.
  - destruct (zeq c n); [inv E; exact H |].
    apply andb_true_iff in H. apply IH; tauto.
  - apply andb_true_iff in H. apply IH; tauto.
Qed.

Lemma nobls_select n sl : nobls sl = true -> nobls (select_switch n sl) = true.
Proof.
  intro H. unfold select_switch.
  destruct (select_switch_case n sl) eqn:E.
  - eapply nobls_case; eauto.
  - apply nobls_default; auto.
Qed.

Lemma find_label_nob lbl : forall s k s' k',
  find_label lbl s k = Some (s', k') -> nob s = true -> nobk k ->
  nob s' = true /\ nobk k'
with find_label_ls_nob lbl : forall sl k s' k',
  find_label_ls lbl sl k = Some (s', k') -> nobls sl = true -> nobk k ->
  nob s' = true /\ nobk k'.
Proof.
  - destruct s; simpl; intros k s' k' H N K; try discriminate H.
    + apply andb_true_iff in N. destruct N as [N1 N2].
      destruct (find_label lbl s1 (Kseq s2 k)) eqn:E.
      * inv H. eapply find_label_nob; [exact E | exact N1 | simpl; auto].
      * eapply find_label_nob; eauto.
    + apply andb_true_iff in N. destruct N as [N1 N2].
      destruct (find_label lbl s1 k) eqn:E.
      * inv H. eapply find_label_nob; eauto.
      * eapply find_label_nob; eauto.
    + apply andb_true_iff in N. destruct N as [N1 N2].
      destruct (find_label lbl s1 (Kloop1 s1 s2 k)) eqn:E.
      * inv H. eapply find_label_nob; [exact E | exact N1 | simpl; auto].
      * eapply find_label_nob; [exact H | exact N2 | simpl; auto].
    + eapply find_label_ls_nob; [exact H | exact N | simpl; auto].
    + destruct (ident_eq lbl l).
      * inv H. auto.
      * eapply find_label_nob; eauto.
  - destruct sl; simpl; intros k s' k' H N K; try discriminate H.
    apply andb_true_iff in N. destruct N as [N1 N2].
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement sl) k)) eqn:E.
    + inv H. eapply find_label_nob; [exact E | exact N1 |].
      simpl. split; [apply nob_seq_ls; exact N2 | exact K].
    + eapply find_label_ls_nob; eauto.
Qed.

Section PROGRAM.
Variable p : Clight.program.
Hypothesis clean : no_builtin_statement p = true.

Let ge := globalenv p.

(** A function the program declares. *)
Definition declared (fd : Clight.fundef) : Prop :=
  exists id, In (id, Gfun fd) (prog_defs p).

Lemma declared_body f : declared (Internal f) -> nob (fn_body f) = true.
Proof.
  intros (id & I). unfold no_builtin_statement in clean.
  rewrite forallb_forall in clean. exact (clean _ I).
Qed.

Definition tidy (s : state) : Prop :=
  match s with
  | State f st k _ _ _ => nob st = true /\ nob (fn_body f) = true /\ nobk k
  | Callstate fd _ k _ => declared fd /\ nobk k
  | Returnstate _ k _ => nobk k
  end.

Ltac split_all :=
  repeat match goal with
         | H : _ /\ _ |- _ => destruct H
         | H : andb _ _ = true |- _ => apply andb_true_iff in H
         end.

Lemma tidy_step s t s' : step2 ge s t s' -> tidy s -> tidy s'.
Proof.
  intros H T. inv H; simpl in T |- *; split_all;
    try discriminate; try (repeat split; auto; fail).
  - (* a call *)
    split; [| repeat split; auto].
    match goal with
    | X : Genv.find_funct _ _ = Some _ |- _ =>
        apply Genv.find_funct_inversion in X; destruct X as (id & I)
    end.
    exists id. exact I.
  - (* a test *)
    repeat split; auto. destruct b; auto.
  - (* round the loop again *)
    repeat split; auto. apply andb_true_iff. auto.
  - (* return *)
    apply nobk_call_cont. auto.
  - apply nobk_call_cont. auto.
  - (* switch *)
    repeat split; auto. apply nob_seq_ls. apply nobls_select. auto.
  - (* goto *)
    match goal with
    | X : find_label _ _ _ = Some _ |- _ =>
        destruct (find_label_nob _ _ _ _ _ X) as (A & B);
          [assumption | apply nobk_call_cont; assumption |]
    end.
    repeat split; auto.
  - (* into a function of the program *)
    match goal with X : declared (Internal _) |- _ =>
      pose proof (declared_body _ X) end.
    repeat split; auto.
Qed.

Lemma tidy_initial s : initial_state p s -> tidy s.
Proof.
  intros H. inv H. simpl. split; [| exact I].
  match goal with
  | X : Genv.find_funct_ptr _ _ = Some _ |- _ =>
      apply Genv.find_funct_ptr_inversion in X; destruct X as (id & J)
  end.
  exists id. exact J.
Qed.

Theorem tidy_reachable s : reachable p s -> tidy s.
Proof.
  intros (s0 & t & I & St).
  apply tidy_initial in I. revert I.
  induction St; intros I; [exact I |].
  apply IHSt. eapply tidy_step; eassumption.
Qed.

End PROGRAM.

(** ** The builtins a program declares, by name *)
Fixpoint builtin_names (dl : list (ident * globdef Clight.fundef type))
    : list String.string :=
  match dl with
  | (_, Gfun (External (EF_builtin name _) _ _ _)) :: dl' =>
      name :: builtin_names dl'
  | _ :: dl' => builtin_names dl'
  | nil => nil
  end.

Lemma builtin_declared dl id name sg targs tres cc :
  In (id, Gfun (External (EF_builtin name sg) targs tres cc)) dl ->
  In name (builtin_names dl).
Proof.
  induction dl as [| [i g] dl IH]; simpl; intro H; [contradiction |].
  destruct H as [H | H].
  - inv H. left. reflexivity.
  - destruct g as [[f | ef ? ? ?] | v]; try (apply IH; exact H).
    destruct ef; try (apply IH; exact H). right. apply IH. exact H.
Qed.
