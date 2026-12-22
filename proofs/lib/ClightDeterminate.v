(** * Clight takes one step at a time, and only one

    CompCert proves that Clight is receptive, for the semantics in which
    parameters are variables.  It does not prove that Clight is
    determinate.  This file proves both for [Clight.semantics2], the
    semantics the project states its results in.

    - [clight_determinate]: from one state, two steps with the same
      events reach the same state, and two steps with different events
      differ only in what the outside world answered.
    - [clight_receptive]: CompCert's proof, repeated for [semantics2].

    What they are for.  CompCert turns a simulation in one direction into
    a simulation in the other when the first program is receptive and the
    second is determinate.  [JumpsSound.v] uses that.

    The proof needs CompCert only.  It uses CompCert's axiom that an
    external call is determinate. *)

From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Clight Maps.

Lemma deref_loc_determ ty m b ofs bf v1 v2 :
  deref_loc ty m b ofs bf v1 -> deref_loc ty m b ofs bf v2 -> v1 = v2.
Proof.
  intros H1 H2. inv H1; inv H2; try congruence.
  match goal with
  | A : load_bitfield _ _ _ _ _ _ _ _, B : load_bitfield _ _ _ _ _ _ _ _ |- _ =>
      inv A; inv B
  end.
  congruence.
Qed.

Lemma assign_loc_determ ce ty m b ofs bf v m1 m2 :
  assign_loc ce ty m b ofs bf v m1 -> assign_loc ce ty m b ofs bf v m2 ->
  m1 = m2.
Proof.
  intros H1 H2. inv H1; inv H2; try congruence.
  match goal with
  | A : store_bitfield _ _ _ _ _ _ _ _ _ _,
    B : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv A; inv B
  end.
  congruence.
Qed.

Section DETERMINATE.
Variable ge : genv.

(** Use an induction hypothesis where one fits.  Otherwise take apart an
    evaluation of an expression whose shape is known. *)
Ltac open_evals :=
  repeat first
  [ match goal with
    | IH : forall v2, eval_expr _ _ _ _ ?a v2 -> _ = v2,
      H : eval_expr _ _ _ _ ?a _ |- _ => apply IH in H; inv H
    | IH : forall b2 o2 bf2, eval_lvalue _ _ _ _ ?a b2 o2 bf2 -> _,
      H : eval_lvalue _ _ _ _ ?a _ _ _ |- _ =>
        apply IH in H; destruct H as (? & ? & ?); subst
    end
  | match goal with
    | H : eval_expr _ _ _ _ ?a _ |- _ => tryif is_var a then fail else inv H
    | H : eval_lvalue _ _ _ _ ?a _ _ _ |- _ => tryif is_var a then fail else inv H
    end ].

Lemma eval_determ e le m :
  (forall a v1, eval_expr ge e le m a v1 ->
     forall v2, eval_expr ge e le m a v2 -> v1 = v2) /\
  (forall a b1 o1 bf1, eval_lvalue ge e le m a b1 o1 bf1 ->
     forall b2 o2 bf2, eval_lvalue ge e le m a b2 o2 bf2 ->
     b1 = b2 /\ o1 = o2 /\ bf1 = bf2).
Proof.
  apply eval_expr_lvalue_ind; intros.
  all: try match goal with
       | H : eval_lvalue _ _ _ _ ?a _ _ _, D : deref_loc _ _ _ _ _ _ |- _ =>
           is_var a; inversion H; subst
       end.
  all: open_evals.
  all: try congruence; eauto using deref_loc_determ.
  all: repeat split; congruence.
Qed.

Lemma eval_expr_determ e le m a v1 v2 :
  eval_expr ge e le m a v1 -> eval_expr ge e le m a v2 -> v1 = v2.
Proof. intros H1 H2. exact (proj1 (eval_determ e le m) _ _ H1 _ H2). Qed.

Lemma eval_lvalue_determ e le m a b1 o1 bf1 b2 o2 bf2 :
  eval_lvalue ge e le m a b1 o1 bf1 -> eval_lvalue ge e le m a b2 o2 bf2 ->
  b1 = b2 /\ o1 = o2 /\ bf1 = bf2.
Proof. intros H1 H2. exact (proj2 (eval_determ e le m) _ _ _ _ H1 _ _ _ H2). Qed.

Lemma eval_exprlist_determ e le m al tys vl1 vl2 :
  eval_exprlist ge e le m al tys vl1 -> eval_exprlist ge e le m al tys vl2 ->
  vl1 = vl2.
Proof.
  intros H1. revert vl2. induction H1; intros vl2 H2; inv H2; auto.
  match goal with
  | A : eval_expr _ _ _ _ ?a ?x, B : eval_expr _ _ _ _ ?a ?y |- _ =>
      assert (x = y) by (eapply eval_expr_determ; eassumption); subst
  end.
  f_equal; [congruence | auto].
Qed.

Lemma alloc_variables_determ e m vars e1 m1 e2 m2 :
  alloc_variables ge e m vars e1 m1 -> alloc_variables ge e m vars e2 m2 ->
  e1 = e2 /\ m1 = m2.
Proof.
  intros H1. revert e2 m2. induction H1; intros e3 m3 H2; inv H2; auto.
  match goal with
  | A : Mem.alloc _ _ _ = _, B : Mem.alloc _ _ _ = _ |- _ =>
      rewrite A in B; inv B
  end.
  auto.
Qed.

Lemma function_entry2_determ f vargs m e1 le1 m1 e2 le2 m2 :
  function_entry2 ge f vargs m e1 le1 m1 ->
  function_entry2 ge f vargs m e2 le2 m2 ->
  e1 = e2 /\ le1 = le2 /\ m1 = m2.
Proof.
  intros H1 H2. inv H1; inv H2.
  match goal with
  | A : alloc_variables _ _ _ _ _ _, B : alloc_variables _ _ _ _ _ _ |- _ =>
      destruct (alloc_variables_determ _ _ _ _ _ _ _ A B); subst
  end.
  repeat split; congruence.
Qed.

(** Make equal what two steps from one state have each computed. *)
Ltac same_values :=
  repeat match goal with
  | A : ?x = Sskip \/ ?x = _ |- _ => destruct A; subst
  | A : classify_fun ?t = _, B : classify_fun ?t = _ |- _ =>
      rewrite A in B; inv B
  | A : eval_lvalue _ ?e ?le ?m ?a _ _ _, B : eval_lvalue _ ?e ?le ?m ?a _ _ _ |- _ =>
      destruct (eval_lvalue_determ _ _ _ _ _ _ _ _ _ _ A B) as (? & ? & ?);
      clear B; subst
  | A : eval_expr _ ?e ?le ?m ?a ?x, B : eval_expr _ ?e ?le ?m ?a ?y |- _ =>
      assert (x = y) by (exact (eval_expr_determ _ _ _ _ _ _ A B));
      clear B; subst
  | A : eval_exprlist _ ?e ?le ?m ?al ?tys ?x,
    B : eval_exprlist _ ?e ?le ?m ?al ?tys ?y |- _ =>
      assert (x = y) by (exact (eval_exprlist_determ _ _ _ _ _ _ _ A B));
      clear B; subst
  | A : assign_loc _ ?ty ?m ?b ?o ?bf ?v ?x, B : assign_loc _ ?ty ?m ?b ?o ?bf ?v ?y |- _ =>
      assert (x = y) by (exact (assign_loc_determ _ _ _ _ _ _ _ _ _ A B));
      clear B; subst
  | A : function_entry2 _ ?f ?vs ?m _ _ _, B : function_entry2 _ ?f ?vs ?m _ _ _ |- _ =>
      destruct (function_entry2_determ _ _ _ _ _ _ _ _ _ A B) as (? & ? & ?);
      clear B; subst
  | A : ?x = Some _, B : ?x = Some _ |- _ => rewrite A in B; inv B
  end.

Lemma step2_determ s t1 s1 t2 s2 :
  step2 ge s t1 s1 -> step2 ge s t2 s2 ->
  match_traces ge t1 t2 /\ (t1 = t2 -> s1 = s2).
Proof.
  intros H1 H2. inv H1; same_values; inv H2; same_values.
  all: try discriminate.
  all: try match goal with
       | C : is_call_cont _ |- _ => simpl in C; contradiction
       end.
  all: try match goal with
       | A : external_call ?ef _ ?vs ?m _ _ _, B : external_call ?ef _ ?vs ?m _ _ _ |- _ =>
           destruct (external_call_determ _ _ _ _ _ _ _ _ _ _ A B) as (MT & EQ);
           split; [exact MT | intros E; destruct (EQ E); subst; reflexivity]
       end.
  all: split; [apply match_traces_E0 | intros _; reflexivity].
Qed.

End DETERMINATE.

Theorem clight_determinate (p : Clight.program) : determinate (semantics2 p).
Proof.
  constructor; simpl; intros.
  - exact (step2_determ (globalenv p) _ _ _ _ _ H H0).
  - red; simpl; intros s t s' H. inv H; simpl; try lia.
    + eapply external_call_trace_length; eauto.
    + eapply external_call_trace_length; eauto.
  - inv H; inv H0. unfold ge, ge0 in *. congruence.
  - inv H. intros t s' S. inv S.
  - inv H; inv H0. reflexivity.
Qed.

Theorem clight_receptive (p : Clight.program) : receptive (semantics2 p).
Proof.
  unfold semantics2. set (ge := globalenv p). constructor; simpl; intros.
  - assert (t1 = E0 -> exists s2, step2 ge s t2 s2).
    { intros. subst. inv H0. exists s1; auto. }
    inversion H; subst; auto.
    + exploit external_call_receptive; eauto. intros [vres2 [m2 EC2]].
      econstructor; econstructor; eauto.
    + exploit external_call_receptive; eauto. intros [vres2 [m2 EC2]].
      exists (Returnstate vres2 k m2). econstructor; eauto.
  - red; simpl; intros. inv H; simpl; try lia.
    + eapply external_call_trace_length; eauto.
    + eapply external_call_trace_length; eauto.
Qed.
