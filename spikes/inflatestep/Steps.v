(** * Steps: small rules and tactics for a proof inside [inflate]

    What the two proofs of this spike use that VST does not give as it
    is.  One rule is proven here, for a loop that runs its body once.
    The rest are tactics and small facts about numbers. *)

Require Import VST.floyd.proofauto.

(** ** A loop that runs once

    The macros of [inflate.c] are written [do { ... } while (0)], and
    clightgen gives each as a loop whose second part is a [break].  If
    the body goes from [P] to [Q], with no [break], no [continue] and no
    [return] of its own, then so does the loop. *)
Lemma semax_once {Espec : OracleKind} {CS : compspecs} Delta P body Q :
  semax Delta P body (normal_ret_assert Q) ->
  semax Delta P (Sloop body Sbreak) (normal_ret_assert Q).
Proof.
  intros B.
  apply semax_loop with (Q' := Q).
  - eapply semax_post; [ .. | exact B ]; intros; simpl; intros;
      apply andp_left2; first [ apply derives_refl | apply FF_left ].
  - eapply semax_pre; [ | apply semax_break ].
    unfold loop2_ret_assert, normal_ret_assert. simpl RA_break.
    apply andp_left2. apply derives_refl.
Qed.

(* Pass such a loop: step through its body with [tac], and take the state
   at its end as the state after the loop.  No state is written down. *)
Tactic Notation "loop_once" tactic3(tac) :=
  repeat apply seq_assoc1; eapply semax_seq';
  [ apply semax_once; tac; apply ENTAIL_refl | abbreviate_semax ].

(** ** Statements and tests *)

(* One statement, with the check that a shift is by fewer bits than the
   word has, where there is one. *)
Ltac side :=
  entailer!; try (change (Int.unsigned Int.iwordsize) with 32);
  try (change (Int.unsigned Int64.iwordsize') with 64); try lia.
Ltac step := first [ forward; [ ] | forward; [ solve [side] | ] ].

(* A test that is followed by more code, where one branch is ruled out or
   returns: the code is taken into both branches. *)
Ltac branch := repeat apply seq_assoc1; apply semax_if_seq; forward_if.

(* A test whose two branches end in the same state: that state is taken
   from the first branch that reaches its end, and the other has to reach
   it too.  No state is written down. *)
Ltac join :=
  repeat apply seq_assoc1; eapply semax_seq'; [ forward_if | abbreviate_semax ].

(* Say what a temporary holds, in a plainer form. *)
Ltac holds x v tac :=
  match goal with
  | |- context [temp x ?w] => replace w with v by tac
  end.

(** ** Branches that cannot be taken *)

(* An equation between two values with no variable in them. *)
Ltac closed :=
  repeat match goal with
         | |- Vint _ = Vint _ => f_equal
         | |- Vlong _ = Vlong _ => f_equal
         end;
  first [ apply Int.same_if_eq | apply Int64.same_if_eq ];
  vm_compute; reflexivity.
(* A term with no variable in it. *)
Ltac no_vars t :=
  match t with
  | context [?v] => is_var v; fail 1
  | _ => idtac
  end.
(* A branch that the values rule out.  The last two ways compute, and are
   kept to hypotheses that have no variable in them: computing on one
   that has a variable does not come back. *)
Ltac absurd :=
  first [ contradiction
        | congruence
        | lia
        | match goal with
          | H : ?a <> ?b |- _ =>
              no_vars a; no_vars b; exfalso; apply H; closed
          end
        | match goal with
          | H : @eq int ?a ?b |- _ =>
              no_vars a; no_vars b;
              apply (f_equal Int.unsigned) in H; vm_compute in H; discriminate H
          end ].
(* A branch where a pointer that points somewhere would be null. *)
Ltac null_absurd :=
  match goal with
  | H : ?p = nullval, P : isptr ?p |- _ => rewrite H in P; contradiction P
  end.
(* A case of the switch that is not the mode's.  VST gives a goal for
   each case, with the mode set equal to the case's number. *)
Ltac other_case :=
  match goal with
  | E : _ = _ :> Z |- _ => discriminate E
  | NE : ?a <> ?a |- _ => exfalso; apply NE; reflexivity
  end.
(* What is left of the other cases in the goal of the mode's case.  Left
   in place they make arithmetic slow. *)
Ltac forget_other_cases :=
  repeat match goal with
         | NE : Int.unsigned _ <> Int.unsigned _ |- _ => clear NE
         end.

(** ** Pointers and null *)

(* A pointer to bytes that points somewhere is not null. *)
Lemma not_null {CS : compspecs} p : isptr p ->
  force_val (sem_cast tint tbool
     (eval_binop Oeq (tptr tuchar) (tptr tvoid) p
        (eval_cast tint (tptr tvoid) (Vint (Int.repr 0)))))
  = Vint (Int.repr 0).
Proof. intros. destruct p; try contradiction. reflexivity. Qed.

(* A pointer to a structure may be compared, where the first field of the
   structure is owned. *)
Ltac first_field p :=
  apply field_at_valid_ptr0;
  [ auto with valid_pointer | simpl; lia | reflexivity ].
Ltac owned p :=
  repeat match goal with
         | |- field_at _ _ _ _ p |-- valid_pointer p => first_field p
         | |- _ * field_at _ _ _ _ p |-- valid_pointer p =>
             apply sepcon_valid_pointer2; solve [ first_field p ]
         | |- _ * _ |-- valid_pointer p => apply sepcon_valid_pointer1
         end.
Ltac not_null_test :=
  match goal with
  | |- _ |-- denote_tc_test_eq ?p _ =>
      apply denote_tc_test_eq_split; [ owned p | apply valid_pointer_null ]
  end.

(** ** Numbers *)

(* A test of the mode against one end of its range. *)
Ltac in_range :=
  idtac;
  match goal with
  | |- context [zlt ?a ?b] => destruct (zlt a b); [ lia | reflexivity ]
  end.

(* The bits beyond a whole byte are dropped: what the machine computes,
   in terms of numbers. *)
Lemma bits_dropped bits : 0 <= bits < 64 ->
  Int.sub (Int.repr bits) (Int.and (Int.repr bits) (Int.repr 7))
  = Int.repr (bits - Z.land bits 7).
Proof. intros. rewrite and_repr, sub_repr. reflexivity. Qed.
Lemma hold_dropped hold bits :
  0 <= hold <= Int64.max_unsigned -> 0 <= Z.land bits 7 <= 7 ->
  Int64.shru (Int64.repr hold)
    (Int64.repr (Int.unsigned (Int.and (Int.repr bits) (Int.repr 7))))
  = Int64.repr (Z.shiftr hold (Z.land bits 7)).
Proof.
  intros. rewrite and_repr, Int.unsigned_repr by rep_lia.
  rewrite Int64.shru_div_two_p. rewrite !Int64.unsigned_repr by rep_lia.
  rewrite Z.shiftr_div_pow2 by lia. rewrite two_p_equiv. reflexivity.
Qed.

(* The data type, as the function adds it up. *)
Lemma add_two_zeros x y :
  Int.add (Int.add (Int.add (Int.repr x) (Int.repr y)) (Int.repr 0)) (Int.repr 0)
  = Int.repr (x + y).
Proof. rewrite !Int.add_zero. apply add_repr. Qed.
