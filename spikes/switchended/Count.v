(** * Counting the [switch]es that the transformation changes

    [runs_off s] counts the [switch]es in [s] whose last case does not
    end by leaving.  Those are the ones that [end_stmt] changes: where
    there is none, it changes nothing. *)

From compcert Require Import Coqlib AST Ctypes Clight.
From Stdlib Require Import List Lia.
Require Import EndSwitch.

Scheme stmt_ind3 := Induction for statement Sort Prop
  with cases_ind3 := Induction for labeled_statements Sort Prop.
Combined Scheme stmt_cases_ind from stmt_ind3, cases_ind3.

(** Whether the last case ends by leaving.  A [switch] with no case has
    nothing to end. *)
Fixpoint last_leaves (ls : labeled_statements) : bool :=
  match ls with
  | LSnil => true
  | LScons _ s rest =>
      match rest with
      | LSnil => leaves s
      | LScons _ _ _ => last_leaves rest
      end
  end.

(** The [switch]es in a statement. *)
Fixpoint switches (s : statement) : nat :=
  match s with
  | Ssequence a b => switches a + switches b
  | Sifthenelse _ a b => switches a + switches b
  | Sloop a b => switches a + switches b
  | Sswitch _ ls => S (switches_in ls)
  | Slabel _ a => switches a
  | _ => 0
  end
with switches_in (ls : labeled_statements) : nat :=
  match ls with
  | LSnil => 0
  | LScons _ s rest => switches s + switches_in rest
  end.

(** Those of them whose last case runs off the end. *)
Fixpoint runs_off (s : statement) : nat :=
  match s with
  | Ssequence a b => runs_off a + runs_off b
  | Sifthenelse _ a b => runs_off a + runs_off b
  | Sloop a b => runs_off a + runs_off b
  | Sswitch _ ls => (if last_leaves ls then 0 else 1) + runs_off_in ls
  | Slabel _ a => runs_off a
  | _ => 0
  end
with runs_off_in (ls : labeled_statements) : nat :=
  match ls with
  | LSnil => 0
  | LScons _ s rest => runs_off s + runs_off_in rest
  end.

(** Where no [switch] runs off its end, the transformation changes
    nothing. *)
Lemma nothing_to_end :
  (forall s, runs_off s = 0%nat -> end_stmt s = s) /\
  (forall ls, runs_off_in ls = 0%nat -> last_leaves ls = true ->
     end_cases ls = ls).
Proof.
  apply stmt_cases_ind; intros; try reflexivity.
  - simpl in *. rewrite H, H0 by lia. reflexivity.
  - simpl in *. rewrite H, H0 by lia. reflexivity.
  - simpl in *. rewrite H, H0 by lia. reflexivity.
  - simpl in *. destruct (last_leaves l) eqn:L; [| discriminate].
    rewrite H by (auto; lia). reflexivity.
  - simpl in *. rewrite H by lia. reflexivity.
  - destruct l as [| c2 s2 r2].
    + simpl in *. rewrite H2, H by lia. reflexivity.
    + change (runs_off_in (LScons o s (LScons c2 s2 r2)))
        with (runs_off s + runs_off_in (LScons c2 s2 r2))%nat in H1.
      change (last_leaves (LScons o s (LScons c2 s2 r2)))
        with (last_leaves (LScons c2 s2 r2)) in H2.
      change (end_cases (LScons o s (LScons c2 s2 r2)))
        with (LScons o (end_stmt s) (end_cases (LScons c2 s2 r2))).
      rewrite H by lia. rewrite H0 by (assumption || lia). reflexivity.
Qed.

Lemma function_as_it_was f :
  runs_off (fn_body f) = 0%nat -> end_fun f = f.
Proof.
  intros H. unfold end_fun. rewrite (proj1 nothing_to_end _ H).
  destruct f; reflexivity.
Qed.
