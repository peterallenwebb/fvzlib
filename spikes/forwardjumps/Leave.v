(** * Spike: the removal of forward jumps, on the real functions

    [GotoElim.v] of [spikes/transfer] removes each forward jump to a
    cleanup label by a copy of the code at the label.  It was tried on a
    toy function only.  This file has what was needed to try it on
    [inflate] of [inflate.c]: a weaker side condition, and functions that
    count.

    Nothing here is a proof that a removal keeps a program's behaviour.
    That is T0001 of the ledger, and it is not proven. *)

From compcert Require Import Coqlib AST Ctypes Clight.
From Stdlib Require Import List ZArith Bool.
Require Import GotoElim.
Import ListNotations.
Local Open Scope Z_scope.

(** ** A weaker side condition

    [straight] of [GotoElim.v] allows no [break] and no [continue] at all.
    Here one is allowed where a loop or a [switch] of the code itself
    takes it.  [brk] says that a [break] here is taken inside the code,
    and [cont] says so of a [continue].

    In [Sloop a b] a [continue] in [a] goes on to [b].  In [b] Clight has
    no step for it, so there it is not allowed. *)
Fixpoint closed_at (brk cont : bool) (s : statement) : bool :=
  match s with
  | Sgoto _ | Slabel _ _ => false
  | Sbreak => brk
  | Scontinue => cont
  | Ssequence a b => closed_at brk cont a && closed_at brk cont b
  | Sifthenelse _ a b => closed_at brk cont a && closed_at brk cont b
  | Sloop a b => closed_at true true a && closed_at true false b
  | Sswitch _ cases => closed_cases cont cases
  | _ => true
  end
with closed_cases (cont : bool) (cases : labeled_statements) : bool :=
  match cases with
  | LSnil => true
  | LScons _ s rest => closed_at true cont s && closed_cases cont rest
  end.

Definition closed (s : statement) : bool := closed_at false false s.

Definition tail_ok' (tail : statement) : bool :=
  closed tail && always_returns tail.

Definition elim_tail_goto' (L : label) (body : statement) : option statement :=
  match find_tail L body with
  | Some tail =>
      if tail_ok' tail
      then Some (drop_label L (subst_goto L tail body))
      else None
  | None => None
  end.

Definition transform_function' (L : label) (f : function) : option function :=
  match elim_tail_goto' L (fn_body f) with
  | Some body =>
      Some {| fn_return := fn_return f; fn_callconv := fn_callconv f;
              fn_params := fn_params f; fn_vars := fn_vars f;
              fn_temps := fn_temps f; fn_body := body |}
  | None => None
  end.

(** [straight] code is [closed]: the weaker condition allows whatever the
    stronger did. *)
Lemma straight_closed_at :
  forall s brk cont, straight s = true -> closed_at brk cont s = true
with straight_closed_cases :
  forall cases cont, straight_cases cases = true ->
                     closed_cases cont cases = true.
Proof.
  - induction s; simpl; intros brk cont H; try reflexivity;
      try discriminate H;
      try (apply andb_true_iff in H; destruct H as [Ha Hb];
           apply andb_true_iff; split; auto).
    apply straight_closed_cases; assumption.
  - induction cases; simpl; intros cont H; [reflexivity |].
    apply andb_true_iff in H. destruct H as [Ha Hb].
    apply andb_true_iff. split; auto.
Qed.

Lemma straight_closed s : straight s = true -> closed s = true.
Proof. apply straight_closed_at. Qed.

(** ** Counting *)

Section Count.
  (* What one statement counts for, itself. *)
  Variable here : statement -> Z.

  Fixpoint count (s : statement) : Z :=
    here s +
    match s with
    | Ssequence a b => count a + count b
    | Sifthenelse _ a b => count a + count b
    | Sloop a b => count a + count b
    | Sswitch _ cases => count_cases cases
    | Slabel _ a => count a
    | _ => 0
    end
  with count_cases (cases : labeled_statements) : Z :=
    match cases with
    | LSnil => 0
    | LScons _ s rest => count s + count_cases rest
    end.
End Count.

Definition is_goto s := match s with Sgoto _ => 1 | _ => 0 end.
Definition is_label s := match s with Slabel _ _ => 1 | _ => 0 end.
Definition is_loop s := match s with Sloop _ _ => 1 | _ => 0 end.
Definition is_switch s := match s with Sswitch _ _ => 1 | _ => 0 end.
Definition is_return s := match s with Sreturn _ => 1 | _ => 0 end.
Definition is_call s := match s with Scall _ _ _ => 1 | _ => 0 end.
Definition is_break s := match s with Sbreak => 1 | _ => 0 end.
Definition is_continue s := match s with Scontinue => 1 | _ => 0 end.
(* Every statement but the sequence that joins two. *)
Definition is_any s := match s with Ssequence _ _ => 0 | _ => 1 end.

(** A loop that runs its body once: [do ... while (0)], which clightgen
    gives as [Sloop body Sbreak]. *)
Definition is_once s := match s with Sloop _ Sbreak => 1 | _ => 0 end.
(** One of those whose body has no [break] or [continue] of the loop's
    own: the body's statements, run in order, and nothing more. *)
Definition is_once_plain s :=
  match s with
  | Sloop a Sbreak =>
      if (count is_goto a =? 0) && (count is_label a =? 0)
         && closed_at false false a then 1 else 0
  | _ => 0
  end.

(** ** The cases of a [switch]

    Whether a statement can end and let the next one run.  This errs
    towards saying it can. *)
Fixpoint has_break (s : statement) : bool :=
  match s with
  | Sbreak => true
  | Ssequence a b => has_break a || has_break b
  | Sifthenelse _ a b => has_break a || has_break b
  | Slabel _ a => has_break a
  | _ => false   (* a loop or a switch takes its own *)
  end.

Fixpoint can_end (s : statement) : bool :=
  match s with
  | Sbreak | Scontinue | Sreturn _ | Sgoto _ => false
  | Ssequence a b => can_end a && can_end b
  | Sifthenelse _ a b => can_end a || can_end b
  | Sloop a b => has_break a || has_break b
  | Slabel _ a => can_end a
  | _ => true
  end.

Fixpoint cases_count (cases : labeled_statements) : Z :=
  match cases with LSnil => 0 | LScons _ _ rest => 1 + cases_count rest end.

(** Cases that can run on into the case after them. *)
Fixpoint cases_running_on (cases : labeled_statements) : Z :=
  match cases with
  | LSnil => 0
  | LScons _ s LSnil => 0
  | LScons _ s rest => (if can_end s then 1 else 0) + cases_running_on rest
  end.

(** For each [switch] in turn: how many cases, how many run on, and how
    many statements. *)
Fixpoint switches (s : statement) : list (Z * Z * Z) :=
  match s with
  | Ssequence a b => switches a ++ switches b
  | Sifthenelse _ a b => switches a ++ switches b
  | Sloop a b => switches a ++ switches b
  | Slabel _ a => switches a
  | Sswitch _ cases =>
      (cases_count cases, cases_running_on cases, count is_any s)
      :: switches_cases cases
  | _ => []
  end
with switches_cases (cases : labeled_statements) : list (Z * Z * Z) :=
  match cases with
  | LSnil => []
  | LScons _ s rest => switches s ++ switches_cases rest
  end.

(** ** A probe: the function without its structure copies

    VST refuses a statement that copies a structure.  To see what else it
    refuses, the copies into a local structure are taken out.  What is
    left is not the same function, and nothing is claimed of it. *)
Definition is_local_copy (s : statement) : bool :=
  match s with
  | Sassign (Evar _ (Tstruct _ _)) _ => true
  | _ => false
  end.

Fixpoint without_copies (s : statement) : statement :=
  match s with
  | Ssequence a b => Ssequence (without_copies a) (without_copies b)
  | Sifthenelse e a b => Sifthenelse e (without_copies a) (without_copies b)
  | Sloop a b => Sloop (without_copies a) (without_copies b)
  | Slabel l a => Slabel l (without_copies a)
  | Sswitch e cases => Sswitch e (without_copies_cases cases)
  | _ => if is_local_copy s then Sskip else s
  end
with without_copies_cases (cases : labeled_statements) : labeled_statements :=
  match cases with
  | LSnil => LSnil
  | LScons c s rest => LScons c (without_copies s) (without_copies_cases rest)
  end.

Definition probe (f : function) : function :=
  {| fn_return := fn_return f; fn_callconv := fn_callconv f;
     fn_params := fn_params f; fn_vars := fn_vars f;
     fn_temps := fn_temps f; fn_body := without_copies (fn_body f) |}.
