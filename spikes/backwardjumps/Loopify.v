(** * Spike: making a backward jump into a loop

    A transformation on Clight statements, for code of this shape, where
    the code at the label runs to the end of its block:

<<
      L:                            leave = 0;
        ... goto L; ...             for (;;) {
        ... break; ...                ... continue; ...
                                      ... leave = 1; break; ...
                                      break;
                                    }
                                    if (leave) break;
>>

    The code at the label becomes the body of a loop that ends in a
    [break], so it runs once unless something sends it round again.  A
    [goto L] in it becomes [continue].  A [break] in it would now leave
    the new loop and not the loop around it, so it first sets a flag, and
    the flag is tested after the new loop.

    Nothing here is a proof that the transformation keeps a program's
    behaviour.  No ledger entry says that it does. *)

From compcert Require Import Coqlib AST Integers Ctypes Clight.
From Stdlib Require Import List ZArith Bool.
Import ListNotations.

(** The type of the flag: [int]. *)
Definition tflag : type := Tint I32 Signed noattr.

Definition set_flag (flag : ident) (n : Z) : statement :=
  Sset flag (Econst_int (Int.repr n) tflag).

(** The code at the label, rewritten to be the body of the new loop.
    [brk] says whether a [break] here would leave the code.  Loops inside
    the code are left as they are: a [break] in one is its own. *)
Fixpoint inside (L : label) (flag : ident) (brk : bool) (s : statement)
  : statement :=
  match s with
  | Sgoto l => if Pos.eqb l L then Scontinue else s
  | Sbreak => if brk then Ssequence (set_flag flag 1) Sbreak else s
  | Ssequence a b => Ssequence (inside L flag brk a) (inside L flag brk b)
  | Sifthenelse e a b =>
      Sifthenelse e (inside L flag brk a) (inside L flag brk b)
  | Sswitch e cases => Sswitch e (inside_cases L flag cases)
  | Slabel l a => Slabel l (inside L flag brk a)
  | _ => s
  end
with inside_cases (L : label) (flag : ident) (cases : labeled_statements)
  : labeled_statements :=
  match cases with
  | LSnil => LSnil
  | LScons c s rest =>
      LScons c (inside L flag false s) (inside_cases L flag rest)
  end.

Definition made (L : label) (flag : ident) (code : statement) : statement :=
  Ssequence (set_flag flag 0)
    (Ssequence (Sloop (Ssequence (inside L flag true code) Sbreak) Sskip)
               (Sifthenelse (Etempvar flag tflag) Sbreak Sskip)).

(** Find the label and put the loop in its place.  In Clight a label is
    attached to one statement, and the statements after it follow in the
    enclosing sequence.  The code at the label is the labelled statement
    together with what follows it there. *)
Fixpoint loop_at (L : label) (flag : ident) (s : statement) : statement :=
  match s with
  | Slabel l t =>
      if Pos.eqb l L then made L flag t else Slabel l (loop_at L flag t)
  | Ssequence (Slabel l t) rest =>
      if Pos.eqb l L then made L flag (Ssequence t rest)
      else Ssequence (Slabel l (loop_at L flag t)) (loop_at L flag rest)
  | Ssequence a b => Ssequence (loop_at L flag a) (loop_at L flag b)
  | Sifthenelse e a b => Sifthenelse e (loop_at L flag a) (loop_at L flag b)
  | Sloop a b => Sloop (loop_at L flag a) (loop_at L flag b)
  | Sswitch e cases => Sswitch e (loop_at_cases L flag cases)
  | _ => s
  end
with loop_at_cases (L : label) (flag : ident) (cases : labeled_statements)
  : labeled_statements :=
  match cases with
  | LSnil => LSnil
  | LScons c s rest =>
      LScons c (loop_at L flag s) (loop_at_cases L flag rest)
  end.

Definition loop_function (L : label) (flag : ident) (f : function)
  : function :=
  {| fn_return := fn_return f; fn_callconv := fn_callconv f;
     fn_params := fn_params f; fn_vars := fn_vars f;
     fn_temps := (flag, tflag) :: fn_temps f;
     fn_body := loop_at L flag (fn_body f) |}.

(** ** Side conditions *)

(** The code at the label [L], wherever the label is.  One piece of code
    for each place the label is found. *)
Fixpoint code_at (L : label) (s : statement) : list statement :=
  match s with
  | Slabel l t => if Pos.eqb l L then [t] else code_at L t
  | Ssequence (Slabel l t) rest =>
      if Pos.eqb l L then [Ssequence t rest]
      else code_at L t ++ code_at L rest
  | Ssequence a b => code_at L a ++ code_at L b
  | Sifthenelse _ a b => code_at L a ++ code_at L b
  | Sloop a b => code_at L a ++ code_at L b
  | Sswitch _ cases => code_at_cases L cases
  | _ => []
  end
with code_at_cases (L : label) (cases : labeled_statements)
  : list statement :=
  match cases with
  | LSnil => []
  | LScons _ s rest => code_at L s ++ code_at_cases L rest
  end.

(** No label in [s].  Then no jump from elsewhere lands inside it, past
    the statement that clears the flag. *)
Fixpoint label_free (s : statement) : bool :=
  match s with
  | Slabel _ _ => false
  | Ssequence a b => label_free a && label_free b
  | Sifthenelse _ a b => label_free a && label_free b
  | Sloop a b => label_free a && label_free b
  | Sswitch _ cases => label_free_cases cases
  | _ => true
  end
with label_free_cases (cases : labeled_statements) : bool :=
  match cases with
  | LSnil => true
  | LScons _ s rest => label_free s && label_free_cases rest
  end.

(** No [continue] in [s] that would leave it.  One would be caught by the
    new loop, and the transformation has no flag for it. *)
Fixpoint continue_free (s : statement) : bool :=
  match s with
  | Scontinue => false
  | Ssequence a b => continue_free a && continue_free b
  | Sifthenelse _ a b => continue_free a && continue_free b
  | Sswitch _ cases => continue_free_cases cases
  | Slabel _ a => continue_free a
  | _ => true
  end
with continue_free_cases (cases : labeled_statements) : bool :=
  match cases with
  | LSnil => true
  | LScons _ s rest => continue_free s && continue_free_cases rest
  end.

(** No jump to [L] in [s]. *)
Fixpoint no_jump_to (L : label) (s : statement) : bool :=
  match s with
  | Sgoto l => negb (Pos.eqb l L)
  | Ssequence a b => no_jump_to L a && no_jump_to L b
  | Sifthenelse _ a b => no_jump_to L a && no_jump_to L b
  | Sloop a b => no_jump_to L a && no_jump_to L b
  | Sswitch _ cases => no_jump_to_cases L cases
  | Slabel _ a => no_jump_to L a
  | _ => true
  end
with no_jump_to_cases (L : label) (cases : labeled_statements) : bool :=
  match cases with
  | LSnil => true
  | LScons _ s rest => no_jump_to L s && no_jump_to_cases L rest
  end.

Definition fresh (flag : ident) (f : function) : bool :=
  negb (existsb (Pos.eqb flag)
          (map fst (fn_params f) ++ map fst (fn_vars f)
           ++ map fst (fn_temps f))).

(** The conditions under which the transformation is meant to be used.

    - The label is found once.
    - The code at it has no label, and no [continue] that would leave it.
    - No jump to the label is left afterwards.  A jump that was outside
      the code, or inside a loop of the code, is not rewritten, so this
      says that every jump was in the code and outside its loops.
    - The flag is a new name. *)
Definition loop_ok (L : label) (flag : ident) (f : function) : bool :=
  match code_at L (fn_body f) with
  | [code] =>
      label_free code && continue_free code
      && no_jump_to L (loop_at L flag (fn_body f))
      && fresh flag f
  | _ => false
  end.
