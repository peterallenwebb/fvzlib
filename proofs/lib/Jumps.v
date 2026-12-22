(** * Removing forward jumps to one label

    zlib's [inflate] and [inflateBack] leave their main loop by [goto] to
    a label near the end of the function.  VST has no rule for [goto].
    The removal here puts a copy of the code at the label in place of
    each jump, and takes the label away.

    This file is the removal and what it checks.  [JumpsSound.v] proves
    that it keeps the behaviour of the program.  The obligation is T0001
    of the ledger.

    The removal was first written in [spikes/transfer/GotoElim.v], and
    its side condition was weakened in [spikes/forwardjumps/Leave.v].
    The functions here compute the same body.  They check more: the two
    conditions marked "new" below, which the proof needed.

    Needs CompCert only. *)

From compcert Require Import Coqlib AST Ctypes Clight.
From Stdlib Require Import List.
Import ListNotations.

(** ** The parts *)

(** Put [tail] in place of every [goto L]. *)
Fixpoint subst_goto (L : label) (tail : statement) (s : statement) : statement :=
  match s with
  | Sgoto l => if Pos.eqb l L then tail else s
  | Ssequence a b => Ssequence (subst_goto L tail a) (subst_goto L tail b)
  | Sifthenelse e a b => Sifthenelse e (subst_goto L tail a) (subst_goto L tail b)
  | Sloop a b => Sloop (subst_goto L tail a) (subst_goto L tail b)
  | Sswitch e cases => Sswitch e (subst_goto_cases L tail cases)
  | Slabel l a => Slabel l (subst_goto L tail a)
  | _ => s
  end
with subst_goto_cases (L : label) (tail : statement) (cases : labeled_statements)
  : labeled_statements :=
  match cases with
  | LSnil => LSnil
  | LScons c s rest => LScons c (subst_goto L tail s) (subst_goto_cases L tail rest)
  end.

(** Where the label is, when it labels a statement of the sequence that
    is the function's body: the labelled statement, and what follows it
    in that sequence if anything does. *)
Fixpoint label_parts (L : label) (s : statement)
  : option (statement * option statement) :=
  match s with
  | Slabel l t => if Pos.eqb l L then Some (t, None) else None
  | Ssequence (Slabel l t) rest =>
      if Pos.eqb l L then Some (t, Some rest) else label_parts L rest
  | Ssequence _ rest => label_parts L rest
  | _ => None
  end.

(** The code from the label to the end of the function. *)
Definition tail_of (t : statement) (rest : option statement) : statement :=
  match rest with
  | None => t
  | Some r => Ssequence t r
  end.

Definition find_tail (L : label) (s : statement) : option statement :=
  match label_parts L s with
  | Some (t, rest) => Some (tail_of t rest)
  | None => None
  end.

(** Take the label away, and leave its statement. *)
Fixpoint drop_label (L : label) (s : statement) : statement :=
  match s with
  | Slabel l t => if Pos.eqb l L then t else s
  | Ssequence (Slabel l t) rest =>
      if Pos.eqb l L then Ssequence t rest
      else Ssequence (Slabel l t) (drop_label L rest)
  | Ssequence a rest => Ssequence a (drop_label L rest)
  | _ => s
  end.

(** ** What is checked *)

(** [s] has no jump and no label, and no [break] or [continue] that
    would leave it.  [brk] says that a [break] here is taken by a loop or
    a [switch] of [s] itself, and [cont] says so of a [continue].

    In [Sloop a b] a [continue] in [a] goes on to [b].  In [b] Clight has
    no step for it, so there it is not allowed.  The theorem does not
    need that: both programs would be stuck there alike.  It is kept so
    that this accepts no more than the removal the spikes used. *)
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

(** Every path through [s] ends in a [return]. *)
Fixpoint always_returns (s : statement) : bool :=
  match s with
  | Sreturn _ => true
  | Ssequence a b => always_returns a || always_returns b
  | Sifthenelse _ a b => always_returns a && always_returns b
  | _ => false
  end.

(** [s] has no jump. *)
Fixpoint goto_free (s : statement) : bool :=
  match s with
  | Sgoto _ => false
  | Ssequence a b => goto_free a && goto_free b
  | Sifthenelse _ a b => goto_free a && goto_free b
  | Sloop a b => goto_free a && goto_free b
  | Sswitch _ cases => goto_free_cases cases
  | Slabel _ a => goto_free a
  | _ => true
  end
with goto_free_cases (cases : labeled_statements) : bool :=
  match cases with
  | LSnil => true
  | LScons _ s rest => goto_free s && goto_free_cases rest
  end.

(** [s] has the label [L] somewhere in it. *)
Fixpoint labelled (L : label) (s : statement) : bool :=
  match s with
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => labelled L a || labelled L b
  | Sswitch _ cases => labelled_cases L cases
  | Slabel l a => Pos.eqb l L || labelled L a
  | _ => false
  end
with labelled_cases (L : label) (cases : labeled_statements) : bool :=
  match cases with
  | LSnil => false
  | LScons _ s rest => labelled L s || labelled_cases L rest
  end.

(** New.  No statement before the label has a label of the same name in
    it.  A jump in Clight goes to the first label of that name in the
    body, so without this it could go somewhere else than to the code
    that [label_parts] found. *)
Fixpoint label_first (L : label) (s : statement) : bool :=
  match s with
  | Slabel l t => Pos.eqb l L
  | Ssequence (Slabel l t) rest =>
      if Pos.eqb l L then true else negb (labelled L t) && label_first L rest
  | Ssequence a rest => negb (labelled L a) && label_first L rest
  | _ => false
  end.

(** ** The removal *)

(** The body with its jumps to [L] removed.  [None] if a check fails.

    - The code at the label is [closed] and [always_returns]: it may be
      run anywhere in the function with the same effect, and it never
      runs on into what follows the place it was put.
    - New: [label_first].
    - New: no jump is left.  So every jump of the function went to [L]. *)
Definition remove_jumps_body (L : label) (body : statement) : option statement :=
  match find_tail L body with
  | Some tail =>
      let body' := drop_label L (subst_goto L tail body) in
      if closed tail && always_returns tail && label_first L body
         && goto_free body'
      then Some body'
      else None
  | None => None
  end.

Definition remove_jumps (L : label) (f : function) : option function :=
  match remove_jumps_body L (fn_body f) with
  | Some body =>
      Some {| fn_return := fn_return f; fn_callconv := fn_callconv f;
              fn_params := fn_params f; fn_vars := fn_vars f;
              fn_temps := fn_temps f; fn_body := body |}
  | None => None
  end.

(** ** A whole program

    [which] names the functions to change, each with its label.  Every
    other definition is left as it is. *)
Definition label_for (which : list (ident * label)) (id : ident) : option label :=
  match find (fun x => Pos.eqb (fst x) id) which with
  | Some x => Some (snd x)
  | None => None
  end.

Definition remove_jumps_globdef (which : list (ident * label))
    (d : ident * globdef Clight.fundef type)
  : option (ident * globdef Clight.fundef type) :=
  match d with
  | (id, Gfun (Internal f)) =>
      match label_for which id with
      | Some L =>
          match remove_jumps L f with
          | Some f' => Some (id, Gfun (Internal f'))
          | None => None
          end
      | None => Some d
      end
  | _ => Some d
  end.

Fixpoint remove_jumps_globdefs (which : list (ident * label))
    (ds : list (ident * globdef Clight.fundef type))
  : option (list (ident * globdef Clight.fundef type)) :=
  match ds with
  | [] => Some []
  | d :: rest =>
      match remove_jumps_globdef which d, remove_jumps_globdefs which rest with
      | Some d', Some rest' => Some (d' :: rest')
      | _, _ => None
      end
  end.

(** The program with the jumps of the named functions removed.  [None] if
    the removal refuses one of them. *)
Definition remove_jumps_program (which : list (ident * label))
    (p : Clight.program) : option Clight.program :=
  match remove_jumps_globdefs which (prog_defs p) with
  | Some defs =>
      Some {| prog_defs := defs;
              prog_public := prog_public p;
              prog_main := prog_main p;
              prog_types := prog_types p;
              prog_comp_env := prog_comp_env p;
              prog_comp_env_eq := prog_comp_env_eq p |}
  | None => None
  end.
