(** * Spike: copying a structure field by field

    VST does not support a statement that copies a whole structure.
    This file has a transformation on Clight statements that replaces
    such a statement by loads of the fields into temporaries, and stores
    of the temporaries into the fields:

<<
      a = b;        becomes       t1 = b.f1;  t2 = b.f2;  ...
                                  a.f1 = t1;  a.f2 = t2;  ...
>>

    All the loads come before all the stores.

    Nothing here is a proof that the transformation keeps a program's
    behaviour.  No ledger entry says that it does. *)

From compcert Require Import Coqlib AST Ctypes Clight.
From Stdlib Require Import List ZArith Bool.
Import ListNotations.

(** One field of the structure: its name, its type, and the temporary
    that carries it. *)
Definition carrier : Type := ident * type * ident.

Fixpoint sequence (l : list statement) : statement :=
  match l with
  | [] => Sskip
  | [s] => s
  | s :: rest => Ssequence s (sequence rest)
  end.

Definition load_field (rhs : expr) (c : carrier) : statement :=
  match c with (f, t, tmp) => Sset tmp (Efield rhs f t) end.

Definition store_field (lhs : expr) (c : carrier) : statement :=
  match c with (f, t, tmp) => Sassign (Efield lhs f t) (Etempvar tmp t) end.

Definition split (lhs rhs : expr) (cs : list carrier) : statement :=
  sequence (map (load_field rhs) cs ++ map (store_field lhs) cs).

(** Whether a statement copies the structure named [sid]. *)
Definition is_copy (sid : ident) (s : statement) : bool :=
  match s with
  | Sassign lhs _ =>
      match typeof lhs with
      | Tstruct id _ => Pos.eqb id sid
      | _ => false
      end
  | _ => false
  end.

Definition split_statement (sid : ident) (cs : list carrier) (s : statement)
  : statement :=
  match s with
  | Sassign lhs rhs => if is_copy sid s then split lhs rhs cs else s
  | _ => s
  end.

Fixpoint split_copies (sid : ident) (cs : list carrier) (s : statement)
  : statement :=
  match s with
  | Ssequence a b =>
      Ssequence (split_copies sid cs a) (split_copies sid cs b)
  | Sifthenelse e a b =>
      Sifthenelse e (split_copies sid cs a) (split_copies sid cs b)
  | Sloop a b => Sloop (split_copies sid cs a) (split_copies sid cs b)
  | Slabel l a => Slabel l (split_copies sid cs a)
  | Sswitch e cases => Sswitch e (split_cases sid cs cases)
  | _ => split_statement sid cs s
  end
with split_cases (sid : ident) (cs : list carrier) (cases : labeled_statements)
  : labeled_statements :=
  match cases with
  | LSnil => LSnil
  | LScons c s rest =>
      LScons c (split_copies sid cs s) (split_cases sid cs rest)
  end.

Definition carrier_temp (c : carrier) : ident * type :=
  match c with (_, t, tmp) => (tmp, t) end.

(** The function with its copies split.  The temporaries are added to
    those it has. *)
Definition split_function (sid : ident) (cs : list carrier) (f : function)
  : function :=
  {| fn_return := fn_return f; fn_callconv := fn_callconv f;
     fn_params := fn_params f; fn_vars := fn_vars f;
     fn_temps := fn_temps f ++ map carrier_temp cs;
     fn_body := split_copies sid cs (fn_body f) |}.

(** ** Side conditions *)

(** The temporaries are new to the function, and differ from each
    other. *)
Definition names_of (f : function) : list ident :=
  map fst (fn_params f) ++ map fst (fn_vars f) ++ map fst (fn_temps f).

Fixpoint distinct (l : list ident) : bool :=
  match l with
  | [] => true
  | x :: rest => negb (existsb (Pos.eqb x) rest) && distinct rest
  end.

Definition temps_fresh (cs : list carrier) (f : function) : bool :=
  distinct (map (fun c => fst (carrier_temp c)) cs)
  && forallb (fun c => negb (existsb (Pos.eqb (fst (carrier_temp c)))
                                     (names_of f))) cs.

(** The carriers are the members of the structure, in order, each a
    plain member of a type that is loaded and stored by value. *)
Definition by_value (t : type) : bool :=
  match access_mode t with By_value _ => true | _ => false end.

Fixpoint carriers_match (ms : members) (cs : list carrier) : bool :=
  match ms, cs with
  | [], [] => true
  | Member_plain f t :: ms', (f', t', _) :: cs' =>
      Pos.eqb f f' && (if type_eq t t' then true else false) && by_value t
      && carriers_match ms' cs'
  | _, _ => false
  end.

Fixpoint members_of (sid : ident) (defs : list composite_definition)
  : option members :=
  match defs with
  | [] => None
  | Composite id Struct ms _ :: rest =>
      if Pos.eqb id sid then Some ms else members_of sid rest
  | _ :: rest => members_of sid rest
  end.

(** The structure has no byte that is not a byte of a field: the sizes
    of its fields add up to its size. *)
Definition no_padding (ce : composite_env) (sid : ident) (ms : members)
  : bool :=
  Z.eqb (fold_right (fun m n => (Ctypes.sizeof ce (type_member m) + n)%Z) 0%Z ms)
        (Ctypes.sizeof ce (Tstruct sid noattr)).

(** ** Splitting by a list made beforehand

    [split_copies] looks at the type of what each assignment stores to.
    Computed in a way that keeps the names in a function as names, that
    does not reduce.  So the same thing is done in two steps: the list of
    which simple statements are copies is computed first, and
    [split_by] then splits by that list, looking at no type.  That the
    two give the same function is checked where they are used. *)
Fixpoint mask (sid : ident) (s : statement) : list bool :=
  match s with
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => mask sid a ++ mask sid b
  | Slabel _ a => mask sid a
  | Sswitch _ cases => mask_cases sid cases
  | _ => [is_copy sid s]
  end
with mask_cases (sid : ident) (cases : labeled_statements) : list bool :=
  match cases with
  | LSnil => []
  | LScons _ s rest => mask sid s ++ mask_cases sid rest
  end.

Definition split_marked (cs : list carrier) (marked : bool) (s : statement)
  : statement :=
  match marked, s with
  | true, Sassign lhs rhs => split lhs rhs cs
  | _, _ => s
  end.

Fixpoint split_by (cs : list carrier) (m : list bool) (s : statement)
  : statement * list bool :=
  match s with
  | Ssequence a b =>
      let (a', m1) := split_by cs m a in
      let (b', m2) := split_by cs m1 b in (Ssequence a' b', m2)
  | Sifthenelse e a b =>
      let (a', m1) := split_by cs m a in
      let (b', m2) := split_by cs m1 b in (Sifthenelse e a' b', m2)
  | Sloop a b =>
      let (a', m1) := split_by cs m a in
      let (b', m2) := split_by cs m1 b in (Sloop a' b', m2)
  | Slabel l a => let (a', m1) := split_by cs m a in (Slabel l a', m1)
  | Sswitch e cases =>
      let (cases', m1) := split_by_cases cs m cases in (Sswitch e cases', m1)
  | _ => match m with
         | marked :: rest => (split_marked cs marked s, rest)
         | [] => (s, [])
         end
  end
with split_by_cases (cs : list carrier) (m : list bool)
                    (cases : labeled_statements)
  : labeled_statements * list bool :=
  match cases with
  | LSnil => (LSnil, m)
  | LScons c s rest =>
      let (s', m1) := split_by cs m s in
      let (rest', m2) := split_by_cases cs m1 rest in (LScons c s' rest', m2)
  end.

Definition split_function_by (cs : list carrier) (m : list bool) (f : function)
  : function :=
  {| fn_return := fn_return f; fn_callconv := fn_callconv f;
     fn_params := fn_params f; fn_vars := fn_vars f;
     fn_temps := fn_temps f ++ map carrier_temp cs;
     fn_body := fst (split_by cs m (fn_body f)) |}.
