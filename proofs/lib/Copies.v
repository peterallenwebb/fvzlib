(** * Splitting a copy of a structure into its fields

    VST refuses a statement that copies a whole structure.  zlib's
    [inflate], [inflateBack] and [inflate_table] have eighteen, each a
    copy of an entry of a decoding table: four bytes, in fields of one,
    one and two.  The split here writes such a copy as loads of the three
    fields into three new temporaries, and stores of them:

<<
      a = b;        becomes       t1 = b.f1;  t2 = b.f2;  t3 = b.f3;
                                  a.f1 = t1;  a.f2 = t2;  a.f3 = t3;
>>

    All the loads come before all the stores.

    This file is the split and what it checks.  [CopiesSound.v] proves
    that it keeps the behaviour of the program.

    The split was first written in [spikes/structcopies/Split.v].  The
    functions here compute the same body.  They check more: what is
    marked "new" below, which the proof needed.

    It is for a structure of the shape of zlib's [code] and for no other:
    three fields, of types [unsigned char], [unsigned char] and [unsigned
    short], with no padding.

    Needs CompCert only. *)

From compcert Require Import Coqlib Integers AST Ctypes Clight Maps Errors.
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.

(** ** What is split

    The structure, its three fields, and the three temporaries that
    carry them. *)
Record shape : Type := {
  sh_struct : ident;
  sh_f1 : ident; sh_f2 : ident; sh_f3 : ident;
  sh_t1 : ident; sh_t2 : ident; sh_t3 : ident
}.

Section SPLIT.
Variable S : shape.

Definition tstruct : type := Tstruct (sh_struct S) noattr.
Definition tuchar : type := Tint I8 Unsigned noattr.
Definition tushort : type := Tint I16 Unsigned noattr.

(** ** The parts *)

Definition load1 (rhs : expr) : statement :=
  Sset (sh_t1 S) (Efield rhs (sh_f1 S) tuchar).
Definition load2 (rhs : expr) : statement :=
  Sset (sh_t2 S) (Efield rhs (sh_f2 S) tuchar).
Definition load3 (rhs : expr) : statement :=
  Sset (sh_t3 S) (Efield rhs (sh_f3 S) tushort).
Definition store1 (lhs : expr) : statement :=
  Sassign (Efield lhs (sh_f1 S) tuchar) (Etempvar (sh_t1 S) tuchar).
Definition store2 (lhs : expr) : statement :=
  Sassign (Efield lhs (sh_f2 S) tuchar) (Etempvar (sh_t2 S) tuchar).
Definition store3 (lhs : expr) : statement :=
  Sassign (Efield lhs (sh_f3 S) tushort) (Etempvar (sh_t3 S) tushort).

(** One copy, split. *)
Definition split (lhs rhs : expr) : statement :=
  Ssequence (load1 rhs)
  (Ssequence (load2 rhs)
  (Ssequence (load3 rhs)
  (Ssequence (store1 lhs)
  (Ssequence (store2 lhs)
             (store3 lhs))))).

(** Whether a statement copies the structure. *)
Definition is_copy (s : statement) : bool :=
  match s with
  | Sassign lhs _ =>
      match typeof lhs with
      | Tstruct id _ => Pos.eqb id (sh_struct S)
      | _ => false
      end
  | _ => false
  end.

(** Every copy in a statement, split.  [on] is false for a function that
    is left as it is. *)
Fixpoint split_copies (on : bool) (s : statement) : statement :=
  match s with
  | Sassign lhs rhs => if on && is_copy s then split lhs rhs else s
  | Ssequence a b => Ssequence (split_copies on a) (split_copies on b)
  | Sifthenelse e a b =>
      Sifthenelse e (split_copies on a) (split_copies on b)
  | Sloop a b => Sloop (split_copies on a) (split_copies on b)
  | Slabel l a => Slabel l (split_copies on a)
  | Sswitch e cases => Sswitch e (split_cases on cases)
  | _ => s
  end
with split_cases (on : bool) (cases : labeled_statements) : labeled_statements :=
  match cases with
  | LSnil => LSnil
  | LScons c s rest =>
      LScons c (split_copies on s) (split_cases on rest)
  end.

(** ** What is checked *)

(** New.  The temporary [x] is read nowhere in an expression. *)
Fixpoint reads (x : ident) (e : expr) : bool :=
  match e with
  | Etempvar y _ => Pos.eqb x y
  | Ederef a _ | Eaddrof a _ | Eunop _ a _ | Ecast a _ | Efield a _ _ =>
      reads x a
  | Ebinop _ a b _ => reads x a || reads x b
  | _ => false
  end.

Definition reads_list (x : ident) (l : list expr) : bool :=
  existsb (reads x) l.

Fixpoint reads_in (x : ident) (s : statement) : bool :=
  match s with
  | Sassign a b => reads x a || reads x b
  | Sset _ a => reads x a
  | Scall _ a l => reads x a || reads_list x l
  | Sbuiltin _ _ _ l => reads_list x l
  | Ssequence a b | Sloop a b => reads_in x a || reads_in x b
  | Sifthenelse c a b => reads x c || reads_in x a || reads_in x b
  | Sreturn (Some a) => reads x a
  | Sswitch c cases => reads x c || reads_cases x cases
  | Slabel _ a => reads_in x a
  | _ => false
  end
with reads_cases (x : ident) (cases : labeled_statements) : bool :=
  match cases with
  | LSnil => false
  | LScons _ s rest => reads_in x s || reads_cases x rest
  end.

(** No expression of [s] reads one of the three temporaries. *)
Definition carriers_unread (s : statement) : bool :=
  negb (reads_in (sh_t1 S) s) && negb (reads_in (sh_t2 S) s)
  && negb (reads_in (sh_t3 S) s).

(** The three temporaries differ from each other. *)
Definition carriers_distinct : bool :=
  negb (Pos.eqb (sh_t1 S) (sh_t2 S)) && negb (Pos.eqb (sh_t1 S) (sh_t3 S))
  && negb (Pos.eqb (sh_t2 S) (sh_t3 S)).

(** New.  An expression whose value does not depend on what memory
    holds: it reads no variable and nothing through a pointer. *)
Fixpoint quiet (e : expr) : bool :=
  match e with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _
  | Etempvar _ _ | Esizeof _ _ | Ealignof _ _ => true
  | Eunop _ a _ | Ecast a _ => quiet a
  | Ebinop _ a b _ => quiet a && quiet b
  | _ => false
  end.

(** New.  A variable of the function that holds one structure, named
    whole: it has the type of the structure, and the function declares
    it. *)
Definition is_local (f : function) (e : expr) : bool :=
  match e with
  | Evar x ty =>
      type_eq ty tstruct
      && existsb (fun v => Pos.eqb x (fst v)) (fn_vars f)
  | _ => false
  end.

(** A place reached through a pointer whose value does not depend on
    memory. *)
Definition is_quiet_place (e : expr) : bool :=
  match e with
  | Ederef a ty => type_eq ty tstruct && quiet a
  | _ => false
  end.

(** New.  A copy that may be split: the destination is such a variable,
    or it is such a place and the source is such a variable.  Both sides
    have the type of the structure. *)
Definition copy_ok (f : function) (lhs rhs : expr) : bool :=
  type_eq (typeof lhs) tstruct && type_eq (typeof rhs) tstruct
  && (is_local f lhs || (is_quiet_place lhs && is_local f rhs)).

(** Every copy of the structure in [s] may be split. *)
Fixpoint copies_ok (f : function) (s : statement) : bool :=
  match s with
  | Sassign lhs rhs => if is_copy s then copy_ok f lhs rhs else true
  | Ssequence a b | Sifthenelse _ a b | Sloop a b =>
      copies_ok f a && copies_ok f b
  | Slabel _ a => copies_ok f a
  | Sswitch _ cases => copies_cases_ok f cases
  | _ => true
  end
with copies_cases_ok (f : function) (cases : labeled_statements) : bool :=
  match cases with
  | LSnil => true
  | LScons _ s rest => copies_ok f s && copies_cases_ok f rest
  end.

(** A field is at the offset [z], and is no bit field. *)
Definition is_at (r : res (Z * bitfield)) (z : Z) : bool :=
  match r with
  | OK (d, Full) => Z.eqb d z
  | _ => false
  end.

(** The structure has the shape the split is for: three fields at 0, 1
    and 2, four bytes in all, to be copied at an alignment of two. *)
Definition shape_ok (ce : composite_env) : bool :=
  match ce ! (sh_struct S) with
  | Some co =>
      is_at (field_offset ce (sh_f1 S) (co_members co)) 0
      && is_at (field_offset ce (sh_f2 S) (co_members co)) 1
      && is_at (field_offset ce (sh_f3 S) (co_members co)) 2
      && Z.eqb (sizeof ce tstruct) 4
      && Z.eqb (alignof_blockcopy ce tstruct) 2
  | None => false
  end.

(** ** The split of a function *)

Definition carrier_temps : list (ident * type) :=
  [(sh_t1 S, tuchar); (sh_t2 S, tuchar); (sh_t3 S, tushort)].

(** New.  None of the three temporaries is a parameter of the function. *)
Definition carriers_not_params (f : function) : bool :=
  forallb (fun x => negb (existsb (Pos.eqb x) (var_names (fn_params f))))
          [sh_t1 S; sh_t2 S; sh_t3 S].

Definition function_ok (f : function) : bool :=
  carriers_distinct && carriers_not_params f
  && carriers_unread (fn_body f) && copies_ok f (fn_body f).

(** The function with its copies split.  The temporaries are added to
    those it has.  [None] if a check fails. *)
Definition split_function (f : function) : option function :=
  if function_ok f
  then Some {| fn_return := fn_return f; fn_callconv := fn_callconv f;
               fn_params := fn_params f; fn_vars := fn_vars f;
               fn_temps := fn_temps f ++ carrier_temps;
               fn_body := split_copies true (fn_body f) |}
  else None.

(** ** A whole program

    [which] names the functions to split.  Every other definition is
    left as it is. *)
Definition split_globdef (which : list ident)
    (d : ident * globdef Clight.fundef type)
  : option (ident * globdef Clight.fundef type) :=
  match d with
  | (id, Gfun (Internal f)) =>
      if existsb (Pos.eqb id) which
      then match split_function f with
           | Some f' => Some (id, Gfun (Internal f'))
           | None => None
           end
      else Some d
  | _ => Some d
  end.

Fixpoint split_globdefs (which : list ident)
    (ds : list (ident * globdef Clight.fundef type))
  : option (list (ident * globdef Clight.fundef type)) :=
  match ds with
  | [] => Some []
  | d :: rest =>
      match split_globdef which d, split_globdefs which rest with
      | Some d', Some rest' => Some (d' :: rest')
      | _, _ => None
      end
  end.

(** The program with the copies of the named functions split.  [None] if
    the structure has not the shape, or the split refuses a function. *)
Definition split_program (which : list ident) (p : Clight.program)
  : option Clight.program :=
  if shape_ok (prog_comp_env p)
  then match split_globdefs which (prog_defs p) with
       | Some defs =>
           Some {| prog_defs := defs;
                   prog_public := prog_public p;
                   prog_main := prog_main p;
                   prog_types := prog_types p;
                   prog_comp_env := prog_comp_env p;
                   prog_comp_env_eq := prog_comp_env_eq p |}
       | None => None
       end
  else None.

End SPLIT.
