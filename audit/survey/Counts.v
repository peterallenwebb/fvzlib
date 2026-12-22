(** * Counts of what a function of zlib holds that a proof has to deal with

    Each is a count over the Clight that clightgen gives for a function.
    They are computed, not proven of anything. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import String.
Local Open Scope Z_scope.

(** ** Over every expression of a statement *)
Section Exprs.
  Variable p : expr -> Z.

  Fixpoint in_expr (e : expr) : Z :=
    p e + match e with
          | Ederef a _ | Eaddrof a _ | Eunop _ a _ | Ecast a _
          | Efield a _ _ => in_expr a
          | Ebinop _ a b _ => in_expr a + in_expr b
          | _ => 0
          end.

  Definition in_exprs (l : list expr) : Z :=
    fold_right (fun e n => in_expr e + n) 0 l.

  Fixpoint in_stmt (s : statement) : Z :=
    match s with
    | Sassign a b => in_expr a + in_expr b
    | Sset _ a => in_expr a
    | Scall _ a l => in_expr a + in_exprs l
    | Sbuiltin _ _ _ l => in_exprs l
    | Ssequence a b => in_stmt a + in_stmt b
    | Sifthenelse e a b => in_expr e + in_stmt a + in_stmt b
    | Sloop a b => in_stmt a + in_stmt b
    | Sswitch e ls => in_expr e + in_cases ls
    | Sreturn (Some e) => in_expr e
    | Slabel _ a => in_stmt a
    | _ => 0
    end
  with in_cases (ls : labeled_statements) : Z :=
    match ls with
    | LSnil => 0
    | LScons _ a r => in_stmt a + in_cases r
    end.
End Exprs.

(** ** Over every statement *)
Section Stmts.
  Variable q : statement -> Z.

  Fixpoint of_stmt (s : statement) : Z :=
    q s + match s with
          | Ssequence a b | Sloop a b | Sifthenelse _ a b =>
              of_stmt a + of_stmt b
          | Sswitch _ ls => of_cases ls
          | Slabel _ a => of_stmt a
          | _ => 0
          end
  with of_cases (ls : labeled_statements) : Z :=
    match ls with
    | LSnil => 0
    | LScons _ a r => of_stmt a + of_cases r
    end.
End Stmts.

(** ** What is counted in an expression *)
Definition is_ptr (t : type) : bool :=
  match t with Tpointer _ _ | Tarray _ _ _ => true | _ => false end.
Definition is_int (t : type) : bool :=
  match t with Tint _ _ _ | Tlong _ _ => true | _ => false end.
Definition pointee (t : type) : option type :=
  match t with Tpointer u _ | Tarray u _ _ => Some u | _ => None end.
Definition int_bytes (t : type) : option Z :=
  match t with
  | Tint I8 _ _ | Tint IBool _ _ => Some 1
  | Tint I16 _ _ => Some 2
  | Tint I32 _ _ => Some 4
  | Tlong _ _ => Some 8
  | _ => None
  end.

(* Two pointers compared for order. *)
Definition ptr_order (e : expr) : Z :=
  match e with
  | Ebinop (Olt | Ogt | Ole | Oge) a b _ =>
      if andb (is_ptr (typeof a)) (is_ptr (typeof b)) then 1 else 0
  | _ => 0
  end.
(* One pointer subtracted from another. *)
Definition ptr_diff (e : expr) : Z :=
  match e with
  | Ebinop Osub a b _ =>
      if andb (is_ptr (typeof a)) (is_ptr (typeof b)) then 1 else 0
  | _ => 0
  end.
(* A member of a union read or written. *)
Definition union_member (e : expr) : Z :=
  match e with
  | Efield a _ _ => match typeof a with Tunion _ _ => 1 | _ => 0 end
  | _ => 0
  end.
(* A pointer to numbers of one size made into a pointer to numbers of
   another size: [wider] says which way. *)
Definition resize_cast (wider : bool) (e : expr) : Z :=
  match e with
  | Ecast a (Tpointer u _) =>
      match pointee (typeof a) with
      | Some v =>
          match int_bytes v, int_bytes u with
          | Some m, Some n =>
              if wider then (if m <? n then 1 else 0)
              else (if n <? m then 1 else 0)
          | _, _ => 0
          end
      | None => 0
      end
  | _ => 0
  end.
(* A pointer made into a number, and a number that is not a constant
   made into a pointer. *)
Definition ptr_to_int (e : expr) : Z :=
  match e with
  | Ecast a t => if andb (is_ptr (typeof a)) (is_int t) then 1 else 0
  | _ => 0
  end.
Definition int_to_ptr (e : expr) : Z :=
  match e with
  | Ecast a (Tpointer _ _) =>
      if is_int (typeof a)
      then match a with Econst_int _ _ | Econst_long _ _ => 0 | _ => 1 end
      else 0
  | _ => 0
  end.

(** ** A member of a union, by its name: read, written, or its address
    taken *)
Definition is_member (m : ident) (e : expr) : bool :=
  match e with
  | Efield a f _ =>
      match typeof a with Tunion _ _ => Pos.eqb f m | _ => false end
  | _ => false
  end.
Definition member_used (m : ident) (e : expr) : Z :=
  if is_member m e then 1 else 0.
Definition member_stored (m : ident) (s : statement) : Z :=
  match s with
  | Sassign a _ => if is_member m a then 1 else 0
  | _ => 0
  end.
Definition member_addressed (m : ident) (e : expr) : Z :=
  match e with
  | Eaddrof a _ => if is_member m a then 1 else 0
  | _ => 0
  end.

(** ** What is counted in a statement *)
Definition a_statement s := match s with Ssequence _ _ => 0 | _ => 1 end.
Definition a_loop s := match s with Sloop _ _ => 1 | _ => 0 end.
Definition a_jump s := match s with Sgoto _ => 1 | _ => 0 end.
Definition a_label s := match s with Slabel _ _ => 1 | _ => 0 end.
Definition a_builtin s := match s with Sbuiltin _ _ _ _ => 1 | _ => 0 end.
(* A statement that VST's first check refuses because it copies a
   structure. *)
Definition a_copy (s : statement) : Z :=
  match s with
  | Ssequence _ _ | Sifthenelse _ _ _ | Sloop _ _ | Sswitch _ _
  | Slabel _ _ => 0
  | _ => match check_norm_stmt s with DE_copy _ => 1 | _ => 0 end
  end.
(* A call through a pointer to a function. *)
Definition a_pointer_call s :=
  match s with
  | Scall _ (Evar _ _) _ => 0
  | Scall _ _ _ => 1
  | _ => 0
  end.

(** ** The functions called by name *)
Fixpoint called (s : statement) : list ident :=
  match s with
  | Scall _ (Evar id _) _ => [id]
  | Ssequence a b | Sloop a b | Sifthenelse _ a b => called a ++ called b
  | Sswitch _ ls => called_cases ls
  | Slabel _ a => called a
  | _ => []
  end
with called_cases (ls : labeled_statements) : list ident :=
  match ls with
  | LSnil => []
  | LScons _ a r => called a ++ called_cases r
  end.

Definition defs_t := list (ident * globdef Clight.fundef type).

(* What a called name is: a function of the same file, or one from
   outside it with its name and whether it takes a variable number of
   arguments. *)
Inductive callee := Same | Outside (name : string) (variadic : bool).

Definition callee_of (defs : defs_t) (id : ident) : option callee :=
  match find (fun d => Pos.eqb (fst d) id) defs with
  | Some (_, Gfun (Internal _)) => Some Same
  | Some (_, Gfun (External ef _ _ cc)) =>
      Some (Outside
              (match ef with
               | EF_external n _ | EF_builtin n _ | EF_runtime n _ => n
               | EF_malloc => "malloc"
               | EF_free => "free"
               | EF_memcpy _ _ => "memcpy"
               | _ => "?"
               end)
              (match cc_vararg cc with Some _ => true | None => false end))
  | _ => None
  end.

Fixpoint outside (defs : defs_t) (ids : list ident) : list (string * bool) :=
  match ids with
  | [] => []
  | id :: r =>
      match callee_of defs id with
      | Some (Outside n v) => (n, v) :: outside defs r
      | _ => outside defs r
      end
  end.
Fixpoint same (defs : defs_t) (ids : list ident) : Z :=
  match ids with
  | [] => 0
  | id :: r =>
      match callee_of defs id with
      | Some Same => 1 + same defs r
      | _ => same defs r
      end
  end.

(** ** The row for one function *)
Record row := {
  statements : Z; loops : Z;
  jumps : Z; labels : Z; copies : Z;
  variadic : bool;
  union_members : Z;
  pointers_ordered : Z; pointers_subtracted : Z;
  casts_to_wider : Z; casts_to_narrower : Z;
  pointers_to_numbers : Z; numbers_to_pointers : Z;
  pointer_calls : Z; builtins : Z;
  addressed_locals : Z;
  calls_same_file : Z;
  calls_outside : list (string * bool)
}.

Definition survey (defs : defs_t) (f : function) : row :=
  let b := fn_body f in
  {| statements := of_stmt a_statement b; loops := of_stmt a_loop b;
     jumps := of_stmt a_jump b; labels := of_stmt a_label b;
     copies := of_stmt a_copy b;
     variadic := match cc_vararg (fn_callconv f) with
                 | Some _ => true | None => false end;
     union_members := in_stmt union_member b;
     pointers_ordered := in_stmt ptr_order b;
     pointers_subtracted := in_stmt ptr_diff b;
     casts_to_wider := in_stmt (resize_cast true) b;
     casts_to_narrower := in_stmt (resize_cast false) b;
     pointers_to_numbers := in_stmt ptr_to_int b;
     numbers_to_pointers := in_stmt int_to_ptr b;
     pointer_calls := of_stmt a_pointer_call b;
     builtins := of_stmt a_builtin b;
     addressed_locals := Zlength (fn_vars f);
     calls_same_file := same defs (called b);
     calls_outside := outside defs (called b) |}.

(** ** Reads and writes of one member of a union

    A member is written where it is what an assignment stores into, and
    read everywhere else it stands, but where its address is taken:
    the third number counts those. *)
Definition member_row (m : ident) (f : function) : Z * Z * Z :=
  let b := fn_body f in
  (in_stmt (member_used m) b - of_stmt (member_stored m) b
   - in_stmt (member_addressed m) b,
   of_stmt (member_stored m) b,
   in_stmt (member_addressed m) b).
