(** * The eighteen copies of zlib, by what stands on each side

    [Overlap.v] shows that the split and the copy differ where source and
    destination overlap in part.  This file looks at the copies zlib
    makes: four in [inflate_table], seven in [inflate], seven in
    [inflateBack].  Each result is computed by Rocq from the function
    that clightgen gives.

    - Every one has a local variable of the function on one side, whole:
      [here] or [last].  The other side is that kind too, or is reached
      through a pointer.
    - Each of those variables is declared in its function with the type
      of the structure, so its block is four bytes.
    - Neither is used anywhere but as a whole side of a copy, or by one
      of its fields.  So the address of neither is taken.

    What this does not show.  These are counts of shapes.  That a copy
    with such a side cannot overlap in part is argued in the README, from
    [Overlap.only_four_bytes], and is not proven as a theorem about
    programs. *)

From compcert Require Import Coqlib AST Ctypes Clight Clightdefs.
From Stdlib Require Import List ZArith.
Require inflate_clight infback_clight inftrees_clight.
Import ListNotations.
Local Open Scope Z_scope.

(** A side of a copy: a variable of the function, whole, or anything
    else, which is a place reached through a pointer. *)
Inductive side : Type := Local (x : ident) | Through.

Definition side_of (e : expr) : side :=
  match e with
  | Evar x _ => Local x
  | _ => Through
  end.

Fixpoint copies (s : statement) : list (side * side) :=
  match s with
  | Sassign l r =>
      match typeof l with
      | Tstruct _ _ => [(side_of l, side_of r)]
      | _ => []
      end
  | Ssequence a b | Sifthenelse _ a b | Sloop a b => copies a ++ copies b
  | Sswitch _ ls => copies_ls ls
  | Slabel _ a => copies a
  | _ => []
  end
with copies_ls (ls : labeled_statements) : list (side * side) :=
  match ls with
  | LSnil => []
  | LScons _ s r => copies s ++ copies_ls r
  end.

(** How often the variable [x] is named in an expression other than to
    take one of its fields.  Taking its address counts. *)
Fixpoint bare (x : ident) (e : expr) : Z :=
  match e with
  | Evar y _ => if Pos.eqb x y then 1 else 0
  | Efield (Evar _ _) _ _ => 0
  | Efield a _ _ | Ederef a _ | Eaddrof a _ | Eunop _ a _ | Ecast a _ => bare x a
  | Ebinop _ a b _ => bare x a + bare x b
  | _ => 0
  end.

Definition bare_list (x : ident) (l : list expr) : Z :=
  fold_right (fun e n => bare x e + n) 0 l.

Definition whole (e : expr) : bool :=
  match e with Evar _ _ => true | _ => false end.

(** The same over a statement.  A whole side of a copy is not counted. *)
Fixpoint bare_in (x : ident) (s : statement) : Z :=
  match s with
  | Sassign l r =>
      match typeof l with
      | Tstruct _ _ =>
          (if whole l then 0 else bare x l) + (if whole r then 0 else bare x r)
      | _ => bare x l + bare x r
      end
  | Sset _ e => bare x e
  | Scall _ f args => bare x f + bare_list x args
  | Sbuiltin _ _ _ args => bare_list x args
  | Ssequence a b | Sloop a b => bare_in x a + bare_in x b
  | Sifthenelse c a b => bare x c + bare_in x a + bare_in x b
  | Sreturn (Some e) => bare x e
  | Sswitch c ls => bare x c + bare_in_ls x ls
  | Slabel _ a => bare_in x a
  | _ => 0
  end
with bare_in_ls (x : ident) (ls : labeled_statements) : Z :=
  match ls with
  | LSnil => 0
  | LScons _ s r => bare_in x s + bare_in_ls x r
  end.

(** The declared type of a variable of the function. *)
Definition var_type (f : function) (x : ident) : option type :=
  option_map snd (find (fun v => Pos.eqb (fst v) x) (fn_vars f)).

(** The two variables, and the structure.  A name is a number made from
    its letters, so they are the same in the three files. *)
Definition _here : ident := inftrees_clight._here.
Definition _last : ident := inflate_clight._last.
Definition tcode : type := Tstruct inftrees_clight.__1195 noattr.

Example same_names :
  (inflate_clight._here, infback_clight._here, infback_clight._last,
   inflate_clight.__1195, infback_clight.__1195)
  = (_here, _here, _last, inftrees_clight.__1195, inftrees_clight.__1195).
Proof. vm_compute. reflexivity. Qed.

(** ** [inflate_table]: four copies, each of [here] to a place in the
    table *)
Example table_copies :
  copies (fn_body inftrees_clight.f_inflate_table)
  = [(Through, Local _here); (Through, Local _here);
     (Through, Local _here); (Through, Local _here)].
Proof. vm_compute. reflexivity. Qed.

(** ** [inflate] and [inflateBack]: seven each.  Five fill [here] from a
    table, and two copy [here] to [last]. *)
Definition seven : list (side * side) :=
  [(Local _here, Through); (Local _here, Through);
   (Local _last, Local _here);
   (Local _here, Through); (Local _here, Through);
   (Local _last, Local _here);
   (Local _here, Through)].

Example inflate_copies : copies (fn_body inflate_clight.f_inflate) = seven.
Proof. vm_compute. reflexivity. Qed.

Example back_copies : copies (fn_body infback_clight.f_inflateBack) = seven.
Proof. vm_compute. reflexivity. Qed.

(** So all eighteen have a local variable on one side. *)
Definition has_local (c : side * side) : bool :=
  match c with
  | (Local _, _) | (_, Local _) => true
  | _ => false
  end.

Example every_copy_has_a_local_side :
  forallb has_local
    (copies (fn_body inftrees_clight.f_inflate_table)
     ++ copies (fn_body inflate_clight.f_inflate)
     ++ copies (fn_body infback_clight.f_inflateBack)) = true /\
  length (copies (fn_body inftrees_clight.f_inflate_table)
          ++ copies (fn_body inflate_clight.f_inflate)
          ++ copies (fn_body infback_clight.f_inflateBack)) = 18%nat.
Proof. split; vm_compute; reflexivity. Qed.

(** ** The variables have the structure's type *)
Example locals_are_structures :
  (var_type inftrees_clight.f_inflate_table _here,
   var_type inflate_clight.f_inflate _here,
   var_type inflate_clight.f_inflate _last,
   var_type infback_clight.f_inflateBack _here,
   var_type infback_clight.f_inflateBack _last)
  = (Some tcode, Some tcode, Some tcode, Some tcode, Some tcode).
Proof. vm_compute. reflexivity. Qed.

(** ** They are used whole in a copy, or by a field, and in no other
    way *)
Example locals_are_not_named_otherwise :
  (bare_in _here (fn_body inftrees_clight.f_inflate_table),
   bare_in _here (fn_body inflate_clight.f_inflate),
   bare_in _last (fn_body inflate_clight.f_inflate),
   bare_in _here (fn_body infback_clight.f_inflateBack),
   bare_in _last (fn_body infback_clight.f_inflateBack))
  = (0, 0, 0, 0, 0).
Proof. vm_compute. reflexivity. Qed.

(** The count does find a use where there is one: taking the address of
    the variable, and passing it whole. *)
Example bare_counts :
  (bare _here (Eaddrof (Evar _here tcode) (tptr tcode)),
   bare _here (Efield (Evar _here tcode) inftrees_clight._op tuchar),
   bare_in _here (Scall None (Evar _here tcode) [Evar _here tcode]))
  = (1, 0, 2).
Proof. vm_compute. reflexivity. Qed.
