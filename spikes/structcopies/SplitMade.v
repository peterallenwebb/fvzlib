(** * The split, run on the three functions that copy a structure

    Each result here is computed by Rocq from the function that clightgen
    gives, and checked when this file is compiled. *)

From compcert Require Import Coqlib AST Ctypes Clight Clightdefs Values Cop
  Memory.
From Stdlib Require Import List ZArith String.
Require Import GotoElim Leave Made Split.
Require inflate_clight infback_clight inftrees_clight.
Import ListNotations.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

(** The temporaries that carry the three fields of a [code]. *)
Definition _copy_op : ident := $"copy_op".
Definition _copy_bits : ident := $"copy_bits".
Definition _copy_val : ident := $"copy_val".

(** The structure is the same in the three files, and so are the names
    of its fields: a name is a number made from its letters. *)
Definition _code : ident := inftrees_clight.__1195.
Definition carriers : list carrier :=
  [(inftrees_clight._op, tuchar, _copy_op);
   (inftrees_clight._bits, tuchar, _copy_bits);
   (inftrees_clight._val, tushort, _copy_val)].

Example same_names :
  (inflate_clight.__1195, inflate_clight._op, inflate_clight._bits,
   inflate_clight._val, infback_clight.__1195, infback_clight._op,
   infback_clight._bits, infback_clight._val)
  = (_code, inftrees_clight._op, inftrees_clight._bits, inftrees_clight._val,
     _code, inftrees_clight._op, inftrees_clight._bits, inftrees_clight._val).
Proof. vm_compute. reflexivity. Qed.

(** ** The side conditions *)

(** The carriers are the members of the structure, in each file. *)
Example carriers_are_members :
  (option_map (fun ms => carriers_match ms carriers)
              (members_of _code inflate_clight.composites),
   option_map (fun ms => carriers_match ms carriers)
              (members_of _code infback_clight.composites),
   option_map (fun ms => carriers_match ms carriers)
              (members_of _code inftrees_clight.composites))
  = (Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.

(** The structure is four bytes, and its fields are one, one and two. *)
Example code_has_no_padding :
  (Ctypes.sizeof (prog_comp_env inftrees_clight.prog) (Tstruct _code noattr),
   option_map (no_padding (prog_comp_env inftrees_clight.prog) _code)
              (members_of _code inftrees_clight.composites),
   option_map (no_padding (prog_comp_env inflate_clight.prog) _code)
              (members_of _code inflate_clight.composites),
   option_map (no_padding (prog_comp_env infback_clight.prog) _code)
              (members_of _code infback_clight.composites))
  = (4, Some true, Some true, Some true).
Proof. vm_compute. reflexivity. Qed.

(** The temporaries are new to each function. *)
Example temps_are_fresh :
  (temps_fresh carriers inftrees_clight.f_inflate_table,
   temps_fresh carriers f_inflate_leave,
   temps_fresh carriers f_inflateBack_leave)
  = (true, true, true).
Proof. vm_compute. reflexivity. Qed.

(** ** [inflate_table] *)

Definition table_mask : list bool :=
  Eval vm_compute in mask _code (fn_body inftrees_clight.f_inflate_table).

Definition f_inflate_table_split : function :=
  ltac:(let r := eval cbv beta iota zeta delta
            [split_function_by split_by split_by_cases split_marked split
             sequence load_field store_field carrier_temp carriers
             table_mask map app fst snd
             inftrees_clight.f_inflate_table
             fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
          in (split_function_by carriers table_mask
                                inftrees_clight.f_inflate_table) in
        exact r).

Example made_table :
  split_function _code carriers inftrees_clight.f_inflate_table
  = f_inflate_table_split.
Proof. vm_compute. reflexivity. Qed.

(** Four copies, each now six statements: 240 + 4 * 5 = 260. *)
Example table_counts :
  (count is_any (fn_body inftrees_clight.f_inflate_table),
   Zlength (filter (fun b => b) table_mask),
   count is_any (fn_body f_inflate_table_split))
  = (240, 4, 260).
Proof. vm_compute. reflexivity. Qed.

(** ** [inflate], with its jumps removed *)

Definition inflate_mask : list bool :=
  Eval vm_compute in mask _code (fn_body f_inflate_leave).

Definition f_inflate_split : function :=
  ltac:(let r := eval cbv beta iota zeta delta
            [split_function_by split_by split_by_cases split_marked split
             sequence load_field store_field carrier_temp carriers
             inflate_mask map app fst snd f_inflate_leave
             fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
          in (split_function_by carriers inflate_mask f_inflate_leave) in
        exact r).

Example made_inflate_split :
  split_function _code carriers f_inflate_leave = f_inflate_split.
Proof. vm_compute. reflexivity. Qed.

(** Seven copies: 5014 + 7 * 5 = 5049. *)
Example inflate_counts :
  (Zlength (filter (fun b => b) inflate_mask),
   count is_any (fn_body f_inflate_split),
   goto_free (fn_body f_inflate_split))
  = (7, 5049, true).
Proof. vm_compute. reflexivity. Qed.

(** ** [inflateBack], with its jumps removed *)

Definition back_mask : list bool :=
  Eval vm_compute in mask _code (fn_body f_inflateBack_leave).

Definition f_inflateBack_split : function :=
  ltac:(let r := eval cbv beta iota zeta delta
            [split_function_by split_by split_by_cases split_marked split
             sequence load_field store_field carrier_temp carriers
             back_mask map app fst snd f_inflateBack_leave
             fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
          in (split_function_by carriers back_mask f_inflateBack_leave) in
        exact r).

Example made_back_split :
  split_function _code carriers f_inflateBack_leave = f_inflateBack_split.
Proof. vm_compute. reflexivity. Qed.

(** Seven copies: 1224 + 7 * 5 = 1259. *)
Example back_counts :
  (Zlength (filter (fun b => b) back_mask),
   count is_any (fn_body f_inflateBack_split),
   goto_free (fn_body f_inflateBack_split))
  = (7, 1259, true).
Proof. vm_compute. reflexivity. Qed.

(** ** A catch

    A copy of a whole structure copies its bytes, whatever they are.  A
    store of a field has a step only if the value is defined: the cast
    that Clight makes at an assignment has no result for an undefined
    value.  So the split function gets stuck where it copies a field that
    was never written, and the function as it was does not. *)
Example undefined_is_not_stored :
  (sem_cast Vundef tuchar tuchar Mem.empty,
   sem_cast Vundef tushort tushort Mem.empty)
  = (None, None).
Proof. reflexivity. Qed.
