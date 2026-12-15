(** * The removal, run on [inflate] and on [inflateBack]

    Each result here is computed by Rocq from the function that clightgen
    gives, and checked when this file is compiled. *)

From compcert Require Import Coqlib AST Ctypes Clight.
From Stdlib Require Import List ZArith.
Require Import GotoElim Leave.
Require inflate_clight infback_clight inffast_clight.
Import ListNotations.
Local Open Scope Z_scope.

(** What is counted of a function's body: statements, jumps, labels,
    loops, loops that run their body once, [switch]es, returns, calls. *)
Definition census (s : statement) : list Z :=
  [count is_any s; count is_goto s; count is_label s; count is_loop s;
   count is_once s; count is_switch s; count is_return s; count is_call s].

(** ** [inflate] *)

Definition inflate_body := fn_body inflate_clight.f_inflate.

Example inflate_before :
  census inflate_body = [1574; 37; 1; 116; 85; 2; 6; 25].
Proof. vm_compute. reflexivity. Qed.

(** The removal of [spikes/transfer] refuses it. *)
Example strict_refuses_inflate :
  transform_function inflate_clight._inf_leave inflate_clight.f_inflate = None.
Proof. vm_compute. reflexivity. Qed.

(** The code at the label is found, and returns on every path.  It is
    refused for a [break]: it begins with a macro that is written
    [do ... while (0)], which clightgen gives as a loop that ends in one.
    The weaker condition allows that. *)
Example why_refused :
  option_map (fun t => (census t, straight t, closed t, always_returns t))
             (find_tail inflate_clight._inf_leave inflate_body)
  = Some ([94; 0; 0; 1; 1; 0; 2; 3], false, true, true).
Proof. vm_compute. reflexivity. Qed.

(** The function with its jumps removed under the weaker condition.  It
    is computed so that the names in it stay names, which VST needs. *)
Definition f_inflate_leave : function :=
  ltac:(let r := eval cbv beta iota zeta delta
            [transform_function' elim_tail_goto' tail_ok' closed closed_at
             closed_cases always_returns find_tail subst_goto
             subst_goto_cases drop_label andb orb Pos.eqb
             inflate_clight._inf_leave inflate_clight.f_inflate
             fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
          in (transform_function' inflate_clight._inf_leave
                                  inflate_clight.f_inflate) in
        lazymatch r with Some ?g => exact g end).

Example made_inflate :
  transform_function' inflate_clight._inf_leave inflate_clight.f_inflate
  = Some f_inflate_leave.
Proof. vm_compute. reflexivity. Qed.

(** No jump and no label is left.  There are 37 more copies of the 94
    statements at the label: 1574 - 37 - 1 + 37 * 94 = 5014. *)
Example inflate_after :
  census (fn_body f_inflate_leave) = [5014; 0; 0; 153; 122; 2; 80; 136].
Proof. vm_compute. reflexivity. Qed.

Example inflate_no_jump : goto_free (fn_body f_inflate_leave) = true.
Proof. vm_compute. reflexivity. Qed.

(** Every loop that runs once is plain after the removal: none has a
    [break] or a [continue] of its own inside it.  Before it, 41 of the
    85 held a jump. *)
Example once_plain :
  (count is_once_plain inflate_body,
   count is_once_plain (fn_body f_inflate_leave)) = (44, 122).
Proof. vm_compute. reflexivity. Qed.

(** The two [switch]es: how many cases, how many can run on into the
    next, how many statements.  The first is the one over the state. *)
Example inflate_switches :
  switches inflate_body = [(33, 23, 1442); (4, 0, 17)].
Proof. vm_compute. reflexivity. Qed.

(** ** [inflateBack] *)

Definition back_body := fn_body infback_clight.f_inflateBack.

Example back_before :
  census back_body = [910; 21; 1; 87; 65; 2; 2; 25].
Proof. vm_compute. reflexivity. Qed.

(** Here the code at the label has no loop, and the removal of
    [spikes/transfer] applies as it is. *)
Example back_tail :
  option_map (fun t => (census t, straight t, always_returns t))
             (find_tail infback_clight._inf_leave back_body)
  = Some ([16; 0; 0; 0; 0; 0; 1; 1], true, true).
Proof. vm_compute. reflexivity. Qed.

Definition f_inflateBack_leave : function :=
  ltac:(let r := eval cbv beta iota zeta delta
            [transform_function elim_tail_goto tail_ok straight
             straight_cases always_returns find_tail subst_goto
             subst_goto_cases drop_label andb orb Pos.eqb
             infback_clight._inf_leave infback_clight.f_inflateBack
             fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
          in (transform_function infback_clight._inf_leave
                                 infback_clight.f_inflateBack) in
        lazymatch r with Some ?g => exact g end).

Example made_back :
  transform_function infback_clight._inf_leave infback_clight.f_inflateBack
  = Some f_inflateBack_leave.
Proof. vm_compute. reflexivity. Qed.

(** The weaker condition gives the same function. *)
Example made_back_weaker :
  transform_function' infback_clight._inf_leave infback_clight.f_inflateBack
  = Some f_inflateBack_leave.
Proof. vm_compute. reflexivity. Qed.

(** 910 - 21 - 1 + 21 * 16 = 1224. *)
Example back_after :
  census (fn_body f_inflateBack_leave) = [1224; 0; 0; 87; 65; 2; 23; 46].
Proof. vm_compute. reflexivity. Qed.

Example back_no_jump : goto_free (fn_body f_inflateBack_leave) = true.
Proof. vm_compute. reflexivity. Qed.

(** ** [inflate_fast]

    Its two labels are inside loops, and its two jumps go backward.
    Neither removal applies, as was expected: that is for another
    spike. *)
Definition fast_body := fn_body inffast_clight.f_inflate_fast.

Example fast_census : census fast_body = [308; 2; 2; 7; 0; 0; 1; 0].
Proof. vm_compute. reflexivity. Qed.

Example fast_not_removed :
  (elim_tail_goto' inffast_clight._dolen fast_body,
   elim_tail_goto' inffast_clight._dodist fast_body) = (None, None).
Proof. vm_compute. reflexivity. Qed.
