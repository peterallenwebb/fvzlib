(** * What VST's first check makes of every function of the library

    [start_function] of VST begins with a check of the whole body,
    [check_norm_stmt].  Here that check is run on each function that
    clightgen gives for the fifteen source files of the library, and the
    jumps and labels are counted. *)

Require Import VST.floyd.proofauto.
Require Import GotoElim Leave Made.
Require adler32_clight compress_clight crc32_clight deflate_clight
        gzclose_clight gzlib_clight gzread_clight gzwrite_clight
        infback_clight inffast_clight inflate_clight inftrees_clight
        trees_clight uncompr_clight zutil_clight.
Local Open Scope Z_scope.

(** A statement that VST refuses because it copies a structure. *)
Definition copies (s : statement) : Z :=
  match s with
  | Ssequence _ _ | Sifthenelse _ _ _ | Sloop _ _ | Sswitch _ _
  | Slabel _ _ => 0
  | _ => match check_norm_stmt s with DE_copy _ => 1 | _ => 0 end
  end.

(** What the check says of a whole body. *)
Inductive verdict := Accepted | Copies | Other.
Definition verdict_of (s : statement) : verdict :=
  match check_norm_stmt s with
  | DE_OK => Accepted
  | DE_copy _ => Copies
  | _ => Other
  end.

Definition variadic (f : function) : bool :=
  match cc_vararg (fn_callconv f) with None => false | Some _ => true end.

Definition functions_of (defs : list (ident * globdef Clight.fundef type))
  : list (ident * function) :=
  flat_map (fun d => match d with
                     | (id, Gfun (Internal f)) => [(id, f)]
                     | _ => []
                     end) defs.

(** A function with a jump, a label, a structure copy, or a body the
    check does not accept: its name, and the jumps, labels and copies. *)
Definition quiet (f : function) : bool :=
  (count is_goto (fn_body f) =? 0) && (count is_label (fn_body f) =? 0)
  && (count copies (fn_body f) =? 0)
  && match verdict_of (fn_body f) with Accepted => true | _ => false end.

Definition loud (defs : list (ident * globdef Clight.fundef type))
  : list (ident * (Z * Z * Z)) :=
  flat_map (fun p => if quiet (snd p) then []
                     else [(fst p, (count is_goto (fn_body (snd p)),
                                    count is_label (fn_body (snd p)),
                                    count copies (fn_body (snd p))))])
           (functions_of defs).

Definition how_many (defs : list (ident * globdef Clight.fundef type)) : Z :=
  Zlength (functions_of defs).

(** ** The four files of inflate *)

Example loud_inflate :
  loud inflate_clight.global_definitions
  = [(inflate_clight._inflate, (37, 1, 7))].
Proof. vm_compute. reflexivity. Qed.

Example loud_infback :
  loud infback_clight.global_definitions
  = [(infback_clight._inflateBack, (21, 1, 7))].
Proof. vm_compute. reflexivity. Qed.

Example loud_inffast :
  loud inffast_clight.global_definitions
  = [(inffast_clight._inflate_fast, (2, 2, 0))].
Proof. vm_compute. reflexivity. Qed.

Example loud_inftrees :
  loud inftrees_clight.global_definitions
  = [(inftrees_clight._inflate_table, (0, 0, 4))].
Proof. vm_compute. reflexivity. Qed.

(** The check refuses three functions, each for a structure copy.  It
    does not look for a jump: [inflate_fast] is accepted. *)
Example verdicts :
  (verdict_of (fn_body inflate_clight.f_inflate),
   verdict_of (fn_body infback_clight.f_inflateBack),
   verdict_of (fn_body inftrees_clight.f_inflate_table),
   verdict_of (fn_body inffast_clight.f_inflate_fast))
  = (Copies, Copies, Copies, Accepted).
Proof. vm_compute. reflexivity. Qed.

(** Removing the jumps does not change that. *)
Example verdicts_made :
  (verdict_of (fn_body f_inflate_leave), count copies (fn_body f_inflate_leave),
   verdict_of (fn_body f_inflateBack_leave),
   count copies (fn_body f_inflateBack_leave))
  = (Copies, 7, Copies, 7).
Proof. vm_compute. reflexivity. Qed.

(** ** The other eleven files: nothing *)

Example loud_others :
  (loud adler32_clight.global_definitions,
   loud compress_clight.global_definitions,
   loud crc32_clight.global_definitions,
   loud deflate_clight.global_definitions,
   loud gzclose_clight.global_definitions,
   loud gzlib_clight.global_definitions,
   loud gzread_clight.global_definitions,
   loud gzwrite_clight.global_definitions,
   loud trees_clight.global_definitions,
   loud uncompr_clight.global_definitions,
   loud zutil_clight.global_definitions)
  = ([], [], [], [], [], [], [], [], [], [], []).
Proof. vm_compute. reflexivity. Qed.

(** How many functions that is: 27 in the files of inflate, 133 in the
    others. *)
Example functions_counted :
  (how_many inflate_clight.global_definitions
   + how_many infback_clight.global_definitions
   + how_many inffast_clight.global_definitions
   + how_many inftrees_clight.global_definitions,
   how_many adler32_clight.global_definitions
   + how_many compress_clight.global_definitions
   + how_many crc32_clight.global_definitions
   + how_many deflate_clight.global_definitions
   + how_many gzclose_clight.global_definitions
   + how_many gzlib_clight.global_definitions
   + how_many gzread_clight.global_definitions
   + how_many gzwrite_clight.global_definitions
   + how_many trees_clight.global_definitions
   + how_many uncompr_clight.global_definitions
   + how_many zutil_clight.global_definitions)
  = (27, 133).
Proof. vm_compute. reflexivity. Qed.

(** One function of the library takes a variable number of arguments,
    which [start_function] also refuses to define: [gzprintf]. *)
Example variadic_functions :
  map fst (filter (fun p => variadic (snd p))
                  (functions_of gzwrite_clight.global_definitions))
  = [gzwrite_clight._gzprintf].
Proof. vm_compute. reflexivity. Qed.

(** ** The probe

    With the copies into a local structure taken out, the check accepts
    [inflate], with its jumps and without. *)
Definition f_probe_jumps : function :=
  ltac:(let r := eval cbv beta iota zeta delta
            [probe without_copies without_copies_cases is_local_copy
             inflate_clight.f_inflate
             fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
          in (probe inflate_clight.f_inflate) in exact r).

Definition f_probe_leave : function :=
  ltac:(let r := eval cbv beta iota zeta delta
            [probe without_copies without_copies_cases is_local_copy
             f_inflate_leave
             fn_return fn_callconv fn_params fn_vars fn_temps fn_body]
          in (probe f_inflate_leave) in exact r).

Example probes_made :
  (f_probe_jumps, f_probe_leave)
  = (probe inflate_clight.f_inflate, probe f_inflate_leave).
Proof. vm_compute. reflexivity. Qed.

Example probes_accepted :
  (verdict_of (fn_body f_probe_jumps), verdict_of (fn_body f_probe_leave))
  = (Accepted, Accepted).
Proof. vm_compute. reflexivity. Qed.

(** The probe takes out seven statements of [inflate] and nothing
    else. *)
Example probe_takes_seven :
  (count is_any (fn_body inflate_clight.f_inflate)
   - count is_any (fn_body f_probe_jumps),
   count (fun s => match s with Sskip => 1 | _ => 0 end) (fn_body f_probe_jumps)
   - count (fun s => match s with Sskip => 1 | _ => 0 end)
           (fn_body inflate_clight.f_inflate))
  = (0, 7).
Proof. vm_compute. reflexivity. Qed.
