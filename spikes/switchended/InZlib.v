(** * Where zlib has a [switch] that runs off its end

    The count of [Count.v], taken over zlib as [../forwardjumps]
    translates it: for each function that has a [switch], how many it
    has, and how many of them have a last case that does not end by
    leaving.  Those are the ones VST's rule cannot take as written.

    Of the 12 that zlib has, 9 run off the end.  [inflate],
    [inflateBack] and [inflate_table] have one each. *)

From compcert Require Import Coqlib AST Ctypes Clight.
From Stdlib Require Import List.
Require Import EndSwitch Count.
Require inflate_clight inftrees_clight infback_clight inffast_clight
        deflate_clight gzlib_clight gzread_clight zutil_clight.
Import ListNotations.

(** For each function of a program that has a [switch]: its name, how
    many it has, and how many of them run off the end. *)
Definition census (p : Clight.program) : list (ident * nat * nat) :=
  flat_map (fun d =>
    match d with
    | (id, Gfun (Internal f)) =>
        match switches (fn_body f) with
        | O => []
        | n => [(id, n, runs_off (fn_body f))]
        end
    | _ => []
    end) (prog_defs p).

(** Decompression. *)
Example in_inflate :
  census inflate_clight.prog = [(inflate_clight._inflate, 2, 1)]%nat.
Proof. vm_compute. reflexivity. Qed.

Example in_inftrees :
  census inftrees_clight.prog = [(inftrees_clight._inflate_table, 1, 1)]%nat.
Proof. vm_compute. reflexivity. Qed.

Example in_infback :
  census infback_clight.prog = [(infback_clight._inflateBack, 2, 1)]%nat.
Proof. vm_compute. reflexivity. Qed.

Example in_inffast : census inffast_clight.prog = [].
Proof. vm_compute. reflexivity. Qed.

(** The rest of zlib that has a [switch]. *)
Example in_deflate :
  census deflate_clight.prog = [(deflate_clight._deflateBound_z, 1, 1)]%nat.
Proof. vm_compute. reflexivity. Qed.

Example in_gzlib :
  census gzlib_clight.prog = [(gzlib_clight._gz_open, 1, 1)]%nat.
Proof. vm_compute. reflexivity. Qed.

Example in_gzread :
  census gzread_clight.prog = [(gzread_clight._gz_fetch, 1, 0)]%nat.
Proof. vm_compute. reflexivity. Qed.

Example in_zutil :
  census zutil_clight.prog = [(zutil_clight._zlibCompileFlags, 4, 4)]%nat.
Proof. vm_compute. reflexivity. Qed.
