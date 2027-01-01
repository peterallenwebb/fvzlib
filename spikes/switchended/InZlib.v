(** * Where zlib has a [switch] that runs off its end

    The count of [SwitchCount.v], taken over zlib as [../forwardjumps]
    translates it: for each function that has a [switch], how many it
    has, and how many of them have a last case that does not end by
    leaving.  Those are the ones VST's rule cannot take as written.

    Of the 12 that zlib has, 9 have such a last case.  [inflate],
    [inflateBack] and [inflate_table] have one each.  The count is of
    the text: it does not say that a run reaches the end of any of
    them.  The four of [zlibCompileFlags] are [default]s for a size
    that no type has on this target.

    Eight of the fifteen files that [../forwardjumps] translates are
    counted one by one, and seven of them have a [switch].  The other
    seven files have none: the last example.  The
    spike's Makefile checks that the fifteen named here are every file
    translated there, so a file added there is not left uncounted. *)

From compcert Require Import Coqlib AST Ctypes Clight.
From Stdlib Require Import List.
Require Import EndSwitch SwitchCount.
Require inflate_clight inftrees_clight infback_clight inffast_clight
        deflate_clight gzlib_clight gzread_clight zutil_clight.
Require adler32_clight compress_clight crc32_clight gzclose_clight
        gzwrite_clight trees_clight uncompr_clight.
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

(** The other seven files have no [switch].  The example is the
    collaborator's, from the review of 2027-01-01. *)
Example in_the_other_files :
  flat_map census [adler32_clight.prog; compress_clight.prog;
    crc32_clight.prog; gzclose_clight.prog; gzwrite_clight.prog;
    trees_clight.prog; uncompr_clight.prog] = [].
Proof. vm_compute. reflexivity. Qed.
