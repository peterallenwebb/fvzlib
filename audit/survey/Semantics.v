(** * What CompCert's semantics of C gives for four things zlib does

    The verifier proves a program against CompCert's semantics of
    Clight.  Where that semantics gives an operation no value, no proof
    goes through a run that reaches it.  Each fact here says that one
    operation has no value.  They are facts about CompCert on the
    project's target, where a pointer is 64 bits. *)

From compcert Require Import Coqlib Integers Values Memory AST Ctypes Cop
  Clight Maps Clightdefs.

Section Target.
  Variables (ce : composite_env) (m : mem).
  Variables (b b1 b2 : block) (o o1 o2 : ptrofs).

  (** A pointer made into a number keeps being a pointer, and has no
      low bits: [(unsigned long)p & 7].  [crc32_z] does this to find
      where a word begins. *)
  Lemma pointer_as_number_is_the_pointer :
    sem_cast (Vptr b o) (tptr tuchar) tulong m = Some (Vptr b o).
  Proof. reflexivity. Qed.

  Lemma pointer_masked_has_no_value :
    sem_binary_operation ce Oand (Vptr b o) tulong (Vint (Int.repr 7)) tint m
    = None.
  Proof. reflexivity. Qed.

  (** Two pointers into different blocks of memory have no order.
      [inflateCopy] asks whether a pointer lies inside a table that it
      may not point into. *)
  Lemma pointers_apart_have_no_order :
    b1 <> b2 ->
    sem_binary_operation ce Oge (Vptr b1 o1) (tptr tuchar)
                         (Vptr b2 o2) (tptr tuchar) m = None
    /\ sem_binary_operation ce Ole (Vptr b1 o1) (tptr tuchar)
                            (Vptr b2 o2) (tptr tuchar) m = None
    /\ sem_binary_operation ce Olt (Vptr b1 o1) (tptr tuchar)
                            (Vptr b2 o2) (tptr tuchar) m = None
    /\ sem_binary_operation ce Ogt (Vptr b1 o1) (tptr tuchar)
                            (Vptr b2 o2) (tptr tuchar) m = None.
  Proof.
    intros NE.
    unfold sem_binary_operation, sem_cmp, cmp_ptr; simpl.
    unfold Val.cmplu_bool; simpl.
    destruct (eq_block b1 b2) as [E | _]; [ contradiction | ].
    destruct (Mem.valid_pointer m b1 (Ptrofs.unsigned o1)
              && Mem.valid_pointer m b2 (Ptrofs.unsigned o2));
      repeat split; reflexivity.
  Qed.

  (** Nor a difference. *)
  Lemma pointers_apart_have_no_difference :
    b1 <> b2 ->
    sem_binary_operation ce Osub (Vptr b1 o1) (tptr tuchar)
                         (Vptr b2 o2) (tptr tuchar) m = None.
  Proof.
    intros NE.
    unfold sem_binary_operation, sem_sub; simpl.
    destruct (eq_block b1 b2) as [E | _]; [ contradiction | reflexivity ].
  Qed.

  (** The null pointer subtracted from the null pointer has no value.
      [compress2_z] does this when it is given no destination and no
      room. *)
  Lemma null_minus_null_has_no_value :
    sem_binary_operation ce Osub Vnullptr (tptr tuchar)
                         Vnullptr (tptr tuchar) m = None.
  Proof. reflexivity. Qed.

  (** A pointer that was never set has no value to add 0 to.  [gzseek]
      does this on a file not yet read. *)
  Lemma unset_plus_zero_has_no_value :
    sem_binary_operation ce Oadd Vundef (tptr tuchar)
                         (Vint Int.zero) tuint m = None.
  Proof. reflexivity. Qed.
End Target.

