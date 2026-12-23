(** * A function pointer whose contract is known can be held as one of
      which nothing is known *)
Require Import VST.floyd.proofauto.
Require Import Contracts.
Require Import inflate_clight.
Require Import InitContracts.

Section TOKEN.
Variable token : val -> Z -> mpred.

Lemma zcalloc_any : funspec_sub (snd (zcalloc_spec token)) any_alloc.
Proof. do_funspec_sub. Qed.

Lemma zcfree_any : funspec_sub (snd (zcfree_spec token)) any_free.
Proof. do_funspec_sub. Qed.

Lemma zcalloc_ptr_any v :
  func_ptr' (snd (zcalloc_spec token)) v |-- func_ptr' any_alloc v.
Proof. apply func_ptr'_mono. apply zcalloc_any. Qed.

Lemma zcfree_ptr_any v :
  func_ptr' (snd (zcfree_spec token)) v |-- func_ptr' any_free v.
Proof. apply func_ptr'_mono. apply zcfree_any. Qed.
End TOKEN.
