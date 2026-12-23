(** * [inflateInit2_], proven

    Against the contract drafted for it in [InitContracts.v], for both
    outcomes: a state made as [state_made] says, or no memory.

    The steps that are not plain steps of the function:

    - **The call of [zcalloc]** is through the pointer the function has
      just put in the stream.  Its contract is the assumed one.
    - **Afterwards both pointers are held as functions of which nothing
      is known,** which is how the contracts of the reset functions and
      of [inflate] ask for them: [Ptrs.v].  No call through a pointer
      follows on this path.
    - **After [memset],** which is assumed too, the block is bytes.  It
      is a state of which nothing is said, [block_is_state], because
      [zcalloc] gave it aligned; and the 24 fields the function and the
      reset functions set are then taken out of it: [state_take].
    - **The call of [inflateReset2]** is by its contract, and it answers
      [Z_OK], so the branch that frees the state is never taken. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts StateWhole Ptrs InitResets.

Section TOKEN.
Variable token : val -> Z -> mpred.

Lemma body_inflateInit2_ :
  semax_body Vprog (Gprog_init token) f_inflateInit2_ (inflateInit2__spec token).
Proof.
  start_function.
  make_func_ptr _zcalloc. make_func_ptr _zcfree.
  unfold cstring. Intros.
  assert_PROP (isptr version) as Pv by entailer!.
  branch; [ null_absurd |].
  unfold zlib_version.
  pose proof (Zlength_nonneg rest) as Lr.
  rewrite Zlength_cons. simpl app. simpl map.
  change (Zlength [Byte.repr 49; Byte.repr 46; Byte.repr 52] + 1) with 4.
  forward.
  forward.
  rewrite !Znth_0_cons.
  forward.
  rewrite Int.eq_true. simpl negb. simpl bool2val.
  branch; [ exfalso; try discriminate; try congruence |].
  forward.
  rewrite Int.eq_true. simpl negb. simpl bool2val.
  branch; [ exfalso; try discriminate; try congruence |].
  assert_PROP (isptr strm) as Ps by entailer!.
  branch; [ not_null_test | null_absurd | ].
  forward.
  forward.
  branch; [ | exfalso; apply H6; reflexivity ].
  forward. forward.
  forward.
  branch; [ | exfalso; apply H7; reflexivity ].
  forward.
  repeat apply seq_assoc1.
  forward. forward.
  forward_call (nullval, 1, 7176).
  Intros p.
  change (1 * 7176) with 7176.
  forward.
  gather_SEP (func_ptr' _ (gv _zcalloc)).
  replace_SEP 0 (func_ptr' any_alloc (gv _zcalloc)).
  { go_lower. apply (zcalloc_ptr_any token). }
  gather_SEP (func_ptr' _ (gv _zcfree)).
  replace_SEP 0 (func_ptr' any_free (gv _zcfree)).
  { go_lower. apply (zcfree_ptr_any token). }
  destruct (eq_dec p nullval) as [-> | NN].
  - (* no memory *)
    branch; [ | exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end ].
    forward.
    Exists (-4) nullval.
    rewrite if_false by lia.
    unfold cstring, zlib_version.
    rewrite Zlength_cons. simpl app. simpl map.
    change (Zlength [Byte.repr 49; Byte.repr 46; Byte.repr 52] + 1) with 4.
    entailer!.
  - Intros.
    branch; [ exfalso; apply NN; assumption |].
    forward_call (Ews, p, 0, 7176).
    (* the zeroed bytes are a state of which nothing is said *)
    sep_apply (data_at_memory_block Ews (tarray tuchar 7176)
                 (Zrepeat (Vint (Int.repr 0)) 7176) p).
    change (sizeof (tarray tuchar 7176)) with (sizeof tstate).
    rewrite (block_is_state Ews p) by assumption.
    rewrite (state_take made_fields Ews p), made_fields_are.
    Intros.
    forward. forward. forward. forward.
    forward_call (strm, shs, Ews, p, gv _zcalloc, gv _zcfree, nin, 16180, w).
    branch; [ exfalso; first [ contradiction | congruence
                             | match goal with H : _ <> _ |- _ => apply H; reflexivity end ] |].
    forward.
    Exists 0 p.
    rewrite if_true by reflexivity.
    unfold state_made, cstring, zlib_version.
    rewrite Zlength_cons. simpl app. simpl map.
    change (Zlength [Byte.repr 49; Byte.repr 46; Byte.repr 52] + 1) with 4.
    entailer!.
Qed.
End TOKEN.
