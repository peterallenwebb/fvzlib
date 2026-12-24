(** * [inflateInit2_], proven for any two allocators

    Against [inflateInit2_keep_spec]: one contract for both of the
    function's branches, which keeps on -4 what four fields of the
    stream held.

    - [D] is the default allocator: what [zcalloc] and [zcfree] are.
    - [A] is the caller's, when the caller put its own two functions
      in the stream.

    The proof knows nothing of either but the interface of
    [AllocAPI.v].  It does not read the definition of any allocator.

    It is the proof of [spikes/initclient/InitMake.v] with three things
    changed.

    - **Two cases at the start,** by whether the stream's [zalloc] is
      null.  From the call that allocates on they are one text.
    - **The call that allocates** is by the interface's contract, for
      the allocator in force, and takes the count of blocks out.
    - **Each of the two pointers is held twice afterwards:** with the
      interface's contract, which the contract gives back, and as a
      function of which nothing is known, which is how the reset
      functions ask for them. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts StateWhole.
Require Import AllocAPI.
Require Import ZClient ZBoth ZBothKeep ZResets.

(** A pointer held with the interface's contract can be held a second
    time as one of which nothing is known. *)
Lemma alloc_ptr_both (B : allocator) v :
  func_ptr' (alloc_funspec B) v
  |-- func_ptr' (alloc_funspec B) v * func_ptr' any_alloc v.
Proof.
  eapply derives_trans;
    [ apply derives_refl'; apply (split_func_ptr' (alloc_funspec B) v) | ].
  apply sepcon_derives; [ apply derives_refl | apply alloc_ptr_any ].
Qed.

Lemma free_ptr_both (B : allocator) v :
  func_ptr' (free_funspec B) v
  |-- func_ptr' (free_funspec B) v * func_ptr' any_free v.
Proof.
  eapply derives_trans;
    [ apply derives_refl'; apply (split_func_ptr' (free_funspec B) v) | ].
  apply sepcon_derives; [ apply derives_refl | apply free_ptr_any ].
Qed.

Section TWO_ALLOCATORS.
Variable D : allocator.
Variable A : allocator.

(** The contracts the proof stands on: those of the four functions it
    calls or that they call, [memset], and the default two. *)
Definition Ginit_any : funspecs :=
  [inflateStateCheck_shares_spec; inflateResetKeep_spec; inflateReset_spec;
   inflateReset2_spec; memset_spec;
   (_zcalloc, alloc_funspec D); (_zcfree, free_funspec D);
   inflateInit2_keep_spec D A].

(* From the call that allocates on.  [B] is the allocator in force,
   [za] and [zf] what the stream's two fields hold, [opq] the stream's
   [opaque].  [norm] says which case it is where the contract asks. *)
Ltac the_rest B za zf opq strm shs nin w k gv st0 ti0 to0 dt0 norm :=
  repeat apply seq_assoc1;
  forward; forward;
  forward_call (opq, 1, 7176, k, gv);
  let p := fresh "p" in
  Intros p;
  change (1 * 7176) with 7176;
  forward;
  destruct (eq_dec p nullval) as [-> | NN];
  [ (* no memory *)
    Intros;
    branch; [ | exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end ];
    forward;
    Exists (-4) nullval;
    rewrite if_false by lia;
    unfold cstring, zlib_version, in_force, or_default; norm;
    rewrite Zlength_cons; simpl app; simpl map;
    change (Zlength [Byte.repr 49; Byte.repr 46; Byte.repr 52] + 1) with 4;
    change (sizeof tstate) with 7176;
    entailer!
  | Intros;
    sep_apply (field_at_field_at_ shs tstream [StructField _total_in] ti0 strm);
    sep_apply (field_at_field_at_ shs tstream [StructField _total_out] to0 strm);
    sep_apply (field_at_field_at_ shs tstream [StructField _data_type] dt0 strm);
    branch; [ exfalso; apply NN; assumption |];
    forward_call (Ews, p, 0, 7176);
    (* the zeroed bytes are a state of which nothing is said *)
    sep_apply (data_at_memory_block Ews (tarray tuchar 7176)
                 (Zrepeat (Vint (Int.repr 0)) 7176) p);
    change (sizeof (tarray tuchar 7176)) with (sizeof tstate);
    rewrite (block_is_state Ews p) by assumption;
    rewrite (state_take made_fields Ews p), made_fields_are;
    Intros;
    forward; forward; forward; forward;
    (* each pointer is held a second time, as one of which nothing is
       known *)
    sep_apply (alloc_ptr_both B za);
    sep_apply (free_ptr_both B zf);
    Intros;
    forward_call (strm, shs, Ews, p, za, zf, nin, 16180, w);
    branch; [ exfalso; first [ contradiction | congruence
                             | match goal with H : _ <> _ |- _ => apply H; reflexivity end ] |];
    forward;
    Exists 0 p;
    rewrite if_true by reflexivity;
    sep_apply (func_ptr'_emp any_alloc za);
    sep_apply (func_ptr'_emp any_free zf);
    unfold state_made, cstring, zlib_version, in_force, or_default; norm;
    rewrite Zlength_cons; simpl app; simpl map;
    change (Zlength [Byte.repr 49; Byte.repr 46; Byte.repr 52] + 1) with 4;
    change (sizeof tstate) with 7176;
    entailer! ].

Lemma body_init_any :
  semax_body Vprog Ginit_any f_inflateInit2_ (inflateInit2_keep_spec D A).
Proof.
  start_function.
  match goal with H : fa = nullval <-> ff = nullval |- _ => rename H into Both end.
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
  destruct (eq_dec fa nullval) as [Ea | Na].
  - (* the caller gave no functions: zlib's own *)
    assert (ff = nullval) by tauto. subst fa ff.
    unfold given, in_force, opaque_given. rewrite !if_true by reflexivity.
    make_func_ptr _zcalloc. make_func_ptr _zcfree.
    forward.
    branch; [ | exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end ].
    forward. forward.
    forward.
    branch; [ | exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end ].
    forward.
    the_rest D (gv _zcalloc) (gv _zcfree) nullval strm shs nin w k gv st0 ti0 to0 dt0
      ltac:(rewrite !if_true by reflexivity).
  - (* the caller gave its own *)
    assert (Nf : ff <> nullval) by tauto.
    unfold given, in_force, opaque_given. rewrite !if_false by assumption. Intros.
    assert_PROP (isptr fa /\ isptr ff) as Pf by entailer!.
    forward.
    branch; [ exfalso; apply Na; assumption | ].
    forward.
    branch; [ exfalso; apply Nf; assumption | ].
    the_rest A fa ff opaque strm shs nin w k gv st0 ti0 to0 dt0
      ltac:(rewrite !if_false by assumption).
Qed.

End TWO_ALLOCATORS.
