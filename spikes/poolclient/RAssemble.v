(** * zlib's reporting client over the pool, verified as a whole in VST

    [whole_verified] is VST's statement for the client with its jumps
    removed and its copies split.  No proof is missing.

    - [memcpy], [memset] and [report] have their contracts by VST's
      lemma for outside functions, with nothing to prove about what
      they do.  That is where the three are assumed.
    - Fourteen functions are proven: the five of [spikes/initclient]
      that are unchanged, [inflateInit2_], [inflateEnd], zlib's
      [zcalloc] and [zcfree], the pool's two functions, the program's
      own [malloc] and [free], and [main].
    - Every other function of the program has a contract that can
      never be used.  Nothing is proven about them, and VST's
      statement says that this program never calls them.

    [sfc] is VST's [semax_func_cons] with two attempts taken out: in a
    program whose functions are named [malloc] and [free] those two do
    not fail in reasonable time.  What is proven is not changed. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.extcall_lemmas.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces.
Require Import InitContracts StateWhole HState HJoin.
Require Import AllocAPI.
Require prog_clight PoolSize Base PoolContracts MallocStd.
Require ZutilAny.
Require Import ZClient ZBoth ZBothKeep RStatement ZResets ZInitAny ZEndAny RMain.

Notation Vz := Base.Vprog (only parsing).

Ltac vac :=
  eapply semax_func_cons_int_vacuous;
  [ reflexivity | reflexivity | LookupID | LookupB
  | repeat apply Forall_cons; try apply Forall_nil; reflexivity
  | apply compute_list_norepet_e; reflexivity
  | apply compute_list_norepet_e; reflexivity
  | unfold var_sizes_ok; repeat constructor; try (simpl; rep_lia)
  | ].

(** VST's [semax_func_cons] with two attempts taken out.

    VST's tactic first tries [apply L], and later [simple apply
    tycontext_sub_refl].  Each would have to find the list of
    contracts of the lemma equal to the list in the goal, which has
    the builtins too, so neither can succeed.  In a program whose
    functions are named [malloc] and [free] neither fails in
    reasonable time; with any other two names both fail at once.  Why
    the names matter was not found.

    What is left is VST's own text: the lemma is widened to the goal's
    list by [semax_body_subsumption'] and the hypothesis that
    [try_prove_tycontext_subVG] computes. *)
Ltac sfc L :=
 repeat (eapply semax_func_cons_ext_vacuous; [reflexivity | reflexivity | LookupID | LookupB |]);
 try_prove_tycontext_subVG L;
 eapply semax_func_cons;
   [ reflexivity
   | repeat apply Forall_cons; try apply Forall_nil; try computable; reflexivity
   | unfold var_sizes_ok; repeat constructor; try (simpl; rep_lia)
   | reflexivity | LookupID | LookupB
   | eapply (@semax_body_subsumption' _ _ _ _ _ _ _ _ L);
     [ first [ apply cspecs_sub_refl
             | split3; red; apply @sub_option_get;
               repeat (apply Forall_cons; [reflexivity | ]);  apply Forall_nil ]
     | repeat (apply Forall_cons; [ reflexivity | ]); apply Forall_nil
     | apply tycontext_sub_i99; assumption ]
   | ];
 repeat (eapply semax_func_cons_ext_vacuous; [reflexivity | reflexivity | LookupID | LookupB |]);
 try apply semax_func_nil.

Ltac next :=
  match goal with
  | |- semax_func _ _ _ ((?id, _) :: _) _ => idtac "next:" id
  | |- semax_func _ _ _ nil _ => idtac "next: none"
  | |- ?g => idtac "next: other goal"
  end.

Ltac is_in := repeat (first [ left; reflexivity | right ]).
Ltac all_in :=
  repeat (apply incl_cons; [ is_in | ]); apply incl_nil_l.

(** The global variables of [inflate.c] are among those of the client. *)
Lemma variables_in : incl Contracts.Vprog Vz.
Proof. unfold Contracts.Vprog, Base.Vprog. all_in. Qed.

(** A proof made for [inflate.c], on a list of contracts that are all
    in the client's list, is a proof for the client. *)
Lemma widen (G : funspecs) (f : function) (spec : ident * funspec) :
  incl G Gr -> semax_body Contracts.Vprog G f spec -> semax_body Vz Gr f spec.
Proof.
  intros I H. eapply semax_body_subsumption; [exact H |].
  apply semax_prog.func_tycontext_sub.
  - exact variables_in.
  - exact I.
  - apply list_norepet_NoDup. apply compute_list_norepet_e. reflexivity.
Qed.

Lemma head_in : incl Gprog_head Gr.
Proof. unfold Gprog_head, Gr. all_in. Qed.

Lemma init_in : incl Gprog_init Gr.
Proof. unfold Gprog_init, Gr. all_in. Qed.

Lemma initany_in : incl (Ginit_any pool pool) Gr.
Proof. unfold Ginit_any, Gr. all_in. Qed.

Lemma endany_in : incl (Gend_any pool) Gr.
Proof. unfold Gend_any, Gr. all_in. Qed.

Lemma zutil_in : incl (ZutilAny.Gzutil pool) Gr.
Proof. unfold ZutilAny.Gzutil, Gr. all_in. Qed.

Lemma widen_zutil (f : function) (spec : ident * funspec) :
  semax_body Vz (ZutilAny.Gzutil pool) f spec -> semax_body Vz Gr f spec.
Proof.
  intros H. eapply semax_body_subsumption; [exact H |].
  apply semax_prog.func_tycontext_sub.
  - apply incl_refl.
  - exact zutil_in.
  - apply list_norepet_NoDup. apply compute_list_norepet_e. reflexivity.
Qed.

Lemma alloc_in : incl PoolContracts.Gprog_alloc Gr.
Proof. unfold PoolContracts.Gprog_alloc, Gr. all_in. Qed.

Lemma widen_pool (f : function) (spec : ident * funspec) :
  semax_body Vz PoolContracts.Gprog_alloc f spec -> semax_body Vz Gr f spec.
Proof.
  intros H. eapply semax_body_subsumption; [exact H |].
  apply semax_prog.func_tycontext_sub.
  - apply incl_refl.
  - exact alloc_in.
  - apply list_norepet_NoDup. apply compute_list_norepet_e. reflexivity.
Qed.

Ltac unrepr :=
  repeat match goal with
  | H : context [Int64.unsigned (Int64.repr ?x)] |- _ =>
      rewrite (Int64.unsigned_repr x) in H by rep_lia
  end.

(** The pool under [malloc]'s and [free]'s shapes. *)
Lemma body_pool_malloc :
  semax_body Vz Gr prog_clight.f_malloc pool_malloc_spec.
Proof.
  start_function.
  forward_if.
  { (* more than 32 bits: null *)
    forward. Exists nullval. rewrite if_true by reflexivity.
    entailer!. left. unrepr. rep_lia. }
  assert (Hn : n <= Int.max_unsigned) by (unrepr; rep_lia).
  forward_call (Vlong (Int64.repr (Int.signed (Int.repr 0))), 1, n, k, gv).
  { apply prop_right. cbn.
    rewrite Int64.Z_mod_modulus_eq, Z.mod_small by rep_lia. reflexivity. }
  Intros p.
  forward.
  Exists p. destruct (eq_dec p nullval).
  - entailer!. right. assumption.
  - entailer!.
Qed.

Lemma body_pool_free :
  semax_body Vz Gr prog_clight.f_free pool_free_spec.
Proof.
  start_function.
  destruct (eq_dec p nullval) as [E | NE].
  { (* a null pointer: nothing happens *)
    subst p. rewrite MallocStd.held_null.
    forward_if.
    - discriminate.
    - forward. rewrite MallocStd.count_after_null. entailer!. }
  rewrite (MallocStd.held_ptr _ _ _ _ NE).
  cbn [tok PoolContracts.pool_allocator]. unfold PoolContracts.token at 1. Intros.
  assert (Hv : memory_block Ews (PoolContracts.cell_size - n) (offset_val n p)
               * memory_block Ews n p |-- valid_pointer p).
  { destruct (Z.eq_dec n 0) as [Z0 | NZ].
    - subst n. rewrite Z.sub_0_r.
      assert (isptr p).
      { match goal with H : PoolContracts.pool_cell gv p |- _ =>
          apply PoolContracts.pool_cell_compatible in H end.
        destruct p; try contradiction; exact I. }
      rewrite isptr_offset_val_zero by assumption.
      apply sepcon_valid_pointer1.
      apply memory_block_valid_ptr; [ auto | PoolContracts.sizes; lia ].
    - apply sepcon_valid_pointer2.
      apply memory_block_valid_ptr; [ auto | lia ]. }
  forward_if.
  2: { contradiction. }
  forward_call (Vlong (Int64.repr (Int.signed (Int.repr 0))), p, n, k, gv).
  { cbn [tok PoolContracts.pool_allocator]. unfold PoolContracts.token. entailer!. }
  rewrite (MallocStd.count_after_ptr _ _ NE). entailer!.
Qed.

Opaque f_inflate_split.

#[local] Instance Es : OracleKind := RStatement.Espec.

Lemma whole_verified : semax_prog split_prog tt Vz Gr.
Proof.
  prove_semax_prog.
  next.
  semax_func_cons_ext.
  { destruct ret; unfold make_ext_rval; simpl.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      entailer!.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      exfalso. apply N. subst. reflexivity. }
  next.
  semax_func_cons_ext.
  { destruct ret; unfold make_ext_rval; simpl.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      entailer!.
    - unfold PROPx, LOCALx, SEPx, local, lift1; simpl. unfold_lift. simpl.
      apply derives_extract_prop. intros _.
      apply derives_extract_prop. intros ((E & N) & _).
      exfalso. apply N. subst. reflexivity. }
  next.
  sfc (widen _ _ _ init_in body_inflateStateCheck_shares).
  sfc (widen _ _ _ init_in body_inflateResetKeep).
  sfc (widen _ _ _ init_in body_inflateReset).
  sfc (widen _ _ _ init_in body_inflateReset2).
  next.
  sfc (widen _ _ _ initany_in (body_init_any pool pool)).
  next.
  do 3 vac.
  next.
  sfc (widen _ _ _ head_in body_inflate_raw_stored).
  next.
  sfc (widen _ _ _ endany_in (body_end_any pool)).
  do 11 vac.
  next.
  sfc (widen_pool _ _ PoolContracts.body_my_alloc).
  sfc (widen_pool _ _ PoolContracts.body_my_free).
  next.
  sfc body_pool_malloc.
  sfc body_pool_free.
  next.
  do 3 vac.
  next.
  sfc (widen_zutil _ _ (ZutilAny.body_zcalloc_any pool)).
  sfc (widen_zutil _ _ (ZutilAny.body_zcfree_any pool)).
  next.
  semax_func_cons_ext.
  next.
  sfc body_main.
Qed.
