(** * What VST's specification of outside functions says, for one contract

    VST makes the specification of outside functions from a list of
    contracts.  For an outside function that has a contract in the list,
    [add_funspecs_ext_spec] says what the precondition and the
    postcondition of that specification are: the contract's own, on a
    part of the memory, beside a frame that is the same before and
    after.

    VST has the two halves of this that its own proofs need.  Here are
    the other two: from the precondition to the contract's, and from
    the contract's postcondition to the specification's. *)
Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem.
Require Import VST.veric.juicy_mem_lemmas.
Require Import VST.veric.juicy_mem_ops.
Require Import VST.sepcomp.extspec.
Require Import VST.veric.juicy_extspec.
Require Import VST.veric.tycontext.
Require Import VST.veric.expr2.
Require Import VST.veric.semax.
Require Import VST.veric.semax_call.
Require Import VST.veric.res_predicates.
Require Import compcert.cfrontend.Clight.
Require Import compcert.export.Clightdefs.
Require Import VST.veric.semax_ext.

Lemma add_funspecs_ext_spec (ext_link : Strings.String.string -> ident)
    {Z Espec fs id sig cc A P Q NEP NEQ} :
  let ef := EF_external id (typesig2signature sig cc) in
  funspecs_norepeat fs ->
  In (ext_link id, mk_funspec sig cc A P Q NEP NEQ) fs ->
  forall x : ext_spec_type (add_funspecs_rec ext_link Z Espec fs) ef,
  exists (fr : rmap)
         (t : sigT (fun ts => dependent_type_functor_rec ts A mpred)),
    (forall ge_s tys args z m,
       ext_spec_pre (add_funspecs_rec ext_link Z Espec fs) ef x ge_s tys args z m ->
       Val.has_type_list args (map proj_xtype (sig_args (ef_sig ef))) /\
       exists phi0 phi1,
         join phi0 phi1 (m_phi m) /\
         P (projT1 t) (projT2 t) (filter_genv (symb2genv ge_s), args) phi0 /\
         necR fr phi1 /\ ext_compat z (m_phi m)) /\
    (forall ge_s tret ret z m,
       (exists phi0 phi1,
          join phi0 phi1 (m_phi m) /\
          Q (projT1 t) (projT2 t)
            (make_ext_rval (filter_genv (symb2genv ge_s)) tret ret) phi0 /\
          necR fr phi1) ->
       ext_spec_post (add_funspecs_rec ext_link Z Espec fs) ef x ge_s tret ret z m).
Proof.
  induction fs; [intros; exfalso; auto |]; intros ef H H1.
  destruct H1 as [H1 | H1].
  { subst a; simpl in *.
    clear IHfs H. unfold funspec2pre, funspec2post; simpl.
    destruct sig; simpl.
    if_tac [e0 | e0]; [| exfalso; auto].
    intros x. exists (fst x), (snd x). split; intros; auto. }
  { assert (Hin : In (ext_link id) (map fst fs)).
    { eapply (in_map fst) in H1; apply H1. }
    inversion H as [| ? ? Ha Hb]; subst.
    specialize (IHfs Hb H1).
    clear - Ha Hin H1 IHfs. revert Ha Hin H1 IHfs.
    destruct a; simpl; destruct f; simpl; destruct t; simpl;
      unfold funspec2pre, funspec2post; simpl.
    if_tac [e | e].
    - injection e as E; subst i; destruct fs; [solve [simpl; intros; exfalso; auto] |].
      intros Ha Hb; simpl in Ha, Hb. exfalso; auto.
    - intros. apply IHfs. }
Qed.
