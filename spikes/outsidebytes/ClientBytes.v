(** * The four outside functions of the client, assumed of the bytes of
      memory alone

    [client_never_goes_wrong] takes [outside_functions_meet], which is
    in VST's words.  Here it follows from four hypotheses in CompCert's
    words alone, one for each outside function the client calls:
    [behaves_as].  Each says that CompCert's relation for the function
    does what a model does with the bytes of memory. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.sepcomp.extspec.
Require Import compcert.common.Events.
Require Import VST.floyd.extcall_lemmas.
Require Import Contracts.
Require Import inflate_clight.
Require client_clight Whole.
Require Import InitContracts InitClient ExtNames ExtSpec.
From fvzlib.proofs.lib Require Import OutsideSound.
Require Import SizedModel MemsetModel MemcpyModel CanHold.
Require Import fvzlib.proofs.lib.Executions fvzlib.proofs.lib.Soundness.
Require fvzlib.proofs.lib.Reach.
Require Import CarriedInit.

(** CompCert's relation for an outside function does what a model does,
    whatever the symbols of the program are.  [does_as] is in
    [CanHold.v]: wherever the model has a result, the function has one,
    and every result of the function is one of the model's. *)
Definition behaves_as (ef : external_function)
    (model : list val -> mem -> val -> mem -> Prop) : Prop :=
  does_as (external_call ef) model.

(** The outside functions the program declares, by name. *)
Definition client_names : list (ident * Strings.String.string) :=
  ltac:(let l := eval vm_compute in (ext_names (prog_defs split_prog)) in exact l).

Lemma client_names_are : ext_names (prog_defs split_prog) = client_names.
Proof. vm_compute. reflexivity. Qed.

Lemma client_names_norepet : list_norepet (map fst client_names).
Proof.
  destruct (list_norepet_dec peq (map fst client_names)) as [H | H] eqn:E;
    [exact H |].
  vm_compute in E. discriminate E.
Qed.

Lemma link_name name i :
  i = ext_link_prog split_prog name -> i <> 1%positive ->
  name_of i client_names = Some name.
Proof.
  unfold ext_link_prog.
  destruct (ext_link_prog' (prog_defs split_prog) name) as [j |] eqn:E;
    intros -> N; [| contradiction].
  apply name_of_in; [apply client_names_norepet |].
  rewrite <- client_names_are. apply ext_link_names. exact E.
Qed.

(** A contract of the client that an outside function can be linked to
    is one of four. *)
Lemma client_cases token name f :
  In (ext_link_prog split_prog name, f) (Ginit token) ->
  (name = "memcpy"%string /\ f = snd Memcpy.memcpy_spec) \/
  (name = "memset"%string /\ f = snd memset_spec) \/
  (name = "zcalloc"%string /\ f = snd (zcalloc_spec token)) \/
  (name = "zcfree"%string /\ f = snd (zcfree_spec token)).
Proof.
  intro H.
  unfold Ginit, Memcpy.memcpy_spec, memset_spec, zcalloc_spec, zcfree_spec,
    inflateStateCheck_shares_spec, inflateResetKeep_spec, inflateReset_spec,
    inflateReset2_spec, inflateInit2__spec, inflate_raw_stored_spec,
    inflateEnd_spec, main_spec in H.
  repeat (destruct H as [H | H];
          [injection H as Hi Hf;
           apply link_name in Hi; [| vm_compute; discriminate];
           vm_compute in Hi; try discriminate Hi;
           injection Hi as <-; subst f |]);
    try contradiction H.
  - left. split; reflexivity.
  - right. left. split; reflexivity.
  - right. right. left. split; reflexivity.
  - right. right. right. split; reflexivity.
Qed.

Lemma Ginit_norepeat token : funspecs_norepeat (Ginit token).
Proof. apply compute_funspecs_norepeat_e. reflexivity. Qed.

Lemma memcpy_in :
  In (ext_link_prog split_prog "memcpy"%string, memcpy_funspec)
     (Ginit sized_token).
Proof. left. reflexivity. Qed.

Lemma memset_in :
  In (ext_link_prog split_prog "memset"%string, memset_funspec)
     (Ginit sized_token).
Proof. right. left. reflexivity. Qed.

Lemma zcalloc_in :
  In (ext_link_prog split_prog "zcalloc"%string, sized_zcalloc_funspec)
     (Ginit sized_token).
Proof. right. right. left. reflexivity. Qed.

Lemma zcfree_in :
  In (ext_link_prog split_prog "zcfree"%string, sized_zcfree_funspec)
     (Ginit sized_token).
Proof. right. right. right. left. reflexivity. Qed.

(** The hypothesis in VST's words follows from the four in CompCert's
    words, for the token of the model that keeps sizes. *)
Theorem outside_from_bytes :
  behaves_as memcpy_ef model_memcpy ->
  behaves_as memset_ef model_memset ->
  behaves_as zcalloc_ef sized_zcalloc ->
  behaves_as zcfree_ef sized_zcfree ->
  @outside_functions_meet (Espec sized_token) split_prog.
Proof.
  intros Hcpy Hset Hal Hfr.
  unfold outside_functions_meet.
  intros ef w args z jm0 Hpre.
  destruct (pre_names _ _ _ _ _ _ _ _ _ Hpre) as (name & f & Hin & Eef).
  pose proof (Ginit_norepeat sized_token) as NR.
  destruct (client_cases _ _ _ Hin) as [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]];
    subst ef.
  - destruct (model_memcpy_meets (ext_link_prog split_prog) (Ginit sized_token)
                NR memcpy_in w _ _ args z jm0 Hpre) as (Has & All).
    destruct (Hcpy (globalenv split_prog) args (m_dry jm0) Has) as (Ex & Snd).
    split; [exact Ex |].
    intros t v m' EC. exact (All v m' (Snd t v m' EC)).
  - destruct (model_memset_meets (ext_link_prog split_prog) (Ginit sized_token)
                NR memset_in w _ _ args z jm0 Hpre) as (Has & All).
    destruct (Hset (globalenv split_prog) args (m_dry jm0) Has) as (Ex & Snd).
    split; [exact Ex |].
    intros t v m' EC. exact (All v m' (Snd t v m' EC)).
  - destruct (sized_zcalloc_meets (ext_link_prog split_prog) (Ginit sized_token)
                NR zcalloc_in w _ _ args z jm0 Hpre) as (Has & All).
    destruct (Hal (globalenv split_prog) args (m_dry jm0) Has) as (Ex & Snd).
    split; [exact Ex |].
    intros t v m' EC. exact (All v m' (Snd t v m' EC)).
  - destruct (sized_zcfree_meets (ext_link_prog split_prog) (Ginit sized_token)
                NR zcfree_in w _ _ args z jm0 Hpre) as (Has & All).
    destruct (Hfr (globalenv split_prog) args (m_dry jm0) Has) as (Ex & Snd).
    split; [exact Ex |].
    intros t v m' EC. exact (All v m' (Snd t v m' EC)).
Qed.

(** The client never goes wrong, with the four outside functions
    assumed of the bytes of memory alone. *)
Theorem client_never_goes_wrong_bytes :
  more_permission_same_call -> inline_calls_deterministic ->
  behaves_as memcpy_ef model_memcpy ->
  behaves_as memset_ef model_memset ->
  behaves_as zcalloc_ef sized_zcalloc ->
  behaves_as zcfree_ef sized_zcfree ->
  Reach.outside_calls_within_reach ->
  never_goes_wrong client_clight.prog.
Proof.
  intros MP ID Hcpy Hset Hal Hfr R.
  apply (client_never_goes_wrong sized_token MP ID); [| exact R].
  apply outside_from_bytes; assumption.
Qed.
