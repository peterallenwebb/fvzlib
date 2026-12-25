(** * What is assumed of [next], in the bytes of memory alone

    [InputSafe.v] takes [fed_outside_meet], which is in VST's
    words.  Here it follows from one hypothesis in CompCert's words:
    CompCert's relation for [next] does what [NextModel.model_next]
    does with the bytes of memory.  The pattern is that of
    [spikes/outsidebytes/ClientBytes.v]. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.sepcomp.extspec.
Require Import compcert.common.Events.
Require Import VST.floyd.extcall_lemmas.
Require Import ExtNames ExtSpec CanHold.
From fvzlib.proofs.lib Require Import Executions Soundness OutsideSound.
From fvzlib.proofs.adler32 Require Import Spec Contract Combine Ticked
  CostContract WholeFile.
Require Import input_clight NextModel InputTicked InputProg InputSafe.

Definition behaves_as (ef : external_function)
    (model : list val -> mem -> val -> mem -> Prop) : Prop :=
  does_as (external_call ef) model.

Definition fed_names : list (ident * Strings.String.string) :=
  ltac:(let l := eval vm_compute in (ext_names (prog_defs ticked_prog)) in exact l).

Lemma fed_names_are : ext_names (prog_defs ticked_prog) = fed_names.
Proof. vm_compute. reflexivity. Qed.

Lemma fed_names_norepet : list_norepet (map fst fed_names).
Proof.
  destruct (list_norepet_dec peq (map fst fed_names)) as [H | H] eqn:E;
    [exact H |].
  vm_compute in E. discriminate E.
Qed.

Lemma link_name name i :
  i = ext_link_prog ticked_prog name -> i <> 1%positive ->
  name_of i fed_names = Some name.
Proof.
  unfold ext_link_prog.
  destruct (ext_link_prog' (prog_defs ticked_prog) name) as [j |] eqn:E;
    intros -> N; [| contradiction].
  apply name_of_in; [apply fed_names_norepet |].
  rewrite <- fed_names_are. apply ext_link_names. exact E.
Qed.

(** A contract of the program that an outside function can be linked to
    is the contract of [next]. *)
Lemma fed_cases name f :
  In (ext_link_prog ticked_prog name, f) TickedGprog ->
  name = "next"%string /\ f = next_funspec.
Proof.
  intro H.
  unfold TickedGprog, adler32_z_ticked_contract, adler32_ticked_contract,
    combine_internal_ticked_spec, adler32_combine_ticked_funspec,
    adler32_combine64_ticked_funspec, next_spec, take_ticked_spec,
    ticked_main_spec in H.
  repeat (destruct H as [H | H];
          [injection H as Hi Hf;
           apply link_name in Hi; [| vm_compute; discriminate];
           vm_compute in Hi; try discriminate Hi;
           injection Hi as <-; subst f |]);
    try contradiction H.
  split; reflexivity.
Qed.

Lemma TickedGprog_norepeat : funspecs_norepeat TickedGprog.
Proof. apply compute_funspecs_norepeat_e. reflexivity. Qed.

Lemma next_in :
  In (ext_link_prog ticked_prog "next"%string, next_funspec) TickedGprog.
Proof.
  unfold TickedGprog.
  repeat first [left; reflexivity | right].
Qed.

#[local] Existing Instance InputProg.Espec.

(** The hypothesis in VST's words follows from the one in CompCert's
    words. *)
Theorem fed_outside_from_bytes :
  behaves_as next_ef model_next -> fed_outside_meet.
Proof.
  intros Hnext.
  unfold fed_outside_meet, outside_functions_meet.
  intros ef w args z jm0 Hpre.
  destruct (pre_names _ _ _ _ _ _ _ _ _ Hpre) as (name & f & Hin & Eef).
  pose proof TickedGprog_norepeat as NR.
  destruct (fed_cases _ _ Hin) as [-> ->]. subst ef.
  destruct (model_next_meets (ext_link_prog ticked_prog) TickedGprog
              NR next_in w _ _ args z jm0 Hpre) as (Has & All).
  destruct (Hnext (globalenv ticked_prog) args (m_dry jm0) Has) as (Ex & Snd).
  split; [exact Ex |].
  intros t v m' EC. exact (All v m' (Snd t v m' EC)).
Qed.

(** The program with ticks never goes wrong, with [next] assumed of the
    bytes of memory alone. *)
Theorem ticked_fed_never_goes_wrong_bytes :
  more_permission_same_call ->
  DeclaredSound.declared_inline_one_result ticked_prog ->
  behaves_as next_ef model_next ->
  never_goes_wrong ticked_prog.
Proof.
  intros MP One Hnext.
  apply (ticked_fed_never_goes_wrong_declared MP One).
  apply fed_outside_from_bytes. exact Hnext.
Qed.
