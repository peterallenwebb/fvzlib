(** * zlib's reporting client over the pool, with its outside
      functions assumed of the bytes of memory alone

    Three hypotheses about outside functions, each in CompCert's words:
    [memcpy] and [memset] do with the bytes of memory what their
    models do, and [report] changes no memory.  Nothing is assumed of
    an allocator, in any words: the pool is part of the program.

    - [client_bytes]: the client as clightgen gives it never goes
      wrong.
    - [client_reports_bytes]: what holds at every call of [report], in
      every execution of the program with its jumps removed and its
      copies split.

    Both keep two hypotheses that speak of every outside function.
    [RDeclared.v] asks those only of the builtins the program
    declares. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.sepcomp.extspec.
Require Import compcert.common.Events.
Require Import VST.floyd.extcall_lemmas.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import InitContracts ExtNames ExtSpec.
From fvzlib.proofs.lib Require Import OutsideSound.
Require Import SizedModel MemsetModel MemcpyModel CanHold.
Require Import fvzlib.proofs.lib.Executions fvzlib.proofs.lib.Soundness.
Require fvzlib.proofs.lib.Reach.
Require ClientBytes.
Require Import AllocAPI.
Require prog_clight PoolSize Base PoolContracts.
From compcert Require Import Smallstep Globalenvs.
From fvzlib.proofs.lib Require Import ReachSound.
Require Import ZWhole ZClient ZBoth ZBothKeep RStatement RAssemble RCarried RCanHold.

Notation Vz := Base.Vprog (only parsing).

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
    is one of three. *)
Lemma client_cases name f :
  In (ext_link_prog split_prog name, f) Gr ->
  (name = "memcpy"%string /\ f = snd Memcpy.memcpy_spec) \/
  (name = "memset"%string /\ f = snd memset_spec) \/
  (name = "report"%string /\ f = snd report_spec).
Proof.
  intro H.
  unfold Gr, Memcpy.memcpy_spec, memset_spec, report_spec,
    PoolContracts.my_alloc_spec, PoolContracts.my_free_spec,
    pool_malloc_spec, pool_free_spec,
    inflateStateCheck_shares_spec, inflateResetKeep_spec, inflateReset_spec,
    inflateReset2_spec, inflateInit2_keep_spec, zcalloc_own_spec, zcfree_own_spec, inflate_raw_stored_spec,
    inflateEnd_given_spec, main_spec in H.
  repeat (destruct H as [H | H];
          [injection H as Hi Hf;
           apply link_name in Hi; [| vm_compute; discriminate];
           vm_compute in Hi; try discriminate Hi;
           injection Hi as <-; subst f |]);
    try contradiction H.
  - left. split; reflexivity.
  - right. left. split; reflexivity.
  - right. right. split; reflexivity.
Qed.

Lemma memcpy_in :
  In (ext_link_prog split_prog "memcpy"%string, memcpy_funspec) Gr.
Proof. left. reflexivity. Qed.

Lemma memset_in :
  In (ext_link_prog split_prog "memset"%string, memset_funspec) Gr.
Proof. right. left. reflexivity. Qed.

(** The hypothesis in VST's words follows from the three in CompCert's
    words. *)
Theorem outside_from_bytes :
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  @outside_functions_meet RStatement.Espec split_prog.
Proof.
  intros Hcpy Hset Hrep.
  unfold outside_functions_meet.
  intros ef w args z jm0 Hpre.
  destruct (pre_names _ _ _ _ _ _ _ _ _ Hpre) as (name & f & Hin & Eef).
  pose proof Gr_norepeat as NR.
  destruct (client_cases _ _ Hin) as [[-> ->] | [[-> ->] | [-> ->]]]; subst ef.
  - destruct (model_memcpy_meets (ext_link_prog split_prog) Gr
                NR memcpy_in w _ _ args z jm0 Hpre) as (Has & All).
    destruct (Hcpy (Clight.globalenv split_prog) args (m_dry jm0) Has) as (Ex & Snd).
    split; [exact Ex |].
    intros t v m' EC. exact (All v m' (Snd t v m' EC)).
  - destruct (model_memset_meets (ext_link_prog split_prog) Gr
                NR memset_in w _ _ args z jm0 Hpre) as (Has & All).
    destruct (Hset (Clight.globalenv split_prog) args (m_dry jm0) Has) as (Ex & Snd).
    split; [exact Ex |].
    intros t v m' EC. exact (All v m' (Snd t v m' EC)).
  - destruct (model_report_meets w _ _ args z jm0 Hpre) as (Has & All).
    destruct (Hrep (Clight.globalenv split_prog) args (m_dry jm0) Has) as (Ex & Snd).
    split; [exact Ex |].
    intros t v m' EC. exact (All v m' (Snd t v m' EC)).
Qed.

(** ** The two statements, in bytes *)
Definition client_bytes_statement : Prop :=
  more_permission_same_call -> inline_calls_deterministic ->
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  Reach.outside_calls_within_reach ->
  never_goes_wrong prog_clight.prog.

Definition client_reports_bytes_statement : Prop :=
  more_permission_same_call -> inline_calls_deterministic ->
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  forall s, reachable split_prog s ->
  forall targs tres cc args k m,
    s = Callstate (External report_ef targs tres cc) args k m ->
    reported args m.

Theorem client_bytes : client_bytes_statement.
Proof.
  intros MP ID Hcpy Hset Hrep R.
  apply (client_never_goes_wrong MP ID);
    [| exact R].
  apply outside_from_bytes; assumption.
Qed.

Theorem client_reports_bytes : client_reports_bytes_statement.
Proof.
  intros MP ID Hcpy Hset Hrep.
  apply (client_reports MP ID).
  apply outside_from_bytes; assumption.
Qed.
