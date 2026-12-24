(** * zlib's reporting client over the pool: the two statements, with
      reach and one result asked only of the builtins it declares

    [RBytes.client_bytes] keeps two hypotheses that speak of every
    function outside the program: that no outside function, at any
    call, makes a block out of a pointer's reach
    ([Reach.outside_calls_within_reach]); and that a call CompCert may
    expand inline has one result ([inline_calls_deterministic]), which
    is said of every outside function too.

    Here both are asked only of the builtins the program declares, by
    name: [client_builtins].  They are the thirty-six that clightgen
    declares in every program, the same as the tree's client has.

    This is [spikes/outsidebytes/ClientReach.v] for this program.  For
    the three outside functions the client calls, reach follows from
    the hypotheses about bytes: [memcpy] and [memset] store bytes, and
    [report] changes no memory.

    - [client_declared]: the client as clightgen gives it never goes
      wrong.
    - [client_reports_declared]: what holds at every call of [report].

    VST's own hypothesis, [more_permission_same_call], stays as it
    is. *)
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
From fvzlib.proofs.lib Require Jumps JumpsSound Copies CopiesSound Reach.
Require ClientBytes ClientReach.
From fvzlib.proofs.lib Require Import Declared DeclaredSound ReachSound.
Require Import AllocAPI.
Require prog_clight PoolSize Base PoolContracts.
From compcert Require Import Smallstep Behaviors Globalenvs.
Require Import ZWhole ZClient ZBoth ZBothKeep RStatement RAssemble RCarried
  RCanHold RBytes.

Notation Vz := Base.Vprog (only parsing).

(** [report] changes no memory, so it keeps memory within reach. *)
Lemma model_report_reach args m v m' :
  model_report args m v m' -> Reach.within_reach m -> Reach.within_reach m'.
Proof. intros (st & b & ofs & n & _ & ->) W. exact W. Qed.

(** A call of an outside function of the client whose precondition
    holds keeps memory within reach. *)
Lemma client_pre_reach :
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  forall ef (w : ext_spec_type (@OK_spec RStatement.Espec) ef) args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec RStatement.Espec)) ef w
      (semax.genv_symb_injective
         (Build_genv (Genv.globalenv split_prog) (prog_comp_env split_prog)))
      (map proj_xtype (sig_args (ef_sig ef))) args z jm0 ->
    forall t v m',
      external_call ef (Clight.globalenv split_prog) args (m_dry jm0) t v m' ->
      Reach.within_reach (m_dry jm0) -> Reach.within_reach m'.
Proof.
  intros Hcpy Hset Hrep ef w args z jm0 Hpre t v m' EC W.
  destruct (pre_names _ _ _ _ _ _ _ _ _ Hpre) as (name & f & Hin & Eef).
  pose proof Gr_norepeat as NR.
  destruct (client_cases _ _ Hin) as [[-> ->] | [[-> ->] | [-> ->]]]; subst ef.
  - destruct (model_memcpy_meets (ext_link_prog split_prog) Gr
                NR memcpy_in w _ _ args z jm0 Hpre) as (Has & _).
    destruct (Hcpy (Clight.globalenv split_prog) args (m_dry jm0) Has) as (_ & Snd).
    exact (ClientReach.model_memcpy_reach _ _ _ _ (Snd t v m' EC) W).
  - destruct (model_memset_meets (ext_link_prog split_prog) Gr
                NR memset_in w _ _ args z jm0 Hpre) as (Has & _).
    destruct (Hset (Clight.globalenv split_prog) args (m_dry jm0) Has) as (_ & Snd).
    exact (ClientReach.model_memset_reach _ _ _ _ (Snd t v m' EC) W).
  - destruct (model_report_meets w _ _ args z jm0 Hpre) as (Has & _).
    destruct (Hrep (Clight.globalenv split_prog) args (m_dry jm0) Has) as (_ & Snd).
    exact (model_report_reach _ _ _ _ (Snd t v m' EC) W).
Qed.

(** The builtins the program declares.  Computed. *)
Definition client_builtins : list String.string :=
  ltac:(let l := eval vm_compute in (builtin_names (prog_defs split_prog)) in
        exact l).

Lemma client_builtins_are : builtin_names (prog_defs split_prog) = client_builtins.
Proof. vm_compute. reflexivity. Qed.

(** There are thirty-six, they are those of the tree's client, and
    none is one of the three outside functions this client calls. *)
Lemma client_builtins_count : length client_builtins = 36%nat.
Proof. reflexivity. Qed.

Lemma client_builtins_the_trees : client_builtins = ClientReach.client_builtins.
Proof. reflexivity. Qed.

Ltac not_listed :=
  let H := fresh in
  intro H; unfold client_builtins in H; simpl in H;
  repeat (destruct H as [H | H]; [discriminate H |]); exact H.

Lemma three_are_not_builtins :
  ~ In "memcpy"%string client_builtins /\
  ~ In "memset"%string client_builtins /\
  ~ In "report"%string client_builtins.
Proof. repeat split; not_listed. Qed.

(** ** The two statements *)
Definition client_declared_statement : Prop :=
  more_permission_same_call ->
  builtins_one_result client_builtins ->
  builtins_within_reach client_builtins ->
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  never_goes_wrong prog_clight.prog.

Definition client_reports_declared_statement : Prop :=
  more_permission_same_call ->
  builtins_one_result client_builtins ->
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  forall s, reachable split_prog s ->
  forall targs tres cc args k m,
    s = Callstate (External report_ef targs tres cc) args k m ->
    reported args m.

(** Every state the program with its jumps removed and its copies split
    reaches is safe and tidy. *)
Lemma split_reachable_sound :
  more_permission_same_call ->
  builtins_one_result client_builtins ->
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  forall s, reachable split_prog s ->
  @DeclaredSound.sound RStatement.Espec split_prog s.
Proof.
  intros Jsub B1 Hcpy Hset Hrep.
  destruct split_starts as (m0 & Hm).
  pose proof whole_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (reachable_sound
            (Espec := RStatement.Espec) Jsub
            split_prog _ _ m0 prog_clight.f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog split_prog) Gr); [| exact P].
    intros. contradiction.
  - apply outside_from_bytes; assumption.
  - vm_compute. reflexivity.
  - apply declared_one_result_of_builtins. rewrite client_builtins_are. exact B1.
  - vm_compute. reflexivity.
Qed.

(** That program never goes wrong. *)
Theorem split_never_goes_wrong_declared :
  more_permission_same_call ->
  builtins_one_result client_builtins ->
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  never_goes_wrong split_prog.
Proof.
  intros Jsub B1 Hcpy Hset Hrep.
  destruct split_starts as (m0 & Hm).
  pose proof whole_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong_declared
            (Espec := RStatement.Espec) Jsub
            split_prog _ _ m0 prog_clight.f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog split_prog) Gr); [| exact P].
    intros. contradiction.
  - apply outside_from_bytes; assumption.
  - vm_compute. reflexivity.
  - apply declared_one_result_of_builtins. rewrite client_builtins_are. exact B1.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** Every memory it reaches is within a pointer's reach. *)
Theorem split_within_reach :
  more_permission_same_call ->
  builtins_one_result client_builtins ->
  builtins_within_reach client_builtins ->
  ClientBytes.behaves_as memcpy_ef model_memcpy ->
  ClientBytes.behaves_as memset_ef model_memset ->
  ClientBytes.behaves_as report_ef model_report ->
  forall s, reachable split_prog s -> Reach.within_reach (Reach.mem_of s).
Proof.
  intros Jsub B1 IR Hcpy Hset Hrep.
  apply (@within_reach_of_sound RStatement.Espec split_prog).
  - vm_compute. reflexivity.
  - apply declared_reach_of_builtins. rewrite client_builtins_are. exact IR.
  - apply client_pre_reach; assumption.
  - intros s R. exact (split_reachable_sound Jsub B1 Hcpy Hset Hrep s R).
Qed.

(** ** The client as clightgen gives it never goes wrong *)
Theorem client_declared : client_declared_statement.
Proof.
  intros Jsub B1 IR Hcpy Hset Hrep.
  pose proof split_prog_is_both as B. unfold ZWhole.both in B.
  destruct (Jumps.remove_jumps_program
              [(inflate_clight._inflate, inflate_clight._inf_leave)]
              prog_clight.prog) as [tp1 |] eqn:J; [| discriminate].
  eapply JumpsSound.jumps_removed; [exact J |].
  eapply (CopiesSound.copies_split ZWhole.code_shape
            [inflate_clight._inflate] tp1 split_prog B).
  - apply split_never_goes_wrong_declared; assumption.
  - apply split_within_reach; assumption.
Qed.

(** ** What holds at every call of [report] *)
Theorem client_reports_declared : client_reports_declared_statement.
Proof.
  intros Jsub B1 Hcpy Hset Hrep s R targs tres cc args k m ->.
  destruct (split_reachable_sound Jsub B1 Hcpy Hset Hrep _ R)
    as ((q & m1 & E & Hq) & _).
  destruct q; simpl in E; try discriminate E. inv E.
  eapply safe_report_call; eauto.
Qed.
