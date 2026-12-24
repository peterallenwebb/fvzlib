(** * The client, with reach and one result asked only of the builtins
      it declares

    [ClientBytes.client_never_goes_wrong_bytes] keeps two hypotheses
    that speak of every function outside the program: that no outside
    function, at any call, makes a block out of a pointer's reach; and
    that a call CompCert may expand inline has one result, which
    [InlineDet.v] shows is said of every outside function too.

    Here both are asked only of the builtins the program declares, by
    name: [client_builtins].  They are the thirty-six that clightgen
    declares in every program.  None is [memcpy], [memset], [zcalloc]
    or [zcfree].

    For the four outside functions the client calls, reach follows from
    the hypotheses about bytes: wherever the precondition of a call
    holds, the model has a result, the function's result is the
    model's, and the model keeps memory within reach.  VST's proof says
    that the precondition holds at every call the program makes, and
    that the program calls no other outside function.  That a call of
    one of the four has one result is not needed, and is not assumed.

    VST's own hypothesis about calls CompCert may expand inline stays
    as it is. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.sepcomp.extspec.
Require Import compcert.common.Events.
From compcert Require Import Smallstep Behaviors Globalenvs.
Require Import Contracts.
Require Import inflate_clight.
Require client_clight Whole.
Require Import InitContracts InitClient WholeProg ExtNames ExtSpec.
From fvzlib.proofs.lib Require Import OutsideSound.
Require Import SizedModel MemsetModel MemcpyModel CanHold ClientBytes.
From fvzlib.proofs.lib Require Import Declared DeclaredSound ReachSound.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Jumps JumpsSound Copies CopiesSound Reach.
Require Import CarriedInit.

(** What each model does keeps memory within reach. *)
Lemma model_memcpy_reach args m v m' :
  model_memcpy args m v m' -> Reach.within_reach m -> Reach.within_reach m'.
Proof.
  intros (bp & op & bq & oq & n & bytes & -> & D & L & S & ->).
  eapply storebytes_reach; eauto.
Qed.

Lemma model_memset_reach args m v m' :
  model_memset args m v m' -> Reach.within_reach m -> Reach.within_reach m'.
Proof.
  intros (b & ofs & c & n & -> & S & ->). eapply storebytes_reach; eauto.
Qed.

Lemma sized_zcalloc_reach args m v m' :
  sized_zcalloc args m v m' -> Reach.within_reach m -> Reach.within_reach m'.
Proof.
  intros (op & i & s & -> & Bd & [[-> ->] | (b & m1 & A & S & ->)]) W;
    [exact W |].
  eapply Reach.store_reach; [exact S |].
  eapply Reach.alloc_reach; [exact A | rep_lia | exact W].
Qed.

Lemma sized_zcfree_reach args m v m' :
  sized_zcfree args m v m' -> Reach.within_reach m -> Reach.within_reach m'.
Proof.
  intros (op & b & sz & -> & L & F). eapply free_reach; eauto.
Qed.

(** A call of an outside function of the client whose precondition holds
    keeps memory within reach. *)
Lemma client_pre_reach :
  behaves_as memcpy_ef model_memcpy ->
  behaves_as memset_ef model_memset ->
  behaves_as zcalloc_ef sized_zcalloc ->
  behaves_as zcfree_ef sized_zcfree ->
  forall ef (w : ext_spec_type (@OK_spec (Espec sized_token)) ef) args z jm0,
    ext_spec_pre (@JE_spec _ (@OK_spec (Espec sized_token))) ef w
      (semax.genv_symb_injective
         (Build_genv (Genv.globalenv split_prog) (prog_comp_env split_prog)))
      (map proj_xtype (sig_args (ef_sig ef))) args z jm0 ->
    forall t v m',
      external_call ef (Clight.globalenv split_prog) args (m_dry jm0) t v m' ->
      Reach.within_reach (m_dry jm0) -> Reach.within_reach m'.
Proof.
  intros Hcpy Hset Hal Hfr ef w args z jm0 Hpre t v m' EC W.
  destruct (pre_names _ _ _ _ _ _ _ _ _ Hpre) as (name & f & Hin & Eef).
  pose proof (Ginit_norepeat sized_token) as NR.
  destruct (client_cases _ _ _ Hin) as [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]];
    subst ef.
  - destruct (model_memcpy_meets (ext_link_prog split_prog) (Ginit sized_token)
                NR memcpy_in w _ _ args z jm0 Hpre) as (Has & _).
    destruct (Hcpy (Clight.globalenv split_prog) args (m_dry jm0) Has) as (_ & Snd).
    exact (model_memcpy_reach _ _ _ _ (Snd t v m' EC) W).
  - destruct (model_memset_meets (ext_link_prog split_prog) (Ginit sized_token)
                NR memset_in w _ _ args z jm0 Hpre) as (Has & _).
    destruct (Hset (Clight.globalenv split_prog) args (m_dry jm0) Has) as (_ & Snd).
    exact (model_memset_reach _ _ _ _ (Snd t v m' EC) W).
  - destruct (sized_zcalloc_meets (ext_link_prog split_prog) (Ginit sized_token)
                NR zcalloc_in w _ _ args z jm0 Hpre) as (Has & _).
    destruct (Hal (Clight.globalenv split_prog) args (m_dry jm0) Has) as (_ & Snd).
    exact (sized_zcalloc_reach _ _ _ _ (Snd t v m' EC) W).
  - destruct (sized_zcfree_meets (ext_link_prog split_prog) (Ginit sized_token)
                NR zcfree_in w _ _ args z jm0 Hpre) as (Has & _).
    destruct (Hfr (Clight.globalenv split_prog) args (m_dry jm0) Has) as (_ & Snd).
    exact (sized_zcfree_reach _ _ _ _ (Snd t v m' EC) W).
Qed.

(** The builtins the program declares.  Computed. *)
Definition client_builtins : list String.string :=
  ltac:(let l := eval vm_compute in (builtin_names (prog_defs split_prog)) in
        exact l).

Lemma client_builtins_are : builtin_names (prog_defs split_prog) = client_builtins.
Proof. vm_compute. reflexivity. Qed.

(** There are thirty-six, and none is one of the four outside
    functions the client calls. *)
Lemma client_builtins_count : length client_builtins = 36%nat.
Proof. reflexivity. Qed.

Ltac not_listed :=
  let H := fresh in
  intro H; unfold client_builtins in H; simpl in H;
  repeat (destruct H as [H | H]; [discriminate H |]); exact H.

Lemma four_are_not_builtins :
  ~ In "memcpy"%string client_builtins /\
  ~ In "memset"%string client_builtins /\
  ~ In "zcalloc"%string client_builtins /\
  ~ In "zcfree"%string client_builtins.
Proof. repeat split; not_listed. Qed.

(** Every state the program with its jumps removed and its copies split
    reaches is safe and tidy. *)
Lemma split_reachable_sound :
  more_permission_same_call ->
  builtins_one_result client_builtins ->
  behaves_as memcpy_ef model_memcpy ->
  behaves_as memset_ef model_memset ->
  behaves_as zcalloc_ef sized_zcalloc ->
  behaves_as zcfree_ef sized_zcfree ->
  forall s, reachable split_prog s ->
  @DeclaredSound.sound (Espec sized_token) split_prog s.
Proof.
  intros Jsub B1 Hcpy Hset Hal Hfr.
  destruct split_starts as (m0 & Hm).
  pose proof (whole_verified sized_token) as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (reachable_sound
            (Espec := Espec sized_token) Jsub
            split_prog _ _ m0 client_clight.f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog split_prog) (Ginit sized_token)); [| exact P].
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
  behaves_as memcpy_ef model_memcpy ->
  behaves_as memset_ef model_memset ->
  behaves_as zcalloc_ef sized_zcalloc ->
  behaves_as zcfree_ef sized_zcfree ->
  never_goes_wrong split_prog.
Proof.
  intros Jsub B1 Hcpy Hset Hal Hfr.
  destruct split_starts as (m0 & Hm).
  pose proof (whole_verified sized_token) as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong_declared
            (Espec := Espec sized_token) Jsub
            split_prog _ _ m0 client_clight.f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog split_prog) (Ginit sized_token)); [| exact P].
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
  behaves_as memcpy_ef model_memcpy ->
  behaves_as memset_ef model_memset ->
  behaves_as zcalloc_ef sized_zcalloc ->
  behaves_as zcfree_ef sized_zcfree ->
  forall s, reachable split_prog s -> Reach.within_reach (Reach.mem_of s).
Proof.
  intros Jsub B1 IR Hcpy Hset Hal Hfr.
  apply (@within_reach_of_sound (Espec sized_token) split_prog).
  - vm_compute. reflexivity.
  - apply declared_reach_of_builtins. rewrite client_builtins_are. exact IR.
  - apply client_pre_reach; assumption.
  - intros s R. exact (split_reachable_sound Jsub B1 Hcpy Hset Hal Hfr s R).
Qed.

(** The client never goes wrong.  Of the functions outside it, nothing
    is assumed in CompCert's words but what the four models say.  Of
    the calls CompCert may expand inline, VST's own hypothesis is
    assumed, and that the thirty-six builtins the program declares
    have one result and keep memory within reach. *)
Theorem client_never_goes_wrong_from_bytes :
  more_permission_same_call ->
  builtins_one_result client_builtins ->
  builtins_within_reach client_builtins ->
  behaves_as memcpy_ef model_memcpy ->
  behaves_as memset_ef model_memset ->
  behaves_as zcalloc_ef sized_zcalloc ->
  behaves_as zcfree_ef sized_zcfree ->
  never_goes_wrong client_clight.prog.
Proof.
  intros Jsub B1 IR Hcpy Hset Hal Hfr.
  pose proof split_prog_is_both as B. unfold Whole.both in B.
  destruct (Jumps.remove_jumps_program
              [(inflate_clight._inflate, inflate_clight._inf_leave)]
              client_clight.prog) as [tp1 |] eqn:J; [| discriminate].
  eapply JumpsSound.jumps_removed; [exact J |].
  eapply (CopiesSound.copies_split Whole.code_shape
            [inflate_clight._inflate] tp1 split_prog B).
  - apply split_never_goes_wrong_declared; assumption.
  - apply split_within_reach; assumption.
Qed.
