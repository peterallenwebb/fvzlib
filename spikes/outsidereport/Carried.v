(** * What the small program hands to the outside, in CompCert's words

    [report_program_never_goes_wrong]: the program never goes wrong, as
    for the program of [spikes/outsidealloc].

    [reported_bytes]: in every execution of the program, at every call
    of [report], the first argument is a pointer, the second is 16, and
    CompCert's memory holds sixteen zero bytes at the pointer.

    The contract of [report] says so in VST's words, and VST's proof
    says that the precondition of every outside call the program makes
    holds: [ReachSound.reachable_osafe].  This carries it to the bytes
    of CompCert's memory: [ArrayLoaded.array_in_memory].

    Both theorems take the hypothesis that the outside functions meet
    their contracts, in VST's words. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import VST.sepcomp.extspec.
Require Import VST.floyd.extcall_lemmas.
Require Import compcert.common.Events.
From compcert Require Import Smallstep.
From fvzlib.proofs.lib Require Import Executions Soundness.
Require Import report_clight Contracts Assumed ExtSpec ArrayLoaded.
From fvzlib.proofs.lib Require Import OutsideSound ReachSound.

Lemma report_starts : exists m, Genv.init_mem prog = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  assert (F : forallb (fun d : ident * globdef Clight.fundef type =>
                         match snd d with Gfun _ => true | Gvar _ => false end)
                (AST.prog_defs prog) = true) by reflexivity.
  rewrite forallb_forall in F. specialize (F _ Hin). discriminate.
Qed.

Theorem report_program_never_goes_wrong :
  forall token : val -> Z -> mpred,
  more_permission_same_call -> inline_calls_deterministic ->
  @outside_functions_meet (Espec token) prog ->
  never_goes_wrong prog.
Proof.
  intros token Jsub det Meet. destruct report_starts as (m0 & Hm).
  pose proof (assumed_verified token) as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_with_outside_calls_never_goes_wrong
            (Espec := Espec token) Jsub det prog _ _ m0 f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - apply VST.veric.SequentialClight.add_funspecs_frame'.
    repeat intro. contradiction.
  - intros ef w tys args z jm P.
    eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
              (ext_link_prog prog) (Gprog token)); [| exact P].
    intros. contradiction.
  - exact Meet.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** ** What [report] is handed *)
Definition report_ef : external_function :=
  EF_external "report"
    (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xvoid cc_default).

Lemma Gprog_norepeat token : funspecs_norepeat (Gprog token).
Proof. apply compute_funspecs_norepeat_e. reflexivity. Qed.

Lemma report_in token :
  In (ext_link_prog prog "report"%string, snd report_spec) (Gprog token).
Proof. right. right. right. left. reflexivity. Qed.

(** A safe state at a call of [report]: the bytes are there. *)
Lemma safe_report_call (token : val -> Z -> mpred) targs tres cc args k m :
  @osafe (Espec token) prog
    (Core.Callstate (External report_ef targs tres cc) args k) m ->
  exists b ofs,
    args = [Vptr b ofs; Vlong (Int64.repr 16)] /\
    Mem.loadbytes m b (Ptrofs.unsigned ofs) 16
    = Some (repeat (Byte Byte.zero) 16).
Proof.
  intro Hq.
  destruct (@osafe_cases _ _ _ _ Hq) as [(v & E) | [(q' & m2 & St) | X]].
  - discriminate E.
  - inv St. discriminate.
  - destruct X as (ef & targs' & tres' & cc' & args' & k' & w & z & jm0
                   & E & -> & P).
    inv E.
    destruct (@add_funspecs_ext_spec (ext_link_prog prog) unit
                (@OK_spec NullExtension.Espec) (Gprog token) "report"%string
                _ _ _ _ _ _ _ (Gprog_norepeat token) (report_in token) w)
      as (fr & t & Hpre & _).
    destruct (Hpre _ _ _ _ _ P) as (Hty & phi0 & phi1 & J & HP & _ & _).
    destruct t as (ts & (sh & p)). simpl in HP.
    unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert, local, lift1
      in HP.
    simpl in HP. unfold_lift in HP. simpl in HP.
    destruct HP as [(Rsh & _) [Eargs [_ HS]]].
    assert (Ea : args' = [p; Vlong (Int64.repr 16)]) by exact Eargs.
    clear Eargs. subst args'.
    rewrite sepcon_emp in HS.
    destruct (array_in_memory jm0 phi0 phi1 sh reported p J Rsh HS)
      as (b & ofs & bts & -> & Lb & Mb & LB).
    exists b, ofs. split; [reflexivity |].
    change (Zlength reported) with 16 in LB. rewrite LB. f_equal.
    apply (zero_bytes 16). exact Mb.
Qed.

(** Every state the program reaches is safe. *)
Lemma report_reachable_osafe (token : val -> Z -> mpred) :
  more_permission_same_call -> inline_calls_deterministic ->
  @outside_functions_meet (Espec token) prog ->
  forall s, reachable prog s ->
  exists q m, s = Core.CC_core_to_CC_state q m /\ @osafe (Espec token) prog q m.
Proof.
  intros Jsub det Meet s R.
  destruct report_starts as (m0 & Hm).
  pose proof (assumed_verified token) as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (reachable_osafe
            (Espec := Espec token) Jsub det prog _ _ m0 f_main _ V Hm);
    [ intros v ora jm _ _; exact I
    | intros v z jm; exact I
    | apply VST.veric.SequentialClight.add_funspecs_frame';
      repeat intro; contradiction
    | intros ef w tys args0 z jm P;
      eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
                (ext_link_prog prog) (Gprog token)); [| exact P];
      intros; contradiction
    | exact Meet
    | vm_compute; reflexivity
    | exact R ].
Qed.

Theorem reported_bytes :
  forall token : val -> Z -> mpred,
  more_permission_same_call -> inline_calls_deterministic ->
  @outside_functions_meet (Espec token) prog ->
  forall s, reachable prog s ->
  forall targs tres cc args k m,
    s = Callstate (External report_ef targs tres cc) args k m ->
    exists b ofs,
      args = [Vptr b ofs; Vlong (Int64.repr 16)] /\
      Mem.loadbytes m b (Ptrofs.unsigned ofs) 16
      = Some (repeat (Byte Byte.zero) 16).
Proof.
  intros token Jsub det Meet s R targs tres cc args k m ->.
  destruct (report_reachable_osafe token Jsub det Meet _ R)
    as (q & m1 & E & Hq).
  destruct q; simpl in E; try discriminate E. inv E.
  eapply safe_report_call; eauto.
Qed.
