(** * The statements about executions of the claim for [adler32.c],
      with "one result" asked only of builtins

    The claim for [adler32.c] names four results about executions.
    Three of them take [Soundness.inline_calls_deterministic], which
    says of every function outside a program that a call of it has one
    result: [InlineDet.inline_det_iff].  The fourth,
    [GuardSound.guards_removed], takes no hypothesis about external
    calls.

    Here the two of the three that are about the program of
    [proofs/adler32_client] are proven again without it, and the two
    lemmas between them.  In its place is
    [DeclaredSound.builtins_one_result], asked of the thirty-six
    builtins the program declares, by name.  They are the thirty-six
    the client of zlib declares: [adler_builtins_are].  The third,
    [Soundness.verified_program_never_goes_wrong], is about any
    program, and
    [DeclaredSound.verified_program_never_goes_wrong_declared] is that
    one proven again, for a program with no builtin statement.

    **The claim is not changed by this, and neither is any file it
    names.**  This says only that it could be.

    The program calls no function outside it.  So VST's specification
    of outside functions is the empty one, and what
    [verified_program_never_goes_wrong_declared] asks of it holds for
    want of any call. *)
Require Import VST.floyd.proofauto.
From fvzlib.proofs.lib Require Import Guard Executions Soundness GuardSound.
Require ClientReach.
From fvzlib.proofs.lib Require Import OutsideSound Declared DeclaredSound.
From fvzlib.proofs.adler32_client Require Import client_clight Client Guarded.

(** The program and the program with its guards have no builtin
    statement, and declare the builtins the client of zlib declares. *)
Lemma adler_no_builtin_statement : no_builtin_statement prog = true.
Proof. vm_compute. reflexivity. Qed.

Lemma guarded_no_builtin_statement :
  no_builtin_statement guarded_prog = true.
Proof. vm_compute. reflexivity. Qed.

Lemma adler_builtins_are :
  builtin_names (prog_defs prog) = ClientReach.client_builtins.
Proof. vm_compute. reflexivity. Qed.

Lemma guarded_builtins_are :
  builtin_names (prog_defs guarded_prog) = ClientReach.client_builtins.
Proof. vm_compute. reflexivity. Qed.

(** [Client.client_never_goes_wrong]. *)
Theorem client_never_goes_wrong_declared :
  more_permission_same_call ->
  builtins_one_result ClientReach.client_builtins ->
  never_goes_wrong prog.
Proof.
  intros Jsub B1. destruct client_starts as (m0 & Hm).
  pose proof client_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong_declared
            (Espec := NullExtension.Espec) Jsub
            prog _ _ m0 f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - repeat intro. contradiction.
  - intros ef w tys args z jm P. contradiction.
  - intros ef w args z jm0 P. contradiction.
  - exact adler_no_builtin_statement.
  - apply declared_one_result_of_builtins. rewrite adler_builtins_are.
    exact B1.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** [Guarded.guarded_never_goes_wrong]. *)
Theorem guarded_never_goes_wrong_declared :
  more_permission_same_call ->
  builtins_one_result ClientReach.client_builtins ->
  never_goes_wrong guarded_prog.
Proof.
  intros Jsub B1. destruct guarded_starts as (m0 & Hm).
  pose proof guarded_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong_declared
            (Espec := NullExtension.Espec) Jsub
            guarded_prog _ _ m0 f_main _ V Hm).
  - intros v ora jm _ _. exact I.
  - intros v z jm. exact I.
  - repeat intro. contradiction.
  - intros ef w tys args z jm P. contradiction.
  - intros ef w args z jm0 P. contradiction.
  - exact guarded_no_builtin_statement.
  - apply declared_one_result_of_builtins. rewrite guarded_builtins_are.
    exact B1.
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** [Guarded.client_tests_never_true].  [GuardSound.guards_removed]
    takes no hypothesis about external calls of its own. *)
Theorem client_tests_never_true_declared :
  more_permission_same_call ->
  builtins_one_result ClientReach.client_builtins ->
  forall s, Executions.reachable prog s ->
    no_violation (Clight.globalenv prog) s.
Proof.
  intros Jsub B1 s R.
  eapply (guards_removed prog guarded_prog
            guarded_prog_is_the_transformation guarded_prog_labels
            (guarded_never_goes_wrong_declared Jsub B1)).
  exact R.
Qed.

(** [Guarded.remainder_operand_not_negative].  The proof is that
    file's, with the lemma above in place of its own. *)
Theorem remainder_operand_not_negative_declared :
  more_permission_same_call ->
  builtins_one_result ClientReach.client_builtins ->
  forall f k e le m,
    Executions.reachable prog (State f remainder k e le m) ->
    exists n, Maps.PTree.get _len2 le = Some (Vlong n) /\ 0 <= Int64.signed n.
Proof.
  intros Jsub B1 f k e le m R.
  pose proof (client_tests_never_true_declared Jsub B1 _ R) as N. simpl in N.
  specialize (N _ (remainder_test (fn_return f))).
  inv N. destruct H1 as (v & E & B).
  inv E; [| match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
  repeat match goal with
  | H : Clight.eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv H
  | H : Clight.eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv H
  | H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H
  end.
  match goal with
  | H : Cop.sem_binary_operation _ _ ?v1 _ _ _ _ = Some _ |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith in H;
      simpl in H; destruct v1; simpl in H; try discriminate; inv H
  end.
  eexists. split; [eassumption |].
  assert (Z0 : Int64.signed (Int64.repr (Int.signed (Int.repr 0))) = 0)
    by reflexivity.
  unfold Int64.lt in B. rewrite Z0 in B.
  destruct (zlt (Int64.signed i) 0) as [L | L]; [| lia].
  vm_compute in B. discriminate.
Qed.
