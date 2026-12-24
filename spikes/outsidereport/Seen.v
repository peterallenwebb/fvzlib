(** * What is seen of the small program from outside

    [reported_bytes] is about the states of the program.  CompCert's
    theorem about compilation keeps the events a program emits, and not
    its states.  This file says the same of events.

    Hypotheses about events are taken, in CompCert's words.

    - [report_emits]: a call of [report] with a pointer and 16 emits
      one event, which names [report] and carries the sixteen bytes
      that memory holds at the pointer, and what the outside world
      answered.
    - [quiet]: a function emits no event that names [report].  It is
      asked of the three other outside functions of the program.
    - [builtins_quiet]: the same of the builtins the program declares,
      by name.

    VST's proof says that the program calls no other outside function.
    The program has no builtin statement, so a call is of a function it
    declares: [Declared.v].  And CompCert defines what the other calls
    emit.

    **Why the builtins by name.**  CompCert gives a builtin of a name
    it does not know the same relation as an outside function of that
    name.  A hypothesis that no builtin CompCert does not know emits an
    event that names [report] would say it of [report] itself, and
    contradict [report_emits].  The first form of this file had that
    hypothesis.

    [seen_reports]: in every run of the program, every event that names
    [report] carries sixteen zero bytes.  [seen_in_behaviours]: the
    same of every behaviour. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.semax_ext VST.veric.juicy_extspec VST.veric.juicy_mem.
Require Import compcert.common.Events.
From compcert Require Import Smallstep Behaviors.
From fvzlib.proofs.lib Require Import Executions Soundness.
Require Import VST.sepcomp.extspec.
Require Import VST.floyd.extcall_lemmas.
Require Import report_clight Contracts Assumed ExtNames Carried.
From fvzlib.proofs.lib Require Import OutsideSound Declared ReachSound.

Definition byte_eventval (mv : memval) : eventval :=
  match mv with
  | Byte b => EVint (Int.repr (Byte.unsigned b))
  | _ => EVint Int.zero
  end.

(** The event of a call of [report]: its name, the bytes it was handed,
    and what the outside world answered.  CompCert asks of every
    outside function that it takes whatever the world answers, so the
    answer is left open. *)
Definition report_event (bytes : list memval) (res : eventval) : event :=
  Event_syscall "report" (map byte_eventval bytes) res.

Definition is_report (e : event) : Prop :=
  exists args res, e = Event_syscall "report" args res.

Definition report_emits : Prop :=
  forall (ge : Senv.t) b ofs m t v m' bytes,
    external_call report_ef ge [Vptr b ofs; Vlong (Int64.repr 16)] m t v m' ->
    Mem.loadbytes m b (Ptrofs.unsigned ofs) 16 = Some bytes ->
    exists res, t = [report_event bytes res].

(** No event of a trace names [report]. *)
Definition no_report_events (t : trace) : Prop :=
  forall e, In e t -> ~ is_report e.

Definition quiet (ef : external_function) : Prop :=
  forall (ge : Senv.t) args m t v m',
    external_call ef ge args m t v m' -> no_report_events t.

(** The builtins of these names emit no event that names [report]. *)
Definition builtins_quiet (names : list String.string) : Prop :=
  forall name sg, In name names ->
  forall (ge : Senv.t) args m t v m',
    builtin_or_external_sem name sg ge args m t v m' -> no_report_events t.

Definition memset_ef : external_function :=
  EF_external "memset"
    (mksignature (AST.Xptr :: AST.Xint :: AST.Xlong :: nil) AST.Xptr cc_default).
Definition zcalloc_ef : external_function :=
  EF_external "zcalloc"
    (mksignature (AST.Xptr :: AST.Xint :: AST.Xint :: nil) AST.Xptr cc_default).
Definition zcfree_ef : external_function :=
  EF_external "zcfree"
    (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid cc_default).

(** A function the program declares, whose calls VST's semantics runs
    as a step, emits no event that names [report]: CompCert defines
    what it emits, but for a builtin. *)
Lemma declared_inline_quiet (p : Clight.program) :
  builtins_quiet (builtin_names (prog_defs p)) ->
  forall id ef targs tres cc,
    In (id, Gfun (External ef targs tres cc)) (prog_defs p) ->
    (ef_inline ef && Core.ef_deterministic ef)%bool = true -> quiet ef.
Proof.
  intros B id ef targs tres cc I Hinl ge args m t v m' EC e0 I0 (a & r & E).
  subst e0.
  destruct ef; simpl in Hinl; try discriminate Hinl; simpl in EC.
  - eapply (B name sg); [eapply builtin_declared; exact I | exact EC | exact I0 |].
    exists a, r. reflexivity.
  - inv EC. contradiction I0.
  - inv EC. destruct I0 as [X | []]. discriminate X.
  - inv EC. destruct I0 as [X | []]. discriminate X.
  - inv EC. contradiction I0.
Qed.

(** The builtins the program declares.  Computed.  [report] is not one
    of them, nor is any of the three other outside functions. *)
Definition toy_builtins : list String.string :=
  ltac:(let l := eval vm_compute in (builtin_names (prog_defs prog)) in exact l).

Lemma toy_builtins_are : builtin_names (prog_defs prog) = toy_builtins.
Proof. vm_compute. reflexivity. Qed.

Ltac not_listed :=
  let H := fresh in
  intro H; unfold toy_builtins in H; simpl in H;
  repeat (destruct H as [H | H]; [discriminate H |]); exact H.

Lemma four_are_not_builtins :
  ~ In "report"%string toy_builtins /\
  ~ In "memset"%string toy_builtins /\
  ~ In "zcalloc"%string toy_builtins /\
  ~ In "zcfree"%string toy_builtins.
Proof. repeat split; not_listed. Qed.

Lemma toy_clean : no_builtin_statement prog = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The outside functions of the program, by name *)
Definition toy_names : list (ident * Strings.String.string) :=
  ltac:(let l := eval vm_compute in (ext_names (prog_defs prog)) in exact l).

Lemma toy_names_are : ext_names (prog_defs prog) = toy_names.
Proof. vm_compute. reflexivity. Qed.

Lemma toy_names_norepet : list_norepet (map fst toy_names).
Proof.
  destruct (list_norepet_dec peq (map fst toy_names)) as [H | H] eqn:E;
    [exact H |].
  vm_compute in E. discriminate E.
Qed.

Lemma toy_link_name name i :
  i = ext_link_prog prog name -> i <> 1%positive ->
  name_of i toy_names = Some name.
Proof.
  unfold ext_link_prog.
  destruct (ext_link_prog' (prog_defs prog) name) as [j |] eqn:E;
    intros -> N; [| contradiction].
  apply name_of_in; [apply toy_names_norepet |].
  rewrite <- toy_names_are. apply ext_link_names. exact E.
Qed.

(** A call of an outside function whose precondition holds is a call of
    one of four. *)
Lemma pre_which (token : val -> Z -> mpred) ef
    (w : ext_spec_type (@OK_spec (Espec token)) ef) ge_s tys args z jm :
  ext_spec_pre (@JE_spec _ (@OK_spec (Espec token))) ef w ge_s tys args z jm ->
  ef = zcalloc_ef \/ ef = zcfree_ef \/ ef = memset_ef \/ ef = report_ef.
Proof.
  intro P.
  destruct (pre_names _ _ _ _ _ _ _ _ _ P) as (name & f & H & ->).
  unfold Gprog, zcalloc_spec, zcfree_spec, memset_spec, report_spec, main_spec
    in H.
  repeat (destruct H as [H | H];
          [injection H as Hi Hf;
           apply toy_link_name in Hi; [| vm_compute; discriminate];
           vm_compute in Hi; try discriminate Hi;
           injection Hi as <-; subst f |]);
    try contradiction H.
  - left. reflexivity.
  - right. left. reflexivity.
  - right. right. left. reflexivity.
  - right. right. right. reflexivity.
Qed.

(** An event that names [report] carries sixteen zero bytes. *)
Definition good (e : event) : Prop :=
  is_report e ->
  exists res, e = report_event (repeat (Byte Byte.zero) 16) res.

Section SEEN.
Variable token : val -> Z -> mpred.
Hypothesis Jsub : more_permission_same_call.
Hypothesis det : inline_calls_deterministic.
Hypothesis Meet : @outside_functions_meet (Espec token) prog.
Hypothesis RE : report_emits.
Hypothesis Qmemset : quiet memset_ef.
Hypothesis Qzcalloc : quiet zcalloc_ef.
Hypothesis Qzcfree : quiet zcfree_ef.
Hypothesis BQ : builtins_quiet toy_builtins.

Lemma quiet_good ef (ge : Senv.t) args m t v m' :
  quiet ef -> external_call ef ge args m t v m' -> Forall good t.
Proof.
  intros Q EC. apply Forall_forall. intros e0 I0 R.
  exfalso. exact (Q ge args m t v m' EC e0 I0 R).
Qed.

Lemma step_seen s t s' :
  step2 (Clight.globalenv prog) s t s' ->
  (exists q m, s = Core.CC_core_to_CC_state q m /\
               @osafe (Espec token) prog q m) ->
  tidy prog s ->
  Forall good t.
Proof.
  intros H (q & m & E & Hq) T. subst s.
  pose proof (@osafe_cases _ _ _ _ Hq) as Cases.
  destruct q as [f st k e le | fd args k | v k]; simpl in H.
  - (* a statement: only a builtin statement emits, and there is none *)
    inv H; try (apply Forall_nil).
    simpl in T. destruct T as (T & _). discriminate T.
  - (* a call *)
    inv H; try (apply Forall_nil).
    simpl in T. destruct T as ((id & Decl) & _).
    destruct Cases as [(v0 & D) | [(q' & m2 & St) | X]].
    + discriminate D.
    + (* one VST runs as a step: of a function the program declares *)
      inv St.
      match goal with
      | I : (ef_inline ?ef && _)%bool = true,
        X : external_call ?ef _ _ _ _ _ _ |- Forall good ?t =>
          match type of X with
          | external_call _ _ _ _ t _ _ =>
              refine (quiet_good _ _ _ _ _ _ _ _ X);
              eapply (declared_inline_quiet prog); [| exact Decl | exact I];
              rewrite toy_builtins_are; exact BQ
          end
      end.
    + (* one whose precondition holds: it is one of four *)
      destruct X as (ef' & targs' & tres' & cc' & args' & k' & w & z & jm0
                     & D & Em & P).
      inv D.
      destruct (pre_which token _ _ _ _ _ _ _ P) as [-> | [-> | [-> | ->]]].
      * match goal with X : external_call zcalloc_ef _ _ _ _ _ _ |- _ =>
          exact (quiet_good _ _ _ _ _ _ _ Qzcalloc X) end.
      * match goal with X : external_call zcfree_ef _ _ _ _ _ _ |- _ =>
          exact (quiet_good _ _ _ _ _ _ _ Qzcfree X) end.
      * match goal with X : external_call memset_ef _ _ _ _ _ _ |- _ =>
          exact (quiet_good _ _ _ _ _ _ _ Qmemset X) end.
      * destruct (safe_report_call token _ _ _ _ _ _ Hq) as (b & ofs & -> & LB).
        match goal with X : external_call report_ef _ _ _ _ _ _ |- _ =>
          destruct (RE _ _ _ _ _ _ _ _ X LB) as (res & ->)
        end.
        constructor; [intros _; exists res; reflexivity | constructor].
  - (* a return *)
    inv H. apply Forall_nil.
Qed.

Lemma report_osafe_step q m t s' :
  @osafe (Espec token) prog q m ->
  step2 (Clight.globalenv prog) (Core.CC_core_to_CC_state q m) t s' ->
  exists q' m', s' = Core.CC_core_to_CC_state q' m' /\
                @osafe (Espec token) prog q' m'.
Proof.
  intros Hq St.
  eapply (osafe_step det); [| exact Meet | exact Hq | exact St].
  intros ef w tys args0 z jm P.
  eapply (add_funspecs_pre_typed (@OK_spec NullExtension.Espec)
            (ext_link_prog prog) (Gprog token)); [| exact P].
  intros. contradiction.
Qed.

(** A state the proofs can go on from: safe, and tidy. *)
Definition sound (s : Clight.state) : Prop :=
  (exists q m, s = Core.CC_core_to_CC_state q m /\
               @osafe (Espec token) prog q m) /\
  tidy prog s.

(** A run from such a state: its events are good, and it ends in such a
    state. *)
Lemma safe_star_good s t s' :
  Star (Clight.semantics2 prog) s t s' -> sound s ->
  Forall good t /\ sound s'.
Proof.
  induction 1; intros S0; [split; [apply Forall_nil | exact S0] |].
  subst t. destruct S0 as (S0 & T0).
  assert (S2 : sound s2).
  { split.
    - destruct S0 as (q1 & m1 & -> & Hq1). eapply report_osafe_step; eauto.
    - eapply (tidy_step prog toy_clean); eauto. }
  destruct (IHstar S2) as (G2 & S3).
  split; [| exact S3].
  apply Forall_app. split; [eapply step_seen; eauto | exact G2].
Qed.

Lemma initial_safe s0 : Clight.initial_state prog s0 -> sound s0.
Proof.
  intro I. split.
  - apply (report_reachable_osafe token Jsub det Meet).
    exists s0, E0. split; [exact I | apply star_refl].
  - apply tidy_initial. exact I.
Qed.

Theorem seen_reports :
  forall s0 t s,
    Clight.initial_state prog s0 -> Star (Clight.semantics2 prog) s0 t s ->
    Forall good t.
Proof.
  intros s0 t s I St.
  exact (proj1 (safe_star_good _ _ _ St (initial_safe _ I))).
Qed.

(** ** The same of the program's behaviours

    A behaviour is a trace of events, finite or not, and how the run
    ends.  Every finite start of the trace of every behaviour of the
    program has only good events.  This is the form that a theorem
    about behaviours, such as CompCert's about compilation, carries
    from one program to another. *)
Lemma app_inf_split : forall (t1 t2 : trace) (T1 T2 : traceinf),
  t1 *** T1 = t2 *** T2 ->
  (exists r, t2 = t1 ** r /\ T1 = r *** T2) \/
  (exists r, t1 = t2 ** r /\ T2 = r *** T1).
Proof.
  induction t1 as [| a t1 IH]; intros [| e t2] T1 T2 H; simpl in H.
  - left. exists nil. split; [reflexivity | exact H].
  - left. exists (e :: t2). split; [reflexivity | exact H].
  - right. exists (a :: t1). split; [reflexivity | symmetry; exact H].
  - inversion H as [[Ha Ht]]. subst e.
    destruct (IH t2 T1 T2 Ht) as [(r & -> & E) | (r & -> & E)].
    + left. exists r. split; [reflexivity | exact E].
    + right. exists r. split; [reflexivity | exact E].
Qed.

Lemma reactive_good : forall n t, (length t <= n)%nat ->
  forall s T T',
    sound s ->
    Forever_reactive (Clight.semantics2 prog) s T ->
    T = t *** T' -> Forall good t.
Proof.
  induction n as [| n IH]; intros t Ht s T T' S0 FR E.
  - destruct t; [apply Forall_nil | simpl in Ht; lia].
  - inversion FR as [s1 s2 t1 T1 St NE FR2 E1 E2]. subst s1.
    rewrite E in E2. clear E.
    destruct (safe_star_good _ _ _ St S0) as (G1 & S2).
    destruct (app_inf_split _ _ _ _ E2) as [(r & -> & E3) | (r & E3 & E4)].
    + (* the start asked for goes past this stretch of the run *)
      apply Forall_app. split; [exact G1 |].
      apply (IH r) with (s := s2) (T := T1) (T' := T'); auto.
      destruct t1; [contradiction NE; reflexivity |].
      simpl in Ht. rewrite length_app in Ht. simpl in Ht. lia.
    + (* the start asked for is within this stretch *)
      subst t1. apply Forall_app in G1. exact (proj1 G1).
Qed.

Lemma state_behaves_good s0 beh :
  sound s0 ->
  state_behaves (Clight.semantics2 prog) s0 beh ->
  forall t beh', beh = behavior_app t beh' -> Forall good t.
Proof.
  intros S0 SB t beh' E.
  destruct SB as [t0 s' r St F | t0 s' St FS | T FR | t0 s' St NS NF];
    destruct beh'; simpl in E; inversion E; subst.
  - exact (proj1 (proj1 (Forall_app _ _ _)
                    (proj1 (safe_star_good _ _ _ St S0)))).
  - exact (proj1 (proj1 (Forall_app _ _ _)
                    (proj1 (safe_star_good _ _ _ St S0)))).
  - eapply (reactive_good (length t) t (Nat.le_refl _)); eauto.
  - exact (proj1 (proj1 (Forall_app _ _ _)
                    (proj1 (safe_star_good _ _ _ St S0)))).
Qed.

Theorem seen_in_behaviours :
  forall beh, program_behaves (Clight.semantics2 prog) beh ->
  forall t, behavior_prefix t beh -> Forall good t.
Proof.
  intros beh B t (beh' & E).
  destruct B as [s0 beh0 I SB | NI].
  - exact (state_behaves_good _ _ (initial_safe _ I) SB _ _ E).
  - destruct beh'; simpl in E; inversion E as [E'].
    symmetry in E'. apply app_eq_nil in E'. destruct E' as [-> _].
    apply Forall_nil.
Qed.
End SEEN.
