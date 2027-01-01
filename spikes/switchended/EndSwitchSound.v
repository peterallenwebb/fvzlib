(** * A [break] at the end of every [switch] keeps behaviour

    [end_program which p] is [p] with the last case of every [switch]
    of the functions that [which] names ended by a [break].  If it never
    goes wrong, [p] never goes wrong, and whatever [p] does it does.
    Under the same premise the other way holds too, so the two programs
    have the same behaviours: the last theorem, which the collaborator
    proved in the review of 2027-01-01.

    The proof is a simulation in which the changed program takes the
    lead: each of its steps is one step of [p], or is one of the few
    steps that the added [break] costs, in which [p] waits.  CompCert
    turns that into the direction needed, since the changed program is
    receptive and [p] is determinate. *)

From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Behaviors Clight Maps Linking.
From Stdlib Require Import List Lia.
From fvzlib.proofs.lib Require Import Executions ClightDeterminate.
From fvzlib.proofs.lib Require GuardSound.
Require Import EndSwitch.
Import ListNotations.

Scheme stmt_ind2 := Induction for statement Sort Prop
  with cases_ind2 := Induction for labeled_statements Sort Prop.
Combined Scheme stmt_both_ind from stmt_ind2, cases_ind2.

(** ** The two programs *)

(** A statement, a function and a definition, changed or as they were. *)
Definition tr (b : bool) (s : statement) : statement :=
  if b then end_stmt s else s.
Definition trf (b : bool) (f : function) : function :=
  if b then end_fun f else f.
Definition trfd (b : bool) (fd : Clight.fundef) : Clight.fundef :=
  if b then end_fundef fd else fd.

Definition match_fundef (ctx : AST.program Clight.fundef type)
    (fd' fd : Clight.fundef) : Prop :=
  exists b, fd' = trfd b fd.

Lemma end_program_related which p :
  match_program_gen match_fundef eq
    (program_of_program (end_program which p)) (end_program which p) p.
Proof.
  split; [| split; reflexivity]. simpl.
  generalize (prog_defs p).
  induction l as [| d rest IH]; simpl.
  - constructor.
  - constructor; [| exact IH].
    destruct d as [id [fd | v]]; simpl.
    + split; [reflexivity |]. simpl.
      eapply match_globdef_fun; [apply linkorder_refl |].
      destruct (in_dec ident_eq id which);
        [exists true | exists false]; reflexivity.
    + split; [reflexivity |]. simpl.
      destruct v. constructor. constructor. reflexivity.
Qed.

(** ** The cases of a [switch] *)

Lemma end_cases_one c s :
  end_cases (LScons c s LSnil)
  = LScons c (if leaves s then end_stmt s else Ssequence (end_stmt s) Sbreak)
      LSnil.
Proof. reflexivity. Qed.

Lemma end_cases_cons c s c2 s2 r :
  end_cases (LScons c s (LScons c2 s2 r))
  = LScons c (end_stmt s) (end_cases (LScons c2 s2 r)).
Proof. reflexivity. Qed.

Lemma select_default_end sl :
  select_switch_default (end_cases sl) = end_cases (select_switch_default sl).
Proof.
  induction sl as [| c s rest IH]; [reflexivity |].
  destruct rest as [| c2 s2 r2].
  - destruct c; reflexivity.
  - rewrite end_cases_cons. destruct c; [exact IH | reflexivity].
Qed.

Lemma select_case_end n sl :
  select_switch_case n (end_cases sl)
  = option_map end_cases (select_switch_case n sl).
Proof.
  induction sl as [| c s rest IH]; [reflexivity |].
  destruct rest as [| c2 s2 r2].
  - destruct c as [c |]; simpl; [destruct (zeq c n) |]; reflexivity.
  - rewrite end_cases_cons. destruct c as [c |].
    + change (select_switch_case n (LScons (Some c) (end_stmt s) (end_cases (LScons c2 s2 r2))))
        with (if zeq c n
              then Some (LScons (Some c) (end_stmt s) (end_cases (LScons c2 s2 r2)))
              else select_switch_case n (end_cases (LScons c2 s2 r2))).
      change (select_switch_case n (LScons (Some c) s (LScons c2 s2 r2)))
        with (if zeq c n then Some (LScons (Some c) s (LScons c2 s2 r2))
              else select_switch_case n (LScons c2 s2 r2)).
      destruct (zeq c n); [reflexivity | exact IH].
    + exact IH.
Qed.

Lemma select_end n sl :
  select_switch n (end_cases sl) = end_cases (select_switch n sl).
Proof.
  unfold select_switch. rewrite select_case_end.
  destruct (select_switch_case n sl); simpl;
    [reflexivity | apply select_default_end].
Qed.

(** ** Continuations and states

    The first of each pair is the changed program's.  The flag says
    whether the function at hand is one of those changed. *)

Inductive match_cont : bool -> cont -> cont -> Prop :=
| mc_stop b : match_cont b Kstop Kstop
| mc_seq b s k' k :
    match_cont b k' k -> match_cont b (Kseq (tr b s) k') (Kseq s k)
| mc_loop1 b a c k' k :
    match_cont b k' k ->
    match_cont b (Kloop1 (tr b a) (tr b c) k') (Kloop1 a c k)
| mc_loop2 b a c k' k :
    match_cont b k' k ->
    match_cont b (Kloop2 (tr b a) (tr b c) k') (Kloop2 a c k)
| mc_switch b k' k :
    match_cont b k' k -> match_cont b (Kswitch k') (Kswitch k)
| mc_call b b0 optid f e le k' k :
    match_cont b0 k' k ->
    match_cont b (Kcall optid (trf b0 f) e le k') (Kcall optid f e le k)
(** The cases still to run, inside a [switch]. *)
| mc_sw ls k' k :
    match_cont true k' k ->
    match_cont true
      (Kseq (seq_of_labeled_statement (end_cases ls)) (Kswitch k'))
      (Kseq (seq_of_labeled_statement ls) (Kswitch k))
(** Inside the last case: the added [break] waits. *)
| mc_last k' k :
    match_cont true k' k ->
    match_cont true (Kseq Sbreak (Kseq Sskip (Kswitch k')))
               (Kseq Sskip (Kswitch k)).

Inductive match_states : state -> state -> Prop :=
| ms_state b f s k' k e le m :
    match_cont b k' k ->
    match_states (State (trf b f) (tr b s) k' e le m) (State f s k e le m)
(** At the cases chosen by a [switch]. *)
| ms_sw f ls k' k e le m :
    match_cont true k' k ->
    match_states
      (State (end_fun f) (seq_of_labeled_statement (end_cases ls))
             (Kswitch k') e le m)
      (State f (seq_of_labeled_statement ls) (Kswitch k) e le m)
(** The changed program has entered the last case's sequence. *)
| ms_mid f s k' k e le m :
    match_cont true k' k ->
    match_states
      (State (end_fun f) (Ssequence (end_stmt s) Sbreak)
             (Kseq Sskip (Kswitch k')) e le m)
      (State f (Ssequence s Sskip) (Kswitch k) e le m)
(** The last case has run off its end: the added [break] is running. *)
| ms_brk1 f k' k e le m :
    match_cont true k' k ->
    match_states
      (State (end_fun f) Sbreak (Kseq Sskip (Kswitch k')) e le m)
      (State f Sskip (Kseq Sskip (Kswitch k)) e le m)
| ms_brk2 f k' k e le m :
    match_cont true k' k ->
    match_states (State (end_fun f) Sbreak (Kswitch k') e le m)
                 (State f Sskip (Kswitch k) e le m)
| ms_call b b0 fd args k' k m :
    is_call_cont k' -> match_cont b k' k ->
    match_states (Callstate (trfd b0 fd) args k' m) (Callstate fd args k m)
| ms_return b v k' k m :
    is_call_cont k' -> match_cont b k' k ->
    match_states (Returnstate v k' m) (Returnstate v k m).

(** The steps in which the program as written waits are those that
    lower this. *)
Definition measure (S : state) : nat :=
  match S with
  | State _ s k _ _ _ =>
      match k with
      | Kswitch _ =>
          match s with
          | Ssequence (Ssequence _ Sbreak) Sskip => 1
          | _ => 0
          end
      | Kseq Sbreak _ =>
          match s with
          | Sskip | Sbreak | Scontinue => 1
          | _ => 0
          end
      | _ => 0
      end
  | _ => 0
  end%nat.

Lemma mc_call_cont b k' k :
  match_cont b k' k -> match_cont b (call_cont k') (call_cont k).
Proof. induction 1; simpl; auto; constructor; auto. Qed.

Lemma mc_is_call_cont b k' k :
  match_cont b k' k -> is_call_cont k' -> is_call_cont k.
Proof. destruct 1; simpl; auto. Qed.

(** Between two functions the flag does not matter. *)
Lemma mc_any b b2 k' k :
  is_call_cont k' -> match_cont b k' k -> match_cont b2 k' k.
Proof.
  intros C H. inv H; simpl in C; try contradiction; constructor; auto.
Qed.

(** ** Labels *)

Definition found (b : bool) (x' x : option (statement * cont)) : Prop :=
  match x' with
  | Some (s', k') =>
      exists s k, x = Some (s, k) /\ s' = tr b s /\ match_cont b k' k
  | None => x = None
  end.

Lemma found_or b x' x y' y :
  found b x' x -> found b y' y ->
  found b (match x' with Some sk => Some sk | None => y' end)
          (match x with Some sk => Some sk | None => y end).
Proof.
  destruct x' as [[s' k'] |]; simpl; intros H1 H2.
  - destruct H1 as (s & k & -> & E & M). exists s, k. auto.
  - subst x. exact H2.
Qed.

Lemma found_none b x' x :
  found b x' x ->
  found b (match x' with Some sk => Some sk | None => None end) x.
Proof. destruct x' as [[s' k'] |]; auto. Qed.

(** In a function that is changed. *)
Lemma find_label_end lbl :
  (forall s k' k, match_cont true k' k ->
     found true (find_label lbl (end_stmt s) k') (find_label lbl s k)) /\
  (forall ls k' k, match_cont true k' k ->
     found true (find_label_ls lbl (end_cases ls) (Kswitch k'))
           (find_label_ls lbl ls (Kswitch k))).
Proof.
  apply stmt_both_ind; intros; try reflexivity.
  - (* sequence *)
    apply found_or; [apply H; apply (mc_seq true); assumption
                    | apply H0; assumption].
  - (* if *)
    apply found_or; [apply H; assumption | apply H0; assumption].
  - (* loop *)
    apply found_or;
      [apply H; apply (mc_loop1 true) | apply H0; apply (mc_loop2 true)];
      assumption.
  - (* switch *) apply H. assumption.
  - (* label *)
    simpl. destruct (ident_eq lbl l).
    + exists s, k. auto.
    + apply H. assumption.
  - (* cases *)
    destruct l as [| c2 s2 r2].
    + rewrite end_cases_one. destruct (leaves s).
      * apply (found_or true _ _ None None); [| reflexivity].
        apply H. apply (mc_sw LSnil). assumption.
      * apply (found_or true _ _ None None); [| reflexivity].
        apply found_none. apply H. apply mc_last. assumption.
    + rewrite end_cases_cons.
      apply found_or; [apply H; apply mc_sw; assumption | apply H0; assumption].
Qed.

(** In a function that is left as it was. *)
Lemma find_label_same lbl :
  (forall s k' k, match_cont false k' k ->
     found false (find_label lbl s k') (find_label lbl s k)) /\
  (forall ls k' k, match_cont false k' k ->
     found false (find_label_ls lbl ls k') (find_label_ls lbl ls k)).
Proof.
  apply stmt_both_ind; intros; try reflexivity.
  - apply found_or; [apply H; apply (mc_seq false); assumption
                    | apply H0; assumption].
  - apply found_or; [apply H; assumption | apply H0; assumption].
  - apply found_or;
      [apply H; apply (mc_loop1 false) | apply H0; apply (mc_loop2 false)];
      assumption.
  - apply H. apply mc_switch. assumption.
  - simpl. destruct (ident_eq lbl l).
    + exists s, k. auto.
    + apply H. assumption.
  - apply found_or;
      [apply H; apply (mc_seq false (seq_of_labeled_statement l)); assumption
      | apply H0; assumption].
Qed.

(** ** The simulation *)

Section SIMULATION.
Variable which : list ident.
Variable p : Clight.program.

Let tp := end_program which p.
Let ge := globalenv p.
Let tge := globalenv tp.

Lemma related :
  match_program_gen match_fundef eq (program_of_program tp) tp p.
Proof. apply end_program_related. Qed.

Lemma cenv_same : genv_cenv ge = genv_cenv tge.
Proof. reflexivity. Qed.

Lemma symbols_same id : Genv.find_symbol ge id = Genv.find_symbol tge id.
Proof. exact (Genv.find_symbol_match related id). Qed.

Lemma senv_same : Senv.equiv tge ge.
Proof. exact (Genv.senv_match related). Qed.

Lemma type_of_trfd b fd : type_of_fundef (trfd b fd) = type_of_fundef fd.
Proof. destruct b, fd; reflexivity. Qed.

Lemma function_found v fd' :
  Genv.find_funct tge v = Some fd' ->
  exists fd b, Genv.find_funct ge v = Some fd /\ fd' = trfd b fd.
Proof.
  intros H.
  destruct (Genv.find_funct_match related _ H) as (cu & fd & H' & (b & M) & _).
  exists fd, b. split; auto.
Qed.

Lemma eval_expr' e le m a v :
  eval_expr tge e le m a v -> eval_expr ge e le m a v.
Proof.
  apply GuardSound.eval_expr_same; [exact cenv_same | exact symbols_same].
Qed.

Lemma eval_lvalue' e le m a b o bf :
  eval_lvalue tge e le m a b o bf -> eval_lvalue ge e le m a b o bf.
Proof.
  apply GuardSound.eval_lvalue_same; [exact cenv_same | exact symbols_same].
Qed.

Lemma eval_exprlist' e le m al tys vl :
  eval_exprlist tge e le m al tys vl -> eval_exprlist ge e le m al tys vl.
Proof.
  apply GuardSound.eval_exprlist_same; [exact cenv_same | exact symbols_same].
Qed.

Lemma assign_loc' ty m b o bf v m' :
  assign_loc tge ty m b o bf v m' -> assign_loc ge ty m b o bf v m'.
Proof. apply GuardSound.assign_loc_same. exact cenv_same. Qed.

Lemma function_entry_same f vargs m e le m1 :
  function_entry2 tge f vargs m e le m1 ->
  function_entry2 ge f vargs m e le m1.
Proof.
  intros H. inv H. constructor; auto.
  eapply GuardSound.alloc_variables_same; [exact cenv_same | eassumption].
Qed.

Lemma function_entry_ended f vargs m e le m1 :
  function_entry2 tge (end_fun f) vargs m e le m1 ->
  function_entry2 ge f vargs m e le m1.
Proof.
  intros H. inv H. constructor; auto.
  eapply GuardSound.alloc_variables_same; [exact cenv_same | eassumption].
Qed.

Lemma external_call' ef vargs m t vres m' :
  external_call ef tge vargs m t vres m' -> external_call ef ge vargs m t vres m'.
Proof. apply external_call_symbols_preserved. apply senv_same. Qed.

Create HintDb endsw.
Hint Resolve eval_expr' eval_lvalue' eval_exprlist' assign_loc'
  external_call' function_entry_same function_entry_ended
  mc_is_call_cont : endsw.

(** One step of the program as written for the changed program's. *)
Ltac same := left; eexists; split.
(** The program as written waits. *)
Ltac waits := right; split; [simpl; lia | split; [reflexivity |]].
(** The continuations are related. *)
Ltac mc :=
  repeat first
    [ assumption
    | apply mc_call_cont
    | match goal with
      | |- match_cont ?b (Kseq _ _) (Kseq ?s _) =>
          first [apply (mc_seq b s) | apply mc_sw | apply mc_last]
      | |- match_cont ?b (Kloop1 _ _ _) (Kloop1 ?a ?c _) =>
          apply (mc_loop1 b a c)
      | |- match_cont ?b (Kloop2 _ _ _) (Kloop2 ?a ?c _) =>
          apply (mc_loop2 b a c)
      | |- match_cont _ (Kswitch _) (Kswitch _) => apply mc_switch
      | |- match_cont _ Kstop Kstop => apply mc_stop
      | |- match_cont ?b (Kcall _ _ _ _ _) (Kcall _ _ _ _ _) =>
          first [apply (mc_call b true) | apply (mc_call b false)]
      end ].
(** The two states after the step are related. *)
Ltac fin :=
  first
    [ solve [ match goal with
              | |- match_states _ (State ?f ?s _ _ _ _) =>
                  first [apply (ms_state true f s) | apply (ms_state false f s)]
              end; mc ]
    | solve [ eapply ms_return;
              [ first [assumption | apply GuardSound.call_cont_is_call_cont]
              | first [eassumption | apply mc_call_cont; eassumption] ] ]
    | solve [ econstructor; mc ] ].
Tactic Notation "by_step" uconstr(C) :=
  solve [ same; [ eapply C; eauto with endsw | fin ] ].
Ltac any_step :=
  first
    [ by_step step_assign | by_step step_set | by_step step_builtin
    | by_step step_seq | by_step step_skip_seq | by_step step_continue_seq
    | by_step step_break_seq | by_step step_loop
    | by_step step_skip_or_continue_loop1 | by_step step_break_loop1
    | by_step step_skip_loop2 | by_step step_break_loop2
    | by_step step_return_0 | by_step step_return_1 | by_step step_skip_call
    | by_step step_skip_break_switch | by_step step_continue_switch
    | by_step step_label | by_step step_internal_function
    | by_step step_external_function | by_step step_returnstate ].
(** Steps that the statement at hand cannot take. *)
Ltac no_step :=
  try match goal with
      | H : _ = Sskip \/ _ = _ |- _ => solve [destruct H; discriminate]
      end;
  try match goal with
      | H : is_call_cont _ |- _ => solve [simpl in H; contradiction]
      end.
Ltac inv_conts :=
  try match goal with H : match_cont _ (Kseq _ _) _ |- _ => inv H end;
  try match goal with H : match_cont _ (Kloop1 _ _ _) _ |- _ => inv H end;
  try match goal with H : match_cont _ (Kloop2 _ _ _) _ |- _ => inv H end;
  try match goal with H : match_cont _ (Kswitch _) _ |- _ => inv H end.
(** A call: the function called is changed or not. *)
Ltac the_call b :=
  let fd0 := fresh "fd0" in
  let b1 := fresh "b1" in
  let Hfd := fresh "Hfd" in
  match goal with
  | H : Genv.find_funct _ _ = Some _ |- _ =>
      destruct (function_found _ _ H) as (fd0 & b1 & Hfd & ->)
  end;
  rewrite type_of_trfd in *;
  same; [eapply step_call; eauto with endsw |];
  apply (ms_call b b1); [exact I | apply (mc_call b b); assumption].

Lemma step_sim S1' t S2' :
  step2 tge S1' t S2' ->
  forall S1, match_states S1' S1 ->
  (exists S2, step2 ge S1 t S2 /\ match_states S2' S2)
  \/ (measure S2' < measure S1' /\ t = E0 /\ match_states S2' S1)%nat.
Proof.
  intros St S1 M. inv M.
  - (* at a statement *)
    destruct b.
    + (* of a function that is changed *)
      destruct s; simpl in St; inv St.
      all: inv_conts; no_step.
      all: try any_step.
      * (* the last case has run off its end *)
        waits. apply ms_brk1. assumption.
      * (* a call *) the_call true.
      * (* if *)
        same; [eapply step_ifthenelse; eauto with endsw |].
        match goal with |- context [if ?c then end_stmt _ else _] => destruct c end;
          fin.
      * (* a break inside the last case *)
        waits. apply (ms_state true f Sbreak). apply (mc_seq true Sskip).
        apply mc_switch. assumption.
      * (* a continue inside the last case *)
        waits. apply (ms_state true f Scontinue). apply (mc_seq true Sskip).
        apply mc_switch. assumption.
      * (* switch *)
        rewrite select_end.
        same; [eapply step_switch; eauto with endsw | apply ms_sw; assumption].
      * (* goto *)
        match goal with
        | H : find_label _ _ _ = Some _, M : match_cont _ _ _ |- _ =>
            pose proof (proj1 (find_label_end l) (fn_body f) _ _
                          (mc_call_cont _ _ _ M)) as F;
            simpl in H; rewrite H in F; destruct F as (s1 & k1 & F & -> & M1)
        end.
        same; [eapply step_goto; eassumption | fin].
    + (* of a function left as it was *)
      simpl in St. inv St.
      all: inv_conts; no_step.
      all: try any_step.
      * (* a call *) the_call false.
      * (* if *)
        same; [eapply step_ifthenelse; eauto with endsw |].
        match goal with
        | |- match_states _ (State ?f ?s _ _ _ _) => apply (ms_state false f s)
        end.
        assumption.
      * (* switch *)
        same; [eapply step_switch; eauto with endsw |].
        match goal with
        | |- match_states _ (State ?f ?s _ _ _ _) => apply (ms_state false f s)
        end.
        apply mc_switch. assumption.
      * (* goto *)
        match goal with
        | H : find_label ?lb _ _ = Some _, M : match_cont _ _ _ |- _ =>
            pose proof (proj1 (find_label_same lb) (fn_body f) _ _
                          (mc_call_cont _ _ _ M)) as F;
            rewrite H in F; destruct F as (s1 & k1 & F & -> & M1)
        end.
        same; [eapply step_goto; eassumption | fin].
  - (* at the cases a switch has chosen *)
    destruct ls as [| c s [| c2 s2 r2]].
    + simpl in St. inv St; no_step.
      change (seq_of_labeled_statement LSnil) with Sskip.
      same; [apply step_skip_break_switch; auto |].
      apply (ms_state true f Sskip). assumption.
    + rewrite end_cases_one in St |- *. destruct (leaves s).
      * (* the last case ends by leaving, and is as it was *)
        change (seq_of_labeled_statement (LScons c (end_stmt s) LSnil))
          with (Ssequence (end_stmt s) Sskip) in St.
        inv St; no_step.
        same; [apply step_seq |].
        apply (ms_state true f s). apply (mc_sw LSnil). assumption.
      * simpl in St. inv St; no_step. waits. apply ms_mid. assumption.
    + rewrite end_cases_cons in St.
      change (seq_of_labeled_statement
                (LScons c (end_stmt s) (end_cases (LScons c2 s2 r2))))
        with (Ssequence (end_stmt s)
                (seq_of_labeled_statement (end_cases (LScons c2 s2 r2)))) in St.
      inv St; no_step.
      same; [apply step_seq |].
      apply (ms_state true f s). apply (mc_sw (LScons c2 s2 r2)). assumption.
  - (* the changed program is in the last case's sequence *)
    inv St; no_step. same; [apply step_seq |].
    apply (ms_state true f s). apply mc_last. assumption.
  - (* the added break, first step *)
    inv St; no_step. same; [apply step_skip_seq | apply ms_brk2; assumption].
  - (* the added break, out of the switch *)
    inv St; no_step.
    same; [apply step_skip_break_switch; auto |].
    apply (ms_state true f Sskip). assumption.
  - (* a function is entered *)
    destruct b0, fd; simpl in St; inv St.
    + same; [eapply step_internal_function; eauto with endsw |].
      apply (ms_state true f (fn_body f)). eapply mc_any; eassumption.
    + same; [eapply step_external_function; eauto with endsw |].
      eapply ms_return; eassumption.
    + same; [eapply step_internal_function; eauto with endsw |].
      apply (ms_state false f (fn_body f)). eapply mc_any; eassumption.
    + same; [eapply step_external_function; eauto with endsw |].
      eapply ms_return; eassumption.
  - (* a function returns *)
    inv St.
    match goal with H : match_cont _ (Kcall _ _ _ _ _) _ |- _ => inv H end.
    same; [apply step_returnstate |].
    match goal with
    | |- match_states (State (trf ?bb ?ff) _ _ _ _ _) _ =>
        destruct bb; [apply (ms_state true ff Sskip) | apply (ms_state false ff Sskip)]
    end; assumption.
Qed.

(** ** Whole executions *)

Lemma initial_sim S' :
  initial_state tp S' -> exists S, initial_state p S /\ match_states S' S.
Proof.
  intros H. inv H.
  match goal with
  | Hf : Genv.find_funct_ptr _ _ = Some _ |- _ =>
      destruct (Genv.find_funct_ptr_match related _ Hf)
        as (cu & fd & F & (bb & M) & _)
  end.
  subst f.
  exists (Callstate fd nil Kstop m0). split.
  - econstructor.
    + eapply (Genv.init_mem_match related). eassumption.
    + rewrite (Genv.find_symbol_match related). eassumption.
    + exact F.
    + rewrite <- (type_of_trfd bb). assumption.
  - apply (ms_call true bb); [exact I | constructor].
Qed.

Lemma final_sim S' S r :
  match_states S' S -> final_state S' r -> final_state S r.
Proof.
  intros M F. inv F. inv M.
  match goal with H : match_cont _ Kstop _ |- _ => inv H end.
  constructor.
Qed.

Theorem end_forward : forward_simulation (semantics2 tp) (semantics2 p).
Proof.
  eapply forward_simulation_opt
    with (match_states := match_states) (measure := measure).
  - intros id. exact (proj1 (proj2 senv_same) id).
  - intros S' I. exact (initial_sim _ I).
  - intros S' S r M F. exact (final_sim _ _ _ M F).
  - intros S1' t S2' St S1 M. exact (step_sim _ _ _ St _ M).
Qed.

Theorem end_backward : backward_simulation (semantics2 tp) (semantics2 p).
Proof.
  apply forward_to_backward_simulation.
  - exact end_forward.
  - apply clight_receptive.
  - apply clight_determinate.
Qed.

End SIMULATION.

(** ** The theorem *)

(** If the program with those [switch]es ended never goes wrong, then
    whatever the program as written does, the changed program does. *)
Theorem switches_ended_behaviour which p :
  never_goes_wrong (end_program which p) ->
  forall beh,
  program_behaves (semantics2 p) beh ->
  program_behaves (semantics2 (end_program which p)) beh.
Proof.
  intros N.
  apply backward_simulation_same_safe_behavior.
  - apply end_backward.
  - exact N.
Qed.

(** And so the program as written never goes wrong. *)
Theorem switches_ended which p :
  never_goes_wrong (end_program which p) -> never_goes_wrong p.
Proof.
  intros N beh B.
  apply N. eapply switches_ended_behaviour; eassumption.
Qed.

(** ** The other way, and so the same behaviours

    The theorem above says that what the program as written does, the
    changed program does.  The simulation in which the changed program
    leads gives the other way for a behaviour that does not go wrong,
    and the premise says that none of the changed program's does.

    CompCert's own theorem for this, [forward_simulation_same_safe_behavior],
    passes through the existence of a behaviour, which takes a further
    axiom of choice.  So only the behaviours already known not to go
    wrong are carried, by hand.  The lemma and the theorem are the
    collaborator's. *)
Lemma forward_safe_only (L R : semantics) (F : forward_simulation L R) b :
  program_behaves L b -> not_wrong b -> program_behaves R b.
Proof.
  destruct F as [idx ord matchst sim].
  intros run good. destruct run as [s0 b init acts|]; [|contradiction].
  destruct (fsim_match_initial_states sim _ init) as (i & u & Iu & A).
  eapply program_runs; [exact Iu|].
  destruct acts as [t s r path done|t s path div|trace reacts|];
    try contradiction.
  - destruct (@simulation_star L R idx ord matchst sim _ _ _ path _ _ A)
      as (j & v & walk & B).
    econstructor; [exact walk|]. eapply fsim_match_final_states; eauto.
  - destruct (@simulation_star L R idx ord matchst sim _ _ _ path _ _ A)
      as (j & v & walk & B).
    econstructor; [exact walk|]. eapply simulation_forever_silent; eauto.
  - constructor. eapply simulation_forever_reactive; eauto.
Qed.

Theorem same_behaviours_if_ended_safe which p :
  never_goes_wrong (end_program which p) ->
  forall beh,
  program_behaves (semantics2 p) beh <->
  program_behaves (semantics2 (end_program which p)) beh.
Proof.
  intros N beh. split.
  - exact (switches_ended_behaviour which p N beh).
  - intro B. exact (forward_safe_only _ _ (end_forward which p) beh B (N beh B)).
Qed.
