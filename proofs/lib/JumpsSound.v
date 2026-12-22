(** * Removing forward jumps: the theorem

    [Jumps.v] puts a copy of the code at a label in place of each jump to
    it.  This file proves that the program behaves as before.  It is the
    obligation recorded in the ledger as T0001.

    Let [tp] be [p] with the jumps of some functions removed.

    - [jumps_removed]: if [tp] never goes wrong, [p] never goes wrong.
    - [jumps_removed_behaviour]: if [tp] never goes wrong, every
      behaviour of [p] is a behaviour of [tp].

    A behaviour is CompCert's: the events of an execution, and how it
    ends.  A VST proof is about [tp], and the two carry what it shows to
    [p], the program that is compiled.

    The converse is not stated here: that every behaviour of [tp] that
    is not a wrong one is a behaviour of [p].  It follows from
    [jumps_forward] by a theorem of CompCert's, whose proof takes an
    axiom of choice that the project's audit does not allow.

    The proof is a simulation.  [p] follows each step of [tp].  Where
    [tp] runs a copy of the code at the label, [p] first jumps to the
    label and then runs the code there.  The two then run the same code
    with different things waiting to be done after it.  That does not
    show, because the code returns on every path and never gets to what
    waits: this is what the checks of the removal are for, and it is
    proven here as an invariant of the simulation, in [match_cont].

    The simulation goes from [tp] to [p].  The theorems need the other
    direction.  CompCert gives it for a first program that is receptive
    and a second that is determinate, and [ClightDeterminate.v] proves
    both of Clight.

    The proof needs CompCert only, not VST.  It uses CompCert's two
    axioms about external calls, and excluded middle through CompCert's
    theory of behaviours. *)

From compcert Require Import Coqlib Integers AST Ctypes Cop Values Memory
  Events Globalenvs Smallstep Behaviors Clight Maps Linking.
From Stdlib Require Import List Bool.
From fvzlib.proofs.lib Require Import Jumps Executions ClightDeterminate.
From fvzlib.proofs.lib Require GuardSound.
Import ListNotations.

Scheme stmt_ind2 := Induction for statement Sort Prop
  with cases_ind2 := Induction for labeled_statements Sort Prop.
Combined Scheme stmt_both_ind from stmt_ind2, cases_ind2.

(** ** How a statement can be left

    Three ways matter: by coming to its end, by a [break] that goes out
    of it, by a [continue] that goes out of it.  Each function says
    whether its way is possible, and may say yes too often. *)

Fixpoint can_break (s : statement) : bool :=
  match s with
  | Sbreak => true
  | Ssequence a b | Sifthenelse _ a b => can_break a || can_break b
  | Slabel _ a => can_break a
  | _ => false
  end.

Fixpoint can_continue (s : statement) : bool :=
  match s with
  | Scontinue => true
  | Ssequence a b | Sifthenelse _ a b => can_continue a || can_continue b
  | Sswitch _ cases => continue_cases cases
  | Slabel _ a => can_continue a
  | _ => false
  end
with continue_cases (cases : labeled_statements) : bool :=
  match cases with
  | LSnil => false
  | LScons _ s rest => can_continue s || continue_cases rest
  end.

Fixpoint can_end (s : statement) : bool :=
  match s with
  | Ssequence a b => can_end a && can_end b
  | Sifthenelse _ a b => can_end a || can_end b
  | Sloop a b => can_break a || can_break b
  | Sbreak | Scontinue | Sreturn _ | Sgoto _ => false
  | Slabel _ a => can_end a
  | _ => true
  end.

(** Settle a goal about these by cases. *)
Ltac by_cases :=
  repeat match goal with
  | |- context [can_end ?s] => destruct (can_end s)
  | |- context [can_break ?s] => destruct (can_break s)
  | |- context [can_continue ?s] => destruct (can_continue s)
  | |- context [continue_cases ?s] => destruct (continue_cases s)
  end;
  simpl; intros; try discriminate;
  rewrite ?orb_true_r, ?orb_false_r, ?andb_true_r, ?andb_false_r; auto.

(** Take each hypothesis that one boolean implies another by cases. *)
Ltac weaker :=
  repeat match goal with
  | H : ?x = true -> ?y = true |- _ =>
      destruct x;
      [ let E := fresh in
        pose proof (H eq_refl) as E; clear H; try discriminate; try subst y
      | clear H ]
  end.

Lemma continue_seq_of ls :
  can_continue (seq_of_labeled_statement ls) = true -> continue_cases ls = true.
Proof.
  induction ls; simpl; intros H; [discriminate |].
  apply orb_true_iff in H. apply orb_true_iff. tauto.
Qed.

Lemma continue_default ls :
  continue_cases (select_switch_default ls) = true -> continue_cases ls = true.
Proof.
  induction ls; simpl; auto.
  destruct o; simpl; auto.
  intros H. apply orb_true_iff. auto.
Qed.

Lemma continue_case n ls ls' :
  select_switch_case n ls = Some ls' ->
  continue_cases ls' = true -> continue_cases ls = true.
Proof.
  induction ls; simpl; intros H; [discriminate |].
  destruct o.
  - destruct (zeq z n).
    + inv H. auto.
    + intros. apply orb_true_iff. eauto.
  - intros. apply orb_true_iff. eauto.
Qed.

Lemma continue_select n ls :
  can_continue (seq_of_labeled_statement (select_switch n ls)) = true ->
  continue_cases ls = true.
Proof.
  intros H. apply continue_seq_of in H. unfold select_switch in H.
  destruct (select_switch_case n ls) eqn:E.
  - eapply continue_case; eauto.
  - apply continue_default. assumption.
Qed.

(** ** The removal as a relation

    A function is either left as it is, or its jumps to a label [L] are
    removed.  [None] is the first.  [Some (L, t, r)] is the second: [t]
    is the statement at the label and [r] is what follows it in the
    body's sequence, if anything does. *)

Definition spec : Type := option (label * statement * option statement).

(** What waits after the code at the label, in the function as written. *)
Definition after (r : option statement) (k : cont) : cont :=
  match r with
  | None => k
  | Some rest => Kseq rest k
  end.

(** [l] is the label being removed. *)
Definition names (J : spec) (l : label) : Prop :=
  match J with
  | Some (L, _, _) => l = L
  | None => False
  end.

Section RELATION.
Variable J : spec.

(** [match_stmt s s']: [s'] is [s] with each jump to the label replaced
    by the code there, and the label itself taken away. *)
Inductive match_stmt : statement -> statement -> Prop :=
| ms_skip : match_stmt Sskip Sskip
| ms_assign a b : match_stmt (Sassign a b) (Sassign a b)
| ms_set i a : match_stmt (Sset i a) (Sset i a)
| ms_call o a al : match_stmt (Scall o a al) (Scall o a al)
| ms_builtin o ef tys al :
    match_stmt (Sbuiltin o ef tys al) (Sbuiltin o ef tys al)
| ms_seq a a' b b' :
    match_stmt a a' -> match_stmt b b' ->
    match_stmt (Ssequence a b) (Ssequence a' b')
| ms_if e a a' b b' :
    match_stmt a a' -> match_stmt b b' ->
    match_stmt (Sifthenelse e a b) (Sifthenelse e a' b')
| ms_loop a a' b b' :
    match_stmt a a' -> match_stmt b b' ->
    match_stmt (Sloop a b) (Sloop a' b')
| ms_break : match_stmt Sbreak Sbreak
| ms_continue : match_stmt Scontinue Scontinue
| ms_return o : match_stmt (Sreturn o) (Sreturn o)
| ms_switch e ls ls' :
    match_cases ls ls' -> match_stmt (Sswitch e ls) (Sswitch e ls')
| ms_label l a a' :
    ~ names J l -> match_stmt a a' -> match_stmt (Slabel l a) (Slabel l a')
| ms_goto_kept l : J = None -> match_stmt (Sgoto l) (Sgoto l)
| ms_goto_tail L t r : J = Some (L, t, r) -> match_stmt (Sgoto L) (tail_of t r)
| ms_label_drop L t r : J = Some (L, t, r) -> match_stmt (Slabel L t) t
with match_cases : labeled_statements -> labeled_statements -> Prop :=
| mcs_nil : match_cases LSnil LSnil
| mcs_cons c s s' r r' :
    match_stmt s s' -> match_cases r r' ->
    match_cases (LScons c s r) (LScons c s' r').

Scheme match_stmt_ind2 := Minimality for match_stmt Sort Prop
  with match_cases_ind2 := Minimality for match_cases Sort Prop.
Combined Scheme match_both_ind from match_stmt_ind2, match_cases_ind2.

(** A statement where the two programs are at the same place.  At a jump
    to the label, and at the label, the program as written has a step to
    take that the other does not. *)
Definition calm (s : statement) : bool :=
  match J, s with
  | Some _, Sgoto _ => false
  | Some (L, _, _), Slabel l _ => negb (Pos.eqb l L)
  | _, _ => true
  end.

Lemma match_seq_of ls ls' :
  match_cases ls ls' ->
  match_stmt (seq_of_labeled_statement ls) (seq_of_labeled_statement ls').
Proof. induction 1; simpl; constructor; auto. Qed.

Lemma match_default ls ls' :
  match_cases ls ls' ->
  match_cases (select_switch_default ls) (select_switch_default ls').
Proof.
  induction 1; simpl; [constructor |].
  destruct c; auto. constructor; auto.
Qed.

Lemma match_case n ls ls' :
  match_cases ls ls' ->
  match select_switch_case n ls, select_switch_case n ls' with
  | Some a, Some a' => match_cases a a'
  | None, None => True
  | _, _ => False
  end.
Proof.
  induction 1; simpl; auto.
  destruct c; auto. destruct (zeq z n); auto. constructor; auto.
Qed.

Lemma match_select n ls ls' :
  match_cases ls ls' -> match_cases (select_switch n ls) (select_switch n ls').
Proof.
  intros H. unfold select_switch.
  pose proof (match_case n _ _ H) as C.
  destruct (select_switch_case n ls), (select_switch_case n ls');
    try contradiction; auto.
  apply match_default. assumption.
Qed.

(** Code with no jump and no label is the same in both. *)
Lemma closed_match :
  (forall s brk cont, closed_at brk cont s = true -> match_stmt s s) /\
  (forall ls cont, closed_cases cont ls = true -> match_cases ls ls).
Proof.
  apply stmt_both_ind; simpl; intros; try discriminate.
  all: repeat match goal with
       | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
       end.
  all: constructor; eauto.
Qed.

Lemma closed_calm s brk cont : closed_at brk cont s = true -> calm s = true.
Proof.
  unfold calm. destruct J as [[[] ?] |]; [| reflexivity].
  destruct s; simpl; intros; auto; discriminate.
Qed.

End RELATION.

Lemma match_none_refl :
  (forall s, match_stmt None s s) /\ (forall ls, match_cases None ls ls).
Proof.
  apply stmt_both_ind; intros; constructor; auto.
Qed.

Lemma match_none_eq :
  (forall s s', match_stmt None s s' -> s = s') /\
  (forall ls ls', match_cases None ls ls' -> ls = ls').
Proof.
  apply match_both_ind; intros; subst; try reflexivity; discriminate.
Qed.

(** Code that the removal accepts at the label cannot be left but by a
    [return]. *)
Lemma closed_stays :
  (forall s brk cont, closed_at brk cont s = true ->
     (can_break s = true -> brk = true) /\
     (can_continue s = true -> cont = true)) /\
  (forall ls cont, closed_cases cont ls = true ->
     continue_cases ls = true -> cont = true).
Proof.
  apply stmt_both_ind; simpl; intros; try discriminate.
  all: repeat match goal with
       | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
       end.
  all: try (split; intros; auto; discriminate).
  - destruct (H _ _ H1), (H0 _ _ H2).
    split; intros E; apply orb_true_iff in E; tauto.
  - destruct (H _ _ H1), (H0 _ _ H2).
    split; intros E; apply orb_true_iff in E; tauto.
  - destruct (H _ _ H1).
    apply orb_true_iff in H2. destruct H2; eauto.
Qed.

Lemma returns_no_end s : always_returns s = true -> can_end s = false.
Proof.
  induction s; simpl; intros H; try discriminate; auto.
  - apply orb_true_iff in H. apply andb_false_iff. tauto.
  - apply andb_prop in H. destruct H. apply orb_false_iff. auto.
Qed.

Lemma closed_parts t r :
  closed (tail_of t r) = true ->
  closed_at false false t = true /\
  match r with
  | Some rest => closed_at false false rest = true
  | None => True
  end.
Proof.
  unfold closed. destruct r; simpl; intros H; [| auto].
  apply andb_prop in H. tauto.
Qed.

(** What the program without jumps has where the other is at the label,
    and where it is at a jump. *)
Lemma at_label L t r s s' :
  match_stmt (Some (L, t, r)) (Slabel L s) s' -> s = t /\ s' = t.
Proof.
  intros H. inv H.
  - match goal with N : ~ names _ _ |- _ => exfalso; apply N; reflexivity end.
  - match goal with E : Some _ = Some _ |- _ => inv E end. auto.
Qed.

Lemma at_goto L t r l s' :
  match_stmt (Some (L, t, r)) (Sgoto l) s' -> l = L /\ s' = tail_of t r.
Proof.
  intros H. inv H; [discriminate |].
  match goal with E : Some _ = Some _ |- _ => inv E end. auto.
Qed.

(** ** Functions *)

(** What is known of the label of a function whose jumps are removed:
    the code there passes the checks, and a jump in the function as
    written goes there. *)
Definition site_ok (J : spec) (f : function) : Prop :=
  match J with
  | None => True
  | Some (L, t, r) =>
      closed (tail_of t r) = true /\
      always_returns (tail_of t r) = true /\
      forall k, find_label L (fn_body f) k = Some (t, after r k)
  end.

Record fun_rel (J : spec) (f f' : function) : Prop := {
  fr_return : fn_return f' = fn_return f;
  fr_callconv : fn_callconv f' = fn_callconv f;
  fr_params : fn_params f' = fn_params f;
  fr_vars : fn_vars f' = fn_vars f;
  fr_temps : fn_temps f' = fn_temps f;
  fr_body : match_stmt J (fn_body f) (fn_body f');
  fr_site : site_ok J f
}.

Inductive fundef_rel : Clight.fundef -> Clight.fundef -> Prop :=
| fdr_internal J f f' :
    fun_rel J f f' -> fundef_rel (Internal f) (Internal f')
| fdr_external ef targs tres cc :
    fundef_rel (External ef targs tres cc) (External ef targs tres cc).

Lemma fun_rel_same f : fun_rel None f f.
Proof. constructor; simpl; auto. apply match_none_refl. Qed.

(** *** The removal computes a related function *)

Section REMOVAL.
Variable L : label.
Variable tail : statement.
Hypothesis tail_closed : closed tail = true.

Lemma closed_unchanged :
  (forall s brk cont, closed_at brk cont s = true -> subst_goto L tail s = s) /\
  (forall ls cont, closed_cases cont ls = true ->
     subst_goto_cases L tail ls = ls).
Proof.
  apply stmt_both_ind; simpl; intros; try discriminate; auto.
  all: repeat match goal with
       | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
       end.
  all: f_equal; eauto.
Qed.

Lemma no_label_no_find :
  (forall s, labelled L s = false -> forall k, find_label L s k = None) /\
  (forall ls, labelled_cases L ls = false ->
     forall k, find_label_ls L ls k = None).
Proof.
  apply stmt_both_ind; simpl; intros; auto.
  all: repeat match goal with
       | H : _ || _ = false |- _ => apply orb_false_elim in H; destruct H
       end.
  - rewrite H by auto. auto.
  - rewrite H by auto. auto.
  - rewrite H by auto. auto.
  - destruct (ident_eq L l); [| auto].
    subst. rewrite Pos.eqb_refl in H0. discriminate.
  - rewrite H by auto. auto.
Qed.

(** A statement that is not the label. *)
Definition not_the_label (a : statement) : Prop :=
  match a with
  | Slabel l _ => Pos.eqb l L = false
  | _ => True
  end.

Lemma drop_seq a b :
  not_the_label a -> drop_label L (Ssequence a b) = Ssequence a (drop_label L b).
Proof. destruct a; simpl; try reflexivity. intros E. rewrite E. reflexivity. Qed.

Lemma subst_not_the_label a :
  labelled L a = false -> not_the_label (subst_goto L tail a).
Proof.
  destruct a; simpl; auto.
  - intros H. apply orb_false_elim in H. tauto.
  - intros _. destruct (Pos.eqb l L); simpl; auto.
    unfold closed in tail_closed. destruct tail; simpl; auto. discriminate.
Qed.

(** A statement of the body's sequence is the label, or is passed over. *)
Lemma seq_cases a :
  (exists x, a = Slabel L x) \/
  (forall b, label_parts L (Ssequence a b) = label_parts L b /\
             label_first L (Ssequence a b)
             = negb (labelled L a) && label_first L b).
Proof.
  destruct a; try (right; intros; split; reflexivity).
  destruct (Pos.eqb l L) eqn:E.
  - left. apply Pos.eqb_eq in E. subst. eauto.
  - right. intros. simpl. rewrite E. split; reflexivity.
Qed.

End REMOVAL.

(** A statement before the label, with its jumps replaced. *)
Lemma subst_match L t r :
  (forall s, labelled L s = false ->
     goto_free (subst_goto L (tail_of t r) s) = true ->
     match_stmt (Some (L, t, r)) s (subst_goto L (tail_of t r) s)) /\
  (forall ls, labelled_cases L ls = false ->
     goto_free_cases (subst_goto_cases L (tail_of t r) ls) = true ->
     match_cases (Some (L, t, r)) ls (subst_goto_cases L (tail_of t r) ls)).
Proof.
  apply stmt_both_ind; simpl; intros.
  all: repeat match goal with
       | H : _ || _ = false |- _ => apply orb_false_elim in H; destruct H
       | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
       end.
  all: try (constructor; auto; fail).
  - constructor; auto. simpl. intros E. subst.
    rewrite Pos.eqb_refl in H0. discriminate.
  - destruct (Pos.eqb l L) eqn:E.
    + apply Pos.eqb_eq in E. subst. eapply ms_goto_tail. reflexivity.
    + simpl in H0. discriminate.
Qed.

(** Down the body's sequence to the label. *)
Lemma body_match L t r :
  closed (tail_of t r) = true ->
  forall s,
  label_parts L s = Some (t, r) -> label_first L s = true ->
  goto_free (drop_label L (subst_goto L (tail_of t r) s)) = true ->
  match_stmt (Some (L, t, r)) s (drop_label L (subst_goto L (tail_of t r) s)) /\
  forall k, find_label L s k = Some (t, after r k).
Proof.
  intros Cl. induction s; intros P F G; try discriminate.
  - (* a sequence *)
    destruct (seq_cases L s1) as [(x & ->) | Gen].
    + (* the label, and something after it *)
      simpl in P. rewrite Pos.eqb_refl in P. inv P.
      pose proof Cl as Cl2. unfold closed in Cl2. simpl in Cl2.
      apply andb_prop in Cl2. destruct Cl2 as (Ct & Cr).
      simpl. rewrite Pos.eqb_refl.
      rewrite (proj1 (closed_unchanged L _) _ _ _ Ct).
      rewrite (proj1 (closed_unchanged L _) _ _ _ Cr).
      split.
      * constructor.
        -- eapply ms_label_drop. reflexivity.
        -- exact (proj1 (closed_match _) _ _ _ Cr).
      * intros k. destruct (ident_eq L L); [reflexivity | contradiction].
    + (* a statement before the label *)
      destruct (Gen s2) as (E1 & E2). rewrite E1 in P. rewrite E2 in F.
      apply andb_prop in F. destruct F as (F1 & F2).
      apply negb_true_iff in F1.
      change (subst_goto L (tail_of t r) (Ssequence s1 s2))
        with (Ssequence (subst_goto L (tail_of t r) s1)
                        (subst_goto L (tail_of t r) s2)) in *.
      rewrite drop_seq in * by (apply subst_not_the_label; assumption).
      simpl in G. apply andb_prop in G. destruct G as (G1 & G2).
      destruct (IHs2 P F2 G2) as (M & Fl).
      split.
      * constructor; [apply subst_match; assumption | exact M].
      * intros k. simpl.
        rewrite (proj1 (no_label_no_find L) _ F1). apply Fl.
  - (* the label, last *)
    simpl in P. destruct (Pos.eqb l L) eqn:E; [| discriminate].
    apply Pos.eqb_eq in E. inv P.
    pose proof Cl as Cl2. unfold closed in Cl2. simpl in Cl2.
    simpl. rewrite Pos.eqb_refl.
    rewrite (proj1 (closed_unchanged L _) _ _ _ Cl2).
    split.
    + eapply ms_label_drop. reflexivity.
    + intros k. destruct (ident_eq L L); [reflexivity | contradiction].
Qed.

Lemma remove_jumps_rel L f f' :
  remove_jumps L f = Some f' -> exists J, fun_rel J f f'.
Proof.
  unfold remove_jumps, remove_jumps_body, find_tail. intros H.
  destruct (label_parts L (fn_body f)) as [[t r] |] eqn:P; [| discriminate].
  match type of H with
  | match (if ?c then _ else _) with _ => _ end = _ =>
      destruct c eqn:C; [| discriminate]
  end.
  inv H.
  repeat match goal with
         | H : _ && _ = true |- _ => apply andb_prop in H; destruct H
         end.
  destruct (body_match L t r ltac:(assumption) _ P ltac:(assumption)
              ltac:(assumption)) as (M & Fl).
  exists (Some (L, t, r)). constructor; simpl; auto.
Qed.

(** ** Programs *)

Definition match_fundef (ctx : AST.program Clight.fundef type)
    (fd' fd : Clight.fundef) : Prop :=
  fundef_rel fd fd'.

(** [tp] is [p] with the jumps of some of its functions removed. *)
Record removed_program (p tp : Clight.program) : Prop := {
  rp_defs : match_program_gen match_fundef eq (program_of_program tp) tp p;
  rp_cenv : prog_comp_env tp = prog_comp_env p
}.

Lemma remove_jumps_globdefs_rel which ctx :
  forall l defs,
  remove_jumps_globdefs which l = Some defs ->
  list_forall2 (match_ident_globdef match_fundef eq ctx) defs l.
Proof.
  assert (Same : forall x : ident * globdef Clight.fundef type,
            match_ident_globdef match_fundef eq ctx x x).
  { intros [id [fd | v]]; split; try reflexivity; simpl.
    - eapply match_globdef_fun; [apply linkorder_refl |].
      destruct fd; [eapply fdr_internal; apply fun_rel_same | constructor].
    - destruct v. constructor. constructor. reflexivity. }
  induction l as [| d rest IH]; simpl; intros defs D.
  - inv D. constructor.
  - destruct (remove_jumps_globdef which d) as [d' |] eqn:Dd; [| discriminate].
    destruct (remove_jumps_globdefs which rest) as [rest' |] eqn:Dr;
      [| discriminate].
    inv D. constructor; [| apply IH; reflexivity].
    destruct d as [id [[f | ef targs tres cc] | v]]; simpl in Dd.
    + destruct (label_for which id) as [L |].
      * destruct (remove_jumps L f) as [f' |] eqn:R; [| discriminate].
        inv Dd. split; [reflexivity |]. simpl.
        eapply match_globdef_fun; [apply linkorder_refl |].
        destruct (remove_jumps_rel _ _ _ R) as (J & Rel).
        eapply fdr_internal. exact Rel.
      * inv Dd. apply Same.
    + inv Dd. apply Same.
    + inv Dd. apply Same.
Qed.

Lemma remove_jumps_program_rel which p tp :
  remove_jumps_program which p = Some tp -> removed_program p tp.
Proof.
  unfold remove_jumps_program. intros H.
  destruct (remove_jumps_globdefs which (prog_defs p)) as [defs |] eqn:D;
    [| discriminate].
  inv H. constructor; simpl; auto.
  split; [| split; reflexivity]. simpl.
  apply (remove_jumps_globdefs_rel which). assumption.
Qed.

(** ** What waits to be done

    [match_cont J n b c k k']: [k] waits in the program as written and
    [k'] in the program without jumps.  The three booleans say how the
    statement now running may be left: by its end, by a [break], by a
    [continue].

    The rule that matters is [mc_base].  Inside a copy of the code at the
    label the two programs have different things waiting below that
    code.  That is allowed only when all three booleans are false: the
    code can be left by a [return] and in no other way, and a [return]
    looks only at the caller. *)

Inductive match_cont : spec -> bool -> bool -> bool -> cont -> cont -> Prop :=
| mc_top J n b c k k' :
    match_call k k' -> match_cont J n b c k k'
| mc_seq J n b c s s' k k' :
    match_stmt J s s' ->
    match_cont J (n && can_end s) (b || n && can_break s)
               (c || n && can_continue s) k k' ->
    match_cont J n b c (Kseq s k) (Kseq s' k')
| mc_loop1 J n b c s1 s1' s2 s2' k k' :
    match_stmt J s1 s1' -> match_stmt J s2 s2' ->
    match_cont J (b || can_break s1 || can_break s2) false false k k' ->
    match_cont J n b c (Kloop1 s1 s2 k) (Kloop1 s1' s2' k')
| mc_loop2 J n b c s1 s1' s2 s2' k k' :
    match_stmt J s1 s1' -> match_stmt J s2 s2' ->
    match_cont J (b || can_break s1 || can_break s2) false false k k' ->
    match_cont J n b c (Kloop2 s1 s2 k) (Kloop2 s1' s2' k')
| mc_switch J n b c k k' :
    match_cont J (n || b) false c k k' ->
    match_cont J n b c (Kswitch k) (Kswitch k')
| mc_base J k k' :
    match_call (call_cont k) (call_cont k') ->
    match_cont J false false false k k'
with match_call : cont -> cont -> Prop :=
| mcl_stop : match_call Kstop Kstop
| mcl_call J optid f f' e le k k' :
    fun_rel J f f' -> match_cont J true false false k k' ->
    match_call (Kcall optid f e le k) (Kcall optid f' e le k').

(** A statement that can be left in fewer ways is matched too. *)
Lemma mc_weaken J n b c k k' :
  match_cont J n b c k k' ->
  forall n2 b2 c2,
  (n2 = true -> n = true) -> (b2 = true -> b = true) ->
  (c2 = true -> c = true) ->
  match_cont J n2 b2 c2 k k'.
Proof.
  induction 1; intros n2 b2 c2 Hn Hb Hc.
  - apply mc_top. assumption.
  - apply mc_seq; auto. apply IHmatch_cont; weaker; by_cases.
  - apply mc_loop1; auto. apply IHmatch_cont; weaker; by_cases.
  - apply mc_loop2; auto. apply IHmatch_cont; weaker; by_cases.
  - apply mc_switch. apply IHmatch_cont; weaker; by_cases.
  - weaker. apply mc_base. assumption.
Qed.

Lemma match_call_is_call k k' : match_call k k' -> is_call_cont k.
Proof. destruct 1; exact I. Qed.

Lemma match_call_call_cont k k' :
  match_call k k' -> call_cont k = k /\ call_cont k' = k'.
Proof. destruct 1; split; reflexivity. Qed.

Lemma mc_call_cont J n b c k k' :
  match_cont J n b c k k' -> match_call (call_cont k) (call_cont k').
Proof.
  induction 1; simpl; auto.
  destruct (match_call_call_cont _ _ H) as (-> & ->). assumption.
Qed.

(** Where the statement can come to its end, the two programs have the
    same kind of thing waiting. *)
Lemma mc_at_call J b c k k' :
  match_cont J true b c k k' -> is_call_cont k' -> match_call k k'.
Proof. intros H C. inv H; simpl in C; try contradiction. assumption. Qed.

Lemma idempotent k : call_cont (call_cont k) = call_cont k.
Proof. induction k; simpl; auto. Qed.

(** In a function left as it is, a label is found at the same place. *)
Definition found (x x' : option (statement * cont)) : Prop :=
  match x, x' with
  | Some (s, k), Some (s', k') =>
      s = s' /\ forall n b c, match_cont None n b c k k'
  | None, None => True
  | _, _ => False
  end.

Lemma find_label_kept l :
  (forall s k k', (forall n b c, match_cont None n b c k k') ->
     found (find_label l s k) (find_label l s k')) /\
  (forall ls k k', (forall n b c, match_cont None n b c k k') ->
     found (find_label_ls l ls k) (find_label_ls l ls k')).
Proof.
  apply stmt_both_ind; simpl; intros; try exact I.
  - assert (C : forall n b c, match_cont None n b c (Kseq s0 k) (Kseq s0 k'))
      by (intros; apply mc_seq; [apply match_none_refl | apply H1]).
    specialize (H _ _ C). specialize (H0 _ _ H1). unfold found in *.
    destruct (find_label l s (Kseq s0 k)) as [[] |],
             (find_label l s (Kseq s0 k')) as [[] |]; try contradiction; auto.
  - specialize (H _ _ H1). specialize (H0 _ _ H1). unfold found in *.
    destruct (find_label l s k) as [[] |],
             (find_label l s k') as [[] |]; try contradiction; auto.
  - assert (C1 : forall n b c,
              match_cont None n b c (Kloop1 s s0 k) (Kloop1 s s0 k'))
      by (intros; apply mc_loop1; try apply match_none_refl; apply H1).
    assert (C2 : forall n b c,
              match_cont None n b c (Kloop2 s s0 k) (Kloop2 s s0 k'))
      by (intros; apply mc_loop2; try apply match_none_refl; apply H1).
    specialize (H _ _ C1). specialize (H0 _ _ C2). unfold found in *.
    destruct (find_label l s (Kloop1 s s0 k)) as [[] |],
             (find_label l s (Kloop1 s s0 k')) as [[] |];
      try contradiction; auto.
  - apply H. intros. apply mc_switch. apply H0.
  - destruct (ident_eq l l0).
    + split; auto.
    + auto.
  - assert (C : forall n b c,
              match_cont None n b c (Kseq (seq_of_labeled_statement l0) k)
                         (Kseq (seq_of_labeled_statement l0) k'))
      by (intros; apply mc_seq; [apply match_none_refl | apply H1]).
    specialize (H _ _ C). specialize (H0 _ _ H1). unfold found in *.
    destruct (find_label l s (Kseq (seq_of_labeled_statement l0) k)) as [[] |],
             (find_label l s (Kseq (seq_of_labeled_statement l0) k')) as [[] |];
      try contradiction; auto.
Qed.

(** ** States *)

Inductive match_states : state -> state -> Prop :=
| mst_state J f f' s s' k k' e le m :
    fun_rel J f f' -> match_stmt J s s' ->
    match_cont J (can_end s) (can_break s) (can_continue s) k k' ->
    match_states (State f s k e le m) (State f' s' k' e le m)
| mst_call fd fd' args k k' m :
    fundef_rel fd fd' -> match_call k k' ->
    match_states (Callstate fd args k m) (Callstate fd' args k' m)
| mst_return v k k' m :
    match_call k k' ->
    match_states (Returnstate v k m) (Returnstate v k' m).

(** The same, where the program as written has no step of its own to
    take first. *)
Inductive aligned : state -> state -> Prop :=
| al_state J f f' s s' k k' e le m :
    fun_rel J f f' -> match_stmt J s s' -> calm J s = true ->
    match_cont J (can_end s) (can_break s) (can_continue s) k k' ->
    aligned (State f s k e le m) (State f' s' k' e le m)
| al_call fd fd' args k k' m :
    fundef_rel fd fd' -> match_call k k' ->
    aligned (Callstate fd args k m) (Callstate fd' args k' m)
| al_return v k k' m :
    match_call k k' ->
    aligned (Returnstate v k m) (Returnstate v k' m).

(** ** The simulation *)

Section SIMULATION.
Variables p tp : Clight.program.
Hypothesis related : removed_program p tp.

Let ge := globalenv p.
Let tge := globalenv tp.

Lemma cenv_same : genv_cenv ge = genv_cenv tge.
Proof. symmetry. exact (rp_cenv _ _ related). Qed.

Lemma symbols_same id : Genv.find_symbol ge id = Genv.find_symbol tge id.
Proof. exact (Genv.find_symbol_match (rp_defs _ _ related) id). Qed.

Lemma senv_same : Senv.equiv tge ge.
Proof. exact (Genv.senv_match (rp_defs _ _ related)). Qed.

Lemma type_of_related fd fd' :
  fundef_rel fd fd' -> type_of_fundef fd = type_of_fundef fd'.
Proof.
  destruct 1 as [J f f' [] |]; simpl; auto.
  unfold type_of_function. congruence.
Qed.

Lemma function_found v fd' :
  Genv.find_funct tge v = Some fd' ->
  exists fd, Genv.find_funct ge v = Some fd /\ fundef_rel fd fd'.
Proof.
  intros H.
  destruct (Genv.find_funct_match (rp_defs _ _ related) _ H)
    as (cu & fd & H' & M & _).
  exists fd. split; auto.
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

Lemma blocks_of_env' e : blocks_of_env ge e = blocks_of_env tge e.
Proof. apply GuardSound.blocks_of_env_same. exact cenv_same. Qed.

Lemma function_entry' J f f' vargs m e le m1 :
  fun_rel J f f' ->
  function_entry2 tge f' vargs m e le m1 ->
  function_entry2 ge f vargs m e le m1.
Proof.
  intros [] H. inv H. constructor.
  - rewrite <- fr_vars0. assumption.
  - rewrite <- fr_params0. assumption.
  - rewrite <- fr_params0, <- fr_temps0. assumption.
  - rewrite <- fr_vars0.
    eapply GuardSound.alloc_variables_same; [exact cenv_same | eassumption].
  - rewrite <- fr_params0, <- fr_temps0. assumption.
Qed.

Lemma external_call' ef vargs m t vres m' :
  external_call ef tge vargs m t vres m' -> external_call ef ge vargs m t vres m'.
Proof. apply external_call_symbols_preserved. apply senv_same. Qed.

(** Take the relation of the two statements apart.  The two cases in
    which the program as written is at a jump or at the label do not
    arise where the statement is [calm]. *)
Ltac inv_stmt :=
  match goal with
  | H : match_stmt _ _ _ |- _ => inv H
  end;
  try match goal with
      | C : calm _ _ = true |- _ =>
          simpl in C; rewrite ?Pos.eqb_refl in C; discriminate
      end;
  repeat match goal with
         | K : match_cont _ _ _ _ _ _ |- _ => progress simpl in K
         end.

Ltac inv_cont :=
  match goal with
  | H : match_cont _ _ _ _ _ (Kseq _ _) |- _ => inv H
  | H : match_cont _ _ _ _ _ (Kloop1 _ _ _) |- _ => inv H
  | H : match_cont _ _ _ _ _ (Kloop2 _ _ _) |- _ => inv H
  | H : match_cont _ _ _ _ _ (Kswitch _) |- _ => inv H
  end;
  try match goal with
      | H : match_call _ _ |- _ => solve [inv H]
      end.

Ltac one_step := eexists; split.

(** One step of the program without jumps, taken by the program as
    written too. *)
Lemma step_aligned S S' t S2' :
  aligned S S' -> step2 tge S' t S2' ->
  exists S2, step2 ge S t S2 /\ match_states S2 S2'.
Proof.
  intros A St. inv St; inv A.
  - (* assign *) inv_stmt. one_step.
    + eapply step_assign; eauto using eval_lvalue', eval_expr', assign_loc'.
    + econstructor; eauto. constructor.
  - (* set *) inv_stmt. one_step.
    + eapply step_set; eauto using eval_expr'.
    + econstructor; eauto. constructor.
  - (* call *) inv_stmt.
    match goal with
    | H : Genv.find_funct _ _ = Some _ |- _ =>
        destruct (function_found _ _ H) as (fd0 & F0 & R0)
    end.
    one_step.
    + eapply step_call; eauto using eval_expr', eval_exprlist'.
      rewrite (type_of_related _ _ R0). assumption.
    + constructor; auto. econstructor; eauto.
  - (* builtin *) inv_stmt. one_step.
    + eapply step_builtin; eauto using eval_exprlist', external_call'.
    + econstructor; eauto. constructor.
  - (* seq *) inv_stmt. one_step.
    + apply step_seq.
    + econstructor; eauto. apply mc_seq; auto.
      eapply mc_weaken; [eassumption | by_cases ..].
  - (* skip seq *) inv_stmt. inv_cont. one_step.
    + apply step_skip_seq.
    + econstructor; eauto.
  - (* continue seq *) inv_stmt. inv_cont. one_step.
    + apply step_continue_seq.
    + econstructor; eauto. constructor.
  - (* break seq *) inv_stmt. inv_cont. one_step.
    + apply step_break_seq.
    + econstructor; eauto. constructor.
  - (* if *) inv_stmt. one_step.
    + eapply step_ifthenelse; eauto using eval_expr'.
    + econstructor; eauto.
      * destruct b; auto.
      * destruct b; (eapply mc_weaken; [eassumption | by_cases ..]).
  - (* loop *) inv_stmt. one_step.
    + apply step_loop.
    + econstructor; eauto. apply mc_loop1; auto.
      eapply mc_weaken; [eassumption | by_cases ..].
  - (* skip or continue loop1 *)
    match goal with H : _ \/ _ |- _ => destruct H; subst end;
      inv_stmt; inv_cont; one_step;
      try (apply step_skip_or_continue_loop1; auto; fail);
      (econstructor; eauto; apply mc_loop2; auto;
       eapply mc_weaken; [eassumption | by_cases ..]).
  - (* break loop1 *) inv_stmt. inv_cont. one_step.
    + apply step_break_loop1.
    + econstructor; eauto. constructor.
  - (* skip loop2 *) inv_stmt. inv_cont. one_step.
    + apply step_skip_loop2.
    + econstructor; eauto. constructor; auto.
  - (* break loop2 *) inv_stmt. inv_cont. one_step.
    + apply step_break_loop2.
    + econstructor; eauto. constructor.
  - (* return *) inv_stmt. one_step.
    + eapply step_return_0. rewrite blocks_of_env'. eassumption.
    + constructor. eapply mc_call_cont. eassumption.
  - (* return a value *) inv_stmt. one_step.
    + eapply step_return_1; eauto using eval_expr'.
      * erewrite <- fr_return by eassumption. eassumption.
      * rewrite blocks_of_env'. eassumption.
    + constructor. eapply mc_call_cont. eassumption.
  - (* fall off the end *) inv_stmt.
    match goal with
    | K : match_cont _ true _ _ _ ?k', C : is_call_cont ?k' |- _ =>
        pose proof (mc_at_call _ _ _ _ _ K C) as MC
    end.
    one_step.
    + apply step_skip_call.
      * eapply match_call_is_call. eassumption.
      * rewrite blocks_of_env'. eassumption.
    + constructor. assumption.
  - (* switch *) inv_stmt. one_step.
    + eapply step_switch; eauto using eval_expr'.
    + econstructor; eauto.
      * apply match_seq_of. apply match_select. assumption.
      * apply mc_switch.
        eapply mc_weaken; [eassumption | auto | intros; discriminate |].
        apply continue_select.
  - (* skip or break switch *)
    match goal with H : _ \/ _ |- _ => destruct H; subst end;
      inv_stmt; inv_cont; one_step;
      try (apply step_skip_break_switch; auto; fail);
      (econstructor; eauto; constructor).
  - (* continue switch *) inv_stmt. inv_cont. one_step.
    + apply step_continue_switch.
    + econstructor; eauto. constructor.
  - (* label *) inv_stmt. one_step.
    + apply step_label.
    + econstructor; eauto.
  - (* goto, in a function left as it is *) inv_stmt.
    match goal with
    | R : fun_rel None ?f ?f', K : match_cont None _ _ _ ?k ?k',
      Fl : find_label ?lbl (fn_body ?f') (call_cont ?k') = Some _ |- _ =>
        pose proof (proj1 match_none_eq _ _ (fr_body _ _ _ R)) as Eb;
        pose proof (mc_call_cont _ _ _ _ _ _ K) as MC;
        assert (C : forall n b c,
                  match_cont None n b c (call_cont k) (call_cont k'))
          by (intros; apply mc_top; exact MC);
        pose proof (proj1 (find_label_kept lbl) (fn_body f) _ _ C) as F;
        rewrite Eb in F at 2; rewrite Fl in F;
        destruct (find_label lbl (fn_body f) (call_cont k)) as [[s1 k1] |] eqn:E;
          [destruct F as (-> & Kk) | contradiction]
    end.
    one_step.
    + eapply step_goto. eassumption.
    + econstructor; eauto. apply match_none_refl.
  - (* enter a function *)
    match goal with H : fundef_rel _ (Internal _) |- _ => inv H end.
    one_step.
    + apply step_internal_function. eapply function_entry'; eauto.
    + econstructor; eauto.
      * eapply fr_body. eassumption.
      * apply mc_top. assumption.
  - (* external call *)
    match goal with H : fundef_rel _ (External _ _ _ _) |- _ => inv H end.
    one_step.
    + apply step_external_function. apply external_call'. eassumption.
    + constructor. assumption.
  - (* return to the caller *)
    match goal with H : match_call _ (Kcall _ _ _ _ _) |- _ => inv H end.
    one_step.
    + apply step_returnstate.
    + econstructor; eauto. constructor.
Qed.

(** Every step of the program without jumps is one or two steps of the
    program as written. *)
Lemma step_sim S S' t S2' :
  match_states S S' -> step2 tge S' t S2' ->
  exists S2, plus step2 ge S t S2 /\ match_states S2 S2'.
Proof.
  intros M St. inv M.
  - destruct (calm J s) eqn:C.
    + (* at the same place *)
      destruct (step_aligned _ _ _ _ (al_state _ _ _ _ _ _ _ _ _ _ H H0 C H1) St)
        as (S2 & St2 & M2).
      exists S2. split; [apply plus_one |]; assumption.
    + unfold calm in C. destruct J as [[[L t0] r] |]; [| discriminate].
      pose proof (fr_site _ _ _ H) as (Cl & Ret & Fl).
      pose proof (proj1 closed_stays _ _ _ Cl) as (Nb & Nc).
      pose proof (returns_no_end _ Ret) as Ne.
      assert (Eb : can_break (tail_of t0 r) = false)
        by (apply not_true_is_false; intros X; discriminate (Nb X)).
      assert (Ec : can_continue (tail_of t0 r) = false)
        by (apply not_true_is_false; intros X; discriminate (Nc X)).
      destruct (closed_parts _ _ Cl) as (Ct & Cr).
      destruct s; try discriminate.
      * (* at the label: one step to the statement it labels *)
        apply negb_false_iff in C. apply Pos.eqb_eq in C. subst l.
        destruct (at_label _ _ _ _ _ H0) as (-> & ->).
        assert (A : aligned (State f t0 k e le m) (State f' t0 k' e le m)).
        { apply al_state with (J := Some (L, t0, r)); auto.
          - exact (proj1 (closed_match _) _ _ _ Ct).
          - eapply closed_calm. exact Ct. }
        destruct (step_aligned _ _ _ _ A St) as (S2 & St2 & M2).
        exists S2. split; [| assumption].
        eapply plus_left; [apply step_label | apply star_one; exact St2 |].
        reflexivity.
      * (* at a jump: one step to the label *)
        destruct (at_goto _ _ _ _ _ H0) as (-> & ->).
        simpl in H1.
        pose proof (mc_call_cont _ _ _ _ _ _ H1) as MC.
        rewrite <- (idempotent k) in MC.
        destruct r as [rest |]; simpl in Ne, Eb, Ec, Cr, St.
        -- (* the label has something after it *)
           inv St;
             try match goal with
                 | X : _ = _ \/ _ = _ |- _ => destruct X; discriminate
                 end.
           apply orb_false_elim in Eb. destruct Eb as (Eb1 & Eb2).
           apply orb_false_elim in Ec. destruct Ec as (Ec1 & Ec2).
           eexists. split.
           ++ apply plus_one. eapply step_goto. apply Fl.
           ++ apply mst_state with (J := Some (L, t0, Some rest)); auto.
              ** exact (proj1 (closed_match _) _ _ _ Ct).
              ** simpl. apply mc_seq.
                 --- exact (proj1 (closed_match _) _ _ _ Cr).
                 --- rewrite Ne, Eb1, Eb2, Ec1, Ec2, !andb_false_r. simpl.
                     apply mc_base. exact MC.
        -- (* the label is last *)
           assert (A : aligned (State f t0 (call_cont k) e le m)
                               (State f' t0 k' e le m)).
           { apply al_state with (J := Some (L, t0, None)); auto.
             - exact (proj1 (closed_match _) _ _ _ Ct).
             - eapply closed_calm. exact Ct.
             - rewrite Ne, Eb, Ec. apply mc_base. exact MC. }
           destruct (step_aligned _ _ _ _ A St) as (S2 & St2 & M2).
           exists S2. split; [| assumption].
           eapply plus_left;
             [eapply step_goto; apply Fl | apply star_one; exact St2 |].
           reflexivity.
  - destruct (step_aligned _ _ _ _ (al_call _ _ _ _ _ _ H H0) St)
      as (S2 & St2 & M2).
    exists S2. split; [apply plus_one |]; assumption.
  - destruct (step_aligned _ _ _ _ (al_return _ _ _ _ H) St)
      as (S2 & St2 & M2).
    exists S2. split; [apply plus_one |]; assumption.
Qed.

Lemma initial_sim S' :
  initial_state tp S' -> exists S, initial_state p S /\ match_states S S'.
Proof.
  intros H. inv H.
  match goal with
  | Hf : Genv.find_funct_ptr _ _ = Some _ |- _ =>
      destruct (Genv.find_funct_ptr_match (rp_defs _ _ related) _ Hf)
        as (cu & fd & F & M & _)
  end.
  exists (Callstate fd nil Kstop m0). split.
  - econstructor.
    + eapply (Genv.init_mem_match (rp_defs _ _ related)). eassumption.
    + replace (prog_main p) with (prog_main tp)
        by (symmetry; exact (proj1 (proj2 (rp_defs _ _ related)))).
      rewrite (Genv.find_symbol_match (rp_defs _ _ related)). eassumption.
    + exact F.
    + rewrite (type_of_related _ _ M). assumption.
  - constructor; [exact M | constructor].
Qed.

Lemma final_sim S S' r :
  match_states S S' -> final_state S' r -> final_state S r.
Proof.
  intros M F. inv F. inv M.
  match goal with H : match_call _ Kstop |- _ => inv H end.
  constructor.
Qed.

Theorem jumps_forward : forward_simulation (semantics2 tp) (semantics2 p).
Proof.
  eapply forward_simulation_plus
    with (match_states := fun S' S => match_states S S').
  - intros id. exact (proj1 (proj2 senv_same) id).
  - intros S' I. exact (initial_sim _ I).
  - intros S' S r M F. exact (final_sim _ _ _ M F).
  - intros S1' t S2' St S1 M. exact (step_sim _ _ _ _ M St).
Qed.

Theorem jumps_backward : backward_simulation (semantics2 tp) (semantics2 p).
Proof.
  apply forward_to_backward_simulation.
  - exact jumps_forward.
  - apply clight_receptive.
  - apply clight_determinate.
Qed.

End SIMULATION.

(** ** The result

    [tp] is [p] with the jumps of the functions named in [which]
    removed. *)

(** If [tp] never goes wrong, then whatever [p] does, [tp] does. *)
Theorem jumps_removed_behaviour which p tp :
  remove_jumps_program which p = Some tp ->
  never_goes_wrong tp ->
  forall beh,
  program_behaves (semantics2 p) beh -> program_behaves (semantics2 tp) beh.
Proof.
  intros R N.
  apply backward_simulation_same_safe_behavior.
  - apply jumps_backward. apply (remove_jumps_program_rel _ _ _ R).
  - exact N.
Qed.

(** If [tp] never goes wrong, [p] never goes wrong. *)
Theorem jumps_removed which p tp :
  remove_jumps_program which p = Some tp ->
  never_goes_wrong tp -> never_goes_wrong p.
Proof.
  intros R N beh B.
  apply N. eapply jumps_removed_behaviour; eassumption.
Qed.
