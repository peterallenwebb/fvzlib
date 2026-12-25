(** * Why erasure asks that no data hold the counter's address

    Until 2026-12-24 the theorem that erasing the ticks keeps behavior
    was stated in [TickStatements.v] with one side condition,
    [names_are_new].  That statement is false, and this file proves so.
    [erasure_as_first_stated] is the statement as it stood, and
    [first_statement_is_false] is its negation.

    The program [p1] has a function [main] that returns 0, and a global
    variable that starts out holding the address of a name [p1] does not
    define: the name the instrumentation gives the counter.

    - It meets [names_are_new], and two of the three conditions that
      were added: the counter's name is not public, and it has no jump.
      It fails the third, [counter_not_in_data].
    - As written it has no start-up memory, so it goes wrong at once.
    - With ticks the name is defined.  The program starts, spends one
      tick, and returns.  It never goes wrong.

    So the program with ticks never goes wrong, and the program as
    written has a behavior the program with ticks has not.

    [one_behavior] is general: in a determinate semantics, a state with a
    silent run to a final state has that one behavior.

    Needs CompCert only. *)

From compcert Require Import Coqlib Maps Integers AST Ctypes Values Memory
  Events Globalenvs Smallstep Behaviors Clight Clightdefs.
From Stdlib Require Import List.
From fvzlib.proofs.lib Require Import Executions Ticks TickStatements TickBound.
From compcert Require Import Cop.
From Stdlib Require Import Lia.
From fvzlib.proofs.lib Require Import ClightDeterminate.
From fvzlib.proofs.lib Require Import EraseGlobals TickCount.
Import ListNotations.

Definition _x : ident := 9001%positive.
Definition _main : ident := 9002%positive.

Definition f_main : function := {|
  fn_return := tint; fn_callconv := cc_default;
  fn_params := nil; fn_vars := nil; fn_temps := nil;
  fn_body := Sreturn (Some (Econst_int (Int.repr 0) tint)) |}.

(** A variable that starts out holding the address of a name the program
    does not define. *)
Definition v_x : globvar type := {|
  gvar_info := tptr tulong;
  gvar_init := [Init_addrof _fvz_ticks Ptrofs.zero];
  gvar_readonly := false; gvar_volatile := false |}.

Definition p1 : Clight.program := {|
  prog_defs := [(_x, Gvar v_x); (_main, Gfun (Internal f_main))];
  prog_public := [_main];
  prog_main := _main;
  prog_types := nil;
  prog_comp_env := PTree.empty composite;
  prog_comp_env_eq := eq_refl |}.

Lemma not_in_by_computation (x : ident) l :
  existsb (Pos.eqb x) l = false -> ~ In x l.
Proof.
  intros H Hin.
  assert (existsb (Pos.eqb x) l = true).
  { apply existsb_exists. exists x. split; auto. apply Pos.eqb_refl. }
  congruence.
Qed.

(** It meets the one side condition of [TickStatements.v]... *)
Lemma p1_names_are_new : names_are_new p1.
Proof.
  split.
  - apply not_in_by_computation. reflexivity.
  - intros id f [E | [E | []]]; inv E.
    repeat split; try (intros []); reflexivity.
Qed.

(** ... and two of the three that were added, but not the one about
    data. *)
Lemma p1_private : ~ In _fvz_ticks (prog_public p1).
Proof. apply not_in_by_computation. reflexivity. Qed.

Lemma p1_no_jumps : no_jumps p1.
Proof. intros id f [E | [E | []]]; inv E. reflexivity. Qed.

Lemma p1_names_counter_in_data : ~ counter_not_in_data p1.
Proof.
  intros C. apply (C _x v_x Ptrofs.zero); left; reflexivity.
Qed.

(** As written it has no start-up memory, so it goes wrong at once. *)
Lemma p1_cannot_start : Genv.init_mem p1 = None.
Proof.
  destruct (Genv.init_mem p1) as [m |] eqn:E; [| reflexivity]. exfalso.
  exploit Genv.init_mem_inversion.
  - exact E.
  - instantiate (1 := v_x). instantiate (1 := _x). left. reflexivity.
  - intros (_ & A).
    destruct (A _fvz_ticks Ptrofs.zero (or_introl eq_refl)) as (b & S).
    apply Genv.find_symbol_inversion in S.
    revert S. apply not_in_by_computation. reflexivity.
Qed.

Lemma p1_goes_wrong : program_behaves (semantics2 p1) (Goes_wrong E0).
Proof.
  apply program_goes_initially_wrong. intros s I. inv I.
  match goal with H : Genv.init_mem _ = Some _ |- _ =>
    rewrite p1_cannot_start in H; discriminate H end.
Qed.

Lemma p1_is_not_safe : ~ never_goes_wrong p1.
Proof. intros N. exact (N _ p1_goes_wrong). Qed.

(** With ticks it has one. *)
Lemma p1_with_ticks_starts :
  exists m, Genv.init_mem (instrument_program (Int64.repr 1) p1) = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  assert (D : v = counter (Int64.repr 1) \/ v = v_x).
  { destruct Hin as [E | [E | [E | []]]]; inv E; auto. }
  destruct D as [-> | ->]; simpl.
  - split; [split; [apply Z.divide_0_r | exact I] |].
    intros i o [E | []]. discriminate E.
  - split; [split; [apply Z.divide_0_r | exact I] |].
    intros i o [E | []]. inv E.
    eapply Genv.find_symbol_exists. left. reflexivity.
Qed.

(** ** The other half: with ticks it never goes wrong *)

(** In a determinate semantics, a state with a silent run to a final
    state has that one behavior. *)
Section ONE_WAY.
Variable L : semantics.
Hypothesis D : determinate L.

Lemma silent_path s sf r :
  Star L s E0 sf -> Smallstep.final_state L sf r ->
  forall t s', Star L s t s' -> t = E0 /\ Star L s' E0 sf.
Proof.
  intros S F. remember E0 as t0 eqn:Et. revert Et.
  induction S as [s | s t1 s1 t2 sf t ST1 S IH Et]; intros Et0 u s' S'.
  - inv S'; [split; [reflexivity | apply star_refl] |].
    exfalso. eapply (sd_final_nostep D); eauto.
  - subst t. destruct (Eapp_E0_inv _ _ Et0) as [-> ->].
    inv S'; [split; [reflexivity | eapply star_step; eauto] |].
    match goal with X : Step L s ?u1 ?s1' |- _ =>
      destruct (sd_determ D _ _ _ _ _ ST1 X) as [MT EQ] end.
    inv MT. rewrite <- (EQ eq_refl) in *.
    match goal with X : Star L s1 _ _ |- _ =>
      destruct (IH F eq_refl _ _ X) as [-> P] end.
    split; [reflexivity | exact P].
Qed.

Lemma no_silent_forever s sf r :
  Star L s E0 sf -> Smallstep.final_state L sf r -> ~ Forever_silent L s.
Proof.
  intros S F. remember E0 as t0 eqn:Et. revert Et.
  induction S as [s | s t1 s1 t2 sf t ST1 S IH Et]; intros Et0 FS.
  - inv FS. eapply (sd_final_nostep D); eauto.
  - subst t. destruct (Eapp_E0_inv _ _ Et0) as [-> ->]. inv FS.
    match goal with X : Step L s E0 ?s1' |- _ =>
      destruct (sd_determ D _ _ _ _ _ ST1 X) as [_ EQ] end.
    rewrite <- (EQ eq_refl) in *. eapply IH; eauto.
Qed.

Lemma one_behavior s sf r beh :
  Star L s E0 sf -> Smallstep.final_state L sf r ->
  state_behaves L s beh -> beh = Terminates E0 r.
Proof.
  intros S F B. inv B.
  - destruct (silent_path _ _ _ S F _ _ H) as [-> P].
    inv P; [| exfalso; eapply (sd_final_nostep D); eauto].
    f_equal. eapply (sd_final_determ D); eauto.
  - exfalso. destruct (silent_path _ _ _ S F _ _ H) as [-> P].
    eapply no_silent_forever; eauto.
  - exfalso. inv H.
    match goal with X : Star L s _ _, N : _ <> E0 |- _ =>
      destruct (silent_path _ _ _ S F _ _ X) as [E _]; exact (N E) end.
  - exfalso. destruct (silent_path _ _ _ S F _ _ H) as [-> P].
    inv P; [eapply H1; eauto | eapply H0; eauto].
Qed.

End ONE_WAY.
Definition tp1 : Clight.program := instrument_program (Int64.repr 1) p1.
Definition fm : function := instrument_function f_main.

Lemma p1_fresh : ~ In _fvz_ticks (map fst (prog_defs p1)).
Proof. apply not_in_by_computation. reflexivity. Qed.

Local Abbreviation tick_read := (Sset _fvz_t (Evar _fvz_ticks tulong)).
Local Abbreviation tick_test :=
  (Sifthenelse
     (Ebinop Oeq (Etempvar _fvz_t tulong) (Econst_long (Int64.repr 0) tulong)
        tint)
     (Sgoto _fvz_exhausted) Sskip).
Local Abbreviation tick_write :=
  (Sassign (Evar _fvz_ticks tulong)
     (Ebinop Osub (Etempvar _fvz_t tulong) (Econst_long (Int64.repr 1) tulong)
        tulong)).
Local Abbreviation ret := (Sreturn (Some (Econst_int (Int.repr 0) tint))).

(** From its start, the program with ticks runs to its end in silence. *)
Lemma tp1_run s0 :
  initial_state tp1 s0 ->
  exists sf, star step2 (globalenv tp1) s0 E0 sf /\ final_state sf Int.zero.
Proof.
  intros I. inversion I as [b f m0 ge0 IM FS FP TY]; subst.
  assert (f = Internal fm).
  { apply Genv.find_funct_ptr_inversion in FP. destruct FP as (id & Hin).
    simpl in Hin. destruct Hin as [E | [E | [E | []]]]; inv E. reflexivity. }
  subst f.
  destruct (start_counter (Int64.repr 1) p1 p1_fresh m0 IM) as (cb & CS & Ld).
  destruct (counter_symbol (Int64.repr 1) p1 p1_fresh) as (cb' & CS' & CD).
  assert (X : Some cb' = Some cb) by exact (eq_trans (eq_sym CS') CS).
  inv X. apply Genv.find_var_info_iff in CD.
  exploit Genv.init_mem_characterization; eauto. intros (RP & _).
  assert (VA : Mem.valid_access m0 Mint64 cb 0 Writable).
  { split; [| apply Z.divide_0_r]. intros o Ho. apply RP. exact Ho. }
  destruct (Mem.valid_access_store _ _ _ _
              (Vlong (Int64.sub (Int64.repr 1) (Int64.repr 1))) VA)
    as (m2 & ST).
  set (le0 := create_undef_temps (fn_temps fm)).
  set (le1 := PTree.set _fvz_t (Vlong (Int64.repr 1)) le0).
  assert (EL : forall le m,
             eval_lvalue (globalenv tp1) empty_env le m
               (Evar _fvz_ticks tulong) cb Ptrofs.zero Full).
  { intros. apply eval_Evar_global; [apply PTree.gempty | exact CS]. }
  assert (T1 : forall m, eval_expr (globalenv tp1) empty_env le1 m
                           (Etempvar _fvz_t tulong) (Vlong (Int64.repr 1))).
  { intros. constructor. apply PTree.gss. }
  exists (Returnstate (Vint (Int.repr 0)) Kstop m2). split; [| constructor].
  (* into main *)
  eapply star_step with (t1 := E0) (t2 := E0) (s2 := State fm (fn_body fm) Kstop empty_env le0 m0);
    [| | reflexivity].
  { apply step_internal_function.
    econstructor; simpl; [constructor | constructor | intros x y [] |
                          constructor | reflexivity]. }
  (* the tick *)
  eapply star_step with (t1 := E0) (t2 := E0); [apply step_seq | | reflexivity].
  eapply star_step with (t1 := E0) (t2 := E0); [apply step_seq | | reflexivity].
  eapply star_step with (t1 := E0) (t2 := E0) (s2 := State fm Sskip _ empty_env le1 m0);
    [| | reflexivity].
  { apply step_set. eapply eval_Elvalue; [apply EL |].
    eapply deref_loc_value; [reflexivity |].
    simpl. rewrite Ptrofs.unsigned_zero.
    destruct (zle _ _) as [_ | N]; [exact Ld | elim N; vm_compute; discriminate]. }
  eapply star_step with (t1 := E0) (t2 := E0); [apply step_skip_seq | | reflexivity].
  eapply star_step with (t1 := E0) (t2 := E0); [apply step_seq | | reflexivity].
  eapply star_step with (t1 := E0) (t2 := E0) (s2 := State fm Sskip _ empty_env le1 m0);
    [| | reflexivity].
  { eapply step_ifthenelse with (b := false).
    - eapply eval_Ebinop; [apply T1 | constructor | apply oeq_long].
    - reflexivity. }
  eapply star_step with (t1 := E0) (t2 := E0); [apply step_skip_seq | | reflexivity].
  eapply star_step with (t1 := E0) (t2 := E0) (s2 := State fm Sskip _ empty_env le1 m2);
    [| | reflexivity].
  { eapply step_assign.
    - apply EL.
    - eapply eval_Ebinop; [apply T1 | constructor | apply osub_long].
    - reflexivity.
    - eapply assign_loc_value; [reflexivity |].
      simpl. rewrite Ptrofs.unsigned_zero.
      destruct (zle _ _) as [_ | N]; [exact ST | elim N; vm_compute; discriminate]. }
  eapply star_step with (t1 := E0) (t2 := E0); [apply step_skip_seq | | reflexivity].
  (* the return *)
  eapply star_step with (t1 := E0) (t2 := E0); [| apply star_refl | reflexivity].
  eapply step_return_1; [constructor | reflexivity | reflexivity].
Qed.

Theorem tp1_never_goes_wrong : never_goes_wrong tp1.
Proof.
  intros beh B. inv B.
  - destruct (tp1_run _ H) as (sf & S & F).
    rewrite (one_behavior _ (clight_determinate tp1) _ _ _ _ S F H0).
    exact Logic.I.
  - exfalso. destruct p1_with_ticks_starts as (m0 & IM).
    assert (DM : (prog_defmap tp1) ! _main = Some (Gfun (Internal fm)))
      by reflexivity.
    apply Genv.find_def_symbol in DM. destruct DM as (b & FS & FD).
    apply (H (Callstate (Internal fm) nil Kstop m0)).
    econstructor; [exact IM | exact FS |
                   apply Genv.find_funct_ptr_iff; exact FD | reflexivity].
Qed.

(** The statement as [TickStatements.v] had it until 2026-12-24. *)
Definition erasure_as_first_stated : Prop :=
  forall (budget : int64) (p : Clight.program),
    names_are_new p ->
    never_goes_wrong (instrument_program budget p) ->
    forall beh,
      program_behaves (Clight.semantics2 p) beh ->
      program_behaves (Clight.semantics2 (instrument_program budget p)) beh.

(** It does not hold. *)
Theorem first_statement_is_false : ~ erasure_as_first_stated.
Proof.
  intros E.
  exact (tp1_never_goes_wrong _
           (E (Int64.repr 1) p1 p1_names_are_new tp1_never_goes_wrong _
              p1_goes_wrong)).
Qed.
