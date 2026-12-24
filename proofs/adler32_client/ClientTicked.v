(** * The client with ticks, and how it runs

    [Client.v] takes the contracts of [adler32.c] to a statement about
    executions, for one program.  This file does the same for the
    contracts with a cost bound.

    The program is the client with ticks added: [instrument_program] of
    [proofs/lib/TickStatements.v] applied to the client as clightgen gives
    it, with a counter that starts at 86.  Every function spends a tick on
    entry and at each loop iteration, [main] included, and a tick with the
    counter at zero is stuck.

    What is proven, in order:

    - [ticked_prog_is]: the program is what [instrument_program] makes.
    - [ticked_body_main]: [main] with ticks meets its contract.  It spends
      its own tick and gives each call the budget that is left.  Each call
      has to meet its callee's precondition, so the budget is enough for
      every call.
    - [ticked_client_verified]: the whole program is verified in VST's
      sense, with the cost contracts of [proofs/adler32/WholeFile.v].
    - [ticked_client_never_goes_wrong]: no behavior of the program with
      ticks is a wrong one.  So no tick finds the counter at zero.

    The budget is the sum of what [main] may spend: 1 for its own tick,
    then 2, 20, 19, 20, 20, 2 and 2 for its seven calls.  A budget of 85
    is not enough for this proof: the last call could not be shown to
    have its 2.

    The limits.  The program with ticks is not the program as written,
    and nothing here is about the program as written: that needs the
    second theorem of [TickStatements.v], which is not proven.  "Never
    goes wrong" does not say the program ends.  The contract of [main]
    says nothing of the counter at return.  And it is one program with
    inputs of 9, 4 and 5 bytes. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Bytes Adler32.
From fvzlib.api Require Import Adler32.
From fvzlib.proofs.lib Require Import Executions Soundness Ticks TickLogic
  TickStatements.
From fvzlib.proofs.adler32 Require adler32_clight.
From fvzlib.proofs.adler32 Require Import Spec Contract Combine Ticked
  CostContract WholeFile.
From fvzlib.proofs.adler32_client Require Import client_clight Client.

(** ** The program with ticks *)

Definition budget_Z : Z := 86.
Definition budget : int64 := Int64.repr budget_Z.

Definition f_main_ticked : function :=
  ltac:(let r := eval cbv -[_adler _adler1 _adler2 _adler32 _adler32_combine
                            _adler32_combine64 _adler32_combine_ _adler32_z
                            _again _both _buf _data _first _len _len2 _main
                            _n _rem _second _start _sum1 _sum2 _whole _wide
                            _t'1 _t'2 _t'3 _t'4 _t'5 _t'6 _t'7
                            _fvz_ticks _fvz_t _fvz_exhausted
                            tuchar tuint tint tulong tlong tptr tvoid tarray
                            Int.repr Int64.repr cc_default]
                 in (instrument_function f_main) in
        exact r).

Example ticked_main : f_main_ticked = instrument_function f_main.
Proof. reflexivity. Qed.

Definition v_fvz_ticks : globvar type :=
  {| gvar_info := tulong;
     gvar_init := Init_int64 (Int64.repr 86) :: nil;
     gvar_readonly := false;
     gvar_volatile := false |}.

Ltac put_for r a b :=
  match r with
  | context C [a] => let q := context C [b] in q
  end.

Definition ticked_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let r := eval cbv [map fst snd instrument_globdef instrument_fundef
                           global_definitions]
                 in (map (fun d => (fst d, instrument_globdef (snd d)))
                         global_definitions) in
        let r := put_for r (instrument_function f_adler32_z) f_adler32_z_ticked in
        let r := put_for r (instrument_function f_adler32) f_adler32_ticked in
        let r := put_for r (instrument_function f_adler32_combine_)
                        f_adler32_combine__ticked in
        let r := put_for r (instrument_function f_adler32_combine)
                        f_adler32_combine_ticked in
        let r := put_for r (instrument_function f_adler32_combine64)
                        f_adler32_combine64_ticked in
        let r := put_for r (instrument_function f_main) f_main_ticked in
        exact ((_fvz_ticks, Gvar v_fvz_ticks) :: r)).

Definition ticked_prog : Clight.program :=
  Clightdefs.mkprogram composites ticked_definitions public_idents _main Logic.I.

(** It is what [instrument_program] makes of the client as written. *)
Lemma ticked_prog_is : ticked_prog = instrument_program budget prog.
Proof. reflexivity. Qed.

Definition TickedVprog : varspecs. mk_varspecs ticked_prog. Defined.

Example ticked_varspecs : TickedVprog = Vprog_ticks.
Proof. reflexivity. Qed.

Definition ticked_main_spec : ident * funspec :=
 DECLARE _main
  WITH gv : globals
  PRE [] main_pre ticked_prog tt gv
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).

Definition TickedGprog : funspecs :=
  ltac:(with_library ticked_prog
    [adler32_z_ticked_contract; adler32_ticked_contract;
     combine_internal_ticked_spec; adler32_combine_ticked_funspec;
     adler32_combine64_ticked_funspec; ticked_main_spec]).

Lemma widen_ticked_client (f : function) (spec : ident * funspec) :
  semax_body Vprog_ticks Gprog_ticked f spec ->
  semax_body TickedVprog TickedGprog f spec.
Proof.
  intros H. eapply semax_body_subsumption; [exact H |].
  apply semax_prog.func_tycontext_sub.
  - apply incl_refl.
  - intros x Hx. simpl in Hx. unfold TickedGprog. simpl. tauto.
  - apply list_norepet_NoDup. apply compute_list_norepet_e. reflexivity.
Qed.

(** ** The proof of [main]

    What each call of [main] may cost, computed. *)
Ltac costs :=
  change (adler32_cost Null 0) with 2 in *;
  change (adler32_cost whole_buffer 9) with 20 in *;
  change (adler32_z_cost whole_buffer 9) with 19 in *;
  change (adler32_cost head_buffer 4) with 20 in *;
  change (adler32_cost tail_buffer 5) with 20 in *;
  change adler32_combine_cost with 2 in *.

Ltac named := let r := fresh "r" in let u := fresh "u" in
  let v := fresh "vret" in
  Intros v; destruct v as [r u]; cbn [fst snd] in *; costs; unfold ticks.

Lemma ticked_body_main : semax_body TickedVprog TickedGprog f_main_ticked ticked_main_spec.
Proof.
  start_function.
  change (Tlong Unsigned noattr) with tulong.
  spend_tick.
  rewrite sub64_repr. change (86 - 1) with 85.
  do 9 forward.
  match goal with
  | |- context [data_at Tsh (tarray tuchar 9) ?c v_data] =>
      replace c with (map Vubyte wiki) by reflexivity
  end.
  forward_call (0, Null, v_data, 0, gv, 85).
  { simpl buffer_rep. unfold ticks. cancel. }
  { costs. rep_lia. }
  named. simpl buffer_rep.
  forward_call (r, whole_buffer, v_data, 9, gv, 85 - u).
  { split; [buffer_fits | costs; rep_lia]. }
  named.
  forward_call (r, whole_buffer, v_data, 9, gv, 85 - u - u0).
  { split; [buffer_fits | costs; rep_lia]. }
  named. rewrite whole_rep, <- head_rep.
  forward_call (r, head_buffer, v_data, 4, gv, 85 - u - u0 - u1).
  { split; [buffer_fits | costs; rep_lia]. }
  named. rewrite head_rep, <- tail_rep.
  forward_call (r, tail_buffer, v_data, 5, gv, 85 - u - u0 - u1 - u2).
  { split; [buffer_fits | costs; rep_lia]. }
  named. rewrite tail_rep.
  forward_call (r2, r3, 5, gv, 85 - u - u0 - u1 - u2 - u3).
  named.
  forward_call (r2, r3, 5, gv, 85 - u - u0 - u1 - u2 - u3 - u4).
  named.
  forward.
  cancel.
Qed.

(** ** The whole program with ticks *)

Lemma ticked_body_adler32_z :
  semax_body TickedVprog TickedGprog f_adler32_z_ticked adler32_z_ticked_contract.
Proof. apply widen_ticked_client. exact (proj1 each_function_ticked). Qed.

Lemma ticked_body_adler32 :
  semax_body TickedVprog TickedGprog f_adler32_ticked adler32_ticked_contract.
Proof. apply widen_ticked_client. exact (proj1 (proj2 each_function_ticked)). Qed.

Lemma ticked_body_combine_internal :
  semax_body TickedVprog TickedGprog f_adler32_combine__ticked
    combine_internal_ticked_spec.
Proof.
  apply widen_ticked_client. exact (proj1 (proj2 (proj2 each_function_ticked))).
Qed.

Lemma ticked_body_adler32_combine :
  semax_body TickedVprog TickedGprog f_adler32_combine_ticked
    adler32_combine_ticked_funspec.
Proof.
  apply widen_ticked_client.
  exact (proj1 (proj2 (proj2 (proj2 each_function_ticked)))).
Qed.

Lemma ticked_body_adler32_combine64 :
  semax_body TickedVprog TickedGprog f_adler32_combine64_ticked
    adler32_combine64_ticked_funspec.
Proof.
  apply widen_ticked_client.
  exact (proj2 (proj2 (proj2 (proj2 each_function_ticked)))).
Qed.

#[local] Existing Instance NullExtension.Espec.

Lemma ticked_client_verified : semax_prog ticked_prog tt TickedVprog TickedGprog.
Proof.
  prove_semax_prog.
  semax_func_cons ticked_body_adler32_z.
  semax_func_cons ticked_body_adler32.
  semax_func_cons ticked_body_combine_internal.
  semax_func_cons ticked_body_adler32_combine.
  semax_func_cons ticked_body_adler32_combine64.
  semax_func_cons ticked_body_main.
Qed.

(** ** What follows for executions *)

(** The counter is the program's one global variable, so its initial
    memory exists. *)
Lemma ticked_client_starts : exists m, Genv.init_mem ticked_prog = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  assert (F : forallb (fun d : ident * globdef Clight.fundef type =>
                         match snd d with
                         | Gfun _ => true
                         | Gvar v => match gvar_init v with
                                     | Init_int64 _ :: nil => true
                                     | _ => false
                                     end
                         end)
                (AST.prog_defs ticked_prog) = true) by reflexivity.
  rewrite forallb_forall in F. specialize (F _ Hin). simpl in F.
  destruct (gvar_init v) as [| [] []]; try discriminate. split.
  - simpl. split; [apply Z.divide_0_r | exact I].
  - intros sym ofs [E | []]. discriminate.
Qed.

(** The client with ticks never goes wrong, in CompCert's semantics of
    Clight, given the two hypotheses about external calls.  [main] holds
    the jump of its tick, which [Soundness.v] admits because [main] has no
    label. *)
Theorem ticked_client_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong ticked_prog.
Proof.
  intros Jsub det. destruct ticked_client_starts as (m0 & Hm).
  pose proof ticked_client_verified as V.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound
    in V.
  eapply (verified_program_never_goes_wrong Jsub det ticked_prog _ _ m0
            f_main_ticked V Hm).
  - vm_compute. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(** Said of what [instrument_program] makes, with the budget in view. *)
Corollary instrumented_client_never_goes_wrong :
  more_permission_same_call -> inline_calls_deterministic ->
  never_goes_wrong (instrument_program (Int64.repr 86) prog).
Proof. exact ticked_client_never_goes_wrong. Qed.
