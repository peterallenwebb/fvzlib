(** * The client that asks for a distance table: its program, its
    contracts, and [main] proven

    [main] of [dclient.c] holds two lengths, both 1, a work area of two
    and room for 592 entries, which is the room zlib keeps for a
    distance code.  It calls [inflate_table] for a distance code and
    returns what it returns, which is 0.

    - **The program** is the client with [inflate_table] replaced by
      [f_inflate_table_ended].  It is what the two transformations make
      of the client: [ended_prog_is_both].
    - **The call** is by the contract of [WholeEnded.v], with the room
      by [RoomFor.room_dists].
    - **The two constant tables** the contract asks for are what [main]
      is given when the program starts.  So for this program they are
      no premise.
    - **Two variables of the program are left as they are given:** the
      fixed tables of [inflate_fixed], which [main] has no use for.
      VST's own start of [main] unpacks every variable, and did not
      end on these two in forty minutes.

    The contract of [main] is the assistant's.  It says [main] returns
    0 and nothing of what is left in memory. *)
Require Import VST.floyd.proofauto.
From compcert Require Import Smallstep Behaviors Globalenvs.
From fvzlib.proofs.lib Require Import Executions Soundness.
From fvzlib.proofs.lib Require Copies CopiesSound Reach.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe General Total Sort InOrder Accepts RoomFor.
Require Import CountsZ.
Require Import Loop Bridge Parts Frame PartA PartB PartC PartD Body Tail SetUp Pre SortV.
Require Import WholeDefs Ended WholeEnded.
Require dclient_clight DistProgram.
Require Import EndSwitch EndSwitchSound.

(** ** The program *)
Ltac swap_table l :=
  lazymatch l with
  | (?id, Gfun (Internal dclient_clight.f_inflate_table)) :: ?rest =>
      constr:((id, Gfun (Internal f_inflate_table_ended)) :: rest)
  | ?d :: ?rest => let r := swap_table rest in constr:(d :: r)
  end.

Definition ended_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let l := eval unfold dclient_clight.global_definitions
                 in dclient_clight.global_definitions in
        let r := swap_table l in exact r).

Definition ended_prog : Clight.program :=
  Clightdefs.mkprogram dclient_clight.composites ended_definitions
    dclient_clight.public_idents dclient_clight._main Logic.I.

Example ended_prog_is_both : DistProgram.both = Some ended_prog.
Proof. vm_compute. reflexivity. Qed.

Definition the_lens : list nat := [1%nat; 1%nat].

Definition main_spec : ident * funspec :=
 DECLARE dclient_clight._main
  WITH gv : globals
  PRE [] main_pre ended_prog tt gv
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).

Definition Gprog : funspecs :=
  ltac:(with_library ended_prog [inflate_table_ended_spec; main_spec]).

Lemma body_table_here :
  semax_body Vprog Gprog f_inflate_table_ended inflate_table_ended_spec.
Proof.
  eapply semax_body_subsumption; [ exact body_inflate_table_ended |].
  apply tycontext_sub_Gprog_nil.
  apply compute_list_norepet_e. reflexivity.
Qed.

(** A variable of the program that [main] has no use for is left as it
    is given. *)
Lemma leave_globvar : forall {CS : compspecs} Delta done gz i gv al,
  ENTAIL Delta, globvars_in_process gz done emp ((i, gv) :: al) |--
    globvars_in_process gz (globvar2pred gz (i, gv) :: done) emp al.
Proof.
  intros. apply andp_left2. unfold globvars_in_process. intro rho.
  apply andp_derives; auto.
  rewrite !globvars2pred_unfold.
  cbn [map fold_right fold_right_sepcon].
  cancel.
Qed.

Lemma the_table :
  Table.inflate_table Table.DISTS the_lens 6
  = Table.Built [Some (16, 1, 1); Some (16, 1, 2)] 1.
Proof. vm_compute. reflexivity. Qed.

Lemma body_main : semax_body Vprog Gprog dclient_clight.f_main main_spec.
Proof.
  start_function1.
  start_function2.
  simpl app.
  simplify_func_tycontext.
  rewrite main_pre_start_old.
  unfold prog_vars, ended_prog.
  rewrite prog_defs_Clight_mkprogram.
  simpl globvars2pred.
  simple eapply semax_process_globvars.
  { do 5 (eapply ENTAIL_trans; [ process_one_globvar' | simpl float_constructor ]).
    do 2 (eapply ENTAIL_trans; [ apply leave_globvar | ]).
    change (Share.lub extern_retainer _) with Ews;
    change (Share.lub extern_retainer _) with Ers;
    try change (Vint oo _) with (Vint oo id);
    fold_types;
    rewrite ?Combinators.compose_id_right;
    apply ENTAIL_refl. }
  simple apply finish_process_globvars.
  rewrite ?offset_val_unsigned_repr.
  simpl readonly2share.
  process_stackframe_of.
  repeat change_mapsto_gvar_to_data_at.
  repeat rewrite <- data_at__offset_zero.
  try simple apply start_function_aux1.
  abbreviate_semax.
  do 4 forward.
  (* what main holds, said as the contract says it *)
  match goal with |- context [data_at Ers ?t ?l (gv dclient_clight._dbase)] =>
    change (data_at Ers t l (gv dclient_clight._dbase))
      with (data_at Ers (tarray tushort (Zlength (Table.base_of Table.DISTS)))
              (zsv (Table.base_of Table.DISTS)) (base_ptr Table.DISTS gv))
  end.
  match goal with |- context [data_at Ers ?t ?l (gv dclient_clight._dext)] =>
    change (data_at Ers t l (gv dclient_clight._dext))
      with (data_at Ers (tarray tushort (Zlength (Table.extra_of Table.DISTS)))
              (zsv (Table.extra_of Table.DISTS)) (extra_ptr Table.DISTS gv))
  end.
  match goal with |- context [data_at Tsh (tarray tushort 2) ?l v_lens] =>
    change (data_at Tsh (tarray tushort 2) l v_lens)
      with (data_at Tsh (tarray tushort (Zlength the_lens)) (natv the_lens) v_lens)
  end.
  change (data_at_ Tsh (tarray tushort 2) v_work)
    with (data_at Tsh (tarray tushort 2) [Vundef; Vundef] v_work).
  change (data_at_ Tsh (tarray (Tstruct dclient_clight.__1195 noattr) 592) v_table)
    with (data_at Tsh (tarray tcode 592)
            (Zrepeat ((Vundef, (Vundef, Vundef)) : centry) 592) v_table).
  change (data_at Tsh tuint (zv 6) v_bits)
    with (data_at Tsh tuint (nv 6%nat) v_bits).
  change (data_at Tsh (tptr (Tstruct dclient_clight.__1195 noattr)) v_table v_next)
    with (data_at Tsh (tptr tcode) v_table v_next).
  forward_call (Table.DISTS, the_lens, 6%nat, v_lens, Tsh, v_next, Tsh,
                v_table, Tsh, 592,
                Zrepeat ((Vundef, (Vundef, Vundef)) : centry) 592,
                v_bits, Tsh, v_work, Tsh, 2, [Vundef; Vundef], Ers, gv).
  { unfold kind_tables. cancel. }
  { split3.
    - unfold the_lens. repeat constructor.
    - vm_compute. lia.
    - apply RoomFor.room_dists. lia. }
  Intros vret.
  rewrite the_table. cbn [ret_of].
  forward.
  change (Zlength the_lens) with 2.
  change tcode with (Tstruct dclient_clight.__1195 noattr).
  cancel.
Qed.
