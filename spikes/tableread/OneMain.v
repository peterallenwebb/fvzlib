(** * The client that reads a distance table back: [main] proven

    [main] of [readone.c] holds two lengths, both 1, a work area of two
    and room for 592 entries, which is the room zlib keeps for a
    distance code.  It calls [inflate_table] for a distance code.  Then
    it reads back what was returned, the root, where the pointer stands
    and the two entries, and returns 0 only if each is what it expects.

    - **The program** is the client with [inflate_table] replaced by
      [f_inflate_table_ended].  It is what the two transformations make
      of the client: [ended_prog_is_both].
    - **The call** is by the contract of [../tableproven/WholeEnded.v],
      with the room by [RoomFor.room_dists].
    - **What main reads** is from the call's postcondition and from
      nothing else: the model's answer for these two lengths, which is
      [the_table], by computation.
    - **The pointer is compared** with [table + 2].  C asks that both
      point into the array; that they do is [Hvp].

    The contract of [main] is the assistant's.  It says [main] returns
    0: every check passes.  It says nothing of what is left in
    memory. *)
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
Require readone_clight OneProgram.
Require Import ClientStart.
Require Import EndSwitch EndSwitchSound.

(** ** The program *)
Ltac swap_table l :=
  lazymatch l with
  | (?id, Gfun (Internal readone_clight.f_inflate_table)) :: ?rest =>
      constr:((id, Gfun (Internal f_inflate_table_ended)) :: rest)
  | ?d :: ?rest => let r := swap_table rest in constr:(d :: r)
  end.

Definition ended_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let l := eval unfold readone_clight.global_definitions
                 in readone_clight.global_definitions in
        let r := swap_table l in exact r).

Definition ended_prog : Clight.program :=
  Clightdefs.mkprogram readone_clight.composites ended_definitions
    readone_clight.public_idents readone_clight._main Logic.I.

Example ended_prog_is_both : OneProgram.both = Some ended_prog.
Proof. vm_compute. reflexivity. Qed.

Definition the_lens : list nat := [1%nat; 1%nat].

Definition main_spec : ident * funspec :=
 DECLARE readone_clight._main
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

Lemma the_table :
  Table.inflate_table Table.DISTS the_lens 6
  = Table.Built [Some (16, 1, 1); Some (16, 1, 2)] 1.
Proof. vm_compute. reflexivity. Qed.

Lemma body_main : semax_body Vprog Gprog readone_clight.f_main main_spec.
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
  match goal with |- context [data_at Ers ?t ?l (gv readone_clight._dbase)] =>
    change (data_at Ers t l (gv readone_clight._dbase))
      with (data_at Ers (tarray tushort (Zlength (Table.base_of Table.DISTS)))
              (zsv (Table.base_of Table.DISTS)) (base_ptr Table.DISTS gv))
  end.
  match goal with |- context [data_at Ers ?t ?l (gv readone_clight._dext)] =>
    change (data_at Ers t l (gv readone_clight._dext))
      with (data_at Ers (tarray tushort (Zlength (Table.extra_of Table.DISTS)))
              (zsv (Table.extra_of Table.DISTS)) (extra_ptr Table.DISTS gv))
  end.
  match goal with |- context [data_at Tsh (tarray tushort 2) ?l v_lens] =>
    change (data_at Tsh (tarray tushort 2) l v_lens)
      with (data_at Tsh (tarray tushort (Zlength the_lens)) (natv the_lens) v_lens)
  end.
  change (data_at_ Tsh (tarray tushort 2) v_work)
    with (data_at Tsh (tarray tushort 2) [Vundef; Vundef] v_work).
  change (data_at_ Tsh (tarray (Tstruct readone_clight.__1195 noattr) 592) v_table)
    with (data_at Tsh (tarray tcode 592)
            (Zrepeat ((Vundef, (Vundef, Vundef)) : centry) 592) v_table).
  change (data_at Tsh tuint (zv 6) v_bits)
    with (data_at Tsh tuint (nv 6%nat) v_bits).
  change (data_at Tsh (tptr (Tstruct readone_clight.__1195 noattr)) v_table v_next)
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
  (* The model's answer is put in place before the result of the call is
     taken in.  VST looks at each new fact for a contradiction, and on
     [shown] of the model's function it would run the model. *)
  remember (Table.inflate_table Table.DISTS the_lens 6) as R1 eqn:ER1.
  rewrite the_table in ER1. subst R1.
  Intros vret. destruct vret as [work1 c].
  change (fst (work1, c)) with work1 in *. change (snd (work1, c)) with c in *.
  match goal with H : shown _ _ _ |- _ =>
    cbn [shown] in H; destruct H as [Hc _] end.
  cbn [ret_of table_after bits_after Datatypes.length].
  assert (Hc2 : c = entry_val (16, 1, 1) :: entry_val (16, 1, 2) ::
                    Zrepeat ((Vundef, (Vundef, Vundef)) : centry) 590).
  { rewrite Hc. reflexivity. }
  clear Hc. subst c. cbn [entry_val].
  change (Z.of_nat 1) with 1. change (4 * Z.of_nat 2) with 8.
  change tcode with (Tstruct readone_clight.__1195 noattr).
  assert_PROP (isptr v_table) as Ptab by entailer!.
  (* what was returned *)
  forward_if. { exfalso. first [congruence | lia]. }
  (* the root *)
  forward.
  forward_if. { exfalso. first [congruence | lia]. }
  (* where the pointer stands *)
  forward.
  assert (Hvp : forall X,
            data_at Tsh (tarray (Tstruct readone_clight.__1195 noattr) 592) X v_table
            |-- valid_pointer (offset_val 8 v_table)).
  { intro X. eapply derives_trans; [ apply data_at_memory_block | ].
    apply memory_block_valid_pointer; [ | apply readable_nonidentity; auto ].
    replace (sizeof (tarray (Tstruct readone_clight.__1195 noattr) 592))
      with 2368 by reflexivity.
    lia. }
  (* with [Hvp] at hand, VST shows by itself that the two pointers may be
     compared *)
  forward_if.
  { exfalso.
    match goal with H : _ <> _ |- _ => apply H end.
    rewrite sem_add_pi_ptr_special by (first [reflexivity | assumption | rep_lia]).
    reflexivity. }
  (* the two entries, a field at a time *)
  do 6 (forward; forward_if; [ exfalso; first [congruence | lia] | ]).
  forward.
  change (Zlength the_lens) with 2.
  (* the array is given back as an array of which nothing is said *)
  match goal with |- context [@data_at ?cs Tsh ?t ?v v_table] =>
    eapply derives_trans;
      [ weaken_conjunct (@data_at cs Tsh t v v_table)
                        (@data_at_data_at_ cs Tsh t v v_table) | ]
  end.
  cancel.
Qed.
