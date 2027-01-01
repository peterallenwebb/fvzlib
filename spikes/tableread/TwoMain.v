(** * The client that asks for two tables in one array: [main] proven

    [main] of [readtwo.c] does what [inflate] does for a block with its
    own codes.  It holds one array of 1,444 entries.  It asks
    [inflate_table] for a literal and length table at the start of it,
    with a root of 9 bits, and then for a distance table where the first
    one ended, with a root of 6 bits.  Then it reads both back.

    - **The literal and length code** has eleven symbols, of lengths 1
      to 9 and two of length 10.  The model's table for it has 514
      entries: a first table of 512, and a second table of two that the
      entry for nine one bits links to.  The table is kept closed in
      this file; what [main] reads of it is three entries, each known by
      computation.
    - **The second call** is given what is left of the array: 930
      entries, from where the pointer stands after the first call.  That
      this is room enough for any distance code is
      [RoomExact.enough_after_lens], the collaborator's.
    - **What main reads:** what each call returned, the two roots, where
      the second table starts, where the pointer stands, the link, the
      two entries the link leads to, found through the link's own
      offset, and the two entries of the distance table.
    - **The array is given back as one** when [main] returns, by the
      lemma that split it.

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
Require Table Safe General Total Sort InOrder Accepts RoomFor RoomExact.
Require Import CountsZ.
Require Import Loop Bridge Parts Frame PartA PartB PartC PartD Body Tail SetUp Pre SortV.
Require Import WholeDefs Ended WholeEnded.
Require readtwo_clight TwoProgram.
Require Import ClientStart.
Require Import EndSwitch EndSwitchSound.

(** ** The program *)
Ltac swap_table l :=
  lazymatch l with
  | (?id, Gfun (Internal readtwo_clight.f_inflate_table)) :: ?rest =>
      constr:((id, Gfun (Internal f_inflate_table_ended)) :: rest)
  | ?d :: ?rest => let r := swap_table rest in constr:(d :: r)
  end.

Definition ended_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let l := eval unfold readtwo_clight.global_definitions
                 in readtwo_clight.global_definitions in
        let r := swap_table l in exact r).

Definition ended_prog : Clight.program :=
  Clightdefs.mkprogram readtwo_clight.composites ended_definitions
    readtwo_clight.public_idents readtwo_clight._main Logic.I.

Example ended_prog_is_both : TwoProgram.both = Some ended_prog.
Proof. vm_compute. reflexivity. Qed.


(** ** The two codes, and what the model answers for them *)
Definition llens : list nat :=
  [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 10]%nat.
Definition dlens : list nat := [1%nat; 1%nat].

Definition undef_entry : centry := (Vundef, (Vundef, Vundef)).

(** The literal and length table, as the model computes it, and what
    is in the array after the first call: the model's 514 entries, and
    then what was there.  Both are kept closed, so that no tactic opens
    514 entries: what the proof of [main] needs of them is said here,
    and each part is by computation. *)
Definition first_table :
  { tl : Table.table * list centry |
    Table.inflate_table Table.LENS llens 9 = Table.Built (fst tl) 9 /\
    length (fst tl) = 514%nat /\
    tabv (Zrepeat undef_entry 1444) (fst tl)
      = snd tl ++ Zrepeat undef_entry 930 /\
    Zlength (snd tl) = 514 /\
    Znth 511 (snd tl) = entry_val (1, 9, 512) /\
    Znth 512 (snd tl) = entry_val (0, 1, 9) /\
    Znth 513 (snd tl) = entry_val (0, 1, 10) }.
Proof.
  exists (match Table.inflate_table Table.LENS llens 9 with
          | Table.Built t _ => t
          | _ => []
          end,
          sublist 0 514
            (tabv (Zrepeat undef_entry 1444)
               (match Table.inflate_table Table.LENS llens 9 with
                | Table.Built t _ => t
                | _ => []
                end))).
  vm_compute. repeat split.
Qed.

Definition ltab : Table.table := fst (proj1_sig first_table).
Definition lfirst : list centry := snd (proj1_sig first_table).

Lemma the_ltable :
  Table.inflate_table Table.LENS llens 9 = Table.Built ltab 9.
Proof. exact (proj1 (proj2_sig first_table)). Qed.
Lemma ltab_length : length ltab = 514%nat.
Proof. exact (proj1 (proj2 (proj2_sig first_table))). Qed.
Lemma after_first :
  tabv (Zrepeat undef_entry 1444) ltab = lfirst ++ Zrepeat undef_entry 930.
Proof. exact (proj1 (proj2 (proj2 (proj2_sig first_table)))). Qed.
Lemma lfirst_length : Zlength lfirst = 514.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2_sig first_table))))). Qed.
(** The link, and the two entries it leads to. *)
Lemma lfirst_511 : Znth 511 lfirst = entry_val (1, 9, 512).
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2_sig first_table)))))). Qed.
Lemma lfirst_512 : Znth 512 lfirst = entry_val (0, 1, 9).
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2_sig first_table))))))). Qed.
Lemma lfirst_513 : Znth 513 lfirst = entry_val (0, 1, 10).
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2_sig first_table))))))). Qed.

Lemma the_dtable :
  Table.inflate_table Table.DISTS dlens 6
  = Table.Built [Some (16, 1, 1); Some (16, 1, 2)] 1.
Proof. vm_compute. reflexivity. Qed.

Global Opaque ltab lfirst.

Definition main_spec : ident * funspec :=
 DECLARE readtwo_clight._main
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

(** An entry read from the first table is put as the model has it.  The
    table is closed, so VST cannot compute the entry; the three entries
    that [main] reads are known by the lemmas above. *)
Ltac know_all :=
  repeat match goal with |- context [@Znth ?T ?I ?i lfirst] =>
    first
      [ replace (@Znth T I i lfirst) with (entry_val (1, 9, 512))
          by (symmetry; exact lfirst_511)
      | replace (@Znth T I i lfirst) with (entry_val (0, 1, 9))
          by (symmetry; exact lfirst_512)
      | replace (@Znth T I i lfirst) with (entry_val (0, 1, 10))
          by (symmetry; exact lfirst_513) ]
  end;
  cbn [entry_val].

(** A read, and a check that what was read is what is expected: the
    branch that returns early cannot be taken. *)
Ltac rd := forward; know_all; try solve [entailer!].
Ltac chk := forward_if; [ exfalso; first [congruence | lia] | ].

Lemma body_main : semax_body Vprog Gprog readtwo_clight.f_main main_spec.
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
  repeat forward.
  (* what main holds, said as the contract says it *)
  match goal with |- context [data_at Ers ?t ?l (gv readtwo_clight._dbase)] =>
    change (data_at Ers t l (gv readtwo_clight._dbase))
      with (data_at Ers (tarray tushort (Zlength (Table.base_of Table.DISTS)))
              (zsv (Table.base_of Table.DISTS)) (base_ptr Table.DISTS gv))
  end.
  match goal with |- context [data_at Ers ?t ?l (gv readtwo_clight._dext)] =>
    change (data_at Ers t l (gv readtwo_clight._dext))
      with (data_at Ers (tarray tushort (Zlength (Table.extra_of Table.DISTS)))
              (zsv (Table.extra_of Table.DISTS)) (extra_ptr Table.DISTS gv))
  end.
  match goal with |- context [data_at Ers ?t ?l (gv readtwo_clight._lbase)] =>
    change (data_at Ers t l (gv readtwo_clight._lbase))
      with (data_at Ers (tarray tushort (Zlength (Table.base_of Table.LENS)))
              (zsv (Table.base_of Table.LENS)) (base_ptr Table.LENS gv))
  end.
  match goal with |- context [data_at Ers ?t ?l (gv readtwo_clight._lext)] =>
    change (data_at Ers t l (gv readtwo_clight._lext))
      with (data_at Ers (tarray tushort (Zlength (Table.extra_of Table.LENS)))
              (zsv (Table.extra_of Table.LENS)) (extra_ptr Table.LENS gv))
  end.
  match goal with |- context [data_at Tsh (tarray tushort 11) ?l v_llens] =>
    change (data_at Tsh (tarray tushort 11) l v_llens)
      with (data_at Tsh (tarray tushort (Zlength llens)) (natv llens) v_llens)
  end.
  match goal with |- context [data_at Tsh (tarray tushort 2) ?l v_dlens] =>
    change (data_at Tsh (tarray tushort 2) l v_dlens)
      with (data_at Tsh (tarray tushort (Zlength dlens)) (natv dlens) v_dlens)
  end.
  change (data_at_ Tsh (tarray tushort 11) v_work)
    with (data_at Tsh (tarray tushort 11) (Zrepeat Vundef 11) v_work).
  change (data_at_ Tsh (tarray (Tstruct readtwo_clight.__1195 noattr) 1444) v_table)
    with (data_at Tsh (tarray tcode 1444) (Zrepeat undef_entry 1444) v_table).
  change (data_at Tsh tuint (zv 9) v_lenbits)
    with (data_at Tsh tuint (nv 9%nat) v_lenbits).
  change (data_at Tsh (tptr (Tstruct readtwo_clight.__1195 noattr)) v_table v_next)
    with (data_at Tsh (tptr tcode) v_table v_next).
  assert_PROP (isptr v_table) as Ptab by entailer!.
  assert_PROP (field_compatible (tarray tcode 1444) [] v_table) as FC by entailer!.
  forward_call (Table.LENS, llens, 9%nat, v_llens, Tsh, v_next, Tsh,
                v_table, Tsh, 1444, Zrepeat undef_entry 1444,
                v_lenbits, Tsh, v_work, Tsh, 11, Zrepeat Vundef 11, Ers, gv).
  { unfold kind_tables. cancel. }
  { repeat match goal with |- _ /\ _ => split end.
    all: first [ solve [apply RoomFor.room_lens; lia]
               | solve [unfold llens; repeat (constructor; [lia|]); constructor]
               | solve [vm_compute; first [lia | reflexivity | congruence]] ]. }
  (* The model's answer is put in place before the result of the call is
     taken in.  VST looks at each new fact for a contradiction, and on
     [shown] of the model's function it would run the model. *)
  remember (Table.inflate_table Table.LENS llens 9) as R1 eqn:ER1.
  rewrite the_ltable in ER1. subst R1.
  Intros vret. destruct vret as [work1 c].
  change (fst (work1, c)) with work1 in *. change (snd (work1, c)) with c in *.
  match goal with H : shown _ _ _ |- _ =>
    cbn [shown] in H; destruct H as [Hc _] end.
  cbn [ret_of table_after bits_after].
  rewrite ltab_length.
  rewrite after_first in Hc. subst c.
  change (4 * Z.of_nat 514) with 2056.
  change tcode with (Tstruct readtwo_clight.__1195 noattr).
  forward_if. { exfalso. first [congruence | lia]. }
  forward.
  forward.
  (* ** The second call: where the first table ended, in what is left
     of the same array. *)
  assert_PROP (Zlength work1 = 11) as Hw1 by entailer!.
  assert (FC0 : field_compatible0 (tarray tcode 1444) [ArraySubsc 514] v_table).
  { destruct FC as (? & ? & ? & ? & ?). repeat split; auto; simpl; lia. }
  match goal with |- context [@data_at ?cs Tsh ?t ?v v_table] =>
    match v with context [lfirst] =>
      replace (@data_at cs Tsh t v v_table)
        with (@data_at cs Tsh (tarray (Tstruct readtwo_clight.__1195 noattr) 514)
                lfirst v_table
              * @data_at cs Tsh (tarray (Tstruct readtwo_clight.__1195 noattr) 930)
                  (Zrepeat undef_entry 930) (offset_val 2056 v_table))%logic
    end
  end.
  2: { symmetry.
       etransitivity;
         [ apply (@split2_data_at_Tarray_app CompSpecs 514 1444 Tsh
                    (Tstruct readtwo_clight.__1195 noattr));
           [ exact lfirst_length | reflexivity ] | ].
       rewrite field_address0_offset by exact FC0. reflexivity. }
  Intros.
  change (data_at Tsh tuint (zv 6) v_distbits)
    with (data_at Tsh tuint (nv 6%nat) v_distbits).
  match goal with |- context [@data_at ?cs Tsh ?t ?v v_next] =>
    change (@data_at cs Tsh t v v_next)
      with (@data_at cs Tsh (tptr tcode) (offset_val 2056 v_table) v_next)
  end.
  match goal with
  |- context [@data_at ?cs Tsh ?t ?v (offset_val 2056 v_table)] =>
    change (@data_at cs Tsh t v (offset_val 2056 v_table))
      with (@data_at cs Tsh (tarray tcode 930)
              (Zrepeat undef_entry 930) (offset_val 2056 v_table))
  end.
  (* the room: what is left of 1,444 entries after a literal and length
     table is enough for any distance code *)
  pose proof (RoomExact.enough_after_lens llens dlens ltab 9%nat the_ltable)
    as Room.
  cbv zeta in Room. rewrite ltab_length in Room.
  change (1444 - Z.of_nat 514) with 930 in Room.
  destruct Room as [Room1 Room2].
  forward_call (Table.DISTS, dlens, 6%nat, v_dlens, Tsh, v_next, Tsh,
                offset_val 2056 v_table, Tsh, 930, Zrepeat undef_entry 930,
                v_distbits, Tsh, v_work, Tsh, 11, work1, Ers, gv).
  { unfold kind_tables. cancel. }
  { repeat match goal with |- _ /\ _ => split end.
    all: first [ exact Room2 | exact Hw1
               | solve [unfold dlens; repeat (constructor; [lia|]); constructor]
               | solve [vm_compute; first [lia | reflexivity | congruence]] ]. }
  remember (Table.inflate_table Table.DISTS dlens 6) as R2 eqn:ER2.
  rewrite the_dtable in ER2. subst R2.
  Intros vret. destruct vret as [work2 c2].
  change (fst (work2, c2)) with work2 in *.
  change (snd (work2, c2)) with c2 in *.
  match goal with H : shown _ _ _ |- _ =>
    cbn [shown] in H; destruct H as [Hc _] end.
  cbn [ret_of table_after bits_after Datatypes.length].
  assert (Hc2 : c2 = entry_val (16, 1, 1) :: entry_val (16, 1, 2) ::
                     Zrepeat undef_entry 928).
  { rewrite Hc. reflexivity. }
  clear Hc. subst c2. cbn [entry_val].
  change (Z.of_nat 1) with 1. change (Z.of_nat 9) with 9.
  change (4 * Z.of_nat 2) with 8.
  rewrite offset_offset_val. change (2056 + 8) with 2064.
  change tcode with (Tstruct readtwo_clight.__1195 noattr).
  (* what the second call returned *)
  forward_if. { exfalso. first [congruence | lia]. }
  (* the two roots *)
  forward. forward_if. { exfalso. first [congruence | lia]. }
  forward. forward_if. { exfalso. first [congruence | lia]. }
  (* where the second table starts, and where the pointer stands *)
  assert (Hvp1 : forall X,
            data_at Tsh (tarray (Tstruct readtwo_clight.__1195 noattr) 930) X
              (offset_val 2056 v_table)
            |-- valid_pointer (offset_val 2056 v_table)).
  { intro X. apply data_at_valid_ptr;
      [ apply readable_nonidentity; auto | vm_compute; reflexivity ]. }
  assert (Hvp2 : forall X,
            data_at Tsh (tarray (Tstruct readtwo_clight.__1195 noattr) 930) X
              (offset_val 2056 v_table)
            |-- valid_pointer (offset_val 2064 v_table)).
  { intro X. eapply derives_trans; [ apply data_at_memory_block | ].
    replace (offset_val 2064 v_table)
      with (offset_val 8 (offset_val 2056 v_table))
      by (rewrite offset_offset_val; reflexivity).
    apply memory_block_valid_pointer; [ | apply readable_nonidentity; auto ].
    replace (sizeof (tarray (Tstruct readtwo_clight.__1195 noattr) 930))
      with 3720 by reflexivity.
    lia. }
  forward_if.
  { exfalso.
    match goal with H : _ <> _ |- _ => apply H end.
    rewrite sem_add_pi_ptr_special by (first [reflexivity | assumption | rep_lia]).
    reflexivity. }
  forward.
  forward_if.
  { exfalso.
    match goal with H : _ <> _ |- _ => apply H end.
    rewrite sem_add_pi_ptr_special by (first [reflexivity | assumption | rep_lia]).
    reflexivity. }
  (* the link: the entry for nine one bits *)
  do 3 (rd; chk).
  (* the two entries of the second table, found through the link *)
  do 6 (rd; rd; chk).
  (* the two entries of the distance table *)
  do 6 (rd; chk).
  change (Zlength llens) with 11. change (Zlength dlens) with 2.
  forward.
  (* [main] gives the array back as one array of which nothing is said.
     That is said here as its two parts, by the lemma that split it, and
     each part that [main] holds is given back as such a part. *)
  match goal with
  |- context [@data_at_ ?cs Tsh (tarray ?T 1444) v_table] =>
    replace (@data_at_ cs Tsh (tarray T 1444) v_table)
      with (@data_at_ cs Tsh (tarray T 514) v_table
            * @data_at_ cs Tsh (tarray T 930) (offset_val 2056 v_table))%logic;
    [ | symmetry;
        change (@data_at_ cs Tsh (tarray T 1444) v_table)
          with (@data_at cs Tsh (tarray T 1444)
                  (Zrepeat undef_entry 514 ++ Zrepeat undef_entry 930)
                  v_table);
        etransitivity;
          [ apply (@split2_data_at_Tarray_app cs 514 1444 Tsh T);
            vm_compute; reflexivity | ];
        rewrite field_address0_offset by exact FC0; reflexivity ]
  end.
  match goal with |- context [@data_at ?cs Tsh ?t lfirst v_table] =>
    eapply derives_trans;
      [ weaken_conjunct (@data_at cs Tsh t lfirst v_table)
                        (@data_at_data_at_ cs Tsh t lfirst v_table) | ]
  end.
  match goal with
  |- context [@data_at ?cs Tsh ?t ?v (offset_val 2056 v_table)] =>
    eapply derives_trans;
      [ weaken_conjunct (@data_at cs Tsh t v (offset_val 2056 v_table))
          (@data_at_data_at_ cs Tsh t v (offset_val 2056 v_table)) | ]
  end.
  cancel.
Qed.
