(** From the sorted symbols to the return: the set-up for the kind of
    code, the first check of the room, the loop, and what follows it. *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe General.
Require Import Loop Bridge Parts Frame PartA PartB PartC PartD Body Tail.

Section Fixed.
Variable E : env.
Abbreviation ty := (e_ty E).
Abbreviation lens := (e_lens E).
Abbreviation root := (e_root E).
Abbreviation max := (e_max E).
Abbreviation lensp := (e_lensp E).
Abbreviation shl := (e_shl E).
Abbreviation table := (e_table E).
Abbreviation sht := (e_sht E).
Abbreviation tab := (e_tab E).
Abbreviation shc := (e_shc E).
Abbreviation N := (e_N E).
Abbreviation old := (e_old E).
Abbreviation bits := (e_bits E).
Abbreviation shb := (e_shb E).
Abbreviation bitsv := (e_bitsv E).
Abbreviation work := (e_work E).
Abbreviation shw := (e_shw E).
Abbreviation wn := (e_wn E).
Abbreviation rest := (e_rest E).
Abbreviation basep := (e_basep E).
Abbreviation extrap := (e_extrap E).
Abbreviation shr := (e_shr E).
Abbreviation v_offs := (e_v_offs E).
Abbreviation v_count := (e_v_count E).
Abbreviation v_here := (e_v_here E).
Abbreviation tables_sep := (tables_sep_of E).
Abbreviation locs L D C H sy NXp LW U :=
  (temp _len (nv L) :: temp _drop (nv D) :: temp _curr (nv C) ::
   temp _huff (zv H) :: temp _sym (nv sy) :: temp _next NXp ::
   temp _low (zv LW) :: temp _used (zv U) ::
   temp _mask (zv (2 ^ Z.of_nat root - 1)) ::
   temp _root (nv root) :: temp _max (nv max) ::
   temp _match (nv (Table.match_of ty)) ::
   temp _base basep :: temp _extra extrap ::
   lvar _offs (tarray tushort 16) v_offs ::
   lvar _count (tarray tushort 16) v_count ::
   lvar _here tcode v_here ::
   temp _type (zv (code_of ty)) :: temp _lens lensp ::
   temp _codes (zv (Zlength lens)) :: temp _table table ::
   temp _bits bits :: temp _work work :: nil).
Abbreviation seps HERE cnt tabs :=
  (data_at_ Tsh (tarray tushort 16) v_offs ::
   data_at Tsh (tarray tushort 16) (natv cnt) v_count ::
   HERE ::
   data_at shl (tarray tushort (Zlength lens)) (natv lens) lensp ::
   data_at shw (tarray tushort wn) (natv (Table.sorted lens) ++ rest) work ::
   data_at sht (tptr tcode) tab table ::
   data_at shb tuint bitsv bits ::
   tables_sep :: tabs).
Abbreviation at_head := (at_head_in E).
Abbreviation mid := (mid_in E).
Abbreviation ok := (ok_in E).
Abbreviation inv := (inv_in E).
Abbreviation room := (room_in E).
Abbreviation at_ret := (at_ret_in E).
Abbreviation at_break := (at_break_in E).
Abbreviation at_done := (at_done_in E).

Variable gv : globals.

(** After the symbols are sorted: the shortest and longest lengths and the
    root are known, the counts are the model's, and nothing is yet
    written in the table. *)
Definition at_sorted (mn : nat) (cnt0 : list nat) : environ -> mpred :=
  PROPx nil
  (LOCALx (temp _min (nv mn) :: temp _max (nv max) :: temp _root (nv root) ::
           temp _match (zv 0) :: temp _base nullval :: temp _extra nullval ::
           gvars gv ::
           lvar _offs (tarray tushort 16) v_offs ::
           lvar _count (tarray tushort 16) v_count ::
           lvar _here tcode v_here ::
           temp _type (zv (code_of ty)) :: temp _lens lensp ::
           temp _codes (zv (Zlength lens)) :: temp _table table ::
           temp _bits bits :: temp _work work :: nil)
  (SEPx (seps (data_at_ Tsh tcode v_here) cnt0
           (data_at shc (tarray tcode N) old tab :: nil)))).


(** After the choice: [match], [base] and [extra] are the kind's. *)
Definition at_set (mn : nat) (cnt0 : list nat) : environ -> mpred :=
  PROPx nil
     (LOCALx (temp _match (nv (Table.match_of ty)) ::
              temp _base basep :: temp _extra extrap ::
              temp _min (nv mn) :: temp _max (nv max) :: temp _root (nv root) ::
              lvar _offs (tarray tushort 16) v_offs ::
              lvar _count (tarray tushort 16) v_count ::
              lvar _here tcode v_here ::
              temp _type (zv (code_of ty)) :: temp _lens lensp ::
              temp _codes (zv (Zlength lens)) :: temp _table table ::
              temp _bits bits :: temp _work work :: nil)
     (SEPx (seps (data_at_ Tsh tcode v_here) cnt0
              (data_at shc (tarray tcode N) old tab :: nil)))).

Definition kinds : Prop :=
  (ty = Table.CODES -> basep = nullval /\ extrap = nullval)
  /\ (ty = Table.LENS -> basep = gv _lbase /\ extrap = gv _lext)
  /\ (ty = Table.DISTS -> basep = gv _dbase /\ extrap = gv _dext).

Set Default Timeout 300.

Ltac the_case tac_code :=
  match goal with A : code_of ty = _ |- _ =>
    apply tac_code in A; rename A into Hty end.

(** The choice as zlib has it.  Not for distances: that case runs off
    the end of the [switch]. *)
Lemma switch_ok {Espec : OracleKind} : forall mn cnt0,
  kinds -> ty <> Table.DISTS ->
  semax Delta_table (at_sorted mn cnt0) the_switch
    {| RA_normal := at_set mn cnt0; RA_break := FF; RA_continue := FF;
       RA_return := fun _ => FF |}.
Proof.
  intros mn cnt0 (Hcodes & Hlens & Hdists) Hnd.
  unfold at_sorted, at_set, the_switch.
  assert (Hrep : repable_signed (code_of ty))
    by (pose proof (code_range ty); rep_lia).
  forward_if.
  - the_case code_is_codes. destruct (Hcodes Hty) as [Eb Ee].
    forward. forward.
    replace (Table.match_of ty) with 20%nat by (rewrite Hty; reflexivity).
    rewrite Eb, Ee. entailer!.
  - the_case code_1_lens. destruct (Hlens Hty) as [Eb Ee].
    forward. forward. forward. forward.
    replace (Table.match_of ty) with 257%nat by (rewrite Hty; reflexivity).
    rewrite Eb, Ee. entailer!.
  - the_case code_2_dists. contradiction.
  - exfalso. pose proof (code_range ty).
    rewrite !Int.unsigned_repr in * by rep_lia. lia.
Qed.

(** The choice with a [break] at the end of its last case, for each kind. *)
Lemma switch_ended_ok {Espec : OracleKind} : forall mn cnt0,
  kinds ->
  semax Delta_table (at_sorted mn cnt0) the_switch_ended
    {| RA_normal := at_set mn cnt0; RA_break := FF; RA_continue := FF;
       RA_return := fun _ => FF |}.
Proof.
  intros mn cnt0 (Hcodes & Hlens & Hdists).
  unfold at_sorted, at_set, the_switch_ended.
  assert (Hrep : repable_signed (code_of ty))
    by (pose proof (code_range ty); rep_lia).
  forward_if.
  - the_case code_is_codes. destruct (Hcodes Hty) as [Eb Ee].
    forward. forward.
    replace (Table.match_of ty) with 20%nat by (rewrite Hty; reflexivity).
    rewrite Eb, Ee. entailer!.
  - the_case code_1_lens. destruct (Hlens Hty) as [Eb Ee].
    forward. forward. forward. forward.
    replace (Table.match_of ty) with 257%nat by (rewrite Hty; reflexivity).
    rewrite Eb, Ee. entailer!.
  - the_case code_2_dists. destruct (Hdists Hty) as [Eb Ee].
    forward. forward. forward.
    replace (Table.match_of ty) with 0%nat by (rewrite Hty; reflexivity).
    rewrite Eb, Ee. entailer!.
  - exfalso. pose proof (code_range ty).
    rewrite !Int.unsigned_repr in * by rep_lia. lia.
Qed.

Lemma from_set {Espec : OracleKind} :
  forall R (Qf : ret_assert) mn cnt0 fuel0,
  ok -> room R -> R <> Table.Stuck ->
  (mn <= 15)%nat ->
  Forall (fun c => Z.of_nat c <= 65535) cnt0 ->
  let s0 := {| Table.huff := 0; Table.sym := 0; Table.len := mn;
               Table.next := 0; Table.curr := root; Table.drop := 0;
               Table.low := -1; Table.used := 2 ^ Z.of_nat root;
               Table.count := cnt0;
               Table.tbl := repeat None (2 ^ root) |} in
  R = (if Table.too_much ty (2 ^ Z.of_nat root) then Table.Not_enough
       else Table.make fuel0 ty lens (Table.sorted lens) root max s0) ->
  (Table.too_much ty (2 ^ Z.of_nat root) = false ->
   Safe.safe ty lens root max fuel0 s0) ->
  (RA_normal Qf |-- FF) -> (RA_break Qf |-- FF) -> (RA_continue Qf |-- FF) ->
  semax Delta_table (at_ret (R = Table.Not_enough))
    (Sreturn (Some (Econst_int (Int.repr 1) tint))) Qf ->
  semax Delta_table (at_done R)
    (Sreturn (Some (Econst_int (Int.repr 0) tint))) Qf ->
  semax Delta_table (at_set mn cnt0)
    (set_rest (Ssequence main_loop the_tail_stmt))
    {| RA_normal := FF; RA_break := FF; RA_continue := FF;
       RA_return := RA_return Qf |}.
Proof.
  intros R Qf mn cnt0 fuel0 Hok Hroom HR Hmn Hc16 s0 Rdef Hsafe0
         Pn0 Pb0 Pc0 Hret Hdone.
  pose proof Hok as Hok'. take_ok Hok'.
  unfold at_set, set_rest.
  assert_PROP (isptr tab) as Ptab by entailer!.
  set (used0 := 2 ^ Z.of_nat root) in *.
  assert (Hu0 : 0 < used0 <= 32768)
    by (unfold used0; apply pow_le_32768; exact Hroot).
  forward. forward. forward. forward. forward. forward. forward.
  forward; [ shift_ok | ].
  rewrite shl_pow by lia. fold used0.
  forward.
  rewrite sub_repr.
  change (Int.neg (Int.repr 1)) with (Int.repr (-1)).
  (* "check available table space" *)
  set (tm := Table.too_much ty used0) in *.
  set (b5 := match ty with Table.LENS => 852 <? used0 | _ => false end).
  forward_if
    (PROPx nil
       (LOCALx (temp _t'5 (bool2val b5) ::
                temp _min (nv mn) ::
                locs mn 0%nat root 0 0%nat tab (-1) used0)
       (SEPx (seps (data_at_ Tsh tcode v_here) cnt0
                (data_at shc (tarray tcode N) old tab :: nil))))).
  - forward.
    match goal with A : Int.repr (code_of ty) = Int.repr 1 |- _ =>
      apply code_is_lens in A; rename A into Hty end.
    assert (Eb : b5 = (852 <? used0)) by (unfold b5; rewrite Hty; reflexivity).
    rewrite Eb, zlt_ltb. entailer!.
  - forward.
    match goal with A : Int.repr (code_of ty) <> Int.repr 1 |- _ =>
      apply code_not_lens in A; rename A into Hty end.
    assert (Eb : b5 = false).
    { revert Hty. unfold b5. destruct ty; intro A; try reflexivity.
      exfalso. apply A. reflexivity. }
    rewrite Eb. entailer!.
  - assert (Etm : b5 = true -> tm = true).
    { unfold b5, tm. destruct ty; intro A; try discriminate. exact A. }
    assert (Etm0 : b5 = false -> ty <> Table.DISTS -> tm = false).
    { unfold b5, tm. destruct ty; intros A B; try reflexivity.
      - exact A.
      - contradiction. }
    clearbody b5.
    forward_if
      (PROPx nil
       (LOCALx (temp _t'6 (bool2val tm) ::
                temp _min (nv mn) ::
                locs mn 0%nat root 0 0%nat tab (-1) used0)
       (SEPx (seps (data_at_ Tsh tcode v_here) cnt0
                (data_at shc (tarray tcode N) old tab :: nil))))).
    + forward.
      match goal with A : b5 = true |- _ => rewrite (Etm A) end. entailer!.
    + forward_if
        (PROPx nil
       (LOCALx (temp _t'6 (bool2val tm) ::
                temp _min (nv mn) ::
                locs mn 0%nat root 0 0%nat tab (-1) used0)
       (SEPx (seps (data_at_ Tsh tcode v_here) cnt0
                (data_at shc (tarray tcode N) old tab :: nil))))).
      * forward. forward.
        match goal with A : Int.repr (code_of ty) = Int.repr 2 |- _ =>
          apply code_is_dists in A; rename A into Hty end.
        assert (Et : tm = (592 <? used0)) by (unfold tm; rewrite Hty; reflexivity).
        rewrite Et, zlt_ltb. entailer!.
      * forward.
        match goal with
          A : b5 = false, B : Int.repr (code_of ty) <> Int.repr 2 |- _ =>
            rewrite (Etm0 A (code_not_dists _ B)) end.
        entailer!.
    + clear Etm Etm0. subst tm.
      destruct (Table.too_much ty used0) eqn:Htm; cbn [bool2val].
      * (* zlib returns 1: the root table alone is too large *)
        forward_if; [ | discriminate ].
        apply semax_seq with FF; [ | apply semax_ff ].
        eapply semax_pre; [ | eapply semax_post; [ | | | | exact Hret ] ].
        -- unfold at_ret_in. rewrite (data_at__eq Tsh tcode v_here).
           Exists cnt0 (default_val tcode) old. entailer!.
        -- eapply derives_trans; [ apply andp_left2; exact Pn0 | apply FF_left ].
        -- eapply derives_trans; [ apply andp_left2; exact Pb0 | apply FF_left ].
        -- eapply derives_trans; [ apply andp_left2; exact Pc0 | apply FF_left ].
        -- intros vl. apply ENTAIL_refl.
      * forward_if; [ discriminate | ].
        pose proof (Hsafe0 eq_refl) as Hs.
        destruct fuel0 as [|f]; [ exfalso; apply HR; rewrite Rdef; reflexivity | ].
        assert (HU0 : used0 <= N)
          by (apply (Hroom f s0 Hs (eq_sym Rdef)); exact Htm).
        assert (Hinv : inv R (S f) s0).
        { unfold inv_in.
          split; [ exact Hs | ]. split; [ symmetry; exact Rdef | ].
          split; [ exact HU0 | ]. split; [ exact Hc16 | cbn; lia ]. }
        unfold MORE_COMMANDS, abbreviate.
        apply semax_seq with (at_break R).
        -- unfold POSTCONDITION, abbreviate.
           eapply semax_pre;
             [ | eapply semax_post;
                 [ | | | | apply (the_loop E R Qf Hok Hroom HR Pn0 Pb0 Pc0 Hret) ] ].
           ++ Exists (S f) s0. unfold at_head_in. subst s0.
              cbn [Table.huff Table.sym Table.len Table.next Table.curr
                   Table.drop Table.low Table.used Table.count Table.tbl].
              change (4 * 0) with 0.
              rewrite isptr_offset_val_zero by exact Ptab.
              rewrite tabv_none.
              entailer!.
           ++ cbn [RA_normal overridePost]. apply andp_left2. apply derives_refl.
           ++ cbn [RA_break overridePost]. apply andp_left2. apply FF_left.
           ++ cbn [RA_continue overridePost]. apply andp_left2. apply FF_left.
           ++ intros vl. cbn [RA_return overridePost]. apply ENTAIL_refl.
        -- unfold POSTCONDITION, abbreviate.
           apply (the_tail E R Qf Hok Pn0 Pb0 Pc0 Hdone).
Qed.

(** From the sorted symbols to the return, for codes of code lengths and
    for literals and lengths, on zlib's function as it is. *)
Lemma from_sorted {Espec : OracleKind} :
  forall R (Qf : ret_assert) mn cnt0 fuel0,
  ok -> room R -> R <> Table.Stuck ->
  (mn <= 15)%nat ->
  Forall (fun c => Z.of_nat c <= 65535) cnt0 ->
  let s0 := {| Table.huff := 0; Table.sym := 0; Table.len := mn;
               Table.next := 0; Table.curr := root; Table.drop := 0;
               Table.low := -1; Table.used := 2 ^ Z.of_nat root;
               Table.count := cnt0;
               Table.tbl := repeat None (2 ^ root) |} in
  R = (if Table.too_much ty (2 ^ Z.of_nat root) then Table.Not_enough
       else Table.make fuel0 ty lens (Table.sorted lens) root max s0) ->
  (Table.too_much ty (2 ^ Z.of_nat root) = false ->
   Safe.safe ty lens root max fuel0 s0) ->
  kinds -> ty <> Table.DISTS ->
  (RA_normal Qf |-- FF) -> (RA_break Qf |-- FF) -> (RA_continue Qf |-- FF) ->
  semax Delta_table (at_ret (R = Table.Not_enough))
    (Sreturn (Some (Econst_int (Int.repr 1) tint))) Qf ->
  semax Delta_table (at_done R)
    (Sreturn (Some (Econst_int (Int.repr 0) tint))) Qf ->
  semax Delta_table (at_sorted mn cnt0)
    (set_up (Ssequence main_loop the_tail_stmt))
    {| RA_normal := FF; RA_break := FF; RA_continue := FF;
       RA_return := RA_return Qf |}.
Proof.
  intros R Qf mn cnt0 fuel0 Hok Hroom HR Hmn Hc16 s0 Rdef Hsafe0 Hk Hnd
         Pn0 Pb0 Pc0 Hret Hdone.
  rewrite set_up_is.
  apply semax_seq with (at_set mn cnt0).
  - eapply semax_post; [ | | | | apply (switch_ok mn cnt0 Hk Hnd) ].
    + cbn [RA_normal overridePost]. apply andp_left2. apply derives_refl.
    + cbn [RA_break overridePost]. apply andp_left2. apply FF_left.
    + cbn [RA_continue overridePost]. apply andp_left2. apply FF_left.
    + intros vl. cbn [RA_return overridePost]. apply andp_left2. apply FF_left.
  - apply (from_set R Qf mn cnt0 fuel0 Hok Hroom HR Hmn Hc16 Rdef Hsafe0
             Pn0 Pb0 Pc0 Hret Hdone).
Qed.
End Fixed.
