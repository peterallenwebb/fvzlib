(** After the loop of [inflate_table]: the marker entry of an incomplete
    code, and the values returned. *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe General.
Require Import Loop Bridge Parts Frame.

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

Set Default Timeout 300.
Lemma the_tail {Espec : OracleKind} : forall R (Qf : ret_assert),
  ok ->
  (RA_normal Qf |-- FF) -> (RA_break Qf |-- FF) -> (RA_continue Qf |-- FF) ->
  semax Delta_table (at_done R)
    (Sreturn (Some (Econst_int (Int.repr 0) tint))) Qf ->
  semax Delta_table (at_break R) the_tail_stmt
    {| RA_normal := FF; RA_break := FF; RA_continue := FF;
       RA_return := RA_return Qf |}.
Proof.
  intros R Qf Hok Pn0 Pb0 Pc0 Hdone.
  pose proof Hok as Hok'. take_ok Hok'.
  unfold at_break_in, the_tail_stmt.
  Intros L D C H sy NX LW U cnt hv t. unfold mid_in.
  Intros.
  rename H0 into HR. rename H1 into Hat. rename H2 into Hlt. rename H3 into HU.
  rename H4 into HNX. rename H5 into HH. rename H6 into HDL. rename H7 into HL.
  assert_PROP (field_compatible (tarray tcode N) [] tab) as FC by entailer!.
  set (t' := if H =? 0 then t
             else Table.set_at (Z.to_nat (NX + H))
                    (Some (64, Z.of_nat (L - D), 0)) t) in *.
  assert (Hlt' : Z.of_nat (length t') = U).
  { unfold t'. destruct (H =? 0); [ exact Hlt | ].
    rewrite length_set_at. exact Hlt. }
  forward_if
    (EX hv' : centry,
     PROPx nil
     (LOCALx (temp _min (zv (2 ^ Z.of_nat C)) ::
              locs L D C H sy (offset_val (4 * NX) tab) LW U)
     (SEPx (seps (data_at Tsh tcode hv' v_here) cnt
              (data_at shc (tarray tcode N) (tabv old t') tab :: nil)))))%assert.
  - (* the code is incomplete: the marker entry *)
    assert (HtE : t' = Table.set_at (Z.to_nat (NX + H))
                         (Some (64, Z.of_nat (L - D), 0)) t).
    { unfold t'. destruct (Z.eqb_spec H 0); [contradiction | reflexivity]. }
    destruct Hat as [Hz | Hat]; [contradiction | ].
    forward. forward. forward.
    rewrite sub_repr.
    replace (Z.of_nat L - Z.of_nat D) with (Z.of_nat (L - D)) by lia.
    rewrite !zext8, !zext16 by lia.
    forward. load_here. forward.
    assert (HlenT : Zlength (tabv old t) = N) by (rewrite Zlength_tabv; exact HN).
    assert (HNXN : 0 <= NX <= N) by lia.
    rewrite (table_split shc N (tabv old t) tab NX FC HNXN HlenT).
    Intros.
    forward. forward. forward.
    assert (HZs : Zlength (sublist NX N (tabv old t)) = N - NX)
      by (rewrite Zlength_sublist by lia; lia).
    assert (Hin : 0 <= H < Zlength (sublist NX N (tabv old t)))
      by (rewrite HZs; lia).
    rewrite !zext8 by lia.
    rewrite !upd_Znth_same by zl.
    cbn [fst snd].
    rewrite !upd_Znth_twice by zl.
    change (zv 64, (nv (L - D), zv 0))
      with (entry_val (64, Z.of_nat (L - D), 0)).
    pose proof (set_step_mem old (64, Z.of_nat (L - D), 0) t N NX (NX + H)
                  HN ltac:(lia) ltac:(lia) ltac:(lia)) as [E1 E2].
    replace (NX + H - NX) with H in E2 by lia.
    assert (E1' : @sublist (reptype tcode) 0 NX (tabv old t')
                  = @sublist (reptype tcode) 0 NX (tabv old t))
      by (rewrite HtE; exact E1).
    assert (E2' : @sublist (reptype tcode) NX N (tabv old t')
                  = @upd_Znth (reptype tcode) H
                      (@sublist (reptype tcode) NX N (tabv old t))
                      (entry_val (64, Z.of_nat (L - D), 0)))
      by (rewrite HtE; exact E2).
    assert (HlenT' : Zlength (tabv old t') = N)
      by (rewrite Zlength_tabv; exact HN).
    Exists (entry_val (64, Z.of_nat (L - D), 0)).
    rewrite (table_split shc N (tabv old t') tab NX FC HNXN HlenT').
    rewrite E1', E2'.
    entailer!.
  - (* the code is complete *)
    forward. Exists hv.
    replace t' with t
      by (unfold t'; destruct (Z.eqb_spec H 0); [reflexivity | contradiction]).
    entailer!.
  - Intros hv'.
    assert_PROP (isptr tab) as Ptab by entailer!.
    forward.
    forward.
    rewrite table_add by (auto; rep_lia).
    forward.
    eapply semax_pre; [ | eapply semax_post; [ | | | | exact Hdone ] ].
    + unfold at_done_in. Exists cnt hv' t'. rewrite Hlt'. entailer!.
    + eapply derives_trans; [ apply andp_left2; exact Pn0 | apply FF_left ].
    + eapply derives_trans; [ apply andp_left2; exact Pb0 | apply FF_left ].
    + eapply derives_trans; [ apply andp_left2; exact Pc0 | apply FF_left ].
    + intros vl. apply ENTAIL_refl.
Qed.
End Fixed.
