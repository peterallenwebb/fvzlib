(** Piece b of the loop's body: "backwards increment the len-bit code
    huff". *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe.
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

Set Default Timeout 120.
Lemma part_b_ok {Espec : OracleKind} :
  forall L D C H sy NX LW U cnt hv t more Pn Pb Pc Pr,
  ok ->
  (1 <= L <= 15)%nat -> 0 <= H <= Int.max_unsigned ->
  semax Delta_table
    (mid True L D C (Table.back_increment L H) sy NX LW U cnt hv t)
    more
    {| RA_normal := Pn; RA_break := Pb; RA_continue := Pc; RA_return := Pr |} ->
  semax Delta_table (mid True L D C H sy NX LW U cnt hv t) (part_b more)
    {| RA_normal := Pn; RA_break := Pb; RA_continue := Pc; RA_return := Pr |}.
Proof.
  intros L D C H sy NX LW U cnt hv t more Pn Pb Pc Pr Hok HL HH Hmore.
  take_ok Hok.
  unfold mid_in, part_b.
  abbreviate_semax.
  forward; [shift_ok|].
  rewrite sub_repr, shl_pow by lia.
  forward_loop
    (EX j : nat,
     PROPx (((j <= L)%nat /\ Table.back_increment L H = Table.back_increment j H)
            :: nil)
     (LOCALx (temp _incr (zv (incr_of j)) ::
              temp _min (zv (2 ^ Z.of_nat C)) ::
              locs L D C H sy (offset_val (4 * NX) tab) LW U)
     (SEPx (seps (data_at Tsh tcode hv v_here) cnt
              (data_at shc (tarray tcode N) (tabv old t) tab :: nil)))))%assert
    break:
    (EX j : nat,
     PROPx (((j <= L)%nat /\ Table.back_increment L H = Table.back_increment j H
             /\ Z.land H (incr_of j) = 0)
            :: nil)
     (LOCALx (temp _incr (zv (incr_of j)) ::
              temp _min (zv (2 ^ Z.of_nat C)) ::
              locs L D C H sy (offset_val (4 * NX) tab) LW U)
     (SEPx (seps (data_at Tsh tcode hv v_here) cnt
              (data_at shc (tarray tcode N) (tabv old t) tab :: nil)))))%assert.
  - Exists L. entailer!.
    destruct L as [|L']; [lia|]. cbn [incr_of].
    do 2 f_equal. f_equal. lia.
  - Intros j. rename H0 into Hj. rename H1 into Hb.
    pose proof (incr_of_range j ltac:(lia)) as Hir.
    forward_if
      (PROPx ((Z.land H (incr_of j) <> 0) :: nil)
       (LOCALx (temp _incr (zv (incr_of j)) ::
                temp _min (zv (2 ^ Z.of_nat C)) ::
                locs L D C H sy (offset_val (4 * NX) tab) LW U)
       (SEPx (seps (data_at Tsh tcode hv v_here) cnt
                (data_at shc (tarray tcode N) (tabv old t) tab :: nil))))).
    + (* the bit is set: go on down *)
      assert (Z.land H (incr_of j) <> 0)
        by (intro A; apply H0; apply land_incr_zero; [lia | exact A]).
      forward. entailer!.
    + (* the bit is clear: leave *)
      apply land_incr_zero in H0; [ | lia ].
      forward. Exists j. entailer!.
    + Intros. rename H0 into Hset.
      destruct j as [|j']; [ cbn [incr_of] in Hset; rewrite Z.land_0_r in Hset; lia | ].
      forward.
      Exists j'. entailer!. split.
      * rewrite Hb. cbn [Table.back_increment].
        rewrite bit_of_land. cbn [incr_of] in Hset.
        destruct (Z.eqb_spec (Z.land H (2 ^ Z.of_nat j')) 0); [contradiction | reflexivity].
      * pose proof (incr_of_range (S j') ltac:(lia)).
        rewrite shru_repr by rep_lia. rewrite incr_of_half. reflexivity.
  - Intros j. rename H0 into Hj. rename H1 into Hb. rename H2 into Hclr.
    pose proof (incr_of_range j ltac:(lia)) as Hir.
    forward_if
      (PROPx nil
       (LOCALx (temp _min (zv (2 ^ Z.of_nat C)) ::
                locs L D C (Table.back_increment L H) sy
                  (offset_val (4 * NX) tab) LW U)
       (SEPx (seps (data_at Tsh tcode hv v_here) cnt
                (data_at shc (tarray tcode N) (tabv old t) tab :: nil))))).
    + (* a clear bit was found: set it, and clear those below *)
      destruct j as [|j']; [ cbn [incr_of] in *; congruence | ].
      cbn [incr_of] in *.
      forward. forward.
      entailer!.
      rewrite Hb. cbn [Table.back_increment].
      rewrite bit_of_land, Hclr. cbn [Z.eqb negb].
      reflexivity.
    + (* every bit was set: the code wraps to nought *)
      destruct j as [|j'];
        [ | cbn [incr_of] in *; pose proof (pow_le_16384 j' ltac:(lia)); lia ].
      forward. entailer!. rewrite Hb. reflexivity.
    + eapply semax_pre; [ | exact Hmore ].
      unfold mid_in. entailer!.
Qed.
End Fixed.
