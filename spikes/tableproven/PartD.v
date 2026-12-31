(** Piece d of the loop's body: "create new sub-table if needed". *)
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
Lemma part_d_ok {Espec : OracleKind} :
  forall (R : Table.built) (Qf : ret_assert) fuel L1 D C H1 sy NX LW U cnt1 hv t1,
  ok -> room R ->
  (L1 <= 15)%nat -> (D <= 15)%nat -> (C <= 15)%nat -> 0 <= NX ->
  0 <= H1 <= Int.max_unsigned ->
  Z.of_nat (length t1) = U -> U <= N ->
  length cnt1 = 16%nat ->
  Forall (fun c => Z.of_nat c <= 65535) cnt1 ->
  -1 <= LW < 65536 ->
  Safe.safe_to ty root max (Safe.safe ty lens root max fuel)
    sy NX C D LW U t1 H1 cnt1 L1 ->
  (if ((root <? L1)%nat && negb (Z.land H1 (2 ^ Z.of_nat root - 1) =? LW))%bool
   then
     let drop1 := if (D =? 0)%nat then root else D in
     let next1 := NX + 2 ^ Z.of_nat C in
     let curr1 := Table.grow Table.MAXBITS cnt1 max drop1 (L1 - drop1)
                    (2 ^ Z.of_nat (L1 - drop1)) in
     let used1 := U + 2 ^ Z.of_nat curr1 in
     if Table.too_much ty used1 then Table.Not_enough
     else
       let low1 := Z.land H1 (2 ^ Z.of_nat root - 1) in
       let t2 := Table.set_at (Z.to_nat low1)
                   (Some (Z.of_nat curr1, Z.of_nat root, next1))
                   (t1 ++ repeat None (2 ^ curr1)) in
       Table.make fuel ty lens (Table.sorted lens) root max
         {| Table.huff := H1; Table.sym := S sy; Table.len := L1;
            Table.next := next1; Table.curr := curr1; Table.drop := drop1;
            Table.low := low1; Table.used := used1; Table.count := cnt1;
            Table.tbl := t2 |}
   else
     Table.make fuel ty lens (Table.sorted lens) root max
       {| Table.huff := H1; Table.sym := S sy; Table.len := L1;
          Table.next := NX; Table.curr := C; Table.drop := D;
          Table.low := LW; Table.used := U; Table.count := cnt1;
          Table.tbl := t1 |}) = R ->
  R <> Table.Stuck ->
  (RA_normal Qf |-- FF) -> (RA_break Qf |-- FF) ->
  (RA_continue Qf |-- FF) ->
  semax Delta_table (at_ret (R = Table.Not_enough))
    (Sreturn (Some (Econst_int (Int.repr 1) tint))) Qf ->
  semax Delta_table (mid True L1 D C H1 (S sy) NX LW U cnt1 hv t1) part_d
    {| RA_normal := EX s' : Table.state, at_head (inv R fuel s') s';
       RA_break := FF; RA_continue := FF; RA_return := RA_return Qf |}.
Proof.
  intros R Qf fuel L1 D C H1 sy NX LW U cnt1 hv t1 Hok Hroom HL1 HD HC HNX HH1
         Ht1 HU Hcnt Hc16 HLW Hsafe Hgo HR Pn0 Pb0 Pc0 Hret.
  take_ok Hok.
  unfold mid_in, part_d.
  abbreviate_semax.
  unfold Safe.safe_to in Hsafe.
  set (mask := 2 ^ Z.of_nat root - 1) in *.
  set (cond := ((root <? L1)%nat && negb (Z.land H1 mask =? LW))%bool) in *.
  pose proof (pow_le_32768 root Hroot) as Hpr.
  pose proof (land_mask_range H1 (Z.of_nat root) ltac:(lia)) as Hlm.
  fold mask in Hlm.
  forward_if
    (PROPx nil
     (LOCALx (temp _t'10 (bool2val cond) ::
              temp _min (zv (2 ^ Z.of_nat C)) ::
              locs L1 D C H1 (S sy) (offset_val (4 * NX) tab) LW U)
     (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
              (data_at shc (tarray tcode N) (tabv old t1) tab :: nil))))).
  - forward.
    unfold cond. rewrite (proj2 (Nat.ltb_lt root L1) ltac:(lia)). cbn [andb].
    rewrite and_repr, eq_low by lia.
    entailer!.
  - forward.
    unfold cond. rewrite (proj2 (Nat.ltb_ge root L1) ltac:(lia)). cbn [andb].
    entailer!.
  - clearbody cond. destruct cond; cbn [bool2val];
      cbv beta iota zeta in Hgo, Hsafe.
    + (* a sub-table is made *)
      set (drop1 := if (D =? 0)%nat then root else D) in *.
      set (next1 := NX + 2 ^ Z.of_nat C) in *.
      set (curr0 := (L1 - drop1)%nat) in *.
      set (curr1 := Table.grow Table.MAXBITS cnt1 max drop1 curr0
                      (2 ^ Z.of_nat curr0)) in *.
      set (used1 := U + 2 ^ Z.of_nat curr1) in *.
      destruct Hsafe as (Hd1 & Hc1 & Hrest).
      forward_if; [ | discriminate ].
      forward_if
        (PROPx nil
         (LOCALx (temp _t'10 (Vint Int.one) ::
                  temp _min (zv (2 ^ Z.of_nat C)) ::
                  locs L1 drop1 C H1 (S sy) (offset_val (4 * NX) tab) LW U)
         (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
                  (data_at shc (tarray tcode N) (tabv old t1) tab :: nil))))).
      * (* "if first time, transition to sub-tables" *)
        forward.
        assert (D = 0%nat) by lia. subst D.
        entailer!.
      * forward.
        assert (Ed : drop1 = D)
          by (unfold drop1; destruct (Nat.eqb_spec D 0); [lia | reflexivity]).
        rewrite Ed. entailer!.
      * (* "increment past last table" *)
        assert (Hd15 : (drop1 <= 15)%nat)
          by (unfold drop1; destruct (D =? 0)%nat; lia).
        pose proof (pow_le_32768 C HC) as HpC.
        assert_PROP (isptr tab) as Ptab by entailer!.
        assert (Hip : isptr (offset_val (4 * NX) tab)) by auto.
        forward.
        rewrite next_add by (auto; rep_lia). fold next1.
        forward.
        rewrite sub_repr.
        replace (Z.of_nat L1 - Z.of_nat drop1) with (Z.of_nat curr0)
          by (unfold curr0; lia).
        forward; [shift_ok|].
        rewrite shl_pow by (unfold curr0; lia).
        assert (Hc015 : (curr0 <= 15)%nat) by (unfold curr0; lia).
        forward_loop
          (EX k : nat, EX lf : Z,
           PROPx (((k <= 15)%nat /\ (curr0 + k <= 15)%nat
                   /\ 0 < lf <= 2 ^ Z.of_nat (curr0 + k)
                   /\ curr1 = Table.grow (15 - k) cnt1 max drop1 (curr0 + k) lf)
                  :: nil)
           (LOCALx (temp _left (zv lf) :: temp _t'10 (Vint Int.one) ::
                    temp _min (zv (2 ^ Z.of_nat C)) ::
                    locs L1 drop1 (curr0 + k) H1 (S sy)
                      (offset_val (4 * next1) tab) LW U)
           (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
                    (data_at shc (tarray tcode N) (tabv old t1) tab :: nil)))))%assert
          break:
          (PROPx nil
           (LOCALx (temp _t'10 (Vint Int.one) ::
                    temp _min (zv (2 ^ Z.of_nat C)) ::
                    locs L1 drop1 curr1 H1 (S sy)
                      (offset_val (4 * next1) tab) LW U)
           (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
                    (data_at shc (tarray tcode N) (tabv old t1) tab :: nil))))).
        -- Exists 0%nat (2 ^ Z.of_nat curr0).
           rewrite Nat.add_0_r, Nat.sub_0_r.
           entailer!.
        -- Intros k lf. rename H0 into Hk. rename H2 into Hck.
           rename H3 into Hlf. rename H4 into Hg.
           forward_if
             (PROPx ((curr0 + k + drop1 < max)%nat :: nil)
              (LOCALx (temp _left (zv lf) :: temp _t'10 (Vint Int.one) ::
                       temp _min (zv (2 ^ Z.of_nat C)) ::
                       locs L1 drop1 (curr0 + k) H1 (S sy)
                         (offset_val (4 * next1) tab) LW U)
              (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
                       (data_at shc (tarray tcode N) (tabv old t1) tab :: nil))))).
           ++ forward. entailer!.
           ++ assert (Ec1 : curr1 = (curr0 + k)%nat)
                by (rewrite Hg; apply grow_stop; lia).
              forward. rewrite Ec1. entailer!.
           ++ Intros. rename H0 into Hlt.
              set (c' := nth (curr0 + k + drop1) cnt1 0%nat) in *.
              assert (Ec : Znth (Z.of_nat (curr0 + k) + Z.of_nat drop1)
                             (natv cnt1) = nv c').
              { replace (Z.of_nat (curr0 + k) + Z.of_nat drop1)
                  with (Z.of_nat (curr0 + k + drop1)) by lia.
                apply Znth_natv. lia. }
              assert (Hc' : Z.of_nat c' <= 65535)
                by (apply Forall_nth_le; [lia | exact Hc16]).
              pose proof (pow_le_32768 (curr0 + k) Hck) as Hp2.
              assert (Hg' : curr1
                            = (if lf - Z.of_nat c' <=? 0 then (curr0 + k)%nat
                               else Table.grow (14 - k) cnt1 max drop1
                                      (S (curr0 + k)) (2 * (lf - Z.of_nat c')))).
              { rewrite Hg. replace (15 - k)%nat with (S (14 - k)) by lia.
                apply grow_step. exact Hlt. }
              load_by Ec.
              forward. rewrite sub_repr.
              forward_if
                (PROPx ((0 < lf - Z.of_nat c') :: nil)
                 (LOCALx (temp _left (zv (lf - Z.of_nat c')) ::
                          temp _t'10 (Vint Int.one) ::
                          temp _min (zv (2 ^ Z.of_nat C)) ::
                          locs L1 drop1 (curr0 + k) H1 (S sy)
                            (offset_val (4 * next1) tab) LW U)
                 (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
                          (data_at shc (tarray tcode N) (tabv old t1) tab
                           :: nil))))).
              ** (* the codes that are left do not fill a longer table *)
                 assert (Ec1 : curr1 = (curr0 + k)%nat).
                 { rewrite Hg'.
                   destruct (Z.leb_spec (lf - Z.of_nat c') 0); [reflexivity | lia]. }
                 forward. rewrite Ec1. entailer!.
              ** forward. entailer!.
              ** Intros. rename H0 into Hpos.
                 forward. rewrite add_repr.
                 forward. rewrite shl1.
                 Exists (S k) (2 * (lf - Z.of_nat c')).
                 replace (Z.of_nat (curr0 + k) + 1)
                   with (Z.of_nat (curr0 + S k)) by lia.
                 assert (Hg2 : curr1 = Table.grow (15 - S k) cnt1 max drop1
                                         (curr0 + S k) (2 * (lf - Z.of_nat c'))).
                 { rewrite Hg'.
                   destruct (Z.leb_spec (lf - Z.of_nat c') 0); [lia|].
                   rewrite Nat.add_succ_r. reflexivity. }
                 assert (Hp3 : 2 * (lf - Z.of_nat c')
                               <= 2 ^ Z.of_nat (curr0 + S k)).
                 { rewrite Nat.add_succ_r, Nat2Z.inj_succ, Z.pow_succ_r by lia.
                   lia. }
                 entailer!.
        -- (* "check for enough space" *)
           forward; [shift_ok|].
           rewrite shl_pow by lia. rewrite add_repr. fold used1.
           pose proof (pow_le_32768 curr1 Hc1) as Hpc1.
           assert (Hu1 : 0 <= used1 <= 98304) by (unfold used1; lia).
           set (b8 := match ty with Table.LENS => 852 <? used1 | _ => false end).
           forward_if
             (PROPx nil
              (LOCALx (temp _t'8 (bool2val b8) :: temp _t'10 (Vint Int.one) ::
                       temp _min (zv (2 ^ Z.of_nat C)) ::
                       locs L1 drop1 curr1 H1 (S sy)
                         (offset_val (4 * next1) tab) LW used1)
              (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
                       (data_at shc (tarray tcode N) (tabv old t1) tab :: nil))))).
           ++ forward.
              apply code_is_lens in H0.
              assert (Eb : b8 = (852 <? used1)) by (unfold b8; rewrite H0; reflexivity).
              rewrite Eb, zlt_ltb. entailer!.
           ++ forward.
              apply code_not_lens in H0.
              assert (Eb : b8 = false).
              { revert H0. unfold b8. destruct ty; intro A; try reflexivity.
                exfalso. apply A. reflexivity. }
              rewrite Eb. entailer!.
           ++ set (tm := Table.too_much ty used1) in *.
              assert (Etm : b8 = true -> tm = true).
              { unfold b8, tm. destruct ty; intro A; try discriminate. exact A. }
              assert (Etm0 : b8 = false -> ty <> Table.DISTS -> tm = false).
              { unfold b8, tm. destruct ty; intros A B; try reflexivity.
                - exact A.
                - contradiction. }
              clearbody b8.
              forward_if
                (PROPx nil
                 (LOCALx (temp _t'9 (bool2val tm) :: temp _t'10 (Vint Int.one) ::
                          temp _min (zv (2 ^ Z.of_nat C)) ::
                          locs L1 drop1 curr1 H1 (S sy)
                            (offset_val (4 * next1) tab) LW used1)
                 (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
                          (data_at shc (tarray tcode N) (tabv old t1) tab
                           :: nil))))).
              ** forward. rewrite (Etm H0). entailer!.
              ** forward_if
                   (PROPx nil
                    (LOCALx (temp _t'9 (bool2val tm) :: temp _t'10 (Vint Int.one) ::
                             temp _min (zv (2 ^ Z.of_nat C)) ::
                             locs L1 drop1 curr1 H1 (S sy)
                               (offset_val (4 * next1) tab) LW used1)
                    (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
                             (data_at shc (tarray tcode N) (tabv old t1) tab
                              :: nil))))).
                 --- forward. forward.
                     apply code_is_dists in H2.
                     assert (Et : tm = (592 <? used1))
                       by (unfold tm; rewrite H2; reflexivity).
                     rewrite Et, zlt_ltb. entailer!.
                 --- forward.
                     rewrite (Etm0 H0 (code_not_dists _ H2)). entailer!.
              ** (* return 1 where zlib says there is not enough room *)
                 clear Etm Etm0. subst tm.
                 destruct (Table.too_much ty used1) eqn:Htm; cbn [bool2val];
                   try rewrite Htm in Hgo; try rewrite Htm in Hrest;
                   cbv beta iota in Hgo, Hrest.
                 --- forward_if.
                     +++ apply semax_seq with FF; [ | apply semax_ff ].
                         eapply semax_pre;
                           [ | eapply semax_post; [ | | | | exact Hret ] ].
                         *** unfold at_ret_in.
                             Exists cnt1 hv (tabv old t1).
                             entailer!.
                         *** eapply derives_trans;
                               [ apply andp_left2; exact Pn0 | apply FF_left ].
                         *** eapply derives_trans;
                               [ apply andp_left2; exact Pb0 | apply FF_left ].
                         *** eapply derives_trans;
                               [ apply andp_left2; exact Pc0 | apply FF_left ].
                         *** intros vl. apply ENTAIL_refl.
                     +++ discriminate.
                 --- destruct Hrest as [Hlow Hsafe2].
                     set (low1 := Z.land H1 mask) in *.
                     set (s2 := {| Table.huff := H1; Table.sym := S sy;
                                   Table.len := L1; Table.next := next1;
                                   Table.curr := curr1; Table.drop := drop1;
                                   Table.low := low1; Table.used := used1;
                                   Table.count := cnt1;
                                   Table.tbl :=
                                     Table.set_at (Z.to_nat low1)
                                       (Some (Z.of_nat curr1, Z.of_nat root, next1))
                                       (t1 ++ repeat None (2 ^ curr1)) |}) in *.
                     destruct fuel as [|f];
                       [ cbn [Table.make] in Hgo; congruence | ].
                     assert (Hu1N : used1 <= N)
                       by (apply (Hroom f s2 Hsafe2 Hgo); exact Htm).
                     pose proof Hsafe2 as Hs2.
                     rewrite Safe.safe_unfold in Hs2. destruct Hs2 as [Hok2 _].
                     unfold Safe.step_ok, s2 in Hok2.
                     cbn [Table.huff Table.sym Table.len Table.next Table.curr
                          Table.drop Table.low Table.used Table.count Table.tbl]
                       in Hok2.
                     destruct Hok2 as (Hlen2 & _ & _ & _ & HLC2 & _ & _ & _ & _
                                       & HNX2 & HH2 & Hlast2).
                     assert (Hn1N : 0 <= next1 < used1).
                     { pose proof (Z.shiftr_nonneg H1 (Z.of_nat drop1)) as [_ Sn].
                       specialize (Sn HH2).
                       assert (2 ^ Z.of_nat (L1 - drop1) <= 2 ^ Z.of_nat curr1)
                         by (apply Z.pow_le_mono_r; lia).
                       lia. }
                     forward_if; [ discriminate | ].
                     forward.
                     forward. rewrite and_repr.
                     change (Z.land H1 (2 ^ Z.of_nat root - 1)) with low1.
                     assert_PROP (field_compatible (tarray tcode N) [] tab)
                       as FC by entailer!.
                     assert (HZ : Zlength (tabv old t1) = N)
                       by (rewrite Zlength_tabv; exact HN).
                     assert (Hin : 0 <= low1 < Zlength (tabv old t1)) by lia.
                     assert (Hl2 : Z.of_nat (length (t1 ++ repeat None (2 ^ curr1)))
                                   = used1)
                       by (rewrite <- Hlen2, length_set_at; reflexivity).
                     assert (Etab : upd_Znth low1 (tabv old t1)
                                      (entry_val (Z.of_nat curr1, Z.of_nat root, next1))
                                    = tabv old (Table.tbl s2)).
                     { unfold s2. cbn [Table.tbl].
                       rewrite <- (tabv_app_none old t1 (2 ^ curr1)).
                       apply tabv_set_Z; [ lia | ].
                       rewrite Zlength_correct in HN. lia. }
                     forward.
                     forward.
                     forward.
                     forward.
                     forward.
                     forward.
                     { (* the two pointers are into the one table *)
                       entailer!.
                       rewrite sameblock_symm
                         by (apply isptr_offset_val_sameblock; auto).
                       apply prop_right. simpl. auto. }
                     rewrite (code_diff0 N tab next1) by (auto; lia).
                     rewrite link_val by lia.
                     rewrite !zext8 by lia.
                     rewrite !upd_Znth_same by zl.
                     cbn [fst snd].
                     rewrite !upd_Znth_twice by zl.
                     change (zv (Z.of_nat curr1), (zv (Z.of_nat root), zv next1))
                       with (entry_val (Z.of_nat curr1, Z.of_nat root, next1)).
                     match goal with
                     | |- context [data_at shc (tarray tcode N) ?v tab] =>
                         replace v with (tabv old (Table.tbl s2))
                           by (symmetry; exact Etab)
                     end.
                     Exists s2.
                     unfold at_head_in, inv_in, s2.
                     cbn [Table.huff Table.sym Table.len Table.next Table.curr
                          Table.drop Table.low Table.used Table.count Table.tbl].
                     entailer!.
    + (* the table in hand is gone on with *)
      forward_if; [ discriminate | ].
      forward.
      Exists {| Table.huff := H1; Table.sym := S sy; Table.len := L1;
                Table.next := NX; Table.curr := C; Table.drop := D;
                Table.low := LW; Table.used := U; Table.count := cnt1;
                Table.tbl := t1 |}.
      unfold at_head_in, inv_in.
      cbn [Table.huff Table.sym Table.len Table.next Table.curr Table.drop
           Table.low Table.used Table.count Table.tbl].
      entailer!.
Qed.
End Fixed.
