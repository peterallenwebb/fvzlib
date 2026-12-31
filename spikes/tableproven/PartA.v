(** Piece a of the loop's body: make the entry for the symbol, and write
    it in each of its places. *)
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
Lemma part_a_ok {Espec : OracleKind} : forall s more Pn Pb Pc Pr,
  ok ->
  Safe.step_ok ty lens s ->
  Table.used s <= N ->
  semax Delta_table
    (mid True (Table.len s) (Table.drop s) (Table.curr s) (Table.huff s)
       (Table.sym s) (Table.next s) (Table.low s) (Table.used s)
       (Table.count s)
       (entry_val (Table.entry_for ty (nth (Table.sym s) (Table.sorted lens) 0%nat)
                     (Z.of_nat (Table.len s - Table.drop s))))
       (Table.fill (2 ^ (Table.curr s - (Table.len s - Table.drop s)))
          (Table.next s + Z.shiftr (Table.huff s) (Z.of_nat (Table.drop s)))
          (2 ^ Z.of_nat (Table.len s - Table.drop s))
          (Table.entry_for ty (nth (Table.sym s) (Table.sorted lens) 0%nat)
             (Z.of_nat (Table.len s - Table.drop s)))
          (Table.tbl s)))
    more
    {| RA_normal := Pn; RA_break := Pb; RA_continue := Pc; RA_return := Pr |} ->
  semax Delta_table (at_head True s) (part_a more)
    {| RA_normal := Pn; RA_break := Pb; RA_continue := Pc; RA_return := Pr |}.
Proof.
  intros s more Pn Pb Pc Pr Hok Hstep HU Hmore.
  take_ok Hok.
  destruct s as [H sy L NX C D LW U cnt t].
  cbn [Table.used] in HU.
  unfold Safe.step_ok in Hstep.
  cbn [Table.huff Table.sym Table.len Table.next Table.curr Table.drop
       Table.low Table.used Table.count Table.tbl] in Hstep, Hmore.
  destruct Hstep as (Ht & Hsy & Hw & HDL & HLC & HL & HC & Hcnt & Hc1 & HNX & HH & Hlast).
  unfold at_head_in, part_a.
  cbn [Table.huff Table.sym Table.len Table.next Table.curr Table.drop
       Table.low Table.used Table.count Table.tbl].
  abbreviate_semax.
  set (w := nth sy (Table.sorted lens) 0%nat) in *.
  assert (Ew : Znth (Z.of_nat sy) (natv (Table.sorted lens) ++ rest) = nv w)
    by (apply Znth_natv_app; exact Hsy).
  assert (Hsyw : 0 <= Z.of_nat sy < wn).
  { rewrite <- Hwn, Zlength_app, Zlength_natv, Zlength_correct.
    pose proof (Zlength_nonneg rest). lia. }
  assert (Hw288 : (w < 288)%nat)
    by (revert Hw; unfold Safe.syms; destruct ty; lia).
  rewrite (data_at__eq Tsh tcode v_here).
  change (default_val tcode) with ((Vundef, (Vundef, Vundef)) : centry).
  assert (Hm257 : (Table.match_of ty <= 257)%nat) by (destruct ty; cbn; lia).
  assert (Hbits : Z.of_nat L - Z.of_nat D = Z.of_nat (L - D)) by lia.
  forward. forward.
  rewrite ?sub_repr, ?Hbits, zext8, zext8 by lia.
  load_work.
  set (e := Table.entry_for ty w (Z.of_nat (L - D))).
  forward_if
    (PROPx nil
     (LOCALx (locs L D C H sy (offset_val (4 * NX) tab) LW U)
     (SEPx (seps (data_at Tsh tcode (entry_val e) v_here) cnt
              (data_at shc (tarray tcode N) (tabv old t) tab :: nil))))).
  - (* a symbol below match: itself *)
    forward. load_work. forward.
    assert (Ee : e = (0, Z.of_nat (L - D), Z.of_nat w)).
    { unfold e, Table.entry_for.
      destruct (Nat.ltb_spec (w + 1) (Table.match_of ty)); [reflexivity | lia]. }
    rewrite Ee. unfold entry_val.
    rewrite zext8, zext8, zext16 by lia.
    entailer!.
  - (* a symbol at match or above, or the one below match *)
    load_work.
    forward_if.
    + (* at match or above: from the tables of extra bits and base values *)
      assert (Hge : (Table.match_of ty <= w)%nat) by lia.
      pose proof (Safe.within_tables ty w Hw Hge) as [Hxe Hxb].
      assert (Hi : 0 <= Z.of_nat w - Z.of_nat (Table.match_of ty)
                   < Zlength (Table.extra_of ty))
        by (rewrite Zlength_correct; lia).
      assert (Hib : 0 <= Z.of_nat w - Z.of_nat (Table.match_of ty)
                    < Zlength (Table.base_of ty))
        by (rewrite Zlength_correct; lia).
      pose proof (tables_range ty _ Hi) as [R1 R2].
      assert (Ee : e = (Znth (Z.of_nat w - Z.of_nat (Table.match_of ty))
                          (Table.extra_of ty), Z.of_nat (L - D),
                        Znth (Z.of_nat w - Z.of_nat (Table.match_of ty))
                          (Table.base_of ty))).
      { unfold e, Table.entry_for.
        destruct (Nat.ltb_spec (w + 1) (Table.match_of ty)); [lia|].
        destruct (Nat.leb_spec (Table.match_of ty) w); [|lia].
        rewrite !nth_as_Znth by assumption.
        rewrite Nat2Z.inj_sub by assumption. reflexivity. }
      assert (Hty : ty <> Table.CODES)
        by (intro Ety; rewrite Ety in Hw, Hge;
            change (Safe.syms Table.CODES) with 19%nat in Hw;
            change (Table.match_of Table.CODES) with 20%nat in Hge; lia).
      rewrite (tables_sep_unfold E Hty). Intros.
        (load_work;
         forward;
         [ entailer!;
           change (@Znth val Vundef) with (@Znth val Inhabitant_val);
           rewrite Znth_zsv by lia; simpl;
           rewrite Int.unsigned_repr by rep_lia; rep_lia | ];
         change (@Znth val Vundef) with (@Znth val Inhabitant_val);
         rewrite Znth_zsv by lia;
         forward;
         load_work;
         forward;
         [ entailer!;
           change (@Znth val Vundef) with (@Znth val Inhabitant_val);
           rewrite Znth_zsv by lia; simpl;
           rewrite Int.unsigned_repr by rep_lia; rep_lia | ];
         change (@Znth val Vundef) with (@Znth val Inhabitant_val);
         rewrite Znth_zsv by lia;
         forward;
         rewrite Ee; unfold entry_val;
         rewrite zext8, zext8, zext16 by lia;
         rewrite (tables_sep_unfold E Hty);
         entailer!).
    + (* the symbol just below match: the end of a block *)
      forward. forward.
      assert (Ee : e = (96, Z.of_nat (L - D), 0)).
      { unfold e, Table.entry_for.
        destruct (Nat.ltb_spec (w + 1) (Table.match_of ty)); [lia|].
        destruct (Nat.leb_spec (Table.match_of ty) w); [lia | reflexivity]. }
      rewrite Ee. unfold entry_val.
      change (Int.add (Int.repr 32) (Int.repr 64)) with (Int.repr 96).
      rewrite zext8, zext8, zext16 by lia.
      entailer!.
  - forward; [shift_ok|]. rewrite sub_repr, Hbits, shl_pow by lia.
    forward; [shift_ok|]. rewrite shl_pow by lia.
    forward.
    (* replicate for those indices with low len bits equal to huff *)
    assert (He : entry_fits e) by (apply entry_for_fits; [exact Hw | lia]).
    subst e.
    destruct (Table.entry_for ty w (Z.of_nat (L - D)))
      as [[eop ebits] evalue] eqn:Ee.
    destruct He as (Hop & Hbt & Hvl). unfold entry_val in Hmore |- *.
    set (e := (eop, ebits, evalue)) in *.
    set (incr := 2 ^ Z.of_nat (L - D)) in *.
    set (n := (2 ^ (C - (L - D)))%nat) in *.
    set (at_ := NX + Z.shiftr H (Z.of_nat D)) in *.
    assert_PROP (field_compatible (tarray tcode N) [] tab) as FC by entailer!.
    assert (Hlen : Zlength (tabv old t) = N) by (rewrite Zlength_tabv; exact HN).
    set (hd := Z.shiftr H (Z.of_nat D)) in *.
    assert (Hhd : 0 <= hd) by (apply Z.shiftr_nonneg; exact HH).
    assert (Hn : Z.of_nat n * incr = 2 ^ Z.of_nat C) by (apply pow_split; lia).
    assert (Hn1 : (1 <= n)%nat) by apply pow_nat_pos.
    assert (Hincr : 1 <= incr) by (unfold incr; lia).
    assert (Hinc2 : incr <= 2 ^ Z.of_nat C) by nia.
    assert (HNXN : 0 <= NX <= N) by (unfold at_ in Hlast; lia).
    assert (HHmax : 0 <= H <= Int.max_unsigned).
    { split; [exact HH|].
      assert (H < N * 2 ^ Z.of_nat D)
        by (apply shiftr_small; [exact HH | lia | fold hd; unfold at_ in Hlast; lia]).
      assert (2 ^ Z.of_nat D <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
      change (2 ^ 15) with 32768 in *.
      assert (N * 2 ^ Z.of_nat D <= 65536 * 32768)
        by (apply Z.mul_le_mono_nonneg; lia).
      rep_lia. }
    set (Tk := fun k : Z =>
           Table.fill (Z.to_nat (Z.of_nat n - k)) (at_ + k * incr) incr e t).
    rewrite (table_split shc N (tabv old t) tab NX FC HNXN Hlen).
    Intros.
    forward_loop
      (EX k : Z,
       PROPx ((1 <= k <= Z.of_nat n) :: nil)
       (LOCALx (temp _fill (zv (k * incr)) :: temp _incr (zv incr) ::
                temp _min (zv (2 ^ Z.of_nat C)) ::
                locs L D C H sy (offset_val (4 * NX) tab) LW U)
       (SEPx (seps (data_at Tsh tcode (zv eop, (zv ebits, zv evalue)) v_here)
                cnt
                (data_at shc (tarray tcode NX)
                   (sublist 0 NX (tabv old (Tk k))) tab ::
                 data_at shc (tarray tcode (N - NX))
                   (sublist NX N (tabv old (Tk k)))
                   (offset_val (4 * NX) tab) :: nil)))))%assert
      continue:
      (EX k : Z,
       PROPx ((0 <= k < Z.of_nat n) :: nil)
       (LOCALx (temp _fill (zv (k * incr)) :: temp _incr (zv incr) ::
                temp _min (zv (2 ^ Z.of_nat C)) ::
                locs L D C H sy (offset_val (4 * NX) tab) LW U)
       (SEPx (seps (data_at Tsh tcode (zv eop, (zv ebits, zv evalue)) v_here)
                cnt
                (data_at shc (tarray tcode NX)
                   (sublist 0 NX (tabv old (Tk k))) tab ::
                 data_at shc (tarray tcode (N - NX))
                   (sublist NX N (tabv old (Tk k)))
                   (offset_val (4 * NX) tab) :: nil)))))%assert
      break:
      (PROPx nil
       (LOCALx (temp _min (zv (2 ^ Z.of_nat C)) ::
                locs L D C H sy (offset_val (4 * NX) tab) LW U)
       (SEPx (seps (data_at Tsh tcode (zv eop, (zv ebits, zv evalue)) v_here)
                cnt
                (data_at shc (tarray tcode N)
                   (tabv old (Table.fill n at_ incr e t)) tab :: nil))))).
    + (* the loop is entered with every place still to write *)
      Exists (Z.of_nat n). rewrite Hn.
      unfold Tk. replace (Z.to_nat (Z.of_nat n - Z.of_nat n)) with 0%nat by lia.
      cbn [Table.fill]. entailer!.
    + Intros k.
      forward. rewrite sub_repr.
      load_here. load_here. load_here.
      assert (Hk1 : 0 <= (k - 1) * incr <= 2 ^ Z.of_nat C - incr) by nia.
      assert (Hidx : Int.add (Int.shru (Int.repr H) (Int.repr (Z.of_nat D)))
                       (Int.repr (k * incr - incr))
                     = Int.repr (hd + (k - 1) * incr)).
      { rewrite shru_repr by rep_lia. rewrite add_repr. f_equal. unfold hd. lia. }
      forward; [ shift_ok | idx_ok Hidx | ].
      forward; [ shift_ok | idx_ok Hidx | ].
      forward; [ shift_ok | idx_ok Hidx | ].
      rewrite Hidx, Int.unsigned_repr by rep_lia.
      assert (HlenK : Zlength (tabv old (Tk k)) = N)
        by (rewrite Zlength_tabv; exact HN).
      assert (HZk : Zlength (sublist NX N (tabv old (Tk k))) = N - NX)
        by (rewrite Zlength_sublist by lia; lia).
      assert (Hin : 0 <= hd + (k - 1) * incr
                    < Zlength (sublist NX N (tabv old (Tk k))))
        by (rewrite HZk; unfold at_ in Hlast; lia).
      rewrite !zext8, !zext16 by lia.
      rewrite !upd_Znth_same by zl.
      cbn [fst snd].
      rewrite !upd_Znth_twice by zl.
      change (zv eop, (zv ebits, zv evalue)) with (entry_val e).
      assert (EQ : sublist 0 NX (tabv old (Tk (k - 1)))
                  = sublist 0 NX (tabv old (Tk k))
                  /\ sublist NX N (tabv old (Tk (k - 1)))
                     = upd_Znth (hd + (k - 1) * incr)
                         (sublist NX N (tabv old (Tk k))) (entry_val e)).
      { unfold Tk.
        replace (Z.to_nat (Z.of_nat n - (k - 1)))
          with (S (Z.to_nat (Z.of_nat n - k))) by lia.
        replace (at_ + k * incr) with (at_ + (k - 1) * incr + incr) by lia.
        replace (hd + (k - 1) * incr) with (at_ + (k - 1) * incr - NX)
          by (unfold at_; lia).
        apply fill_step_mem; [exact HN | lia | unfold at_; lia | lia]. }
      destruct EQ as [E2 E1].
      Exists (k - 1). rewrite E1, E2.
      replace (k * incr - incr) with ((k - 1) * incr) by lia.
      entailer!.
    + (* while (fill != 0) *)
      Intros k.
      assert (Hpc : 2 ^ Z.of_nat C <= 32768)
        by (change 32768 with (2 ^ 15); apply Z.pow_le_mono_r; lia).
      assert (Hki : 0 <= k * incr < 2 ^ Z.of_nat C) by nia.
      forward_if.
      * (* places are left *)
        forward. Exists k.
        assert (k <> 0) by (intro; subst k; apply H1; reflexivity).
        entailer!.
      * (* every place is written *)
        assert (k = 0) by nia. subst k.
        forward.
        unfold Tk. rewrite Z.sub_0_r, Nat2Z.id, Z.mul_0_l, Z.add_0_r.
        assert (HlenF : Zlength (tabv old (Table.fill n at_ incr e t)) = N)
          by (rewrite Zlength_tabv; exact HN).
        rewrite (table_split shc N (tabv old (Table.fill n at_ incr e t)) tab NX
                   FC HNXN HlenF).
        entailer!.
    + (* after the loop: the rest of the body *)
      eapply semax_pre; [ | exact Hmore ].
      unfold mid_in. entailer!.
Qed.
End Fixed.
