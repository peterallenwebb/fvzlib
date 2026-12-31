(** One pass of the loop of [inflate_table] that makes the entries, and
    the loop. *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe General.
Require Import Loop Bridge Parts Frame PartA PartB PartC PartD.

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

Ltac projs_in H :=
  cbn [Table.huff Table.sym Table.len Table.next Table.curr Table.drop
       Table.low Table.used Table.count Table.tbl] in H.

Set Default Timeout 300.
Lemma body_step {Espec : OracleKind} : forall R (Qf : ret_assert) fuel s,
  ok -> room R -> inv R fuel s -> R <> Table.Stuck ->
  (RA_normal Qf |-- FF) -> (RA_break Qf |-- FF) -> (RA_continue Qf |-- FF) ->
  semax Delta_table (at_ret (R = Table.Not_enough))
    (Sreturn (Some (Econst_int (Int.repr 1) tint))) Qf ->
  semax Delta_table (at_head True s) main_body
    {| RA_normal :=
         (EX fuel' : nat, EX s' : Table.state, at_head (inv R fuel' s') s')%assert;
       RA_break := at_break R; RA_continue := FF;
       RA_return := RA_return Qf |}.
Proof.
  intros R Qf fuel s Hok Hroom Hinv HR Pn0 Pb0 Pc0 Hret.
  destruct Hinv as (Hsafe & Hmake & HU & Hc16 & HLW).
  destruct fuel as [|fuel]; [ cbn [Table.make] in Hmake; congruence | ].
  rewrite Safe.safe_unfold in Hsafe. destruct Hsafe as [Hstep Hnext].
  rewrite (General.make_unfold ty lens root max fuel s) in Hmake.
  pose proof Hok as Hok'. take_ok Hok'.
  destruct s as [H sy L NX C D LW U cnt t].
  projs_in Hnext. projs_in Hmake. projs_in HU. projs_in Hc16. projs_in HLW.
  pose proof Hstep as Hs. unfold Safe.step_ok in Hs. projs_in Hs.
  destruct Hs as (Ht & Hsy & Hw & HDL & HLC & HL & HC & Hcnt & Hc1 & HNX & HH
                  & Hlast).
  cbv zeta in Hnext, Hmake.
  set (e := Table.entry_for ty (nth sy (Table.sorted lens) 0%nat)
              (Z.of_nat (L - D))) in *.
  set (t1 := Table.fill (2 ^ (C - (L - D))) (NX + Z.shiftr H (Z.of_nat D))
               (2 ^ Z.of_nat (L - D)) e t) in *.
  set (H1 := Table.back_increment L H) in *.
  set (c := (nth L cnt 0 - 1)%nat) in *.
  set (cnt1 := Table.set_at L c cnt) in *.
  assert (Hlt1 : Z.of_nat (length t1) = U)
    by (unfold t1; rewrite length_fill; exact Ht).
  assert (HHmax : 0 <= H <= Int.max_unsigned).
  { split; [exact HH|].
    assert (2 ^ Z.of_nat (L - D) <= 2 ^ Z.of_nat C)
      by (apply Z.pow_le_mono_r; lia).
    assert (H < N * 2 ^ Z.of_nat D)
      by (apply shiftr_small; [exact HH | lia | lia]).
    assert (2 ^ Z.of_nat D <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
    change (2 ^ 15) with 32768 in *.
    assert (N * 2 ^ Z.of_nat D <= 65536 * 32768)
      by (apply Z.mul_le_mono_nonneg; lia).
    rep_lia. }
  pose proof (back_increment_range L H HH) as HH1r. fold H1 in HH1r.
  pose proof (pow_le_32768 L ltac:(lia)) as HpL.
  rewrite the_parts.
  apply part_a_ok; [ exact Hok | exact Hstep | exact HU | ].
  cbn [Table.huff Table.sym Table.len Table.next Table.curr Table.drop
       Table.low Table.used Table.count Table.tbl].
  fold e. fold t1.
  apply part_b_ok; [ exact Hok | lia | exact HHmax | ]. fold H1.
  apply part_c_ok; [ exact Hok | lia | exact Hcnt | exact Hc1 | exact Hc16 | | | ];
    fold c; fold cnt1.
  - (* the next symbol and its length can be read *)
    intros Hc Hne.
    rewrite (proj2 (Nat.eqb_eq c 0) Hc), (proj2 (Nat.eqb_neq L max) Hne) in Hnext.
    destruct Hnext as (A & B & _). split; assumption.
  - (* the loop is left *)
    intros Hc Hmx.
    rewrite (proj2 (Nat.eqb_eq c 0) Hc), (proj2 (Nat.eqb_eq L max) Hmx)
      in Hnext, Hmake.
    unfold at_break_in.
    Exists L D C H1 (S sy) NX LW U cnt1 (entry_val e) t1.
    unfold mid_in. entailer!.
  - (* the loop goes on: "create new sub-table if needed" *)
    intros Hnb.
    set (L1 := if (c =? 0)%nat
               then nth (nth (S sy) (Table.sorted lens) 0%nat) lens 0%nat
               else L) in *.
    assert (HL1 : (L1 <= 15)%nat).
    { unfold L1. destruct (c =? 0)%nat; [ | lia ].
      apply Forall_nth_le_nat. exact Hall. }
    assert (Hboth :
      Safe.safe_to ty root max (Safe.safe ty lens root max fuel)
        sy NX C D LW U t1 H1 cnt1 L1
      /\ General.go_to ty lens root max fuel sy NX C D LW U t1 H1 cnt1 L1 = R).
    { unfold L1. destruct (Nat.eqb_spec c 0) as [Ec|Ec].
      - destruct (Nat.eqb_spec L max) as [Em|Em];
          [ exfalso; apply Hnb; split; assumption | ].
        destruct Hnext as (_ & _ & A). split; [ exact A | exact Hmake ].
      - split; [ exact Hnext | exact Hmake ]. }
    destruct Hboth as [Hsafe1 Hgo].
    assert (Hcz : Z.of_nat c <= 65535).
    { pose proof (Forall_nth_le 65535 ltac:(lia) cnt L Hc16). unfold c. lia. }
    eapply semax_post;
      [ | | | | eapply (part_d_ok E R Qf fuel L1 D C H1 sy NX LW U cnt1
                          (entry_val e) t1) ].
    + cbn [RA_normal]. apply andp_left2.
      Intros s'. Exists fuel s'. apply derives_refl.
    + cbn [RA_break]. apply andp_left2. apply FF_left.
    + cbn [RA_continue]. apply andp_left2. apply FF_left.
    + intros vl. cbn [RA_return]. apply ENTAIL_refl.
    + exact Hok.
    + exact Hroom.
    + exact HL1.
    + lia.
    + exact HC.
    + exact HNX.
    + rep_lia.
    + exact Hlt1.
    + exact HU.
    + unfold cnt1. rewrite length_set_at. exact Hcnt.
    + unfold cnt1. apply nth_set_at_le; [ exact Hc16 | exact Hcz ].
    + exact HLW.
    + exact Hsafe1.
    + exact Hgo.
    + exact HR.
    + exact Pn0.
    + exact Pb0.
    + exact Pc0.
    + exact Hret.
Qed.

(** ** The loop *)
Lemma at_head_prop (P : Prop) s :
  at_head P s = (!! P && at_head True s).
Proof.
  unfold at_head_in, PROPx. cbn [fold_right]. apply pred_ext.
  - apply derives_extract_prop; intros [HP _].
    apply andp_right; [ apply prop_right; exact HP | ].
    apply andp_right; [ apply prop_right; auto | apply derives_refl ].
  - apply derives_extract_prop; intro HP.
    apply derives_extract_prop; intros _.
    apply andp_right; [ apply prop_right; auto | apply derives_refl ].
Qed.

Lemma the_loop {Espec : OracleKind} : forall R (Qf : ret_assert),
  ok -> room R -> R <> Table.Stuck ->
  (RA_normal Qf |-- FF) -> (RA_break Qf |-- FF) -> (RA_continue Qf |-- FF) ->
  semax Delta_table (at_ret (R = Table.Not_enough))
    (Sreturn (Some (Econst_int (Int.repr 1) tint))) Qf ->
  semax Delta_table
    (EX fuel : nat, EX s : Table.state, at_head (inv R fuel s) s)%assert
    main_loop
    {| RA_normal := at_break R; RA_break := FF; RA_continue := FF;
       RA_return := RA_return Qf |}.
Proof.
  intros R Qf Hok Hroom HR Pn0 Pb0 Pc0 Hret.
  unfold main_loop.
  fold main_body.
  apply semax_loop with
    (Q' := (EX fuel : nat, EX s : Table.state, at_head (inv R fuel s) s)%assert).
  - apply extract_exists_pre; intro fuel.
    apply extract_exists_pre; intro s.
    rewrite at_head_prop.
    apply semax_extract_prop; intro Hinv.
    eapply semax_post;
      [ | | | | apply (body_step R Qf fuel s Hok Hroom Hinv HR Pn0 Pb0 Pc0 Hret) ].
    + cbn [RA_normal loop1_ret_assert]. apply andp_left2. apply derives_refl.
    + cbn [RA_break RA_normal loop1_ret_assert]. apply andp_left2.
      apply derives_refl.
    + cbn [RA_continue loop1_ret_assert]. apply andp_left2. apply FF_left.
    + intros vl. cbn [RA_return loop1_ret_assert]. apply ENTAIL_refl.
  - eapply semax_post; [ | | | | apply semax_skip ].
    + cbn [RA_normal loop2_ret_assert normal_ret_assert]. apply andp_left2.
      apply derives_refl.
    + cbn [RA_break RA_normal loop2_ret_assert normal_ret_assert].
      apply andp_left2. apply FF_left.
    + cbn [RA_continue loop2_ret_assert normal_ret_assert].
      apply andp_left2. apply FF_left.
    + intros vl. cbn [RA_return loop2_ret_assert normal_ret_assert].
      apply andp_left2. apply FF_left.
Qed.
End Fixed.
