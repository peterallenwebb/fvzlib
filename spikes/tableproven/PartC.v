(** Piece c of the loop's body: "go to next symbol, update count,
    len". *)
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
Lemma part_c_ok {Espec : OracleKind} :
  forall L D C H sy NX LW U cnt hv t more Pn Pb Pc Pr,
  ok ->
  (1 <= L <= 15)%nat -> length cnt = 16%nat -> (1 <= nth L cnt 0)%nat ->
  Forall (fun c => Z.of_nat c <= 65535) cnt ->
  ((nth L cnt 0 - 1)%nat = 0%nat -> L <> max ->
   (S sy < length (Table.sorted lens))%nat
   /\ (nth (S sy) (Table.sorted lens) 0 < length lens)%nat) ->
  ((nth L cnt 0 - 1)%nat = 0%nat -> L = max ->
   ENTAIL Delta_table,
     mid True L D C H (S sy) NX LW U
       (Table.set_at L (nth L cnt 0 - 1)%nat cnt) hv t |-- Pb) ->
  (~ ((nth L cnt 0 - 1)%nat = 0%nat /\ L = max) ->
   semax Delta_table
     (mid True
        (if (nth L cnt 0 - 1 =? 0)%nat
         then nth (nth (S sy) (Table.sorted lens) 0%nat) lens 0%nat else L)
        D C H (S sy) NX LW U
        (Table.set_at L (nth L cnt 0 - 1)%nat cnt) hv t)
     more
     {| RA_normal := Pn; RA_break := Pb; RA_continue := Pc; RA_return := Pr |}) ->
  semax Delta_table (mid True L D C H sy NX LW U cnt hv t) (part_c more)
    {| RA_normal := Pn; RA_break := Pb; RA_continue := Pc; RA_return := Pr |}.
Proof.
  intros L D C H sy NX LW U cnt hv t more Pn Pb Pc Pr Hok HL Hcnt Hc1 Hc16
         Hnext Hbreak Hmore.
  take_ok Hok.
  unfold mid_in, part_c.
  abbreviate_semax.
  set (c0 := nth L cnt 0%nat) in *.
  assert (Ec : Znth (Z.of_nat L) (natv cnt) = nv c0)
    by (apply Znth_natv; lia).
  assert (Hc0 : Z.of_nat c0 <= 65535)
    by (apply Forall_nth_le; [lia | exact Hc16]).
  forward.
  rewrite add_repr. replace (Z.of_nat sy + 1) with (Z.of_nat (S sy)) by lia.
  load_by Ec.
  forward.
  rewrite sub_repr, zext16 by lia.
  replace (Z.of_nat c0 - 1) with (Z.of_nat (c0 - 1)) by lia.
  forward.
  rewrite zext16 by lia. rewrite natv_set by lia.
  set (c := (c0 - 1)%nat) in *.
  set (cnt1 := Table.set_at L c cnt) in *.
  set (w1 := nth (S sy) (Table.sorted lens) 0%nat) in *.
  forward_if
    (PROPx ((~ (c = 0%nat /\ L = max)) :: nil)
     (LOCALx (temp _min (zv (2 ^ Z.of_nat C)) ::
              locs (if (c =? 0)%nat then nth w1 lens 0%nat else L) D C H (S sy)
                (offset_val (4 * NX) tab) LW U)
     (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
              (data_at shc (tarray tcode N) (tabv old t) tab :: nil))))).
  - (* the count has run out *)
    assert (Hc : c = 0%nat) by lia.
    forward_if
      (PROPx ((L <> max) :: nil)
       (LOCALx (temp _t'7 (nv c) :: temp _t'18 (nv c0) ::
                temp _min (zv (2 ^ Z.of_nat C)) ::
                locs L D C H (S sy) (offset_val (4 * NX) tab) LW U)
       (SEPx (seps (data_at Tsh tcode hv v_here) cnt1
                (data_at shc (tarray tcode N) (tabv old t) tab :: nil))))).
    + (* the last code of the longest length: the loop is left *)
      forward.
      eapply ENTAIL_trans; [ | apply Hbreak; [exact Hc | lia] ].
      unfold mid_in. entailer!.
    + forward. entailer!.
    + Intros. rename H1 into Hne.
      destruct (Hnext Hc Hne) as [Hsy1 Hw1].
      assert (Ew1 : Znth (Z.of_nat (S sy)) (natv (Table.sorted lens) ++ rest)
                    = nv w1)
        by (apply Znth_natv_app; exact Hsy1).
      assert (Hsyw : 0 <= Z.of_nat (S sy) < wn).
      { rewrite <- Hwn, Zlength_app, Zlength_natv, Zlength_correct.
        pose proof (Zlength_nonneg rest). lia. }
      pose proof (syms_le ty) as Hs288.
      assert (El : Znth (Z.of_nat w1) (natv lens) = nv (nth w1 lens 0%nat))
        by (apply Znth_natv; exact Hw1).
      assert (Hl15 : (nth w1 lens 0 <= 15)%nat)
        by (apply Forall_nth_le_nat; exact Hall).
      assert (Hwl : 0 <= Z.of_nat w1 < Zlength lens)
        by (rewrite Zlength_correct; lia).
      load_by Ew1.
      load_by El.
      rewrite (proj2 (Nat.eqb_eq c 0) Hc).
      entailer!.
  - (* codes of this length are left *)
    forward.
    rewrite (proj2 (Nat.eqb_neq c 0) ltac:(lia)).
    entailer!.
  - Intros.
    eapply semax_pre; [ | apply Hmore; assumption ].
    unfold mid_in. entailer!.
Qed.
End Fixed.
