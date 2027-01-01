(** zlib's [inflate_table], whole: it does what the model's says, for
    the code of the code lengths and for literal and length codes.

    The contract is by what the model of [spikes/tables] answers.  The
    function is zlib's with its structure copies split, proven with no
    other function's contract.  Distance codes are not covered: see
    [WholeEnded.v] and the README. *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe General Total Sort InOrder Accepts RoomFor.
Require Import CountsZ.
Require Import Loop Bridge Parts Frame PartA PartB PartC PartD Body Tail SetUp Pre SortV.
Require Import WholeDefs.

Definition inflate_table_spec : ident * funspec :=
 DECLARE _inflate_table
  WITH ty : Table.codetype, lens : list nat, bits0 : nat,
       lensp : val, shl : share, table : val, sht : share, tab : val,
       shc : share, N : Z, old : list centry, bits : val, shb : share,
       work : val, shw : share, wn : Z, work0 : list val, shr : share,
       gv : globals
  PRE [ tint, tptr tushort, tuint, tptr (tptr tcode), tptr tuint,
        tptr tushort ]
    PROP (readable_share shl; writable_share shw; readable_share shr;
          writable_share shc; writable_share sht; writable_share shb;
          Forall (fun l => (l <= 15)%nat) lens;
          (length lens <= Safe.syms ty)%nat;
          Z.of_nat bits0 <= Int.max_unsigned;
          Zlength old = N; 2 <= N <= 65536;
          Zlength work0 = wn; Zlength lens <= wn; wn <= Int.max_unsigned;
          ty <> Table.DISTS;
          RoomFor.room_for ty lens bits0 N)
    PARAMS (zv (code_of ty); lensp; zv (Zlength lens); table; bits; work)
    GLOBALS (gv)
    SEP (data_at shl (tarray tushort (Zlength lens)) (natv lens) lensp;
         data_at shw (tarray tushort wn) work0 work;
         data_at sht (tptr tcode) tab table;
         data_at shb tuint (nv bits0) bits;
         kind_tables ty shr gv;
         data_at shc (tarray tcode N) old tab)
  POST [ tint ]
    EX work1 : list val, EX c : list centry,
    PROP (shown (Table.inflate_table ty lens bits0) old c)
    RETURN (zv (ret_of (Table.inflate_table ty lens bits0)))
    SEP (data_at shl (tarray tushort (Zlength lens)) (natv lens) lensp;
         data_at shw (tarray tushort wn) work1 work;
         data_at sht (tptr tcode)
           (table_after (Table.inflate_table ty lens bits0) tab) table;
         data_at shb tuint
           (bits_after (Table.inflate_table ty lens bits0) bits0) bits;
         kind_tables ty shr gv;
         data_at shc (tarray tcode N) c tab).

Local Open Scope assert.

(** The function does what its contract says. *)
Lemma body_inflate_table :
  semax_body Vprog [] f_inflate_table_split inflate_table_spec.
Proof.
  start_function_keep.
  assert (HDelta : Delta = Delta_table) by reflexivity.
  rename H into Hall; rename H0 into Hsyms; rename H1 into Hbits.
  rename H3 into HN2; rename H5 into Hlw; rename H6 into Hwnm.
  rename H7 into Hnd; rename H8 into Hroomf.
  subst N wn.
  assert (Hlen : Zlength lens <= 65535).
  { rewrite Zlength_correct. destruct ty; unfold Safe.syms in Hsyms; lia. }
  forward. forward. forward.
  change (Vlong (Int64.repr (Int.signed (Int.repr 0)))) with nullval.
  set (T := Z.of_nat (length (Table.sorted lens))).
  set (E := {| e_ty := ty; e_lens := lens;
               e_root := Safe.root_of lens bits0; e_max := Safe.max_of lens;
               e_lensp := lensp; e_shl := shl; e_table := table;
               e_sht := sht; e_tab := tab; e_shc := shc; e_N := Zlength old;
               e_old := old; e_bits := bits; e_shb := shb;
               e_bitsv := nv bits0; e_work := work; e_shw := shw;
               e_wn := Zlength work0;
               e_rest := sublist T (Zlength work0) work0;
               e_basep := base_ptr ty gv; e_extrap := extra_ptr ty gv;
               e_shr := shr; e_v_offs := v_offs; e_v_count := v_count;
               e_v_here := v_here |}).
  (* The function's own ways out, as the pieces ask for them. *)
  assert (Pn0 : RA_normal POSTCONDITION |-- FF).
  { unfold POSTCONDITION, abbreviate. simpl RA_normal.
    intro rho. normalize. }
  assert (Pb0 : RA_break POSTCONDITION |-- FF).
  { unfold POSTCONDITION, abbreviate. simpl RA_break.
    intro rho. normalize. }
  assert (Pc0 : RA_continue POSTCONDITION |-- FF).
  { unfold POSTCONDITION, abbreviate. simpl RA_continue.
    intro rho. normalize. }
  assert (Hret : semax Delta
                   (at_ret_in E (Table.inflate_table ty lens bits0
                                 = Table.Not_enough))
                   (Sreturn (Some (Econst_int (Int.repr 1) tint)))
                   POSTCONDITION).
  { unfold at_ret_in.
    change (tables_sep_of E) with (kind_tables ty shr gv). unfold E. proj_E.
    Intros cnt hv c. forward.
    match goal with H : Table.inflate_table _ _ _ = _ |- _ => rewrite H end.
    Exists (natv (Table.sorted lens) ++ sublist T (Zlength work0) work0) c.
    cbn [shown ret_of table_after bits_after]. entailer!. }
  assert (Hdone : semax Delta
                    (at_done_in E (Table.inflate_table ty lens bits0))
                    (Sreturn (Some (Econst_int (Int.repr 0) tint)))
                    POSTCONDITION).
  { unfold at_done_in.
    change (tables_sep_of E) with (kind_tables ty shr gv). unfold E. proj_E.
    Intros cnt hv t. forward.
    match goal with H : Table.inflate_table _ _ _ = _ |- _ => rewrite H end.
    Exists (natv (Table.sorted lens) ++ sublist T (Zlength work0) work0)
           (tabv old t).
    cbn [shown ret_of table_after bits_after]. entailer!. }
  (* count[len] = 0, for each length *)
  rewrite <- lenv_natv.
  rewrite (data_at__eq Tsh (tarray tushort 16) v_count).
  rewrite (data_at__eq Tsh (tarray tushort 16) v_offs).
  change (default_val (tarray tushort 16)) with (Zrepeat Vundef 16).
  forward_loop
    (EX i : Z,
     PROPx ((0 <= i <= 16) :: nil)
     (LOCALx (temp _len (zv i) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
     (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (Zrepeat (zv 0) i ++ Zrepeat Vundef (16 - i)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
    break:
    (PROPx (nil)
     (LOCALx (fr gv v_offs v_count v_here ty lensp lens table bits work)
     (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv []) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
  - forward. Exists 0. entailer!.
  - Intros i.
    forward_if.
    + forward. forward. Exists (i + 1). entailer!.
      all: try (apply derives_refl'; f_equal; list_solve).
    + forward. entailer!.
      all: try (assert (i = 16) by lia; subst i; rewrite cntv_nil;
                apply derives_refl'; f_equal; list_solve).
  - (* count[lens[sym]]++, for each symbol *)
    forward_loop
      (EX i : Z,
       PROPx ((0 <= i <= Zlength lens) :: nil)
       (LOCALx (temp _sym (zv i) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
       (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (sublist 0 i (lenz lens))) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
      break:
      (PROPx (nil)
       (LOCALx (fr gv v_offs v_count v_here ty lensp lens table bits work)
       (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
    + forward. Exists 0. entailer!.
    + Intros i.
      forward_if.
      * pose proof (Znth_lenz lens i Hall ltac:(lia)) as Hx.
        forward.
        { entailer!. rewrite Znth_lenv by lia. simpl.
          rewrite Int.unsigned_repr by rep_lia. rep_lia. }
        rewrite Znth_lenv by lia.
        forward.
        { entailer!. rewrite Znth_lenv by lia. simpl.
          rewrite Int.unsigned_repr by rep_lia. rep_lia. }
        rewrite Znth_lenv by lia.
        forward.
        { entailer!. rewrite Znth_cntv by lia. simpl.
          pose proof (occ_bounds (sublist 0 i (lenz lens)) (Znth i (lenz lens))) as Ob.
          rewrite Zlength_sublist in Ob by (rewrite ?Zlength_lenz; lia).
          rewrite Int.unsigned_repr by rep_lia. rep_lia. }
        rewrite Znth_cntv by lia.
        forward. forward.
        Exists (i + 1). entailer!.
        apply derives_refl'. f_equal.
        rewrite (sublist_split 0 i (i + 1)) by (rewrite ?Zlength_lenz; lia).
        rewrite (sublist_one i (i + 1)) by (rewrite ?Zlength_lenz; lia).
        rewrite <- cntv_snoc; [reflexivity | lia |].
        rewrite Zlength_sublist by (rewrite ?Zlength_lenz; lia). lia.
      * forward. entailer!.
        apply derives_refl'. f_equal. f_equal.
        apply sublist_same; [reflexivity | rewrite Zlength_lenz; lia].
    + (* root = *bits; the longest length in use *)
      forward.
      set (count := Table.counts lens) in *.
      forward_loop
        (EX m : Z,
         PROPx ((0 <= m <= 15) ::
                (Table.max_from count 15 = Table.max_from count (Z.to_nat m)) :: nil)
         (LOCALx (temp _max (zv m) :: temp _root (nv bits0) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
         (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
        continue:
        (EX m : Z,
         PROPx ((1 <= m <= 15) ::
                (Table.max_from count 15
                 = Table.max_from count (Z.to_nat (m - 1))) :: nil)
         (LOCALx (temp _max (zv m) :: temp _root (nv bits0) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
         (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
        break:
        (PROPx nil
         (LOCALx (temp _max (nv (Table.max_from count 15)) ::
                  temp _root (nv bits0) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
         (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
      * forward. Exists 15. entailer!.
      * Intros m.
        forward_if.
        -- forward.
           { entailer!. rewrite Znth_cntv by lia. simpl.
             pose proof (occ_bounds (lenz lens) m) as Ob.
             rewrite Zlength_lenz in Ob.
             rewrite Int.unsigned_repr by rep_lia. rep_lia. }
           rewrite Znth_cntv by lia.
           forward_if.
           ++ forward. entailer!.
              rewrite H0. rewrite max_found; [rewrite Z2Nat.id by lia; reflexivity | lia |].
              apply count_nonzero; [lia | exact Hlen | exact H2].
           ++ forward. Exists m. entailer!.
              rewrite H0. replace (Z.to_nat m) with (S (Z.to_nat (m - 1))) by lia.
              apply max_skip. replace (S (Z.to_nat (m - 1))) with (Z.to_nat m) by lia.
              apply count_zero; [lia | exact Hlen | exact H2].
        -- forward. assert (m = 0) by lia. subst m. entailer!.
           rewrite H0. reflexivity.
      * Intros m. forward. Exists (m - 1). entailer!.
      * (* if (root > max) root = max *)
        pose proof (max_le count 15) as Hle.
        set (mx := Table.max_from count 15) in *.
        forward_if
          (PROPx nil
           (LOCALx (temp _max (nv mx) :: temp _root (nv (Nat.min bits0 mx)) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
           (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
        -- forward. entailer!. rewrite Nat.min_r by lia. reflexivity.
        -- forward. entailer!. rewrite Nat.min_l by lia. reflexivity.
        -- (* if (max == 0): no symbol has a code *)
           forward_if
             (PROPx ((mx <> 0)%nat :: nil)
              (LOCALx (temp _max (nv mx) :: temp _root (nv (Nat.min bits0 mx)) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
              (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
           ++ (* two entries that stop decoding; one bit; 0 *)
              assert (Hmx0 : mx = 0%nat) by lia.
              assert (HR : Table.inflate_table ty lens bits0
                           = Table.Built [Some (64, 1, 0); Some (64, 1, 0)] 1%nat).
              { rewrite Safe.inflate_table_runs.
                replace (Safe.max_of lens) with 0%nat by (symmetry; exact Hmx0).
                reflexivity. }
              forward. forward. forward.
              rewrite cast_64, cast_1, cast_0.
              assert_PROP (isptr tab) as Ptab by entailer!.
              destruct old as [|[a0 [b0 c0]] [|[a1 [b1 c1]] old']];
                try (exfalso; revert HN2; rewrite ?Zlength_cons, ?Zlength_nil; lia).
              match goal with |- context [data_at shc (tarray tcode ?n) ?v tab] =>
                assert_PROP (field_compatible (tarray tcode n) [] tab) as FC
                  by entailer!;
                assert (Hn2 : 0 <= 2 <= n)
                  by (pose proof HN2 as HH; change (2 <= n <= 65536) in HH; lia);
                rewrite (table_split shc n v tab 2 FC Hn2 eq_refl)
              end.
              match goal with |- context [@sublist ?A 0 2 ?v] =>
                change (@sublist A 0 2 v)
                  with ([(a0, (b0, c0)); (a1, (b1, c1))] : list A)
              end.
              Intros.
              assert_PROP (field_compatible (tarray tcode 2) [] tab) as FC2
                by entailer!.
              assert (Eop0 : offset_val 0 tab
                             = field_address (tarray tcode 2)
                                 [StructField _op; ArraySubsc 0] tab).
              { rewrite field_address_offset by auto with field_compatible.
                reflexivity. }
              assert (Ebits0 : offset_val 1 tab
                               = field_address (tarray tcode 2)
                                   [StructField _bits; ArraySubsc 0] tab).
              { rewrite field_address_offset by auto with field_compatible.
                reflexivity. }
              assert (Eval0 : offset_val 2 tab
                              = field_address (tarray tcode 2)
                                  [StructField _val; ArraySubsc 0] tab).
              { rewrite field_address_offset by auto with field_compatible.
                reflexivity. }
              assert (Eop1 : offset_val 0 (offset_val 4 tab)
                             = field_address (tarray tcode 2)
                                 [StructField _op; ArraySubsc 1] tab).
              { rewrite field_address_offset by auto with field_compatible.
                rewrite offset_offset_val. reflexivity. }
              assert (Ebits1 : offset_val 1 (offset_val 4 tab)
                               = field_address (tarray tcode 2)
                                   [StructField _bits; ArraySubsc 1] tab).
              { rewrite field_address_offset by auto with field_compatible.
                rewrite offset_offset_val. reflexivity. }
              assert (Eval1 : offset_val 2 (offset_val 4 tab)
                              = field_address (tarray tcode 2)
                                  [StructField _val; ArraySubsc 1] tab).
              { rewrite field_address_offset by auto with field_compatible.
                rewrite offset_offset_val. reflexivity. }
              forward. forward. next_entry.
              forward. forward. forward.
              forward. forward. forward.
              tidy_table.
              forward. forward. next_entry.
              rewrite offset_offset_val. change (4 + 4) with 8.
              forward. forward. forward.
              forward. forward. forward.
              tidy_table.
              forward.
              forward.
              rewrite HR. cbn [shown ret_of table_after bits_after].
              Exists work0
                ((zv 64, (zv 1, zv 0)) :: (zv 64, (zv 1, zv 0)) :: old').
              rewrite lenv_natv.
              match goal with
              | |- _ |-- ?rhs =>
                match rhs with context [data_at shc (tarray tcode ?n) ?v tab] =>
                  rewrite (table_split shc n v tab 2 FC Hn2 eq_refl)
                end
              end.
              match goal with |- context [@sublist ?A 0 2 ?v] =>
                change (@sublist A 0 2 v)
                  with ([(zv 64, (zv 1, zv 0)); (zv 64, (zv 1, zv 0))] : list A)
              end.
              rewrite (sublist_past2 (zv 64, (zv 1, zv 0)) (zv 64, (zv 1, zv 0))
                         (a0, (b0, c0)) (a1, (b1, c1))).
              entailer!;
                repeat apply conj;
                try (cbn [tabv entry_val]; rewrite tabv_nil; reflexivity);
                try (cbn [Datatypes.length]; lia).
           ++ forward. entailer!.
           ++ Intros. rename H into Hmx0.
              assert (Hmx : (1 <= mx <= 15)%nat) by lia.
              (* the shortest length in use *)
              set (mnn := Table.min_from count mx 1 15) in *.
              forward_loop
                (EX mn : Z,
                 PROPx ((1 <= mn <= Z.of_nat mx) ::
                        (mnn = Table.min_from count mx (Z.to_nat mn)
                                 (Z.to_nat (16 - mn))) :: nil)
                 (LOCALx (temp _min (zv mn) :: temp _max (nv mx) ::
                          temp _root (nv (Nat.min bits0 mx)) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                 (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
                continue:
                (EX mn : Z,
                 PROPx ((1 <= mn < Z.of_nat mx) ::
                        (mnn = Table.min_from count mx (Z.to_nat (mn + 1))
                                 (Z.to_nat (16 - (mn + 1)))) :: nil)
                 (LOCALx (temp _min (zv mn) :: temp _max (nv mx) ::
                          temp _root (nv (Nat.min bits0 mx)) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                 (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
                break:
                (PROPx nil
                 (LOCALx (temp _min (nv mnn) :: temp _max (nv mx) ::
                          temp _root (nv (Nat.min bits0 mx)) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                 (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
              ** forward. Exists 1. entailer!.
              ** Intros mn.
                 forward_if.
                 --- forward.
                     { entailer!. rewrite Znth_cntv by lia. simpl.
                       pose proof (count_fits lens mn Hlen).
                       rewrite Int.unsigned_repr by rep_lia. rep_lia. }
                     rewrite Znth_cntv by lia.
                     forward_if.
                     +++ forward. entailer!.
                         rewrite H0.
                         replace (Z.to_nat (16 - mn)) with (S (Z.to_nat (15 - mn))) by lia.
                         rewrite min_found;
                           [rewrite Z2Nat.id by lia; reflexivity | lia |].
                         apply count_nonzero; [lia | exact Hlen | exact H2].
                     +++ forward. Exists mn. entailer!.
                         rewrite H0.
                         replace (Z.to_nat (16 - mn))
                           with (S (Z.to_nat (16 - (mn + 1)))) by lia.
                         replace (Z.to_nat (mn + 1)) with (S (Z.to_nat mn)) by lia.
                         apply min_step; [lia|].
                         apply count_zero; [lia | exact Hlen | exact H2].
                 --- forward. entailer!.
                     rewrite H0.
                     replace (Z.to_nat (16 - mn)) with (S (Z.to_nat (15 - mn))) by lia.
                     rewrite min_end by lia. f_equal. f_equal. lia.
              ** Intros mn. forward. Exists (mn + 1). entailer!.
              ** (* if (root < min) root = min *)
                 assert (Hmnn : (1 <= mnn <= mx)%nat)
                   by (apply min_from_range; lia).
                 forward_if
                   (PROPx nil
                    (LOCALx (temp _min (nv mnn) :: temp _max (nv mx) ::
                             temp _root (nv (Nat.max (Nat.min bits0 mx) mnn)) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                    (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
                 --- forward. entailer!. rewrite Nat.max_r by lia. reflexivity.
                 --- forward. entailer!. rewrite Nat.max_l by lia. reflexivity.
                 --- (* left = 1; for each length, left <<= 1; left -= count[len] *)
                     set (rt := Nat.max (Nat.min bits0 mx) mnn) in *.
                     forward.
                     forward_loop
                       (EX l : Z, EX L : Z,
                        PROPx ((1 <= l <= 16) :: (0 <= L <= 2 ^ (l - 1)) ::
                               (Table.left_from count 1 15 1
                                = Table.left_from count (Z.to_nat l)
                                    (Z.to_nat (16 - l)) L) :: nil)
                        (LOCALx (temp _len (zv l) :: temp _left (zv L) ::
                                 temp _min (nv mnn) :: temp _max (nv mx) ::
                                 temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                        (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
                       break:
                       (EX L : Z,
                        PROPx ((0 <= L <= 32768) ::
                               (Table.left_from count 1 15 1 = Some L) :: nil)
                        (LOCALx (temp _left (zv L) ::
                                 temp _min (nv mnn) :: temp _max (nv mx) ::
                                 temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                        (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
                     +++ forward. Exists 1 1. entailer!.
                     +++ Intros l L.
                         assert (HL : L <= 32768).
                         { assert (2 ^ (l - 1) <= 2 ^ 15)
                             by (apply Z.pow_le_mono_r; lia).
                           change (2 ^ 15) with 32768 in *. lia. }
                         forward_if.
                         *** forward. rewrite shl_one.
                             pose proof (count_fits lens l Hlen) as Hc.
                             forward.
                             { entailer!. rewrite Znth_cntv by lia. simpl.
                               rewrite Int.unsigned_repr by rep_lia. rep_lia. }
                             rewrite Znth_cntv by lia.
                             forward.
                             forward_if.
                             ---- (* over-subscribed: -1 *)
                                  assert (Hlf : Table.left_from (Table.counts lens) 1
                                                  Table.MAXBITS 1 = None).
                                  { refine (eq_trans H1 _).
                                    apply (left_stop count l L (occ (lenz lens) l));
                                      [lia | apply occ_count; lia | lia]. }
                                  assert (HRi : Table.inflate_table ty lens bits0
                                                = Table.Invalid).
                                  { rewrite Safe.inflate_table_runs.
                                    replace (Safe.max_of lens =? 0)%nat with false
                                      by (symmetry; apply Nat.eqb_neq; exact Hmx0).
                                    rewrite Hlf. reflexivity. }
                                  forward.
                                  rewrite HRi. cbn [shown ret_of table_after bits_after].
                                  Exists work0 old. rewrite lenv_natv. entailer!.
                             ---- forward.
                                  Exists (l + 1) (2 * L - occ (lenz lens) l).
                                  entailer!. split.
                                  { replace (l + 1 - 1) with (Z.succ (l - 1)) by lia.
                                    rewrite Z.pow_succ_r by lia. lia. }
                                  rewrite H1.
                                  apply left_next; [lia | apply occ_count; lia | lia].
                         *** forward. Exists L. entailer!.
                             rewrite H1. assert (l = 16) by lia. subst l. reflexivity.
                     +++ (* if (left > 0 && (type == CODES || max != 1)) return -1 *)
                         Intros L. rename H into HL. rename H0 into Hleft.
                         set (cond := ((0 <? L)
                                       && (match ty with Table.CODES => true | _ => false end
                                           || negb (mx =? 1)%nat))%bool).
                         forward_if
                           (PROPx nil
                            (LOCALx (temp _t'3 (zv (if cond then 1 else 0)) ::
                                     temp _left (zv L) ::
                                     temp _min (nv mnn) :: temp _max (nv mx) ::
                                     temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                            (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
                         *** forward_if
                           (PROPx nil
                            (LOCALx (temp _t'3 (zv (if cond then 1 else 0)) ::
                                     temp _left (zv L) ::
                                     temp _min (nv mnn) :: temp _max (nv mx) ::
                                     temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                            (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
                             ---- assert (Hc : cond = true).
                                  { unfold cond. apply (f_equal Int.unsigned) in H0.
                                    rewrite !Int.unsigned_repr in H0
                                      by (pose proof (code_range ty); rep_lia).
                                    apply code_is_codes in H0. rewrite H0.
                                    destruct (Z.ltb_spec 0 L); [reflexivity | lia]. }
                                  forward. rewrite Hc. entailer!.
                             ---- assert (Hty : ty <> Table.CODES)
                                    by (intro Ety; apply H0; rewrite Ety; reflexivity).
                                  assert (Hc : cond = negb (mx =? 1)%nat).
                                  { unfold cond. destruct (Z.ltb_spec 0 L); [|lia].
                                    destruct ty; [contradiction | reflexivity | reflexivity]. }
                                  forward. forward. rewrite Hc.
                                  destruct (zeq (Z.of_nat mx) 1) as [E1|E1];
                                    destruct (Nat.eqb_spec mx 1) as [E2|E2];
                                    try lia; entailer!.
                         *** assert (Hc : cond = false)
                               by (unfold cond; destruct (Z.ltb_spec 0 L);
                                   [lia | reflexivity]).
                             forward. rewrite Hc. entailer!.
                         *** forward_if
                               (PROPx ((cond = false) :: nil)
                                (LOCALx (temp _left (zv L) ::
                                     temp _min (nv mnn) :: temp _max (nv mx) ::
                                     temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                                (SEPx (mm v_offs v_count v_here (Zrepeat Vundef 16) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
                             ---- (* an incomplete code that is not allowed: -1 *)
                                  assert (Hc : cond = true).
                                  { revert H'. generalize cond.
                                    intros [|]; [reflexivity | intro A; contradiction A; reflexivity]. }
                                  assert (HRi : Table.inflate_table ty lens bits0
                                                = Table.Invalid).
                                  { rewrite Safe.inflate_table_runs.
                                    replace (Safe.max_of lens =? 0)%nat with false
                                      by (symmetry; apply Nat.eqb_neq; exact Hmx0).
                                    assert (Hlf : Table.left_from (Table.counts lens) 1
                                                    Table.MAXBITS 1 = Some L)
                                      by exact Hleft.
                                    rewrite Hlf.
                                    assert (Hc' : ((0 <? L)
                                                   && (match ty with
                                                       | Table.CODES => true
                                                       | _ => false end
                                                       || negb (Safe.max_of lens =? 1)%nat))%bool
                                                  = true) by exact Hc.
                                    rewrite Hc'. reflexivity. }
                                  forward.
                                  rewrite HRi. cbn [shown ret_of table_after bits_after].
                                  Exists work0 old. rewrite lenv_natv. entailer!.
                             ---- assert (Hc : cond = false).
                                  { revert H. generalize cond. intros [|] A; [|reflexivity].
                                    apply (f_equal Int.unsigned) in A. compute in A.
                                    discriminate A. }
                                  forward. entailer!.
                             ---- (* offs[1] = 0; offs[len + 1] = offs[len] + count[len] *)
                                  Intros. rename H into Hcond.
                                  pose proof (sorted_le lens) as Hsl.
                                  assert (HlenZ : Z.of_nat (length lens) = Zlength lens)
                                    by (rewrite Zlength_correct; reflexivity).
                                  forward.
                                  rewrite (zext16 0) by lia.
                                  forward_loop
                                    (EX l : Z, EX ov : list val,
                                     PROPx ((1 <= l <= 15) :: (Zlength ov = 16) ::
                                            (forall j, (1 <= j <= Z.to_nat l)%nat ->
                                               Znth (Z.of_nat j) ov
                                               = nv (Sort.base lens j)) :: nil)
                                     (LOCALx (temp _len (zv l) :: temp _left (zv L) ::
                                     temp _min (nv mnn) :: temp _max (nv mx) ::
                                     temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                                     (SEPx (mm v_offs v_count v_here (ov) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
                                    break:
                                    (EX ov : list val,
                                     PROPx (offs_ok lens 0 ov :: nil)
                                     (LOCALx (temp _left (zv L) ::
                                     temp _min (nv mnn) :: temp _max (nv mx) ::
                                     temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                                     (SEPx (mm v_offs v_count v_here (ov) (cntv (lenz lens)) (work0)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
                                  ++++ forward.
                                       Exists 1 (upd_Znth 1 (Zrepeat Vundef 16) (zv 0)).
                                       entailer!.
                                       intros x Hx1 Hx2. assert (x = 1%nat) by lia.
                                       subst x. change (Z.of_nat 1) with 1.
                                       rewrite upd_Znth_same
                                         by (rewrite Zlength_Zrepeat by lia; lia).
                                       reflexivity.
                                  ++++ Intros l ov.
                                       rename H into Hl; rename H0 into Hov16;
                                         rename H1 into Hov.
                                       assert (Hbl : Znth l ov
                                                     = nv (Sort.base lens (Z.to_nat l))).
                                       { rewrite <- (Hov (Z.to_nat l)) by lia.
                                         f_equal. lia. }
                                       pose proof (base_le_all lens (Z.to_nat l) ltac:(lia))
                                         as Hb1.
                                       pose proof (base_le_all lens (S (Z.to_nat l))
                                                     ltac:(lia)) as Hb2.
                                       pose proof (Sort.base_S lens (Z.to_nat l)
                                                     ltac:(lia)) as HbS.
                                       pose proof (occ_chunk lens l ltac:(lia)) as Hoc.
                                       forward_if.
                                       **** forward.
                                            { entailer!.
                                              change (@Znth val Vundef) with (@Znth val Inhabitant_val).
                                              rewrite Hbl. simpl.
                                              rewrite Int.unsigned_repr by rep_lia. rep_lia. }
                                            change (@Znth val Vundef) with (@Znth val Inhabitant_val).
                                            rewrite Hbl.
                                            forward.
                                            { entailer!. rewrite Znth_cntv by lia. simpl.
                                              pose proof (count_fits lens l Hlen).
                                              rewrite Int.unsigned_repr by rep_lia. rep_lia. }
                                            rewrite Znth_cntv by lia.
                                            forward.
                                            rewrite add_repr, Hoc.
                                            rewrite <- Nat2Z.inj_add, <- HbS.
                                            rewrite zext16 by lia.
                                            assert (Hov16' : Zlength (upd_Znth (l + 1) ov
                                                       (nv (Sort.base lens (S (Z.to_nat l))))) = 16)
                                              by (rewrite upd_Znth_Zlength by lia; lia).
                                            assert (Hov' : forall j,
                                                      (1 <= j <= Z.to_nat (l + 1))%nat ->
                                                      Znth (Z.of_nat j)
                                                        (upd_Znth (l + 1) ov
                                                           (nv (Sort.base lens (S (Z.to_nat l)))))
                                                      = nv (Sort.base lens j)).
                                            { intros j Hj.
                                              destruct (Nat.eq_dec j (S (Z.to_nat l))) as [->|Nj].
                                              - replace (Z.of_nat (S (Z.to_nat l))) with (l + 1) by lia.
                                                rewrite upd_Znth_same by lia. reflexivity.
                                              - rewrite upd_Znth_diff by lia. apply Hov. lia. }
                                            forward.
                                            Exists (l + 1) (upd_Znth (l + 1) ov
                                                       (nv (Sort.base lens (S (Z.to_nat l))))).
                                            entailer!.
                                       **** assert (Hok0 : offs_ok lens 0 ov).
                                            { split; [exact Hov16|]. intros j Hj.
                                              rewrite upto_none.
                                              replace (Sort.base lens j + Datatypes.length (@nil nat))%nat
                                                with (Sort.base lens j) by (simpl; lia).
                                              apply Hov. lia. }
                                            forward. Exists ov. entailer!.
                                  ++++ (* the symbols, sorted by length *)
                                       Intros ov. rename H into Hoffs.
                                       assert (HTw : Z.of_nat (Datatypes.length (Table.sorted lens))
                                                     <= Zlength work0) by lia.
                                       pose proof (work_start lens work0) as Hw00.
                                       forward_loop
                                         (EX k : Z, EX ov1 : list val, EX wv : list val,
                                          PROPx ((0 <= k <= Zlength lens) ::
                                                 offs_ok lens (Z.to_nat k) ov1 ::
                                                 work_ok lens (Z.to_nat k) work0 wv :: nil)
                                          (LOCALx (temp _sym (zv k) :: temp _left (zv L) ::
                                     temp _min (nv mnn) :: temp _max (nv mx) ::
                                     temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                                          (SEPx (mm v_offs v_count v_here (ov1) (cntv (lenz lens)) (wv)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
                                         continue:
                                         (EX k : Z, EX ov1 : list val, EX wv : list val,
                                          PROPx ((0 <= k < Zlength lens) ::
                                                 offs_ok lens (Z.to_nat (k + 1)) ov1 ::
                                                 work_ok lens (Z.to_nat (k + 1)) work0 wv :: nil)
                                          (LOCALx (temp _sym (zv k) :: temp _left (zv L) ::
                                     temp _min (nv mnn) :: temp _max (nv mx) ::
                                     temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                                          (SEPx (mm v_offs v_count v_here (ov1) (cntv (lenz lens)) (wv)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old))))
                                         break:
                                         (EX ov1 : list val, EX wv : list val,
                                          PROPx (work_ok lens (Datatypes.length lens) work0 wv :: nil)
                                          (LOCALx (temp _left (zv L) ::
                                     temp _min (nv mnn) :: temp _max (nv mx) ::
                                     temp _root (nv rt) :: fr gv v_offs v_count v_here ty lensp lens table bits work)
                                          (SEPx (mm v_offs v_count v_here (ov1) (cntv (lenz lens)) (wv)
        shl lens lensp shw work0 work sht tab table shb bits0 bits
        ty shr gv shc old)))).
                                       **** forward. Exists 0 ov work0. entailer!.
                                       **** Intros k ov1 wv.
                                            rename H into Hk; rename H0 into Hofk;
                                              rename H1 into Hwk.
                                            forward_if.
                                            ----- pose proof (Znth_lenz lens k Hall ltac:(lia)) as Hx.
                                                  pose proof (Znth_lenz_nth lens k ltac:(lia)) as Hnth.
                                                  rewrite Hnth in Hx.
                                                  set (lk := nth (Z.to_nat k) lens 0%nat) in *.
                                                  forward.
                                                  { entailer!. rewrite Znth_lenv by lia. simpl.
                                                    rewrite Int.unsigned_repr by rep_lia. rep_lia. }
                                                  rewrite Znth_lenv by lia. rewrite Hnth.
                                                  forward_if.
                                                  +++++ assert (Hlk : (1 <= lk <= 15)%nat).
                                                        { assert (lk <> 0%nat); [|lia].
                                                          intro Z0. apply H0. rewrite Z0. reflexivity. }
                                                        destruct (sort_step lens (Z.to_nat k) lk ov1 work0 wv
                                                                    ltac:(lia) eq_refl Hlk HTw Hofk Hwk)
                                                          as (Hp & Hof' & Hw').
                                                        set (p := (Sort.base lens lk
                                                                   + Datatypes.length (Sort.upto lens (Z.to_nat k) lk))%nat) in *.
                                                        assert (Hop : Znth (Z.of_nat lk) ov1 = nv p)
                                                          by (apply (proj2 Hofk); exact Hlk).
                                                        forward.
                                                        { entailer!. rewrite Znth_lenv by lia. simpl.
                                                          rewrite Int.unsigned_repr by rep_lia. rep_lia. }
                                                        rewrite Znth_lenv by lia. rewrite Hnth.
                                                        forward.
                                                        { entailer!.
                                                          change (@Znth val Vundef) with (@Znth val Inhabitant_val).
                                                          rewrite Hop. simpl.
                                                          rewrite Int.unsigned_repr by rep_lia. rep_lia. }
                                                        change (@Znth val Vundef) with (@Znth val Inhabitant_val).
                                                        rewrite Hop.
                                                        forward.
                                                        { entailer!. rewrite Znth_lenv by lia. simpl.
                                                          rewrite Int.unsigned_repr by rep_lia. rep_lia. }
                                                        rewrite Znth_lenv by lia. rewrite Hnth.
                                                        forward.
                                                        forward.
                                                        rewrite add_repr.
                                                        replace (Z.of_nat p + 1) with (Z.of_nat (S p)) by lia.
                                                        rewrite !zext16 by lia.
                                                        rewrite Z2Nat.id in Hw' by lia.
                                                        replace (S (Z.to_nat k)) with (Z.to_nat (k + 1))
                                                          in Hof', Hw' by lia.
                                                        Exists k (upd_Znth (Z.of_nat lk) ov1 (nv (S p)))
                                                               (upd_Znth (Z.of_nat p) wv (zv k)).
                                                        entailer!.
                                                  +++++ assert (Hz : nth (Z.to_nat k) lens 0%nat = 0%nat).
                                                        { change (lk = 0%nat). lia. }
                                                        destruct (sort_skip lens (Z.to_nat k) ov1 work0 wv
                                                                    Hz Hofk Hwk) as [Hof' Hw'].
                                                        replace (S (Z.to_nat k)) with (Z.to_nat (k + 1))
                                                          in Hof', Hw' by lia.
                                                        forward. Exists k ov1 wv. entailer!.
                                            ----- assert (Hwd : work_ok lens (Datatypes.length lens) work0 wv).
                                                  { replace (Datatypes.length lens) with (Z.to_nat k) by lia.
                                                    exact Hwk. }
                                                  forward. Exists ov1 wv. entailer!.
                                       **** Intros k ov1 wv. forward.
                                            Exists (k + 1) ov1 wv. entailer!.
                                       **** Intros ov1 wv. rename H into Hwd.
                                            pose proof (sort_done lens work0 wv HTw Hwd) as Hwv.
                                            subst wv.
                                            (* the rest, by the pieces *)
                                            assert (Hruns : Table.inflate_table ty lens bits0
                                              = (if Table.too_much ty (2 ^ Z.of_nat (Safe.root_of lens bits0))
                                                 then Table.Not_enough
                                                 else Table.make (S (Datatypes.length (Table.sorted lens)))
                                                        ty lens (Table.sorted lens)
                                                        (Safe.root_of lens bits0) (Safe.max_of lens)
                                                        (Safe.start lens bits0))).
                                            { rewrite Safe.inflate_table_runs.
                                              replace (Safe.max_of lens =? 0)%nat with false
                                                by (symmetry; apply Nat.eqb_neq; exact Hmx0).
                                              assert (Hlf : Table.left_from (Table.counts lens) 1
                                                              Table.MAXBITS 1 = Some L)
                                                by exact Hleft.
                                              rewrite Hlf.
                                              assert (Hc' : ((0 <? L)
                                                             && (match ty with
                                                                 | Table.CODES => true
                                                                 | _ => false end
                                                                 || negb (Safe.max_of lens =? 1)%nat))%bool
                                                            = false) by exact Hcond.
                                              rewrite Hc'. reflexivity. }
                                            assert (Hns : Table.inflate_table ty lens bits0 <> Table.Stuck).
                                            { pose proof (Total.model_answers ty lens bits0 Hall) as K.
                                              intro A. rewrite A in K. exact K. }
                                            assert (Hnz : ~ Forall (fun l => l = 0%nat) lens).
                                            { intro A. apply Hmx0.
                                              exact (proj2 (Accepts.no_longest lens Hall) A). }
                                            assert (Hni : Table.inflate_table ty lens bits0 <> Table.Invalid).
                                            { rewrite Hruns.
                                              destruct (Table.too_much ty _); [discriminate|].
                                              apply RoomFor.make_not_invalid. }
                                            pose proof (Safe.every_run_safe ty lens bits0 Hall Hsyms Hni Hnz)
                                              as Hsafe.
                                            assert (Hok : ok_in E).
                                            { constructor; unfold E; proj_E; auto.
                                              - change (Nat.max (Nat.min bits0 mx) mnn <= 15)%nat. lia.
                                              - exact (proj1 Hwd).
                                              - lia. }
                                            assert (Hkinds : kinds E gv).
                                            { unfold kinds, E. proj_E.
                                              split; [|split]; intro Ety; rewrite Ety;
                                                split; reflexivity. }
                                            assert (Hmn15 : (mnn <= 15)%nat) by lia.
                                            pose proof (counts_fit lens Hlen) as Hc16.
                                            apply semax_pre with (at_sorted E gv mnn (Table.counts lens)).
                                            { unfold at_sorted.
                                              change (tables_sep_of E) with (kind_tables ty shr gv).
                                              unfold E. proj_E.
                                              change (Safe.max_of lens) with mx.
                                              change (Safe.root_of lens bits0) with rt.
                                              rewrite lenv_natv, cntv_natv. fold T.
                                              entailer!. }
                                            rewrite HDelta in Hret, Hdone |- *.
                                            eapply semax_post;
                                              [ | | | |
                                                apply (from_sorted E gv
                                                         (Table.inflate_table ty lens bits0)
                                                         POSTCONDITION mnn (Table.counts lens)
                                                         (S (Datatypes.length (Table.sorted lens)))
                                                         Hok Hroomf Hns Hmn15 Hc16 Hruns
                                                         (fun _ => Hsafe) Hkinds Hnd
                                                         Pn0 Pb0 Pc0 Hret Hdone) ].
                                            +++++ cbn [RA_normal]. apply andp_left2. apply FF_left.
                                            +++++ cbn [RA_break]. apply andp_left2. apply FF_left.
                                            +++++ cbn [RA_continue]. apply andp_left2. apply FF_left.
                                            +++++ intros vl. cbn [RA_return]. apply andp_left2.
                                                  apply derives_refl.
Qed.
