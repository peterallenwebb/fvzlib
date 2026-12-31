(** [inflate_table] with a [break] at the end of the last case of its
    [switch].  VST's rule for a [switch] gives no way out of a last
    case that runs off its end, which is how zlib's function chooses
    the tables for distances.  This is the function with that one
    statement added, and the set-up proven of it for every kind of
    code.  That the added [break] keeps the function's behaviour is
    not proven here. *)
Require Import VST.floyd.proofauto.
Require Import Split SplitMade.
Require Import inftrees_clight.
Require Import TableZero.
Require Table Safe General.
Require Import Loop Bridge Parts Frame PartA PartB PartC PartD Body Tail SetUp.

(** The start of the function, up to the choice. *)
Definition before_switch (more : statement) : statement :=
  ltac:(let r := eval cbv beta iota zeta delta [with_tail split_body]
                 in (with_tail 17 split_body more) in exact r).

Example zlibs_is :
  split_body
  = before_switch (Ssequence the_switch
                     (set_rest (Ssequence main_loop the_tail_stmt))).
Proof. reflexivity. Qed.

Definition ended_body : statement :=
  ltac:(let r := eval cbv beta iota zeta delta
                   [before_switch the_switch_ended set_rest main_loop the_tail_stmt]
                 in (before_switch
                       (Ssequence the_switch_ended
                          (set_rest (Ssequence main_loop the_tail_stmt))))
        in exact r).

(** The whole difference: the cases of the one [switch] are ended. *)
Example ended_differs :
  the_switch_ended
  = match the_switch with
    | Sswitch e ls => Sswitch e (end_cases ls)
    | s => s
    end.
Proof. reflexivity. Qed.

Definition f_inflate_table_ended : function :=
  ltac:(let r := eval cbv beta iota zeta delta
                   [f_inflate_table_split fn_return fn_callconv fn_params
                    fn_vars fn_temps ended_body]
                 in {| fn_return := fn_return f_inflate_table_split;
                       fn_callconv := fn_callconv f_inflate_table_split;
                       fn_params := fn_params f_inflate_table_split;
                       fn_vars := fn_vars f_inflate_table_split;
                       fn_temps := fn_temps f_inflate_table_split;
                       fn_body := ended_body |}
        in exact r).

Example ended_frame :
  (fn_return f_inflate_table_ended, fn_callconv f_inflate_table_ended,
   fn_params f_inflate_table_ended, fn_vars f_inflate_table_ended,
   fn_temps f_inflate_table_ended)
  = (fn_return f_inflate_table_split, fn_callconv f_inflate_table_split,
     fn_params f_inflate_table_split, fn_vars f_inflate_table_split,
     fn_temps f_inflate_table_split).
Proof. reflexivity. Qed.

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

(** From the sorted symbols to the return, for every kind of code. *)
Lemma from_sorted_ended {Espec : OracleKind} :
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
  kinds E gv ->
  (RA_normal Qf |-- FF) -> (RA_break Qf |-- FF) -> (RA_continue Qf |-- FF) ->
  semax Delta_table (at_ret (R = Table.Not_enough))
    (Sreturn (Some (Econst_int (Int.repr 1) tint))) Qf ->
  semax Delta_table (at_done R)
    (Sreturn (Some (Econst_int (Int.repr 0) tint))) Qf ->
  semax Delta_table (at_sorted E gv mn cnt0)
    (Ssequence the_switch_ended (set_rest (Ssequence main_loop the_tail_stmt)))
    {| RA_normal := FF; RA_break := FF; RA_continue := FF;
       RA_return := RA_return Qf |}.
Proof.
  intros R Qf mn cnt0 fuel0 Hok Hroom HR Hmn Hc16 s0 Rdef Hsafe0 Hk
         Pn0 Pb0 Pc0 Hret Hdone.
  apply semax_seq with (at_set E mn cnt0).
  - eapply semax_post; [ | | | | apply (switch_ended_ok E gv mn cnt0 Hk) ].
    + cbn [RA_normal overridePost]. apply andp_left2. apply derives_refl.
    + cbn [RA_break overridePost]. apply andp_left2. apply FF_left.
    + cbn [RA_continue overridePost]. apply andp_left2. apply FF_left.
    + intros vl. cbn [RA_return overridePost]. apply andp_left2. apply FF_left.
  - apply (from_set E R Qf mn cnt0 fuel0 Hok Hroom HR Hmn Hc16 Rdef Hsafe0
             Pn0 Pb0 Pc0 Hret Hdone).
Qed.
End Fixed.
