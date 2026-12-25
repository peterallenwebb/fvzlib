(** * A client that reads its input a byte at a time, with ticks

    The program of [input.c] with a tick on entry to every
    function and at every loop iteration, and a counter that starts at
    4374: 1 for [main], 4098 for [take] on a room of 4096, and 275 for
    [adler32_z] on at most 4096 bytes.  [next] is from outside the
    program and is assumed to meet [NextModel.next_funspec]. *)

Require Import VST.floyd.proofauto.
Require Import VST.floyd.extcall_lemmas.
From fvzlib.format Require Import Bytes Adler32.
From fvzlib.api Require Import Adler32.
From fvzlib.proofs.lib Require Import Executions Soundness Ticks TickLogic
  TickStatements.
From fvzlib.proofs.adler32 Require adler32_clight.
From fvzlib.proofs.adler32 Require Import Spec Contract Combine Ticked
  CostContract WholeFile.
Require Import input_clight NextModel.

Example same_adler32_z : f_adler32_z = adler32_clight.f_adler32_z.
Proof. reflexivity. Qed.
Example same_adler32 : f_adler32 = adler32_clight.f_adler32.
Proof. reflexivity. Qed.
Example same_combine_internal :
  f_adler32_combine_ = adler32_clight.f_adler32_combine_.
Proof. reflexivity. Qed.
Example same_adler32_combine :
  f_adler32_combine = adler32_clight.f_adler32_combine.
Proof. reflexivity. Qed.
Example same_adler32_combine64 :
  f_adler32_combine64 = adler32_clight.f_adler32_combine64.
Proof. reflexivity. Qed.

#[export] Instance FedCompSpecs : compspecs. make_compspecs prog. Defined.

(** ** The program with ticks *)

Definition budget_Z : Z := 4374.
Definition budget : int64 := Int64.repr budget_Z.

Definition f_take_ticked : function :=
  ltac:(let r := eval cbv -[_adler32_z _take _next _data _n _sum _main _t'1 _t'2
                            _buf _cap _i _c
                            _fvz_ticks _fvz_t _fvz_exhausted
                            tuchar tuint tint tulong tlong tptr tvoid tarray
                            Int.repr Int64.repr cc_default]
                 in (instrument_function f_take) in
        exact r).

Example ticked_take : f_take_ticked = instrument_function f_take.
Proof. reflexivity. Qed.

Definition f_main_ticked : function :=
  ltac:(let r := eval cbv -[_adler32_z _take _next _data _n _sum _main _t'1 _t'2
                            _buf _cap _i _c
                            _fvz_ticks _fvz_t _fvz_exhausted
                            tuchar tuint tint tulong tlong tptr tvoid tarray
                            Int.repr Int64.repr cc_default]
                 in (instrument_function f_main) in
        exact r).

Example ticked_main : f_main_ticked = instrument_function f_main.
Proof. reflexivity. Qed.

Definition v_fvz_ticks : globvar type :=
  {| gvar_info := tulong;
     gvar_init := Init_int64 (Int64.repr 4374) :: nil;
     gvar_readonly := false;
     gvar_volatile := false |}.

Ltac put_for r a b :=
  match r with
  | context C [a] => let q := context C [b] in q
  end.

Definition ticked_definitions : list (ident * globdef Clight.fundef type) :=
  ltac:(let r := eval cbv [map fst snd instrument_globdef instrument_fundef
                           global_definitions]
                 in (map (fun d => (fst d, instrument_globdef (snd d)))
                         global_definitions) in
        let r := put_for r (instrument_function f_adler32_z) f_adler32_z_ticked in
        let r := put_for r (instrument_function f_adler32) f_adler32_ticked in
        let r := put_for r (instrument_function f_adler32_combine_)
                        f_adler32_combine__ticked in
        let r := put_for r (instrument_function f_adler32_combine)
                        f_adler32_combine_ticked in
        let r := put_for r (instrument_function f_adler32_combine64)
                        f_adler32_combine64_ticked in
        let r := put_for r (instrument_function f_take) f_take_ticked in
        let r := put_for r (instrument_function f_main) f_main_ticked in
        exact ((_fvz_ticks, Gvar v_fvz_ticks) :: r)).

Definition ticked_prog : Clight.program :=
  Clightdefs.mkprogram composites ticked_definitions public_idents _main Logic.I.

Lemma ticked_prog_is : ticked_prog = instrument_program budget prog.
Proof. reflexivity. Qed.

Definition TickedVprog : varspecs. mk_varspecs ticked_prog. Defined.

Example ticked_varspecs : TickedVprog = Vprog_ticks.
Proof. reflexivity. Qed.

(** ** The contracts *)

(** What is assumed of [next]: it answers a byte, or -1, and changes
    no memory. *)
Definition next_spec : ident * funspec := (_next, next_funspec).

(** The counter's cell. *)
Definition tk (gv : globals) (t : Z) : mpred :=
  data_at Ews tulong (Vlong (Int64.repr t)) (gv _fvz_ticks).

(** [take] with ticks: it reads [n] bytes, at most [cap], and spends
    exactly [n + 2] ticks. *)
Definition take_ticked_spec : ident * funspec :=
 DECLARE _take
  WITH sh : share, buf : val, cap : Z, gv : globals, t : Z
  PRE [ tptr tuchar, tuint ]
    PROP (writable_share sh; 0 <= cap <= Int.max_unsigned;
          cap + 2 <= t <= Int64.max_unsigned)
    PARAMS (buf; Vint (Int.repr cap)) GLOBALS (gv)
    SEP (data_at_ sh (tarray tuchar cap) buf; ticks gv t; has_ext tt)
  POST [ tuint ]
    EX n : Z, EX bs : list byte,
    PROP (Zlength bs = n; 0 <= n <= cap)
    RETURN (Vint (Int.repr n))
    SEP (data_at sh (tarray tuchar cap)
           (map Vubyte bs ++ Zrepeat Vundef (cap - n)) buf;
         ticks gv (t - (n + 2)); has_ext tt).

Definition ticked_main_spec : ident * funspec :=
 DECLARE _main
  WITH gv : globals
  PRE [] main_pre ticked_prog tt gv
  POST [ tint ]
    PROP () RETURN (Vint (Int.repr 0)) SEP (TT).

Definition TickedGprog : funspecs :=
  ltac:(with_library ticked_prog
    [adler32_z_ticked_contract; adler32_ticked_contract;
     combine_internal_ticked_spec; adler32_combine_ticked_funspec;
     adler32_combine64_ticked_funspec; next_spec; take_ticked_spec;
     ticked_main_spec]).

Lemma widen_ticked_fed (f : function) (spec : ident * funspec) :
  semax_body Vprog_ticks Gprog_ticked f spec ->
  semax_body TickedVprog TickedGprog f spec.
Proof.
  intros H. eapply semax_body_subsumption; [exact H |].
  apply semax_prog.func_tycontext_sub.
  - apply incl_refl.
  - intros x Hx. simpl in Hx. unfold TickedGprog. simpl. tauto.
  - apply list_norepet_NoDup. apply compute_list_norepet_e. reflexivity.
Qed.

(** ** The proof of [take] *)

(** One more cell of the room is filled. *)
Lemma one_more_filled (bs : list byte) cap i c :
  Zlength bs = i -> 0 <= i < cap -> 0 <= c <= 255 ->
  upd_Znth i (map Vubyte bs ++ Zrepeat Vundef (cap - i))
    (Vint (Int.zero_ext 8 (Int.repr c)))
  = map Vubyte (bs ++ [Byte.repr c]) ++ Zrepeat Vundef (cap - (i + 1)).
Proof.
  intros L R C.
  rewrite upd_Znth_app2 by (rewrite Zlength_map, Zlength_Zrepeat; lia).
  rewrite Zlength_map, L, Z.sub_diag.
  rewrite map_app, <- app_assoc. f_equal.
  unfold Zrepeat.
  replace (Z.to_nat (cap - i)) with (S (Z.to_nat (cap - (i + 1)))) by lia.
  simpl. rewrite upd_Znth0. f_equal.
  unfold Vubyte. f_equal.
  rewrite Byte.unsigned_repr by rep_lia.
  apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia.
  change (two_p 8 - 1) with 255. lia.
Qed.

Lemma ticked_body_take :
  semax_body TickedVprog TickedGprog f_take_ticked take_ticked_spec.
Proof.
  start_function. unfold ticks in *.
  change (Tlong Unsigned noattr) with tulong.
  spend_tick.
  forward.
  rewrite sub64_repr.
  forward_loop
    (EX i : Z, EX bs : list byte,
       PROP (Zlength bs = i; 0 <= i <= cap)
       LOCAL (temp _i (Vint (Int.repr i)); gvars gv; temp _buf buf;
              temp _cap (Vint (Int.repr cap)))
       SEP (data_at sh (tarray tuchar cap)
              (map Vubyte bs ++ Zrepeat Vundef (cap - i)) buf;
            tk gv (t - 1 - i); has_ext tt))
    break:
    (EX bs : list byte,
       PROP (Zlength bs <= cap)
       LOCAL (temp _i (Vint (Int.repr (Zlength bs))); gvars gv)
       SEP (data_at sh (tarray tuchar cap)
              (map Vubyte bs ++ Zrepeat Vundef (cap - Zlength bs)) buf;
            tk gv (t - (Zlength bs + 2)); has_ext tt)).
  - Exists 0 (@nil byte). unfold tk.
    rewrite data_at__tarray. change (default_val tuchar) with Vundef.
    rewrite !Z.sub_0_r. simpl app. entailer!.
  - Intros i bs. unfold tk.
    spend_tick. rewrite sub64_repr.
    forward_if
      (PROP (i < cap)
       LOCAL (temp _i (Vint (Int.repr i)); gvars gv; temp _buf buf;
              temp _cap (Vint (Int.repr cap)))
       SEP (data_at sh (tarray tuchar cap)
              (map Vubyte bs ++ Zrepeat Vundef (cap - i)) buf;
            tk gv (t - 1 - i - 1); has_ext tt)).
    + forward. unfold tk. entailer!.
    + forward. Exists bs. unfold tk. entailer!.
      apply derives_refl'. do 3 f_equal. lia.
    + Intros. unfold tk.
      forward_call tt.
      Intros c.
      forward_if
        (PROP (0 <= c)
         LOCAL (temp _c (Vint (Int.repr c)); temp _i (Vint (Int.repr i));
                gvars gv; temp _buf buf; temp _cap (Vint (Int.repr cap)))
         SEP (has_ext tt;
              data_at sh (tarray tuchar cap)
                (map Vubyte bs ++ Zrepeat Vundef (cap - i)) buf;
              tk gv (t - 1 - i - 1))).
      * forward. Exists bs. unfold tk. entailer!.
        apply derives_refl'. do 3 f_equal. lia.
      * forward. unfold tk. entailer!.
      * Intros. unfold tk.
        forward. forward.
        Exists (i + 1) (bs ++ [Byte.repr c]). unfold tk.
        rewrite Int.zero_ext_idem by lia.
        rewrite one_more_filled by lia.
        entailer!.
        { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
        apply derives_refl'. do 3 f_equal. lia.
  - Intros bs. pose proof (Zlength_nonneg bs). forward.
    Exists (Zlength bs) bs. unfold tk. entailer!.
Qed.

(** ** The proof of [main] *)

Lemma ticked_body_main :
  semax_body TickedVprog TickedGprog f_main_ticked ticked_main_spec.
Proof.
  start_function.
  change (Tlong Unsigned noattr) with tulong.
  spend_tick.
  rewrite sub64_repr. change (4374 - 1) with 4373.
  forward_call (Tsh, v_data, 4096, gv, 4373).
  Intros vret. destruct vret as [n bs]. cbn [fst snd] in *.
  set (rest := Zrepeat Vundef (4096 - n)).
  assert (Lr : Zlength rest = 4096 - n)
    by (unfold rest; rewrite Zlength_Zrepeat by lia; reflexivity).
  assert (L : Zlength (buffer_array [] bs rest) = 4096).
  { unfold buffer_array. simpl app. rewrite Zlength_app, Zlength_map. lia. }
  forward_call (1, Buffer Tsh [] bs rest, v_data, n, gv, 4373 - (n + 2)).
  { simpl buffer_rep. rewrite L. unfold buffer_array. simpl app. unfold ticks.
    cancel. }
  { split.
    - split; [assumption |].
      split; [apply readable_nonidentity; apply readable_share_top |].
      split; [intros _; apply readable_share_top | lia].
    - unfold adler32_z_cost, buffer_cost.
      assert (n / 5552 = 0) by (apply Z.div_small; lia).
      assert (n / 16 <= 256) by (apply Z.div_le_upper_bound; lia).
      rep_lia. }
  Intros vret. destruct vret as [r used]. cbn [fst snd] in *.
  simpl buffer_rep. rewrite L. unfold buffer_array. simpl app.
  forward.
  sep_apply (data_at_data_at_ Tsh (tarray tuchar 4096)
               (map Vubyte bs ++ rest) v_data).
  cancel.
Qed.

(** ** The whole program with ticks *)

Lemma ticked_body_adler32_z :
  semax_body TickedVprog TickedGprog f_adler32_z_ticked adler32_z_ticked_contract.
Proof. apply widen_ticked_fed. exact (proj1 each_function_ticked). Qed.

Lemma ticked_body_adler32 :
  semax_body TickedVprog TickedGprog f_adler32_ticked adler32_ticked_contract.
Proof. apply widen_ticked_fed. exact (proj1 (proj2 each_function_ticked)). Qed.

Lemma ticked_body_combine_internal :
  semax_body TickedVprog TickedGprog f_adler32_combine__ticked
    combine_internal_ticked_spec.
Proof.
  apply widen_ticked_fed. exact (proj1 (proj2 (proj2 each_function_ticked))).
Qed.

Lemma ticked_body_adler32_combine :
  semax_body TickedVprog TickedGprog f_adler32_combine_ticked
    adler32_combine_ticked_funspec.
Proof.
  apply widen_ticked_fed.
  exact (proj1 (proj2 (proj2 (proj2 each_function_ticked)))).
Qed.

Lemma ticked_body_adler32_combine64 :
  semax_body TickedVprog TickedGprog f_adler32_combine64_ticked
    adler32_combine64_ticked_funspec.
Proof.
  apply widen_ticked_fed.
  exact (proj2 (proj2 (proj2 (proj2 each_function_ticked)))).
Qed.
