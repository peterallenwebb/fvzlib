(** Copied on 2026-12-22 from [spikes/pieces/State.v], with one change:
    the state is held with a share of its own, [sht], beside the
    stream's, [shs].  The contract proven from these pieces is
    [inflate_raw_stored_spec] of [InitContracts.v].  The comment that
    follows is the original's. *)

(** * The state at a case of the [switch], and how a piece is used

    [loop_at] says what the variables of [inflate] hold and what memory
    is owned when a case of the [switch] begins or ends.  What does not
    change on these paths is fixed, and what does is an argument.
    [returned] says what is owned when the function has returned.

    The rules after them are those by which a lemma about a piece is
    used on the code that the piece is part of. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Invariant Arrays Memcpy.
Require Import inflate_clight.
Require Import Pieces.
Require Import InitContracts.

(** The context that every piece is proven in: that of [inflate] with
    its jumps removed and its structure copies split. *)
(* The contracts a piece may use: the state check with two shares, and
   the assumed one for [memcpy]. *)
Definition Gprog_head : funspecs := [inflateStateCheck_shares_spec; memcpy_spec].

Abbreviation Delta_inflate :=
  (func_tycontext f_inflate_split Vprog Gprog_head nil).

Section Fixed.
  (* The stream, the state and the two functions. *)
  Variables (strm : val) (shs sht : share) (state zalloc zfree : val).
  (* What the stream held when the call began: the input, how much of
     it, the output, how much room, and the three counts. *)
  Variables (inp : val) (nin : Z) (outp : val) (m : Z) (tin tout total : Z).
  (* The three local variables that have an address, and the globals. *)
  Variables (v_hbuf v_last v_here : val) (gv : globals).

  (** [ret] is the answer so far.  [mode] and [last] are fields of the
      state.  [hold], [bits], [have], [next], [left] and [put] are the
      local copies.  [lenv] is what the field [length] holds.  [IN] and
      [OUT] are the input and the output, or the parts of them that a
      piece uses, and [MORE] is whatever else is owned. *)
  Definition loop_at (ret mode last hold bits have : Z) (next : val)
      (left : Z) (put : val) (lenv : val) (IN OUT MORE : mpred)
      : environ -> mpred :=
    PROP ()
    LOCAL (gvars gv;
           temp _hold (Vlong (Int64.repr hold));
           temp _bits (Vint (Int.repr bits));
           temp _have (Vint (Int.repr have));
           temp _next next;
           temp _left (Vint (Int.repr left));
           temp _put put;
           temp _in (Vint (Int.repr nin)); temp _out (Vint (Int.repr m));
           temp _ret (Vint (Int.repr ret)); temp _state state;
           temp _strm strm; temp _flush (Vint (Int.repr 4));
           lvar _hbuf (tarray tuchar 4) v_hbuf;
           lvar _last (Tstruct __1195 noattr) v_last;
           lvar _here (Tstruct __1195 noattr) v_here)
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr nin)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at_ shs tstream [StructField _data_type] strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr mode)) state;
         field_at sht tstate [StructField _last] (Vint (Int.repr last)) state;
         field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at sht tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at sht tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _length] lenv state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ Tsh (tarray tuchar 4) v_hbuf;
         data_at_ Tsh (Tstruct __1195 noattr) v_last;
         data_at_ Tsh (Tstruct __1195 noattr) v_here;
         IN; OUT; MORE).

  (** What the function leaves when it returns [ret] from that state:
      the local copies are written back, the counts are moved on by
      what was read and written, and the data type is set. *)
  Definition returned (ret mode last hold bits have : Z) (next : val)
      (left : Z) (put : val) (lenv : val) (IN OUT MORE : mpred)
      : environ -> mpred :=
    PROP ()
    RETURN (Vint (Int.repr ret))
    SEP (field_at shs tstream [StructField _next_in] next strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr have)) strm;
         field_at shs tstream [StructField _total_in]
           (Vlong (Int64.repr (tin + (nin - have)))) strm;
         field_at shs tstream [StructField _next_out] put strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr left)) strm;
         field_at shs tstream [StructField _total_out]
           (Vlong (Int64.repr (tout + (m - left)))) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type]
           (Vint (Int.repr (bits + 64 * last))) strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr mode)) state;
         field_at sht tstate [StructField _last] (Vint (Int.repr last)) state;
         field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _total]
           (Vlong (Int64.repr (total + (m - left)))) state;
         field_at sht tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _hold] (Vlong (Int64.repr hold)) state;
         field_at sht tstate [StructField _bits] (Vint (Int.repr bits)) state;
         field_at sht tstate [StructField _length] lenv state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         IN; OUT; MORE).
End Fixed.

(** ** Using a piece

    A lemma about a case says where the case can end: by running on
    into the next case, by a [break], or by a [return].  It is used on
    the case and what follows it: the state before has to give the
    lemma's, each way of ending has to give what is asked there, and
    what follows is proven from where the case runs on. *)
Lemma use_piece {Espec : OracleKind} {CS : compspecs} Delta P P' s rest
    N B C R Post :
  semax Delta P s
    {| RA_normal := N; RA_break := B; RA_continue := C; RA_return := R |} ->
  ENTAIL Delta, P' |-- P ->
  ENTAIL Delta, B |-- RA_break Post ->
  ENTAIL Delta, C |-- RA_continue Post ->
  (forall vl, ENTAIL Delta, R vl |-- RA_return Post vl) ->
  semax Delta N rest Post ->
  semax Delta P' (Ssequence s rest) Post.
Proof.
  intros S Epre BRK CONT RET REST.
  apply semax_seq with N; [ | exact REST ].
  destruct Post as [n b c r]. unfold overridePost.
  cbn [RA_normal RA_break RA_continue RA_return] in *.
  eapply semax_pre_post; [ exact Epre | .. | exact S ];
    cbn [RA_normal RA_break RA_continue RA_return].
  - apply ENTAIL_refl.
  - exact BRK.
  - exact CONT.
  - exact RET.
Qed.

(** A piece that returns.  Its lemma is about the condition that the
    function has when it returns, [Q]; the function's contract may ask
    for another, [Q'], that follows from it. *)
Lemma use_returning_piece {Espec : OracleKind} {CS : compspecs} Delta P P' s
    rest Q Q' F Post :
  semax Delta P s (frame_ret_assert (function_body_ret_assert tint Q) F) ->
  ENTAIL Delta, P' |-- P ->
  RA_return Post
  = RA_return (frame_ret_assert (function_body_ret_assert tint Q') F) ->
  Q |-- Q' ->
  semax Delta P' (Ssequence s rest) Post.
Proof.
  intros S Epre RET QQ.
  apply semax_seq with FF; [ | apply semax_ff ].
  destruct Post as [n b c r]. unfold overridePost.
  cbn [RA_return] in RET. subst r.
  eapply semax_pre_post; [ exact Epre | .. | exact S ];
    unfold frame_ret_assert, function_body_ret_assert;
    cbn [RA_normal RA_break RA_continue RA_return].
  - apply andp_left2.
    replace (bind_ret None tint Q) with (FF : environ -> mpred)
      by reflexivity.
    rewrite FF_sepcon. apply FF_left.
  - apply andp_left2. rewrite FF_sepcon. apply FF_left.
  - apply andp_left2. rewrite FF_sepcon. apply FF_left.
  - intros vl. apply andp_left2.
    apply sepcon_derives; [ | apply derives_refl ].
    unfold bind_ret. destruct vl as [v | ].
    + apply andp_derives; [ apply derives_refl | ].
      intro rho. unfold_lift. apply QQ.
    + apply derives_refl.
Qed.

(** A piece that is the whole of what is to be proven: once round the
    loop from one place of its invariant. *)
Lemma use_whole {Espec : OracleKind} {CS : compspecs} Delta P s
    N B C R Post :
  semax Delta P s
    {| RA_normal := N; RA_break := B; RA_continue := C; RA_return := R |} ->
  ENTAIL Delta, N |-- RA_normal Post ->
  ENTAIL Delta, B |-- RA_break Post ->
  ENTAIL Delta, C |-- RA_continue Post ->
  (forall vl, ENTAIL Delta, R vl |-- RA_return Post vl) ->
  semax Delta P s Post.
Proof.
  intros S NRM BRK CONT RET.
  destruct Post as [n b c r].
  cbn [RA_normal RA_break RA_continue RA_return] in *.
  eapply semax_pre_post; [ apply ENTAIL_refl | .. | exact S ];
    cbn [RA_normal RA_break RA_continue RA_return].
  - exact NRM.
  - exact BRK.
  - exact CONT.
  - exact RET.
Qed.

(** The body of the loop begins with an empty statement.  VST drops it
    and puts one at the end, before it shows the body: the two are
    the same to prove. *)
Lemma once_round {Espec : OracleKind} {CS : compspecs} Delta P c Q :
  semax Delta P (Ssequence Sskip c) Q ->
  semax Delta P (Ssequence c Sskip) Q.
Proof.
  intros S.
  apply -> semax_seq_skip.
  apply <- semax_skip_seq.
  exact S.
Qed.

(** The same, for once round the loop that ends by a return. *)
Lemma use_returning_whole {Espec : OracleKind} {CS : compspecs} Delta P s
    Q F Post :
  semax Delta P s (frame_ret_assert (function_body_ret_assert tint Q) F) ->
  RA_return Post
  = RA_return (frame_ret_assert (function_body_ret_assert tint Q) F) ->
  semax Delta P s Post.
Proof.
  intros S RET.
  destruct Post as [n b c r].
  cbn [RA_return] in RET. subst r.
  eapply semax_pre_post; [ apply ENTAIL_refl | .. | exact S ];
    unfold frame_ret_assert, function_body_ret_assert;
    cbn [RA_normal RA_break RA_continue RA_return].
  - apply andp_left2.
    replace (bind_ret None tint Q) with (FF : environ -> mpred)
      by reflexivity.
    rewrite FF_sepcon. apply FF_left.
  - apply andp_left2. rewrite FF_sepcon. apply FF_left.
  - apply andp_left2. rewrite FF_sepcon. apply FF_left.
  - intros vl. apply andp_left2. apply derives_refl.
Qed.

(** Ways of ending that a piece does not have, and a return that is
    passed on as it is. *)
Ltac no_way := apply andp_left2; apply FF_left.
Ltac same_return := intros ?vl; apply andp_left2; apply derives_refl.

Import LiftNotation.

(** ** The [switch] over the mode

    Where the mode is known to be [n], the [switch] runs the case of
    [n] and the cases after it, and a [break] in them ends it. *)
Lemma switch_runs {Espec : OracleKind} {CS : compspecs} Delta Pre a Post n :
  is_int_type (typeof a) = true ->
  ENTAIL Delta, Pre |-- tc_expr Delta a ->
  ENTAIL Delta, Pre |-- local (`(eq (Vint (Int.repr n))) (eval_expr a)) ->
  0 <= n <= Int.max_unsigned ->
  semax Delta Pre (run_from n) (switch_ret_assert Post) ->
  semax Delta Pre (Sswitch a mode_cases) Post.
Proof.
  intros T TC V N S.
  apply (semax_switch_PQR n); try assumption.
  rewrite Int.unsigned_repr by assumption. exact S.
Qed.

(* In the body of the loop, with the mode read and known to be [n]:
   take the [switch] to the cases that run from [n]. *)
Ltac take_case n :=
  repeat match goal with
         | M := @abbreviate statement _ |- _ => unfold abbreviate in M; subst M
         end;
  try (apply -> semax_seq_skip);
  eapply (switch_runs _ _ _ _ n);
  [ reflexivity | solve [ entailer! ] | solve [ entailer! ] | rep_lia | ].

(* In the body of the loop: read the mode, and take the [switch] to the
   cases that run from [n]. *)
Ltac enter n :=
  first [ step; take_case n | forward; step; take_case n ].

(* The body of the loop as VST shows it, put as it is in the function. *)
Ltac whole_round :=
  repeat match goal with
         | M := @abbreviate statement _ |- _ => unfold abbreviate in M; subst M
         end;
  apply once_round.

(* Once round the loop ends where the loop's invariant asks. *)
Ltac same_normal :=
  repeat match goal with
         | P := @abbreviate ret_assert _ |- _ =>
             unfold abbreviate in P; subst P
         end;
  try simpl_ret_assert;
  apply andp_left2; apply derives_refl.

(** ** The globals

    A contract that says nothing of the program's globals gives a proof
    no name for them.  The pieces have one, since one of them stores
    the address of a string.  This rule gives the name: whatever the
    globals are, they are some [gv]. *)
Lemma with_gvars {Espec : OracleKind} {CS : compspecs} Delta P Q R c Post :
  (forall gv : globals,
     semax Delta (PROPx P (LOCALx (gvars gv :: Q) (SEPx R))) c Post) ->
  semax Delta (PROPx P (LOCALx Q (SEPx R))) c Post.
Proof.
  intros H.
  apply semax_pre
    with (EX gv : globals, PROPx P (LOCALx (gvars gv :: Q) (SEPx R)))%assert.
  - apply andp_left2.
    apply derives_trans
      with ((EX gv : globals, local (locald_denote (gvars gv)))%assert
            && PROPx P (LOCALx Q (SEPx R))).
    + apply andp_right; [ | apply derives_refl ].
      intro rho. unfold local, lift1. simpl.
      apply exp_right
        with (fun i => match Map.get (ge_of rho) i with
                       | Some b => Vptr b Ptrofs.zero
                       | None => Vundef
                       end).
      apply prop_right. reflexivity.
    + rewrite exp_andp1. apply exp_derives. intro gv.
      rewrite insert_local. apply derives_refl.
  - apply semax_extract_exists. exact H.
Qed.

(** ** Steps on a path where every test is decided *)

(* A branch that the values rule out. *)
Ltac dead := solve [ first [ absurd | int_absurd ] ].

(* A temporary that holds the result of a test on values with no
   variable in them holds 0 or 1: say which. *)
Ltac norm_bool :=
  repeat match goal with
         | |- context [temp ?x ?w] =>
             lazymatch w with
             | Vint (Int.repr _) => fail
             | Vlong _ => fail
             | _ => idtac
             end;
             first [ replace w with (Vint (Int.repr 0)) by reflexivity
                   | replace w with (Vint (Int.repr 1)) by reflexivity ]
         end.

(* Go on for as long as the next statement is one that [step] takes, or
   a test with a branch that is ruled out. *)
Ltac drive :=
  repeat first [ step; rewrite ?sub_repr; norm_bool
               | branch; try dead ].
