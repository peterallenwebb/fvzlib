(** * [inflate] with no input

    The function is [inflate] with its jumps removed and its structure
    copies split, as [spikes/structcopies] makes it.

    The contract: the mode is TYPE, the last block has not been seen,
    fewer than three bits are held, there is no window, and no byte of
    input is available.  The function sets the mode to TYPEDO, as it
    does on every call from TYPE, sets the data type to the bits held,
    and answers [Z_BUF_ERROR], which is -5.  Nothing else is changed.

    The proof enters the case of TYPEDO and meets NEEDBITS(3).  That is
    a loop that runs once, around a [while] loop, around PULLBYTE, which
    is a loop that runs once and holds a copy of the code at
    [inf_leave].  No byte is to be had, so that copy runs and returns.

    The contract is ours, and no one has read it.  That the two
    transformations keep the behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import inflate_clight.

(** The input pointer points at something, so that it may be compared
    with null, and nothing is said of what. *)
Definition inflate_no_input_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, nb : Z, outp : val, sho : share,
       m : Z, tin : Z, tout : Z, total : Z, hold : Z, bits : Z, wrap : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          0 < nb; 0 < m <= Int.max_unsigned; 0 <= bits < 3)
    PARAMS (strm; Vint (Int.repr flush))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at_ shs tstream [StructField _data_type] strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16191)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr hold)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr bits)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ shi (tarray tuchar nb) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (-5)))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr bits)) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16192)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr hold)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr bits)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ shi (tarray tuchar nb) inp;
         data_at_ sho (tarray tuchar m) outp).

Lemma body_inflate_no_input :
  semax_body Vprog Gprog f_inflate_split inflate_no_input_spec.
Proof.
  start_function.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  forward_call (strm, shs, state, zalloc, zfree, inp, 16191).
  branch; [ contradiction | ].
  step.
  forward.
  rewrite (not_null outp) by assumption.
  branch; [ contradiction | ].
  step.
  branch; [ null_absurd | ].
  step.
  branch; [ contradiction | ].
  step. step. step.
  branch; [ | absurd ].
  step.
  loop_once (do 6 forward).
  step. step. step.
  match goal with
  | |- semax _ ?P (Ssequence (Sloop _ _) _) _ =>
      forward_loop P continue: (PROP (False) LOCAL () SEP ())
        break: (PROP (False) LOCAL () SEP ())
  end.
  - entailer!.
  - step.
    forward_if.
    all: try other_case.
    forget_other_cases.
    step.
    branch; [ absurd | ].
    (* NEEDBITS(3): no byte is to be had, and the function leaves *)
    repeat apply seq_assoc1. apply semax_seq with FF; [ | apply semax_ff ].
    apply semax_once_any. abbreviate_semax.
    match goal with |- semax _ ?P _ _ => forward_while P end.
    + entailer!.
    + entailer!.
    + (* PULLBYTE: no byte is left, and the code at the label runs *)
      apply semax_once_any. abbreviate_semax.
      branch; [ | absurd ].
      loop_once (do 6 forward).
      step.
      branch; [ absurd | ].
      step.
      branch; [ absurd | ].
      step.
      branch; [ absurd | ].
      step.
      branch; [ absurd | ].
      step. step. step. step.
      rewrite !Int.sub_idem.
      step. step. step. step. step. step.
      step.
      change (Int.unsigned Int.zero) with 0. rewrite !Int64.add_zero.
      join.
      { forward. holds _t'103 (Vint (Int.repr 0)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      { forward. apply ENTAIL_refl. }
      branch; [ absurd | ].
      step.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      join; [ absurd | | ].
      { forward. forward. holds _t'106 (Vint (Int.repr 0)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      forward.
      rewrite !Int.add_zero.
      join; [ | absurd | ].
      { forward. holds _t'108 (Vint (Int.repr 1)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      join; [ forward; apply ENTAIL_refl | absurd | ].
      join; [ | absurd | ].
      { forward. holds _t'110 (Vint (Int.repr 1)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      branch; [ | absurd ].
      step.
      forward.
      cancel.
    + lia.
Qed.
