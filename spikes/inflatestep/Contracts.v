(** * Three contracts, and the proof of the first

    [inflateStateCheck] is the function [inflate] calls first.  Its
    contract here is for a stream that is in order, and it is proven
    against the function as clightgen gives it: the function has no
    jump and no structure copy.

    The two contracts for [inflate] are proven in [EndState.v] and
    [LastBlock.v], against [inflate] with its jumps removed and its
    structure copies split.

    The contracts are ours, and no one has read them.  The stream and
    the state are given field by field, and only the fields that the
    functions touch on these paths.  The modes are given as zlib's
    numbers: 16191 is TYPE, 16192 TYPEDO, 16206 CHECK, 16207 LENGTH and
    16208 DONE. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps.
Require Import inflate_clight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Abbreviation tstream := (Tstruct _z_stream_s noattr).
Abbreviation tstate := (Tstruct _inflate_state noattr).

(** A function of the type of [zalloc], and one of the type of [zfree].
    Nothing is said of what they do: the contract can never be used to
    call them. *)
Definition any_alloc : funspec :=
  WITH u : unit
  PRE [ tptr tvoid, tuint, tuint ] PROP (False) PARAMS () SEP ()
  POST [ tptr tvoid ] EX v : val, PROP () RETURN (v) SEP ().
Definition any_free : funspec :=
  WITH u : unit
  PRE [ tptr tvoid, tptr tvoid ] PROP (False) PARAMS () SEP ()
  POST [ tvoid ] PROP () RETURN () SEP ().

(** The stream is in order: it and its state point at each other, the
    two functions are there, and the mode is one of zlib's.  The answer
    is then 0, and nothing is changed.  The first field of the stream is
    here only so that the stream pointer may be compared with null. *)
Definition inflateStateCheck_spec : ident * funspec :=
 DECLARE _inflateStateCheck
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       nin : val, mode : Z
  PRE [ tptr tstream ]
    PROP (readable_share shs; 16180 <= mode <= 16211)
    PARAMS (strm)
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr mode)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr mode)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree).

(** [inflate], called when the mode is DONE and there is no window.  It
    answers [Z_STREAM_END], which is 1.  It sets the data type to the
    bits held, and 64 more if the last block has been seen.  The other
    fields are as they were.  What the buffers hold is not kept. *)
Definition inflate_done_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, n : Z, outp : val, sho : share,
       m : Z, tin : Z, tout : Z, total : Z, hold : Z, bits : Z, last : Z,
       wrap : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          0 < n <= Int.max_unsigned; 0 < m <= Int.max_unsigned;
          0 <= bits < 64)
    PARAMS (strm; Vint (Int.repr flush))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr n)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at_ shs tstream [StructField _data_type] strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16208)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr last)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr hold)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr bits)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ shi (tarray tuchar n) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 1))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr n)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type]
                  (Vint (Int.repr (bits + (if Int.eq (Int.repr last) Int.zero then 0 else 64)))) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16208)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr last)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr hold)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr bits)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ shi (tarray tuchar n) inp;
         data_at_ sho (tarray tuchar m) outp).

(** [inflate], called on a raw stream whose last block has been read:
    the mode is TYPE, the last-block flag is set, and no check follows.
    There is no window.  It drops the bits beyond a whole byte, sets
    the mode to DONE, and answers [Z_STREAM_END]. *)
Definition inflate_last_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, n : Z, outp : val, sho : share,
       m : Z, tin : Z, tout : Z, total : Z, hold : Z, bits : Z, last : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          0 < n <= Int.max_unsigned; 0 < m <= Int.max_unsigned;
          0 <= bits < 64; 0 <= hold <= Int64.max_unsigned;
          Int.repr last <> Int.zero)
    PARAMS (strm; Vint (Int.repr flush))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr n)) strm;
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
         field_at shs tstate [StructField _last] (Vint (Int.repr last)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr hold)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr bits)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ shi (tarray tuchar n) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 1))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr n)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type]
                  (Vint (Int.repr (bits - Z.land bits 7 + 64))) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16208)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr last)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold]
                  (Vlong (Int64.repr (Z.shiftr hold (Z.land bits 7)))) state;
         field_at shs tstate [StructField _bits]
                  (Vint (Int.repr (bits - Z.land bits 7))) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ shi (tarray tuchar n) inp;
         data_at_ sho (tarray tuchar m) outp).

Definition Gprog : funspecs := [inflateStateCheck_spec].

(** ** [inflateStateCheck], as it is *)

Lemma body_inflateStateCheck :
  semax_body Vprog Gprog f_inflateStateCheck inflateStateCheck_spec.
Proof.
  start_function.
  assert_PROP (isptr strm /\ isptr state /\ isptr zalloc /\ isptr zfree) as PTR
    by entailer!.
  destruct PTR as (Pstrm & Pstate & Palloc & Pfree).
  branch; [ not_null_test | null_absurd | ].
  step. forward.
  holds _t'1 (Vint (Int.repr 0))
    ltac:(clear - Palloc; destruct zalloc; try contradiction; reflexivity).
  branch; [ absurd | ].
  step. forward.
  holds _t'2 (Vint (Int.repr 0))
    ltac:(clear - Pfree; destruct zfree; try contradiction; reflexivity).
  branch; [ absurd | ].
  step. step.
  branch; [ not_null_test | null_absurd | ].
  step.
  forward; [ entailer!; apply denote_tc_test_eq_split; owned strm | ].
  assert (Same : force_val
                (sem_cast tint tbool
                   (eval_binop Cop.One (tptr tstream)
                      (tptr tstream) strm strm)) = Vint (Int.repr 0)).
  { clear - Pstrm. destruct strm; try contradiction. simpl.
    unfold sem_cmp_pp. simpl.
    destruct (eq_block b b); [ | congruence ].
    rewrite Ptrofs.eq_true. reflexivity. }
  rewrite Same. clear Same.
  branch; [ absurd | ].
  step. forward.
  holds _t'4 (Vint (Int.repr 0)) ltac:(in_range).
  branch; [ absurd | ].
  step. forward.
  holds _t'5 (Vint (Int.repr 0)) ltac:(in_range).
  branch; [ absurd | ].
  forward.
Qed.
