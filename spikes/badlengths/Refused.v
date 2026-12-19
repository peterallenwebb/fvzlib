(** * [inflate] rejects bytes that the specification rejects

    The contract of [WrongLengths.v], restated with the specification.

    Before, the first byte begins a block of type 0 as the specification
    says it: its bits are a first bit, [number_bits 2 0] and a pad.  The
    bytes after the five are numbers, as the specification has bytes.

    After, beside what [WrongLengths.v] says, the contract states a
    fact: under no reading [r] and for no [data] is
    [deflate_as r] of these bytes and [data] so.  The specification
    takes the bytes as no stream, and [inflate] answers [Z_DATA_ERROR].

    The fact does not depend on what the function did.  It is in the
    contract so that one statement says both things.  It is
    [wrong_lengths_no_stream] of [NoStream.v].

    The contract is not proven by going through the function again.  It
    follows from the contract already proven, by VST's rule for a
    contract that asks more and promises less.

    This is one kind of bytes that the specification rejects.  The
    contract does not say that [inflate] rejects everything the
    specification does.  The contract is ours, and no one has read it.
    That the two transformations keep the behaviour of the function is
    not proven. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Bytes Deflate.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits HeaderLink WrongLengths NoStream.
Require Import inflate_clight.

Definition inflate_refuses_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, rest : list Z,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z,
       wrap : Z, b : Z, l0 : Z, l1 : Z, n0 : Z, n1 : Z, gv : globals
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          5 + Zlength rest <= Int.max_unsigned;
          0 < m <= Int.max_unsigned;
          Int.min_signed <= flush <= Int.max_signed;
          0 <= b < 256;
          exists final pad, bits_of_byte b = final :: number_bits 2 0 ++ pad;
          0 <= l0 < 256; 0 <= l1 < 256; 0 <= n0 < 256; 0 <= n1 < 256;
          (l0 + 256 * l1 + (n0 + 256 * n1) <> 65535)%Z)
    PARAMS (strm; Vint (Int.repr flush))
    GLOBALS (gv)
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in]
           (Vint (Int.repr (5 + Zlength rest))) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at_ shs tstream [StructField _data_type] strm;
         field_at_ shs tstream [StructField _msg] strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16191)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar (5 + Zlength rest)) (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
            :: Vint (Int.repr n0) :: Vint (Int.repr n1)
            :: map Vint (map Int.repr rest)) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP (forall (r : reading) (data : list Z),
            ~ deflate_as r (b :: l0 :: l1 :: n0 :: n1 :: rest) data)
    RETURN (Vint (Int.repr (-3)))
    SEP (field_at shs tstream [StructField _next_in] (offset_val 5 inp) strm;
         field_at shs tstream [StructField _avail_in]
           (Vint (Int.repr (Zlength rest))) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + 5))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type]
           (Vint (Int.repr (32 + 64 * Z.land b 1))) strm;
         field_at shs tstream [StructField _msg] (gv ___stringlit_13) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16209)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (Z.land b 1))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold]
           (Vlong (Int64.repr (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1)%Z))
           state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 32)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar (5 + Zlength rest)) (Vint (Int.repr b) :: Vint (Int.repr l0) :: Vint (Int.repr l1)
            :: Vint (Int.repr n0) :: Vint (Int.repr n1)
            :: map Vint (map Int.repr rest)) inp;
         data_at_ sho (tarray tuchar m) outp).

(** The contract of [WrongLengths.v] gives this one. *)
Lemma refuses_sub :
  funspec_sub (snd inflate_bad_lengths_spec) (snd inflate_refuses_spec).
Proof.
  do_funspec_sub.
  destruct w as [[[[[[[[[[[[[[[[[[[[[strm shs] state] zalloc] zfree] flush]
    inp] shi] rest] outp] sho] m] tin] tout] total] wrap] b] l0] l1] n0] n1]
    gv].
  clear H.
  simpl. Intros.
  match goal with
  | H : exists final pad, _ |- _ => destruct H as (final & pad & HB)
  end.
  match goal with
  | Bb : 0 <= b < 256 |- _ =>
      destruct (header_in_words b final pad Bb HB) as (SH & _ & _)
  end.
  assert (forall (r : reading) (data : list Z),
          ~ deflate_as r (b :: l0 :: l1 :: n0 :: n1 :: rest) data) as NS.
  { intros r data.
    apply (wrong_lengths_no_stream r b l0 l1 n0 n1 final pad rest data HB);
      unfold is_byte; assumption. }
  Exists (strm, shs, state, zalloc, zfree, flush, inp, shi,
          map Vint (map Int.repr rest), outp, sho, m, tin, tout, total, wrap,
          b, l0, l1, n0, n1, gv) emp.
  simpl. rewrite !Zlength_map.
  entailer!.
  intros rho'. entailer!.
Qed.

(** So the function meets this one too.  VST's rule also asks that no
    parameter or temporary of the function is named twice, which is
    decided by computing. *)
Lemma body_inflate_refuses :
  semax_body Vprog Gprog f_inflate_split inflate_refuses_spec.
Proof.
  eapply semax_body_funspec_sub.
  - apply body_inflate_bad_lengths.
  - apply refuses_sub.
  - match goal with
    | |- list_norepet ?l =>
        assert (proj_sumbool (list_norepet_dec ident_eq l) = true) as D
          by (vm_compute; reflexivity);
        destruct (list_norepet_dec ident_eq l); [ assumption | discriminate D ]
    end.
Qed.
