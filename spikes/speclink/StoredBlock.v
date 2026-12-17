(** * [inflate] reads the header of a stored block, in the specification's words

    The contract of [StoredHeaders.v] in [spikes/headerbits], restated.

    Before, the byte [b] is said to begin a block of type 0 as the
    specification says it: its bits are [final :: number_bits 2 0 ++ pad].
    That is how the rules of [blocks] in [spec/format/Deflate.v] begin a
    block, with [btype] at 0, and [pad] is the pad of [stored].

    After, the last-block flag is [final], the mode is STORED, and no
    bits are held: the pad has been dropped.  The data type is 64 if
    [final], and 0 if not.

    The contract is not proven by going through the function again.  It
    follows from the contract already proven, by VST's rule for a
    contract that asks more and promises less, and by the facts of
    [HeaderLink.v].

    This joins two statements about one byte.  It does not say that
    [inflate] decodes what the specification says a stream stands for.
    The contract is ours, and no one has read it.  That the two
    transformations keep the behaviour of the function is not proven. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Deflate.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits StoredHeaders HeaderLink.
Require Import inflate_clight.

Definition inflate_stored_block_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, nb : Z, rest : list val,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z,
       wrap : Z, b : Z, final : bool, pad : list bool
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          0 < nb; Zlength rest = nb - 1; 0 < m <= Int.max_unsigned;
          Int.min_signed <= flush <= Int.max_signed; flush <> 4;
          0 <= b < 256;
          bits_of_byte b = final :: number_bits 2 0 ++ pad)
    PARAMS (strm; Vint (Int.repr flush))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 1)) strm;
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
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nb) (Vint (Int.repr b) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] (offset_val 1 inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + 1))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr (if final then 64 else 0))) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16193)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (if final then 1 else 0))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr wrap)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nb) (Vint (Int.repr b) :: rest) inp;
         data_at_ sho (tarray tuchar m) outp).


(** The contract of [spikes/headerbits] gives this one. *)
Lemma stored_block_sub :
  funspec_sub (snd inflate_stored_any_spec) (snd inflate_stored_block_spec).
Proof.
  do_funspec_sub.
  destruct w as [[[[[[[[[[[[[[[[[[[strm shs] state] zalloc] zfree] flush] inp]
    shi] nb] rest] outp] sho] m] tin] tout] total] wrap] b] final] pad].
  clear H.
  Exists (strm, shs, state, zalloc, zfree, flush, inp, shi, nb, rest, outp,
          sho, m, tin, tout, total, wrap, b) emp.
  simpl. Intros.
  match goal with
  | HB : bits_of_byte b = _ |- _ =>
      destruct (header_in_words b final pad ltac:(assumption) HB) as (S & L & _)
  end.
  entailer!.
  intros rho' V R. rewrite L.
  destruct final; simpl Z.mul; entailer!.
Qed.

(** So the function meets this one too.  VST's rule also asks that no
    parameter or temporary of the function is named twice, which is
    decided by computing. *)
Lemma body_inflate_stored_block :
  semax_body Vprog Gprog f_inflate_split inflate_stored_block_spec.
Proof.
  eapply semax_body_funspec_sub.
  - apply body_inflate_stored_any.
  - apply stored_block_sub.
  - match goal with
    | |- list_norepet ?l =>
        assert (proj_sumbool (list_norepet_dec ident_eq l) = true) as D
          by (vm_compute; reflexivity);
        destruct (list_norepet_dec ident_eq l); [ assumption | discriminate D ]
    end.
Qed.
