(** * [inflate] decodes a stream of stored blocks, in the specification's words

    The contract of [StoredBlocks.v] in [spikes/storedblocks], restated.

    Before, [stream] is a Deflate stream that stands for [data], as the
    specification says it, under the reading of RFC 1951 or under
    zlib's: [deflate stream data] or [zlib_deflate stream data].  And
    [stream] is the bytes of a list of stored blocks, as
    [stored_blocks] of [spikes/storedblocks] says.  The memory holds
    [stream], there is room for [data], and the rest is as in
    [StoredBlocks.v].

    After, the output holds [data], the mode is DONE, and the answer is
    [Z_STREAM_END].

    So: for a stream of stored blocks that the specification accepts,
    [inflate] writes what the specification says the stream stands for.

    Nothing is said before about what the blocks hold.  That [data] is
    the data of the blocks follows from two things: the stream of the
    blocks stands for their data, by [stored_blocks_stream] of
    [BlocksStream.v], and a stream stands for one data only, by the
    record's theorems [deflate_unique] and [zlib_deflate_unique].

    The contract is not proven by going through the function again.  It
    follows from the contract already proven, by VST's rule for a
    contract that asks more and promises less.

    That the stream is one of stored blocks is still said in the
    contract's own words, by the list [bs].  The specification has no
    word for it.

    It rests on what that contract rests on: the contract for [memcpy]
    in [Memcpy.v] of [spikes/storedcopy], which is assumed, and the two
    transformations, of which nothing is proven.  The contract is ours,
    and no one has read it. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Bytes Deflate DeflateZlib DeflateStreamFacts.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits Memcpy Blocks StoredBlocks BlocksStream.
Require Import inflate_clight.

Definition inflate_blocks_stream_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       inp : val, shi : share, bs : list block, stream : list Z,
       data : list Z, nin : Z, nout : Z,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          deflate stream data \/ zlib_deflate stream data;
          stored_blocks bs; stream = stream_of bs;
          nin = Zlength stream; nout = Zlength data;
          nin <= Int.max_unsigned;
          nout <= m <= Int.max_unsigned)
    PARAMS (strm; Vint (Int.repr 4))
    SEP (
field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr nin)) strm;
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
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at_ shs tstate [StructField _length] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nin) (vals stream) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 1))
    SEP (field_at shs tstream [StructField _next_in] (offset_val nin inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + nin))) strm;
         field_at shs tstream [StructField _next_out] (offset_val nout outp) strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr (m - nout))) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr (tout + nout))) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr 64)) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16208)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr 1)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr (total + nout))) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _length] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nin) (vals stream) inp;
         data_at sho (tarray tuchar m)
           (vals data ++ Zrepeat Vundef (m - nout)) outp).

(** The data that the specification says the stream stands for is the
    data of the blocks. *)
Lemma stream_stands_for (bs : list block) (stream data : list Z) :
  deflate stream data \/ zlib_deflate stream data ->
  stored_blocks bs -> stream = stream_of bs ->
  data = data_of bs.
Proof.
  intros D SB ->.
  destruct D as [D | D].
  - apply (deflate_unique (stream_of bs)); [ exact D | ].
    apply stored_blocks_stream; [ exact SB | exact (proj1 D) ].
  - apply (zlib_deflate_unique (stream_of bs)); [ exact D | ].
    apply stored_blocks_stream; [ exact SB | exact (proj1 D) ].
Qed.

(** The contract of [spikes/storedblocks] gives this one. *)
Lemma blocks_stream_sub :
  funspec_sub (snd inflate_stored_blocks_spec) (snd inflate_blocks_stream_spec).
Proof.
  do_funspec_sub.
  destruct w as [[[[[[[[[[[[[[[[[strm shs] state] zalloc] zfree] inp] shi] bs]
    stream] data] nin] nout] outp] sho] m] tin] tout] total].
  clear H.
  simpl. Intros.
  match goal with
  | D : deflate stream data \/ _, SB : stored_blocks bs,
    E : stream = stream_of bs |- _ =>
      pose proof (stream_stands_for bs stream data D SB E) as ED
  end.
  subst stream data.
  Exists (strm, shs, state, zalloc, zfree, inp, shi, bs, nin, nout, outp, sho,
          m, tin, tout, total) emp.
  simpl.
  entailer!.
  intros rho'. entailer!.
Qed.

(** So the function meets this one too.  VST's rule also asks that no
    parameter or temporary of the function is named twice, which is
    decided by computing. *)
Lemma body_inflate_blocks_stream :
  semax_body Vprog Gprog_copy f_inflate_split inflate_blocks_stream_spec.
Proof.
  eapply semax_body_funspec_sub.
  - apply body_inflate_stored_blocks.
  - apply blocks_stream_sub.
  - match goal with
    | |- list_norepet ?l =>
        assert (proj_sumbool (list_norepet_dec ident_eq l) = true) as D
          by (vm_compute; reflexivity);
        destruct (list_norepet_dec ident_eq l); [ assumption | discriminate D ]
    end.
Qed.
