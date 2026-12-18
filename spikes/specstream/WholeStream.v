(** * [inflate] decodes a stream, in the specification's words

    The contract of [StoredCopy.v] in [spikes/storedcopy], restated.

    Before, [stream] is a Deflate stream that stands for [data], as the
    specification says it: [deflate_as r stream data], under any
    reading [r].  Its first block is stored and is the last: its bits
    begin with a set BFINAL and [number_bits 2 0], which is how the
    rules of [blocks] in [spec/format/Deflate.v] begin such a block.
    The data is not empty.  The memory holds [stream], there is room
    for [data], and the rest is as in [StoredCopy.v].

    After, the output holds [data], the mode is DONE, and the answer is
    [Z_STREAM_END].

    So: for a stream of this kind that the specification accepts,
    [inflate] writes what the specification says the stream stands for.

    The contract is not proven by going through the function again.  It
    follows from the contract already proven, by VST's rule for a
    contract that asks more and promises less, and by
    [stored_stream_bytes] of [StoredStream.v].

    It rests on what that contract rests on: the contract for [memcpy]
    in [Memcpy.v] of [spikes/storedcopy], which is assumed, and the two
    transformations, of which nothing is proven.  The contract is ours,
    and no one has read it. *)

Require Import VST.floyd.proofauto.
From fvzlib.format Require Import Bytes Deflate.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits HeaderLink Memcpy StoredCopy StoredStream.
Require Import inflate_clight.

Definition inflate_stored_stream_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       inp : val, shi : share, r : reading, stream : list Z, data : list Z,
       body : list bool,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          deflate_as r stream data;
          bits_of_bytes stream = true :: number_bits 2 0 ++ body;
          data <> [];
          Zlength data <= m <= Int.max_unsigned)
    PARAMS (strm; Vint (Int.repr 4))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr (Zlength stream))) strm;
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
         data_at shi (tarray tuchar (Zlength stream))
           (map Vint (map Int.repr stream)) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 1))
    SEP (field_at shs tstream [StructField _next_in] (offset_val (Zlength stream) inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + Zlength stream))) strm;
         field_at shs tstream [StructField _next_out] (offset_val (Zlength data) outp) strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr (m - Zlength data))) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr (tout + Zlength data))) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr 64)) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16208)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr 1)) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr (total + Zlength data))) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _length] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar (Zlength stream))
           (map Vint (map Int.repr stream)) inp;
         data_at sho (tarray tuchar m)
           (map Vint (map Int.repr data) ++ Zrepeat Vundef (m - Zlength data)) outp).

(** The contract of [spikes/storedcopy] gives this one. *)
Lemma stored_stream_sub :
  funspec_sub (snd inflate_stored_copy_spec) (snd inflate_stored_stream_spec).
Proof.
  do_funspec_sub.
  destruct w as [[[[[[[[[[[[[[[[strm shs] state] zalloc] zfree] inp] shi] r]
    stream] data] body] outp] sho] m] tin] tout] total].
  clear H.
  simpl. Intros.
  match goal with
  | D : deflate_as r stream data, F : bits_of_bytes stream = _ |- _ =>
      destruct (stored_stream_bytes r stream data body D F)
        as (b & l0 & l1 & n0 & n1 & pad & S & HB & Bb & Bl0 & Bl1 & Bn0 & Bn1
            & AB & LN & SUM)
  end.
  subst stream.
  destruct (header_in_words b true pad Bb HB) as (SH & L1 & _).
  assert (Zlength (b :: l0 :: l1 :: n0 :: n1 :: data) = 5 + Zlength data) as ZL
    by (rewrite !Zlength_cons; lia).
  rewrite ZL.
  assert (Zlength data = l0 + 256 * l1) as LZ
    by (rewrite Zlength_correct; exact LN).
  assert (0 < Zlength data) as PD.
  { destruct data; [ contradiction | ].
    rewrite Zlength_cons. pose proof (Zlength_nonneg data). lia. }
  unfold is_byte in Bb, Bl0, Bl1, Bn0, Bn1.
  Exists (strm, shs, state, zalloc, zfree, inp, shi, data, Zlength data, outp,
          sho, m, tin, tout, total, b, l0, l1, n0, n1) emp.
  simpl.
  entailer!.
  intros rho'. entailer!.
Qed.

(** So the function meets this one too.  VST's rule also asks that no
    parameter or temporary of the function is named twice, which is
    decided by computing. *)
Lemma body_inflate_stored_stream :
  semax_body Vprog Gprog_copy f_inflate_split inflate_stored_stream_spec.
Proof.
  eapply semax_body_funspec_sub.
  - apply body_inflate_stored_copy.
  - apply stored_stream_sub.
  - match goal with
    | |- list_norepet ?l =>
        assert (proj_sumbool (list_norepet_dec ident_eq l) = true) as D
          by (vm_compute; reflexivity);
        destruct (list_norepet_dec ident_eq l); [ assumption | discriminate D ]
    end.
Qed.

(** ** Nothing is lost by the specification's words

    Every stream that the contract of [spikes/storedcopy] takes, whose
    data are bytes, is a Deflate stream under any reading, it stands for
    that data, and its first block is stored and is the last. *)
Lemma copy_streams_are_streams (r : reading) (b l0 l1 n0 n1 : Z)
    (data : list Z) :
  0 <= b < 256 -> stored_header b -> Z.land b 1 = 1 ->
  0 <= l0 < 256 -> 0 <= l1 < 256 -> 0 <= n0 < 256 -> 0 <= n1 < 256 ->
  l0 + 256 * l1 + (n0 + 256 * n1) = 65535 ->
  Zlength data = l0 + 256 * l1 ->
  all_bytes data ->
  deflate_as r (b :: l0 :: l1 :: n0 :: n1 :: data) data /\
  exists body,
    bits_of_bytes (b :: l0 :: l1 :: n0 :: n1 :: data)
    = true :: number_bits 2 0 ++ body.
Proof.
  intros Bb SH L1 Bl0 Bl1 Bn0 Bn1 SUM LN AB.
  destruct (header_has_words b Bb SH) as (final & pad & HB).
  destruct (header_in_words b final pad Bb HB) as (_ & LF & _).
  destruct final; [ | lia ].
  apply (bytes_stored_stream r b l0 l1 n0 n1 pad data); try assumption.
  rewrite <- Zlength_correct. exact LN.
Qed.
