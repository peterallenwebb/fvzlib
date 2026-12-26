(** * A contract for [inflate] that takes up where a call left off

    The function is [inflate] with its jumps removed and its structure
    copies split.

    Before the call the decoder is at the start of a stored block, or in
    its first five bytes, with the bytes [done] of the five read.  The
    caller gives the bytes [new], at least one, and no more than are
    left of the five.  The first of the five is the header of a stored
    block.  The argument [flush] is not [Z_FINISH] and not [Z_TREES].

    After the call the decoder is where it is when [done ++ new] have
    been read.  The function answers [Z_OK].  The bytes given are
    counted as used, and nothing is written.

    The state before and the state after are the one predicate,
    [between].  So what one call leaves is what the next call asks for,
    whatever the cut.  Nothing in what the call asks for is about the
    buffer that [done] came from. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import inflate_clight.
Require Import Held.

Definition inflate_piece_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       flush : Z, inp : val, shi : share, outp : val, sho : share, m : Z,
       tin : Z, tout : Z, total : Z, wrap : Z,
       done : list Z, new : list Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          0 < m <= Int.max_unsigned;
          Int.min_signed <= flush <= Int.max_signed; flush <> 4; flush <> 6;
          Forall is_byte done; Forall is_byte new;
          0 < Zlength new; Zlength done + Zlength new <= 5;
          stored_header (Znth 0 (done ++ new));
          (Zlength done + Zlength new = 5)%Z -> lengths_ok (done ++ new))
    PARAMS (strm; Vint (Int.repr flush))
    SEP (field_at shs tstream [StructField _next_in] inp strm;
         field_at shs tstream [StructField _avail_in]
           (Vint (Int.repr (Zlength new))) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr tin)) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at_ shs tstream [StructField _data_type] strm;
         between shs strm state zalloc zfree wrap total done;
         data_at shi (tarray tuchar (Zlength new))
           (map Vint (map Int.repr new)) inp;
         data_at_ sho (tarray tuchar m) outp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in]
           (offset_val (Zlength new) inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr 0)) strm;
         field_at shs tstream [StructField _total_in]
           (Vlong (Int64.repr (tin + Zlength new))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _data_type]
           (Vint (Int.repr (bits_after (done ++ new)
                            + 64 * last_after (done ++ new)))) strm;
         between shs strm state zalloc zfree wrap total (done ++ new);
         data_at shi (tarray tuchar (Zlength new))
           (map Vint (map Int.repr new)) inp;
         data_at_ sho (tarray tuchar m) outp).
