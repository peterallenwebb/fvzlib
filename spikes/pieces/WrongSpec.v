(** * A contract for lengths that do not agree, and the places of its loop

    The first block of the input is a stored block, and the second of
    its two lengths is not the complement of the first.  [inflate] is
    called with [Z_FINISH] on a stream with no wrapper and no window.  It
    reads the five bytes, stores the message, and returns
    [Z_DATA_ERROR].

    The contract is less general than that of [spikes/badlengths]: there
    [flush] and [wrap] are any values, and here they are [Z_FINISH] and
    0, as the pieces have them. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State.

Definition inflate_wrong_lengths_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       inp : val, shi : share, rest : list Z, nin : Z,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z,
       b : Z, l0 : Z, l1 : Z, n0 : Z, n1 : Z, gv : globals
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          (nin = 5 + Zlength rest)%Z; nin <= Int.max_unsigned;
          0 < m <= Int.max_unsigned;
          0 <= b < 256; stored_header b;
          0 <= l0 < 256; 0 <= l1 < 256; 0 <= n0 < 256; 0 <= n1 < 256;
          (l0 + 256 * l1 + (n0 + 256 * n1) <> 65535)%Z)
    PARAMS (strm; Vint (Int.repr 4))
    GLOBALS (gv)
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
         (data_at shi (tarray tuchar nin) (vals (b :: l0 :: l1 :: n0 :: n1 :: rest)) inp);
         (data_at_ sho (tarray tuchar m) outp);
         field_at_ shs tstream [StructField _msg] strm)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (-3)))
    SEP (field_at shs tstream [StructField _next_in] (offset_val 5 inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr (nin - 5))) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + 5))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type]
           (Vint (Int.repr (32 + 64 * Z.land b 1))) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16209)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (Z.land b 1))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1))) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 32)) state;
         field_at_ shs tstate [StructField _length] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         (data_at shi (tarray tuchar nin) (vals (b :: l0 :: l1 :: n0 :: n1 :: rest)) inp);
         (data_at_ sho (tarray tuchar m) outp);
         field_at shs tstream [StructField _msg] (gv ___stringlit_13) strm).

(** ** What differs from place to place

    The loop is at one of three places: before the header is read, with
    the header read, and with the mode set to BAD. *)
Definition w_mode (ph : Z) : Z :=
  match ph with 0 => 16192 | 1 => 16193 | _ => 16209 end.
Definition w_last (b ph : Z) : Z :=
  match ph with 0 => 0 | _ => Z.land b 1 end.
Definition w_hold (b l0 l1 n0 n1 ph : Z) : Z :=
  match ph with
  | 0 => 0
  | 1 => Z.shiftr b 3
  | _ => l0 + 256 * l1 + 65536 * n0 + 16777216 * n1
  end.
Definition w_bits (ph : Z) : Z :=
  match ph with 0 => 0 | 1 => 5 | _ => 32 end.
Definition w_used (ph : Z) : Z :=
  match ph with 0 => 0 | 1 => 1 | _ => 5 end.
Definition w_msg (shs : share) (strm : val) (gv : globals) (ph : Z) : mpred :=
  match ph with
  | 0 | 1 => field_at_ shs tstream [StructField _msg] strm
  | _ => field_at shs tstream [StructField _msg] (gv ___stringlit_13) strm
  end.
Ltac at_w :=
  cbv beta iota delta [w_mode w_last w_hold w_bits w_used w_msg].

(** The state at place [ph]. *)
Definition w_at (strm : val) (shs : share) (state zalloc zfree inp : val)
    (nin : Z) (outp : val) (m tin tout total : Z)
    (v_hbuf v_last v_here : val) (gv : globals) (shi sho : share)
    (rest : list Z) (b l0 l1 n0 n1 : Z)
    (ph : Z) : environ -> mpred :=
     PROP ()
     LOCAL (gvars gv;
            temp _hold (Vlong (Int64.repr (w_hold b l0 l1 n0 n1 ph)));
            temp _bits (Vint (Int.repr (w_bits ph)));
            temp _have (Vint (Int.repr (nin - w_used ph)));
            temp _next (offset_val (w_used ph) inp);
            temp _left (Vint (Int.repr m)); temp _put outp;
            temp _in (Vint (Int.repr nin)); temp _out (Vint (Int.repr m));
            temp _ret (Vint (Int.repr 0)); temp _state state;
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
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr (w_mode ph))) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (w_last b ph))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at_ shs tstate [StructField _length] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ Tsh (tarray tuchar 4) v_hbuf;
         data_at_ Tsh (Tstruct __1195 noattr) v_last;
         data_at_ Tsh (Tstruct __1195 noattr) v_here;
         (data_at shi (tarray tuchar nin) (vals (b :: l0 :: l1 :: n0 :: n1 :: rest)) inp);
         (data_at_ sho (tarray tuchar m) outp);
         w_msg shs strm gv ph).

(** The invariant of the loop: the state at one of the three places. *)
Definition w_inv (strm : val) (shs : share) (state zalloc zfree inp : val)
    (nin : Z) (outp : val) (m tin tout total : Z)
    (v_hbuf v_last v_here : val) (gv : globals) (shi sho : share)
    (rest : list Z) (b l0 l1 n0 n1 : Z)
    : environ -> mpred :=
    (EX ph : Z,
     PROP (0 <= ph <= 2)
     LOCAL (gvars gv;
            temp _hold (Vlong (Int64.repr (w_hold b l0 l1 n0 n1 ph)));
            temp _bits (Vint (Int.repr (w_bits ph)));
            temp _have (Vint (Int.repr (nin - w_used ph)));
            temp _next (offset_val (w_used ph) inp);
            temp _left (Vint (Int.repr m)); temp _put outp;
            temp _in (Vint (Int.repr nin)); temp _out (Vint (Int.repr m));
            temp _ret (Vint (Int.repr 0)); temp _state state;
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
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr (w_mode ph))) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (w_last b ph))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at_ shs tstate [StructField _length] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at_ Tsh (tarray tuchar 4) v_hbuf;
         data_at_ Tsh (Tstruct __1195 noattr) v_last;
         data_at_ Tsh (Tstruct __1195 noattr) v_here;
         (data_at shi (tarray tuchar nin) (vals (b :: l0 :: l1 :: n0 :: n1 :: rest)) inp);
         (data_at_ sho (tarray tuchar m) outp);
         w_msg shs strm gv ph))%assert.

(** What the contract says of the return. *)
Definition w_post (strm : val) (shs : share) (state zalloc zfree inp : val)
    (nin : Z) (outp : val) (m tin tout total : Z)
    (v_hbuf v_last v_here : val) (gv : globals) (shi sho : share)
    (rest : list Z) (b l0 l1 n0 n1 : Z)
    : environ -> mpred :=
    PROP ()
    RETURN (Vint (Int.repr (-3)))
    SEP (field_at shs tstream [StructField _next_in] (offset_val 5 inp) strm;
         field_at shs tstream [StructField _avail_in] (Vint (Int.repr (nin - 5))) strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr (tin + 5))) strm;
         field_at shs tstream [StructField _next_out] outp strm;
         field_at shs tstream [StructField _avail_out] (Vint (Int.repr m)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr tout)) strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _data_type]
           (Vint (Int.repr (32 + 64 * Z.land b 1))) strm;
         field_at shs tstate [StructField _strm] strm state;
         field_at shs tstate [StructField _mode] (Vint (Int.repr 16209)) state;
         field_at shs tstate [StructField _last] (Vint (Int.repr (Z.land b 1))) state;
         field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at shs tstate [StructField _hold] (Vlong (Int64.repr (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1))) state;
         field_at shs tstate [StructField _bits] (Vint (Int.repr 32)) state;
         field_at_ shs tstate [StructField _length] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         (data_at shi (tarray tuchar nin) (vals (b :: l0 :: l1 :: n0 :: n1 :: rest)) inp);
         (data_at_ sho (tarray tuchar m) outp);
         field_at shs tstream [StructField _msg] (gv ___stringlit_13) strm).

