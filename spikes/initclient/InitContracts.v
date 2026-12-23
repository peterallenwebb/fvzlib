(** * Contracts for making a state, using it, and ending it

    **This file has statements and no proof,** but for the two facts
    marked "computed" below.  They were drafted for the owner to read
    before any proof was begun, as the owner decided on 2026-12-20, and
    the owner said on 2026-12-22 that they stand.

    Since then some are proven, in other files of this spike, and the
    README says which.  The contracts are as the owner read them.

    The contracts are for one path through each function: a raw stream,
    zlib's own functions for memory, and no window.

    - Four contracts are assumed, for functions from outside:
      [memcpy], which is the one of [spikes/storedcopy] and is not
      repeated here; [memset]; [zcalloc]; and [zcfree].
    - Seven would be proven: [inflateStateCheck], [inflateResetKeep],
      [inflateReset], [inflateReset2], [inflateInit2_], [inflate] and
      [inflateEnd].
    - And one for the [main] of the client.

    The modes are zlib's numbers: 16180 is HEAD, the first, and 16211 is
    SYNC, the last.  16191 is TYPE and 16208 is DONE.  The answers are
    zlib's too: 0 is [Z_OK], 1 is [Z_STREAM_END] and -4 is
    [Z_MEM_ERROR]. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Arrays Memcpy Blocks.
Require Import inflate_clight.

(** ** The state, all of it

    The state of [inflate] is one structure of 7176 bytes with 37
    fields.  A contract names the fields its function touches.  A
    function that makes the state, or gives it back, has to speak of
    all of it. *)

(** The fields of the state, in order.  Computed. *)
Definition state_fields : list ident :=
  map name_member (co_members (get_co _inflate_state)).

Example state_fields_are :
  state_fields =
  [_strm; _mode; _last; _wrap; _reqwrap; _havedict; _flags; _dmax;
   _check; _total; _head; _reqbits; _wbits; _wsize; _whave; _wnext;
   _window; _hold; _bits; _length; _offset; _extra; _lencode; _distcode;
   _lenbits; _distbits; _ncode; _nlen; _ndist; _have; _next; _lens;
   _work; _codes; _sane; _back; _was].
Proof. reflexivity. Qed.

(** Where no field lies: three gaps of four bytes, which the compiler
    leaves so that the fields after them are aligned.  The numbers are
    those of this target. *)
Definition state_gaps : list (Z * Z) := [(36, 40); (84, 88); (7172, 7176)].

(* The gaps, found by walking the fields. *)
Fixpoint gaps_from (at_ : Z) (l : list (Z * Z)) (size : Z) : list (Z * Z) :=
  match l with
  | [] => if Z.eq_dec at_ size then [] else [(at_, size)]
  | (lo, n) :: rest =>
      (if Z.eq_dec at_ lo then [] else [(at_, lo)]) ++ gaps_from (lo + n) rest size
  end.

(** The gaps are those, and no other.  Computed. *)
Example state_gaps_are :
  gaps_from 0
    (map (fun i => (nested_field_offset tstate [StructField i],
                    sizeof (nested_field_type tstate [StructField i])))
         state_fields)
    (sizeof tstate)
  = state_gaps.
Proof. reflexivity. Qed.

Definition state_padding (sh : share) (state : val) : mpred :=
  fold_right sepcon emp
    (map (fun g => memory_block sh (snd g - fst g) (offset_val (fst g) state))
         state_gaps).

(** [state_rest named sh state]: every field of the state that is not in
    [named], each holding some value or none, and the gaps.  With the
    fields in [named] it is the whole state. *)
Definition state_rest (named : list ident) (sh : share) (state : val) : mpred :=
  fold_right sepcon (state_padding sh state)
    (map (fun i => field_at_ sh tstate [StructField i] state)
         (filter (fun i => negb (existsb (Pos.eqb i) named)) state_fields)).

(** Where the tables of codes are, inside the state. *)
Definition codes_of (state : val) : val :=
  field_address tstate [StructField _codes] state.

(** The state as [inflateInit2_] leaves it, for a raw stream with a
    window of [2^w] bytes that has not been asked for yet.  Each line is
    one assignment of [inflateInit2_], [inflateReset2], [inflateReset]
    or [inflateResetKeep].  [length] is named, with no value, because
    the contract for [inflate] names it. *)
Definition made_fields : list ident :=
  [_strm; _mode; _last; _wrap; _reqwrap; _havedict; _flags; _dmax;
   _total; _head; _reqbits; _wbits; _wsize; _whave; _wnext; _window;
   _hold; _bits; _length; _lencode; _distcode; _next; _sane; _back].

Definition state_made (strm : val) (w : Z) (state : val) : mpred :=
 (field_at Ews tstate [StructField _strm] strm state *
  field_at Ews tstate [StructField _mode] (Vint (Int.repr 16180)) state *
  field_at Ews tstate [StructField _last] (Vint (Int.repr 0)) state *
  field_at Ews tstate [StructField _wrap] (Vint (Int.repr 0)) state *
  field_at Ews tstate [StructField _reqwrap] (Vint (Int.repr 0)) state *
  field_at Ews tstate [StructField _havedict] (Vint (Int.repr 0)) state *
  field_at Ews tstate [StructField _flags] (Vint (Int.repr (-1))) state *
  field_at Ews tstate [StructField _dmax] (Vint (Int.repr 32768)) state *
  field_at Ews tstate [StructField _total] (Vlong (Int64.repr 0)) state *
  field_at Ews tstate [StructField _head] nullval state *
  field_at Ews tstate [StructField _reqbits] (Vint (Int.repr w)) state *
  field_at Ews tstate [StructField _wbits] (Vint (Int.repr w)) state *
  field_at Ews tstate [StructField _wsize] (Vint (Int.repr 0)) state *
  field_at Ews tstate [StructField _whave] (Vint (Int.repr 0)) state *
  field_at Ews tstate [StructField _wnext] (Vint (Int.repr 0)) state *
  field_at Ews tstate [StructField _window] nullval state *
  field_at Ews tstate [StructField _hold] (Vlong (Int64.repr 0)) state *
  field_at Ews tstate [StructField _bits] (Vint (Int.repr 0)) state *
  field_at_ Ews tstate [StructField _length] state *
  field_at Ews tstate [StructField _lencode] (codes_of state) state *
  field_at Ews tstate [StructField _distcode] (codes_of state) state *
  field_at Ews tstate [StructField _next] (codes_of state) state *
  field_at Ews tstate [StructField _sane] (Vint (Int.repr 1)) state *
  field_at Ews tstate [StructField _back] (Vint (Int.repr (-1))) state *
  state_rest made_fields Ews state)%logic.

(** ** Assumed: [memset]

    [n] bytes that can be written at [p].  After the call each holds
    the byte [c], and the answer is [p].  The length is kept to 32 bits
    and [c] to a byte, which is more than [memset] needs. *)
Definition memset_spec : ident * funspec :=
 DECLARE _memset
  WITH sh : share, p : val, c : Z, n : Z
  PRE [ tptr tvoid, tint, tulong ]
    PROP (writable_share sh; 0 <= c <= 255; 0 <= n <= Int.max_unsigned)
    PARAMS (p; Vint (Int.repr c); Vlong (Int64.repr n))
    SEP (memory_block sh n p)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (p)
    SEP (data_at sh (tarray tuchar n) (Zrepeat (Vint (Int.repr c)) n) p).

Section TOKEN.

(** ** Assumed: [zcalloc] and [zcfree], zlib's own functions for memory

    [token p n] is meant as: [p] is a block of [n] bytes that [zcalloc]
    gave and that has not been given back.  Nothing here says so: it is
    any predicate, and the two contracts are true of the C for a fit
    one only.  The statement at the end asks them of one token. *)
Variable token : val -> Z -> mpred.

(** [zcalloc] answers null, or a block of [items * size] bytes that can
    be written and is aligned to 8 bytes, with its token.  The product
    has to fit in 32 bits.  The block's contents are not said. *)
Definition zcalloc_spec : ident * funspec :=
 DECLARE _zcalloc
  WITH opaque : val, items : Z, size : Z
  PRE [ tptr tvoid, tuint, tuint ]
    PROP (0 <= items <= Int.max_unsigned; 0 <= size <= Int.max_unsigned;
          items * size <= Int.max_unsigned)
    PARAMS (opaque; Vint (Int.repr items); Vint (Int.repr size))
    SEP ()
  POST [ tptr tvoid ]
    EX p : val,
    PROP ()
    RETURN (p)
    SEP (if eq_dec p nullval then emp
         else (!! malloc_compatible (items * size) p
               && (token p (items * size) * memory_block Ews (items * size) p)%logic)).

(** [zcfree] takes a block with its token.  Both are gone afterwards. *)
Definition zcfree_spec : ident * funspec :=
 DECLARE _zcfree
  WITH opaque : val, p : val, n : Z
  PRE [ tptr tvoid, tptr tvoid ]
    PROP ()
    PARAMS (opaque; p)
    SEP (token p n; memory_block Ews n p)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP ().

(** ** [inflateStateCheck]

    The contract of [spikes/inflatestep], which is proven there, but for
    one thing: the stream and the state may be held with two shares.
    The stream of the client is a variable of [main], and its state
    comes from [zcalloc].  VST gives those two different shares, and the
    contracts so far ask for one. *)
Definition inflateStateCheck_shares_spec : ident * funspec :=
 DECLARE _inflateStateCheck
  WITH strm : val, shs : share, sht : share, state : val, zalloc : val,
       zfree : val, nin : val, mode : Z
  PRE [ tptr tstream ]
    PROP (readable_share shs; readable_share sht; 16180 <= mode <= 16211)
    PARAMS (strm)
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr mode)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr mode)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree).

(** ** [inflateResetKeep], for a raw stream

    The stream is in order and its state says a raw stream.  The
    function sets the counts of the stream to 0, and fourteen fields of
    the state, and answers [Z_OK].  The fields it sets may hold anything
    before, or nothing, but the mode: it is read first, and is in range. *)
Definition inflateResetKeep_spec : ident * funspec :=
 DECLARE _inflateResetKeep
  WITH strm : val, shs : share, sht : share, state : val, zalloc : val,
       zfree : val, nin : val, mode : Z
  PRE [ tptr tstream ]
    PROP (writable_share shs; writable_share sht; 16180 <= mode <= 16211)
    PARAMS (strm)
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at_ shs tstream [StructField _total_in] strm;
         field_at_ shs tstream [StructField _total_out] strm;
         field_at_ shs tstream [StructField _msg] strm;
         field_at_ shs tstream [StructField _data_type] strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr mode)) state;
         field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at_ sht tstate [StructField _last] state;
         field_at_ sht tstate [StructField _havedict] state;
         field_at_ sht tstate [StructField _flags] state;
         field_at_ sht tstate [StructField _dmax] state;
         field_at_ sht tstate [StructField _total] state;
         field_at_ sht tstate [StructField _head] state;
         field_at_ sht tstate [StructField _hold] state;
         field_at_ sht tstate [StructField _bits] state;
         field_at_ sht tstate [StructField _lencode] state;
         field_at_ sht tstate [StructField _distcode] state;
         field_at_ sht tstate [StructField _next] state;
         field_at_ sht tstate [StructField _sane] state;
         field_at_ sht tstate [StructField _back] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr 0)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr 0)) strm;
         field_at shs tstream [StructField _msg] nullval strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr 0)) strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr 16180)) state;
         field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _havedict] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _flags] (Vint (Int.repr (-1))) state;
         field_at sht tstate [StructField _dmax] (Vint (Int.repr 32768)) state;
         field_at sht tstate [StructField _total] (Vlong (Int64.repr 0)) state;
         field_at sht tstate [StructField _head] nullval state;
         field_at sht tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at sht tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _lencode] (codes_of state) state;
         field_at sht tstate [StructField _distcode] (codes_of state) state;
         field_at sht tstate [StructField _next] (codes_of state) state;
         field_at sht tstate [StructField _sane] (Vint (Int.repr 1)) state;
         field_at sht tstate [StructField _back] (Vint (Int.repr (-1))) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree).

(** ** [inflateReset], for a raw stream whose window size is not changed

    The state asks for a raw stream, and the window size it has is the
    one it asks for, so no window is given back.  The function sets
    [wrap] to what is asked, which is 0, sets three fields of the window
    to 0, and does what [inflateResetKeep] does. *)
Definition inflateReset_spec : ident * funspec :=
 DECLARE _inflateReset
  WITH strm : val, shs : share, sht : share, state : val, zalloc : val,
       zfree : val, nin : val, mode : Z, w : Z
  PRE [ tptr tstream ]
    PROP (writable_share shs; writable_share sht; 16180 <= mode <= 16211)
    PARAMS (strm)
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at_ shs tstream [StructField _total_in] strm;
         field_at_ shs tstream [StructField _total_out] strm;
         field_at_ shs tstream [StructField _msg] strm;
         field_at_ shs tstream [StructField _data_type] strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr mode)) state;
         field_at sht tstate [StructField _reqwrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _reqbits] (Vint (Int.repr w)) state;
         field_at sht tstate [StructField _wbits] (Vint (Int.repr w)) state;
         field_at_ sht tstate [StructField _wrap] state;
         field_at_ sht tstate [StructField _wsize] state;
         field_at_ sht tstate [StructField _whave] state;
         field_at_ sht tstate [StructField _wnext] state;
         field_at_ sht tstate [StructField _last] state;
         field_at_ sht tstate [StructField _havedict] state;
         field_at_ sht tstate [StructField _flags] state;
         field_at_ sht tstate [StructField _dmax] state;
         field_at_ sht tstate [StructField _total] state;
         field_at_ sht tstate [StructField _head] state;
         field_at_ sht tstate [StructField _hold] state;
         field_at_ sht tstate [StructField _bits] state;
         field_at_ sht tstate [StructField _lencode] state;
         field_at_ sht tstate [StructField _distcode] state;
         field_at_ sht tstate [StructField _next] state;
         field_at_ sht tstate [StructField _sane] state;
         field_at_ sht tstate [StructField _back] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr 0)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr 0)) strm;
         field_at shs tstream [StructField _msg] nullval strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr 0)) strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr 16180)) state;
         field_at sht tstate [StructField _reqwrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _reqbits] (Vint (Int.repr w)) state;
         field_at sht tstate [StructField _wbits] (Vint (Int.repr w)) state;
         field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _whave] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _wnext] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _havedict] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _flags] (Vint (Int.repr (-1))) state;
         field_at sht tstate [StructField _dmax] (Vint (Int.repr 32768)) state;
         field_at sht tstate [StructField _total] (Vlong (Int64.repr 0)) state;
         field_at sht tstate [StructField _head] nullval state;
         field_at sht tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at sht tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _lencode] (codes_of state) state;
         field_at sht tstate [StructField _distcode] (codes_of state) state;
         field_at sht tstate [StructField _next] (codes_of state) state;
         field_at sht tstate [StructField _sane] (Vint (Int.repr 1)) state;
         field_at sht tstate [StructField _back] (Vint (Int.repr (-1))) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree).

(** ** [inflateReset2], asked for a raw stream, with no window yet

    The argument is [- w] for a [w] from 8 to 15: a raw stream with a
    window of [2^w] bytes.  The state has no window.  The function
    writes what is asked into four fields and does what [inflateReset]
    does. *)
Definition inflateReset2_spec : ident * funspec :=
 DECLARE _inflateReset2
  WITH strm : val, shs : share, sht : share, state : val, zalloc : val,
       zfree : val, nin : val, mode : Z, w : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; writable_share sht; 16180 <= mode <= 16211;
          8 <= w <= 15)
    PARAMS (strm; Vint (Int.repr (- w)))
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at_ shs tstream [StructField _total_in] strm;
         field_at_ shs tstream [StructField _total_out] strm;
         field_at_ shs tstream [StructField _msg] strm;
         field_at_ shs tstream [StructField _data_type] strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr mode)) state;
         field_at sht tstate [StructField _window] nullval state;
         field_at_ sht tstate [StructField _reqwrap] state;
         field_at_ sht tstate [StructField _reqbits] state;
         field_at_ sht tstate [StructField _wbits] state;
         field_at_ sht tstate [StructField _wrap] state;
         field_at_ sht tstate [StructField _wsize] state;
         field_at_ sht tstate [StructField _whave] state;
         field_at_ sht tstate [StructField _wnext] state;
         field_at_ sht tstate [StructField _last] state;
         field_at_ sht tstate [StructField _havedict] state;
         field_at_ sht tstate [StructField _flags] state;
         field_at_ sht tstate [StructField _dmax] state;
         field_at_ sht tstate [StructField _total] state;
         field_at_ sht tstate [StructField _head] state;
         field_at_ sht tstate [StructField _hold] state;
         field_at_ sht tstate [StructField _bits] state;
         field_at_ sht tstate [StructField _lencode] state;
         field_at_ sht tstate [StructField _distcode] state;
         field_at_ sht tstate [StructField _next] state;
         field_at_ sht tstate [StructField _sane] state;
         field_at_ sht tstate [StructField _back] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] zfree strm;
         field_at shs tstream [StructField _state] state strm;
         field_at shs tstream [StructField _total_in] (Vlong (Int64.repr 0)) strm;
         field_at shs tstream [StructField _total_out] (Vlong (Int64.repr 0)) strm;
         field_at shs tstream [StructField _msg] nullval strm;
         field_at shs tstream [StructField _data_type] (Vint (Int.repr 0)) strm;
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr 16180)) state;
         field_at sht tstate [StructField _window] nullval state;
         field_at sht tstate [StructField _reqwrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _reqbits] (Vint (Int.repr w)) state;
         field_at sht tstate [StructField _wbits] (Vint (Int.repr w)) state;
         field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _whave] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _wnext] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _havedict] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _flags] (Vint (Int.repr (-1))) state;
         field_at sht tstate [StructField _dmax] (Vint (Int.repr 32768)) state;
         field_at sht tstate [StructField _total] (Vlong (Int64.repr 0)) state;
         field_at sht tstate [StructField _head] nullval state;
         field_at sht tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at sht tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _lencode] (codes_of state) state;
         field_at sht tstate [StructField _distcode] (codes_of state) state;
         field_at sht tstate [StructField _next] (codes_of state) state;
         field_at sht tstate [StructField _sane] (Vint (Int.repr 1)) state;
         field_at sht tstate [StructField _back] (Vint (Int.repr (-1))) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree).

(** ** [inflateInit2_], for a raw stream and zlib's own memory functions

    What the caller gives:
    - a stream whose two functions for memory are null;
    - [- w] for a [w] from 8 to 15;
    - a version string that begins with the character 1, as zlib's own
      does, which is the string "1.4";
    - and the size of a stream.

    What it gets: [Z_OK] and a state, or [Z_MEM_ERROR] and none.

    Either way the stream's functions for memory are now zlib's own,
    and its message and its [opaque] are null.  With [Z_OK] the stream
    points at a state made as [state_made] says, the counts of the
    stream are 0, and the caller holds the token of the state.  With
    [Z_MEM_ERROR] the contract forgets what the other fields held.

    The first field of the stream, [next_in], is here only so that the
    stream pointer may be compared with null.  It may hold anything. *)
Definition zlib_version : list byte := map Byte.repr [49; 46; 52].

Definition inflateInit2__spec : ident * funspec :=
 DECLARE _inflateInit2_
  WITH strm : val, shs : share, gv : globals, w : Z, nin : val,
       version : val, shv : share, rest : list byte, shl : share
  PRE [ tptr tstream, tint, tptr tschar, tint ]
    PROP (writable_share shs; readable_share shv; readable_share shl;
          8 <= w <= 15)
    PARAMS (strm; Vint (Int.repr (- w)); version;
            Vint (Int.repr (sizeof tstream)))
    GLOBALS (gv)
    SEP (cstring shv (Byte.repr 49 :: rest) version;
         cstring shl zlib_version (gv ___stringlit_1);
         field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] nullval strm;
         field_at shs tstream [StructField _zfree] nullval strm;
         field_at_ shs tstream [StructField _opaque] strm;
         field_at_ shs tstream [StructField _msg] strm;
         field_at_ shs tstream [StructField _state] strm;
         field_at_ shs tstream [StructField _total_in] strm;
         field_at_ shs tstream [StructField _total_out] strm;
         field_at_ shs tstream [StructField _data_type] strm)
  POST [ tint ]
    EX r : Z, EX state : val,
    PROP (r = 0 \/ r = -4)
    RETURN (Vint (Int.repr r))
    SEP (cstring shv (Byte.repr 49 :: rest) version;
         cstring shl zlib_version (gv ___stringlit_1);
         field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] (gv _zcalloc) strm;
         field_at shs tstream [StructField _zfree] (gv _zcfree) strm;
         field_at shs tstream [StructField _opaque] nullval strm;
         field_at shs tstream [StructField _msg] nullval strm;
         func_ptr' any_alloc (gv _zcalloc); func_ptr' any_free (gv _zcfree);
         if Z.eq_dec r 0
         then (field_at shs tstream [StructField _state] state strm *
               field_at shs tstream [StructField _total_in] (Vlong (Int64.repr 0)) strm *
               field_at shs tstream [StructField _total_out] (Vlong (Int64.repr 0)) strm *
               field_at shs tstream [StructField _data_type] (Vint (Int.repr 0)) strm *
               state_made strm w state *
               token state (sizeof tstate))%logic
         else (field_at_ shs tstream [StructField _state] strm *
               field_at_ shs tstream [StructField _total_in] strm *
               field_at_ shs tstream [StructField _total_out] strm *
               field_at_ shs tstream [StructField _data_type] strm)%logic).

(** ** [inflateEnd], for a state that zlib's own function made, with no
       window

    The stream is in order, its function to free memory is zlib's own,
    and the caller holds the whole state and its token.  The state has
    no window.  The function gives the state back, sets the stream's
    pointer to it to null, and answers [Z_OK].  The state and its token
    are gone. *)
Definition inflateEnd_spec : ident * funspec :=
 DECLARE _inflateEnd
  WITH strm : val, shs : share, gv : globals, state : val, zalloc : val,
       opaque : val, nin : val, mode : Z
  PRE [ tptr tstream ]
    PROP (writable_share shs; 16180 <= mode <= 16211;
          is_pointer_or_null opaque)
    PARAMS (strm)
    GLOBALS (gv)
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] (gv _zcfree) strm;
         field_at shs tstream [StructField _opaque] opaque strm;
         field_at shs tstream [StructField _state] state strm;
         field_at Ews tstate [StructField _strm] strm state;
         field_at Ews tstate [StructField _mode] (Vint (Int.repr mode)) state;
         field_at Ews tstate [StructField _window] nullval state;
         state_rest [_strm; _mode; _window] Ews state;
         token state (sizeof tstate);
         func_ptr' any_alloc zalloc)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (field_at shs tstream [StructField _next_in] nin strm;
         field_at shs tstream [StructField _zalloc] zalloc strm;
         field_at shs tstream [StructField _zfree] (gv _zcfree) strm;
         field_at shs tstream [StructField _opaque] opaque strm;
         field_at shs tstream [StructField _state] nullval strm;
         func_ptr' any_alloc zalloc).

End TOKEN.

(** ** [inflate], on a raw stream of stored blocks

    The contract of [spikes/storedblocks], which is proven, but for two
    things.

    - **The mode may be HEAD or TYPE.**  [inflateInit2_] leaves HEAD,
      and the proven contract asks for TYPE.  For a raw stream [inflate]
      goes from HEAD to where it goes from TYPE, in one more round of
      its loop.
    - **Two shares,** one for the stream and one for the state, as for
      [inflateStateCheck] above.

    Everything else is as it was: the stream is one stored block or
    more, none empty, there is room for all the data, no bits are held,
    the window's size is 0, and [flush] is [Z_FINISH], which is 4.  It
    reads the whole stream, writes the data of all the blocks to the
    output, sets the mode to DONE, and answers [Z_STREAM_END]. *)
Definition inflate_raw_stored_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, sht : share, state : val, zalloc : val,
       zfree : val, inp : val, shi : share, bs : list block, nin : Z,
       nout : Z, outp : val, sho : share, m : Z, tin : Z, tout : Z,
       total : Z, mode : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; writable_share sht; readable_share shi;
          writable_share sho;
          mode = 16180 \/ mode = 16191;
          stored_blocks bs;
          nin = Zlength (stream_of bs); nout = Zlength (data_of bs);
          nin <= Int.max_unsigned;
          nout <= m <= Int.max_unsigned)
    PARAMS (strm; Vint (Int.repr 4))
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
         field_at sht tstate [StructField _last] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _total] (Vlong (Int64.repr total)) state;
         field_at sht tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at sht tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at_ sht tstate [StructField _length] state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp;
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
         field_at sht tstate [StructField _strm] strm state;
         field_at sht tstate [StructField _mode] (Vint (Int.repr 16208)) state;
         field_at sht tstate [StructField _last] (Vint (Int.repr 1)) state;
         field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _total] (Vlong (Int64.repr (total + nout))) state;
         field_at sht tstate [StructField _wsize] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
         field_at sht tstate [StructField _bits] (Vint (Int.repr 0)) state;
         field_at sht tstate [StructField _length] (Vint (Int.repr 0)) state;
         func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
         data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp;
         data_at sho (tarray tuchar m)
           (vals (data_of bs) ++ Zrepeat Vundef (m - nout)) outp).
