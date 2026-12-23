(** Copied on 2026-12-22 from [spikes/pieces/BlocksInv.v], with one change:
    the state is held with a share of its own, [sht], beside the
    stream's, [shs].  The contract proven from these pieces is
    [inflate_raw_stored_spec] of [InitContracts.v].  The comment that
    follows is the original's. *)

(** * The loop of the stored-blocks contract: its invariant by place

    The contract is [inflate_stored_blocks_spec] of [spikes/storedblocks],
    and the invariant is the one of its proof there, with a name for the
    globals.  Here the state at one place, the invariant, and what the
    contract says of the return are definitions, so that a lemma can be
    about once round the loop from one place. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks StoredBlocks.
Require Import inflate_clight.
Require Import Pieces HState.

(** The state at place [ph], with the stream split around the block
    [(b, d)]. *)
Definition b_at (strm : val) (shs sht : share) (state zalloc zfree inp : val)
    (nin : Z) (outp : val) (m tin tout total : Z)
    (v_hbuf v_last v_here : val) (gv : globals) (shi sho : share)
    (bs : list block) (nout : Z)
    (pre : list block) (b : Z) (d : list Z) (post : list block) (ph : Z) : environ -> mpred :=
     PROP ()
     LOCAL (gvars gv; temp _hold (Vlong (Int64.repr (hold_at b ph)));
            temp _bits (Vint (Int.repr (bits_at ph)));
            temp _have
              (Vint (Int.repr
                 (have_at nin (Zlength (stream_of pre)) (Zlength d) ph)));
            temp _next (next_at (Zlength (stream_of pre)) (Zlength d) inp ph);
            temp _left
              (Vint (Int.repr
                 (left_at m (Zlength (data_of pre)) (Zlength d) ph)));
            temp _put (put_at (Zlength (data_of pre)) (Zlength d) outp ph);
            temp _in (Vint (Int.repr nin)); temp _out (Vint (Int.repr m));
            temp _ret (Vint (Int.repr 0)); temp _state state;
            temp _strm strm; temp _flush (Vint (Int.repr 4));
            lvar _hbuf (tarray tuchar 4) v_hbuf;
            lvar _last (Tstruct __1195 noattr) v_last;
            lvar _here (Tstruct __1195 noattr) v_here)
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
         field_at sht tstate [StructField _strm] strm state;
          field_at sht tstate [StructField _mode] (Vint (Int.repr (mode_at ph))) state;
          field_at sht tstate [StructField _last] (Vint (Int.repr (last_at b ph))) state;
          field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
          field_at sht tstate [StructField _total] (Vlong (Int64.repr total)) state;
          field_at sht tstate [StructField _wsize] (Vint (Int.repr 0)) state;
          field_at sht tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
          field_at sht tstate [StructField _bits] (Vint (Int.repr 0)) state;
          length_at sht state ph;
          func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
          data_at_ Tsh (tarray tuchar 4) v_hbuf;
          data_at_ Tsh (Tstruct __1195 noattr) v_last;
          data_at_ Tsh (Tstruct __1195 noattr) v_here;
          data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp;
          output_at sho m (Zlength (data_of pre)) (Zlength d) (data_of pre) d
            outp ph).

(** The invariant of the loop. *)
Definition b_inv (strm : val) (shs sht : share) (state zalloc zfree inp : val)
    (nin : Z) (outp : val) (m tin tout total : Z)
    (v_hbuf v_last v_here : val) (gv : globals) (shi sho : share)
    (bs : list block) (nout : Z)
    : environ -> mpred :=
    (EX pre : list block, EX b : Z, EX d : list Z, EX post : list block,
     EX ph : Z,
     PROP (bs = pre ++ (b, d) :: post; 0 <= ph <= 4;
           ph = 0 -> pre = []; ph = 4 -> post = [])
     LOCAL (gvars gv; temp _hold (Vlong (Int64.repr (hold_at b ph)));
            temp _bits (Vint (Int.repr (bits_at ph)));
            temp _have
              (Vint (Int.repr
                 (have_at nin (Zlength (stream_of pre)) (Zlength d) ph)));
            temp _next (next_at (Zlength (stream_of pre)) (Zlength d) inp ph);
            temp _left
              (Vint (Int.repr
                 (left_at m (Zlength (data_of pre)) (Zlength d) ph)));
            temp _put (put_at (Zlength (data_of pre)) (Zlength d) outp ph);
            temp _in (Vint (Int.repr nin)); temp _out (Vint (Int.repr m));
            temp _ret (Vint (Int.repr 0)); temp _state state;
            temp _strm strm; temp _flush (Vint (Int.repr 4));
            lvar _hbuf (tarray tuchar 4) v_hbuf;
            lvar _last (Tstruct __1195 noattr) v_last;
            lvar _here (Tstruct __1195 noattr) v_here)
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
         field_at sht tstate [StructField _strm] strm state;
          field_at sht tstate [StructField _mode] (Vint (Int.repr (mode_at ph))) state;
          field_at sht tstate [StructField _last] (Vint (Int.repr (last_at b ph))) state;
          field_at sht tstate [StructField _wrap] (Vint (Int.repr 0)) state;
          field_at sht tstate [StructField _total] (Vlong (Int64.repr total)) state;
          field_at sht tstate [StructField _wsize] (Vint (Int.repr 0)) state;
          field_at sht tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
          field_at sht tstate [StructField _bits] (Vint (Int.repr 0)) state;
          length_at sht state ph;
          func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
          data_at_ Tsh (tarray tuchar 4) v_hbuf;
          data_at_ Tsh (Tstruct __1195 noattr) v_last;
          data_at_ Tsh (Tstruct __1195 noattr) v_here;
          data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp;
          output_at sho m (Zlength (data_of pre)) (Zlength d) (data_of pre) d
            outp ph))%assert.

(** What the contract says of the return. *)
Definition b_post (strm : val) (shs sht : share) (state zalloc zfree inp : val)
    (nin : Z) (outp : val) (m tin tout total : Z)
    (v_hbuf v_last v_here : val) (gv : globals) (shi sho : share)
    (bs : list block) (nout : Z)
    : environ -> mpred :=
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
