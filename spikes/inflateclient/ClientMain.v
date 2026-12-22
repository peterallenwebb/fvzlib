(** * The client's [main]

    [main] writes one stored block of two bytes, makes the stream and
    the state by hand, calls [inflate], and returns what it answers.
    The call is by the stored-block contract, so the answer is 1,
    [Z_STREAM_END].

    The two structures are held as their bytes with the named fields
    carved out, by [StateMem.v]. *)
Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks StoredBlocks.
Require Import inflate_clight.
Require client_clight Whole.
Require Import Client StateMem.

Lemma body_main : semax_body Vwhole Gwhole client_clight.f_main main_spec.
Proof.
  start_function.
  assert_PROP (field_compatible tstate [] v_st) as FCst by entailer!.
  assert_PROP (field_compatible tstream [] v_strm) as FCsm by entailer!.
  change (Tstruct client_clight._inflate_state noattr) with tstate.
  change (Tstruct client_clight._z_stream_s noattr) with tstream.
  rewrite (state_as_pieces v_st FCst), (stream_as_pieces v_strm FCsm).
  unfold state_pieces, stream_pieces.
  Intros.
  (* the seven bytes of the stream *)
  do 7 forward.
  (* the stream *)
  do 9 forward.
  (* the state *)
  do 8 forward.
  make_func_ptr client_clight._no_alloc.
  make_func_ptr client_clight._no_free.
  rewrite !Int.signed_repr by rep_lia.
  match goal with
  | |- context [data_at Tsh (tarray tuchar 7) ?l v_in] =>
      replace l with (map Vint (map Int.repr (stream_of [(1, [72; 105])])))
        by reflexivity
  end.
  forward_call (v_strm, Tsh, v_st, gv client_clight._no_alloc,
                gv client_clight._no_free, v_in, Tsh, [(1, [72; 105])], 7, 2,
                v_out, Tsh, 2, 0, 0, 0).
  { exact (proj1 one_block). }
  (* the two structures are given back whole *)
  sep_apply (state_fold v_st).
  sep_apply (stream_fold v_strm).
  forward.
  change (Tstruct client_clight._z_stream_s noattr) with tstream.
  change (Tstruct client_clight._inflate_state noattr) with tstate.
  cancel.
Qed.
