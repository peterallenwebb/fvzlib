Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State Largest CleanupShort CodelensState.

(** * The largest case, where no input is left

    A code length is still to be read.  The entry of the table for the
    bits held asks for more bits than are held, and there is no input.
    The function leaves: the cleanup code answers [Z_BUF_ERROR]. *)
Lemma codelens_no_input {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         sht tbl table n got nlen ndist lenbits lens eop eb ev
         last hold bits next put lenv IN OUT MORE,
  writable_share shs -> readable_share sht ->
  last = 0 \/ last = 1 ->
  0 < nin -> nin <= Int.max_unsigned -> m <= Int.max_unsigned ->
  0 <= hold <= Int64.max_unsigned -> 0 <= bits < 64 ->
  isptr next -> isptr put ->
  0 <= nlen -> 0 <= ndist -> nlen + ndist <= Int.max_unsigned ->
  0 <= got < nlen + ndist ->
  0 <= lenbits < 32 ->
  0 <= Z.land hold (Z.ones lenbits) < n ->
  Znth (Z.land hold (Z.ones lenbits)) table
  = (Vint (Int.repr eop), (Vint (Int.repr eb), Vint (Int.repr ev))) ->
  0 <= eop < 256 -> 0 <= eb < 256 -> 0 <= ev < 65536 ->
  bits < eb ->
  semax Delta_inflate
    (loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16198 last hold bits 0 next m put lenv IN OUT
       (lengths_at shs state got nlen ndist tbl lenbits lens sht n table
        * MORE)%logic)
    case_codelens
    (frame_ret_assert
       (function_body_ret_assert tint
          (returned strm shs state zalloc zfree nin m tin tout total
             (-5) 16198 last hold bits 0 next m put lenv IN OUT
             (lengths_at shs state got nlen ndist tbl lenbits lens sht n table
              * MORE)%logic))
       (stackframe_of f_inflate_split)).
Proof.
  intros until MORE.
  intros Wshs Rsht LAST NIN NMAX M HOLD BITS Pnext Pput
         NLEN NDIST SUM GOT LENBITS IDX ENTRY EOP EB EV SHORT.
  remember (Z.land hold (Z.ones lenbits)) as idx eqn:Eidx in *.
  assert (0 <= idx <= Int.max_unsigned) as IDXM
    by (subst idx; apply low_bits_place; assumption).
  assert (Int.and (Int.repr (Int64.Z_mod_modulus hold))
            (Int.sub (Int.shl (Int.repr 1) (Int.repr lenbits)) (Int.repr 1))
          = Int.repr idx) as LOW.
  { fold_unsigned. subst idx. apply low_bits; rep_lia. }
  clear Eidx.
  unfold loop_at, lengths_at, case_codelens.
  Intros.
  abbreviate_semax.
  (* the while: its test holds, and its body does not reach its end *)
  apply semax_seq with FF; [ | apply semax_ff ].
  apply semax_loop_unroll1 with (P' := FF) (Q := FF);
    [ | apply semax_ff | apply semax_ff ].
  abbreviate_semax.
  step. step. step.
  branch; [ | dead ].
  (* the for: the entry of the table for the bits held *)
  apply semax_seq with FF; [ | apply semax_ff ].
  apply semax_loop_unroll1 with (P' := FF) (Q := FF);
    [ | apply semax_ff | apply semax_ff ].
  abbreviate_semax.
  forward.
  step. step.
  read_field LOW. read_field LOW. read_field LOW.
  rewrite LOW, (Int.unsigned_repr idx) by rep_lia.
  the_entry.
  cbv beta iota.
  forward. forward. forward.
  rewrite (zero_ext_8 eop), (zero_ext_8 eb), (zero_ext_16 ev) by lia.
  forward.
  branch; [ dead | ].
  (* a byte is needed, and there is none: the cleanup code returns *)
  apply semax_loop_unroll1 with (P' := FF) (Q := FF);
    [ | apply semax_ff | apply semax_ff ].
  abbreviate_semax.
  branch; [ | dead ].
  eapply (use_returning_piece _ _ _ _ _ _ _ _ _
            (cleanup_short strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
               last hold bits next put lenv IN OUT
               (lengths_at shs state got nlen ndist tbl lenbits lens sht n
                  table * MORE)%logic
               Wshs LAST NIN NMAX M BITS Pnext Pput)).
  - unfold loop_at, lengths_at. entailer!.
  - reflexivity.
  - apply derives_refl.
Qed.
