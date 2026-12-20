Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy Blocks.
Require Import inflate_clight.
Require Import Pieces State Largest CodelensState.

(** * The largest case: the last code length, and no end-of-block code

    One code length is still to be read.  The bits held are enough for
    the entry of the table, and the entry is a length below 16.  The
    case drops the entry's bits and stores the length.  That ends the
    loop.  The length of the end-of-block code, at place 256, is 0, so
    the case stores the message, sets the mode to BAD and ends by a
    [break]. *)
Lemma codelens_no_end {Espec : OracleKind} :
  forall strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
         sht tbl table n got nlen ndist lenbits lens eop eb ev msgv
         last hold bits have next left put lenv IN OUT MORE R,
  writable_share shs -> readable_share sht ->
  0 <= hold <= Int64.max_unsigned -> 0 <= bits < 64 ->
  0 <= nlen -> 0 <= ndist -> nlen + ndist <= 320 ->
  0 <= got -> got + 1 = nlen + ndist ->
  Zlength lens = 320 ->
  0 <= lenbits < 32 ->
  0 <= Z.land hold (Z.ones lenbits) < n ->
  Znth (Z.land hold (Z.ones lenbits)) table
  = (Vint (Int.repr eop), (Vint (Int.repr eb), Vint (Int.repr ev))) ->
  0 <= eop < 256 -> 0 <= eb < 256 -> 0 <= ev < 16 ->
  eb <= bits ->
  Znth 256 (upd_Znth got lens ev) = 0 ->
  semax Delta_inflate
    (loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
       0 16198 last hold bits have next left put lenv IN OUT
       (lengths_at shs state got nlen ndist tbl lenbits lens sht n table
        * field_at shs tstream [StructField _msg] msgv strm
        * MORE)%logic)
    case_codelens
    {| RA_normal := FF;
       RA_break :=
         loop_at strm shs state zalloc zfree inp nin outp m tin tout total
         v_hbuf v_last v_here gv
           0 16209 last (Z.shiftr hold eb) (bits - eb) have next left put
           lenv IN OUT
           (lengths_at shs state (got + 1) nlen ndist tbl lenbits
              (upd_Znth got lens ev) sht n table
            * field_at shs tstream [StructField _msg] (gv ___stringlit_8) strm
            * MORE)%logic;
       RA_continue := FF;
       RA_return := R |}.
Proof.
  intros until R.
  intros Wshs Rsht HOLD BITS NLEN NDIST SUM GOT LASTONE LENS
         LENBITS IDX ENTRY EOP EB EV ENOUGH NOEND.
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
  (* the while, once round and then out *)
  eapply semax_seq.
  { eapply semax_loop_unroll1.
    - abbreviate_semax.
      step. step. step.
      branch; [ | dead ].
      (* the for: the entry of the table, which the bits held are
         enough for *)
      repeat apply seq_assoc1. eapply semax_seq.
      { apply semax_loop_unroll1 with (P' := FF) (Q := FF);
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
        branch; [ | dead ].
        forward. apply ENTAIL_refl. }
      abbreviate_semax.
      step.
      apply <- semax_seq_skip.
      branch; [ | dead ].
      loop_once (step; step; step; step).
      step. step. step. step.
      holds _bits (Vint (Int.repr (bits - eb)))
        ltac:(rewrite sub_repr; reflexivity).
      holds _hold (Vlong (Int64.repr (Z.shiftr hold eb)))
        ltac:(rewrite bits_shifted by rep_lia; reflexivity).
      rewrite add_repr, zero_ext_16 by lia.
      rewrite !upd_Znth_map.
      apply ENTAIL_refl.
    - forward. apply ENTAIL_refl.
    - abbreviate_semax.
      apply semax_loop_unroll1 with (P' := FF) (Q := FF);
        [ | apply semax_ff | apply semax_ff ].
      abbreviate_semax.
      step. step. step.
      branch; [ dead | ].
      forward. apply ENTAIL_refl. }
  abbreviate_semax.
  step.
  branch; [ dead | ].
  forward; [ rewrite NOEND; entailer! | ].
  rewrite NOEND.
  branch; [ | dead ].
  step. step.
  forward.
  entailer!.
Qed.
