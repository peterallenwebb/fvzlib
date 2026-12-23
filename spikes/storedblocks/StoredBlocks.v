(** * [inflate] decodes a stream of several stored blocks

    The function is [inflate] with its jumps removed and its structure
    copies split.

    The contract is for one call that decodes a whole stream.  The
    stream is raw, and it is any number of stored blocks, as
    [stored_blocks] of [Blocks.v] says: each block is a header byte
    that says a stored block, a length that is not 0, its complement and
    its data, and only the last block has the last-block flag.  There is
    room for all the data.  The mode is TYPE, no bits are held, there is
    no window, and the argument [flush] is [Z_FINISH], which is 4.

    The function reads the whole stream, writes the data of all the
    blocks, in order, to the output, sets the mode to DONE, which is
    16208, and answers [Z_STREAM_END], which is 1.

    The loop of the function goes round a number of times that depends
    on the stream: three for each block, and two more.  It is given an
    invariant, as in [spikes/loopinvariant].

    The invariant says the stream is split around one block: the blocks
    before it are done, and the blocks after it are to come.  It says at
    which of five places the loop is with that block:

    - 0: its header is to be read, and it is the first block.  The mode
      is TYPEDO.
    - 1: its header has been read, and its lengths are to be.  The mode
      is STORED.
    - 2: its data has been copied.  The mode is COPY, and the stored
      length is 0.
    - 3: it is done.  The mode is TYPE.
    - 4: it was the last, and it is done.  The mode is CHECK.

    What the counts and the pointers are is said by how long the blocks
    before are: the input has been read as far as their bytes and what
    has been read of this block, and the output holds their data and
    what has been copied of this block.

    The body is proven by cases on the place.  From place 3 there are
    two ways on.  If the block was the last, the loop goes to place 4.
    If not, the header of the next block is read in the same time
    round, and the loop goes to place 1 with that block, the one just
    done having joined the blocks before.  That is the one step that
    goes back.

    The copy is a call of [memcpy], whose contract is assumed, as in
    [spikes/storedcopy].  The contract is ours, and no one has read it.
    That the two transformations keep the behaviour of the function is
    not proven. *)

Require Import VST.floyd.proofauto.
Require Import Leave Made Census Split SplitMade Steps Contracts Returning.
Require Import Bits LengthBytes Invariant.
Require Import Arrays Memcpy StoredCopy Blocks.
Require Import inflate_clight.

Definition inflate_stored_blocks_spec : ident * funspec :=
 DECLARE _inflate
  WITH strm : val, shs : share, state : val, zalloc : val, zfree : val,
       inp : val, shi : share, bs : list block, nin : Z, nout : Z,
       outp : val, sho : share, m : Z, tin : Z, tout : Z, total : Z
  PRE [ tptr tstream, tint ]
    PROP (writable_share shs; readable_share shi; writable_share sho;
          stored_blocks bs;
          nin = Zlength (stream_of bs); nout = Zlength (data_of bs);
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
         data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp;
         data_at sho (tarray tuchar m)
           (vals (data_of bs) ++ Zrepeat Vundef (m - nout)) outp).

(** ** What differs from place to place

    [I] is how many bytes the blocks before have, [O] how many bytes of
    data they have, and [n] how many bytes of data this block has. *)

(* The mode: TYPEDO, STORED, COPY, TYPE, CHECK. *)
Definition mode_at (ph : Z) : Z :=
  match ph with 0 => 16192 | 1 => 16193 | 2 => 16195 | 3 => 16191 | _ => 16206 end.
(* The last-block flag: this block's, once its header is read. *)
Definition last_at (b ph : Z) : Z := match ph with 0 => 0 | _ => Z.land b 1 end.
(* The bit buffer: after the header, the five bits of the byte that
   are left. *)
Definition hold_at (b ph : Z) : Z := match ph with 1 => Z.shiftr b 3 | _ => 0 end.
Definition bits_at (ph : Z) : Z := match ph with 1 => 5 | _ => 0 end.
(* The bytes of input left, and where the next one is. *)
Definition have_at (nin I n ph : Z) : Z :=
  match ph with 0 => nin | 1 => nin - I - 1 | _ => nin - I - 5 - n end.
Definition next_at (I n : Z) (inp : val) (ph : Z) : val :=
  match ph with
  | 0 => inp | 1 => offset_val (I + 1) inp | _ => offset_val (I + 5 + n) inp
  end.
(* The room for output left, and where the next byte goes. *)
Definition left_at (m O n ph : Z) : Z :=
  match ph with 0 => m | 1 => m - O | _ => m - O - n end.
Definition put_at (O n : Z) (outp : val) (ph : Z) : val :=
  match ph with
  | 0 => outp | 1 => offset_val O outp | _ => offset_val (O + n) outp
  end.
(* The stored length: whatever it was at places 0 and 1, and 0 once the
   data is copied. *)
Definition length_at (shs : share) (state : val) (ph : Z) : mpred :=
  match ph with
  | 0 | 1 => field_at_ shs tstate [StructField _length] state
  | _ => field_at shs tstate [StructField _length] (Vint (Int.repr 0)) state
  end.
(* The output: nothing known of it at place 0; the data of the blocks
   before at place 1; and this block's data too from place 2. *)
Definition output_at (sho : share) (m O n : Z) (known d : list Z) (outp : val)
    (ph : Z) : mpred :=
  match ph with
  | 0 => data_at_ sho (tarray tuchar m) outp
  | 1 => data_at sho (tarray tuchar m)
           (vals known ++ Zrepeat Vundef (m - O)) outp
  | _ => data_at sho (tarray tuchar m)
           ((vals known ++ vals d) ++ Zrepeat Vundef (m - O - n)) outp
  end.

(** ** Tactics *)

(* Put the values of a place that is a number in the place of the
   definitions. *)
Ltac at_place :=
  cbv beta iota delta [mode_at last_at hold_at bits_at have_at next_at left_at
                       put_at length_at output_at].
(* The start of the body: the mode is read, and the switch leaves one
   case. *)
Ltac round_start :=
  first [ step; forward_if | forward; step; forward_if ];
  try other_case.

(** ** The proof *)
Lemma body_inflate_stored_blocks :
  semax_body Vprog Gprog_copy f_inflate_split inflate_stored_blocks_spec.
Proof.
  start_function.
  match goal with H : stored_blocks bs |- _ => rename H into SB end.
  match goal with H : nin = _ |- _ => rename H into NIN end.
  match goal with H : nout = _ |- _ => rename H into NOUT end.
  assert_PROP (isptr inp /\ isptr outp /\ isptr state /\ isptr strm) as PTR
    by entailer!.
  destruct PTR as (Pin & Pout & Pstate & Pstrm).
  assert_PROP (field_compatible (tarray tuchar nin) [] inp) as Fin by entailer!.
  assert_PROP (field_compatible (tarray tuchar m) [] outp) as Fout by entailer!.
  destruct (stored_blocks_first bs SB) as (b0 & d0 & post0 & BS0).
  assert (0 < nin /\ 0 < nout) as (Npos & Mpos).
  { destruct (at_block bs [] b0 d0 post0 nin nout SB BS0 NIN NOUT)
      as ((_ & _ & D0) & _ & _ & _ & _ & R00 & RD00 & E1 & E2).
    change (Zlength (stream_of [])) with 0 in E1.
    change (Zlength (data_of [])) with 0 in E2. lia. }
  forward_call (strm, shs, state, zalloc, zfree, inp, 16191).
  branch; [ contradiction | ].
  step.
  forward.
  rewrite (not_null outp) by assumption.
  branch; [ contradiction | ].
  step.
  branch; [ null_absurd | ].
  step.
  branch; [ ruled_out | ].
  step. step. step.
  branch; [ | absurd ].
  step.
  loop_once (do 6 forward).
  step. step. step.
  apply semax_seq with FF; [ | apply semax_ff ].
  (* the invariant: the stream split around one block, and the state at
     one of the five places with that block *)
  forward_loop
    (EX pre : list block, EX b : Z, EX d : list Z, EX post : list block,
     EX ph : Z,
     PROP (bs = pre ++ (b, d) :: post; 0 <= ph <= 4;
           ph = 0 -> pre = []; ph = 4 -> post = [])
     LOCAL (temp _hold (Vlong (Int64.repr (hold_at b ph)));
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
         field_at shs tstate [StructField _strm] strm state;
          field_at shs tstate [StructField _mode] (Vint (Int.repr (mode_at ph))) state;
          field_at shs tstate [StructField _last] (Vint (Int.repr (last_at b ph))) state;
          field_at shs tstate [StructField _wrap] (Vint (Int.repr 0)) state;
          field_at shs tstate [StructField _total] (Vlong (Int64.repr total)) state;
          field_at shs tstate [StructField _wsize] (Vint (Int.repr 0)) state;
          field_at shs tstate [StructField _hold] (Vlong (Int64.repr 0)) state;
          field_at shs tstate [StructField _bits] (Vint (Int.repr 0)) state;
          length_at shs state ph;
          func_ptr' any_alloc zalloc; func_ptr' any_free zfree;
          data_at_ Tsh (tarray tuchar 4) v_hbuf;
          data_at_ Tsh (Tstruct __1195 noattr) v_last;
          data_at_ Tsh (Tstruct __1195 noattr) v_here;
          data_at shi (tarray tuchar nin) (vals (stream_of bs)) inp;
          output_at sho m (Zlength (data_of pre)) (Zlength d) (data_of pre) d
            outp ph))%assert
    break: (PROP (False) LOCAL () SEP ()).
  - (* before the loop: the first block, at place 0 *)
    Exists (@nil block) b0 d0 post0 0. at_place. entailer!.
  - (* the body keeps the invariant, or returns *)
    Intros pre b d post ph.
    match goal with H : bs = _ |- _ => rename H into BS end.
    match goal with H : ph = 0 -> _ |- _ => rename H into P0 end.
    match goal with H : ph = 4 -> _ |- _ => rename H into P4 end.
    (* what is known of this block, and names for the lengths *)
    destruct (at_block bs pre b d post nin nout SB BS NIN NOUT)
      as ((Bb & SHb & Dn) & LAST1 & LAST0 & I0 & O0 & R0 & RD0 & ENIN & ENOUT).
    unfold stored_header in SHb.
    assert (0 <= Z.shiftr b 1 <= b) as B1 by (apply shiftr_bounds; lia).
    assert (0 <= Z.shiftr b 3 <= b) as B3 by (apply shiftr_bounds; lia).
    assert (0 <= Z.land b 1 <= 1) as LB by (apply land_1_bounds; lia).
    pose proof (header_byte_at bs pre b d post BS) as Hb.
    pose proof (length_byte_at bs pre b d post) as Hlen.
    specialize (fun j => Hlen j BS).
    destruct (lens_of_facts (Zlength d) Dn) as (L0b & L1b & N0b & N1b & SUM & N).
    unfold lens_of in Hlen.
    remember (Zlength (stream_of pre)) as I eqn:EI in *.
    remember (Zlength (data_of pre)) as O eqn:EO in *.
    remember (Zlength d) as n eqn:EN in *.
    remember (Zlength (stream_of post)) as R eqn:ER in *.
    remember (Zlength (data_of post)) as RD eqn:ERD in *.
    remember (n mod 256) as l0 eqn:El0 in *.
    remember (n / 256) as l1 eqn:El1 in *.
    remember (255 - l0) as n0 eqn:En0 in *.
    remember (255 - l1) as n1 eqn:En1 in *.
    assert (ph = 0 \/ ph = 1 \/ ph = 2 \/ ph = 3 \/ ph = 4) as PH by lia.
    destruct PH as [-> | [-> | [-> | [-> | ->]]]]; at_place.
    { (* place 0: the header of the first block is read *)
      assert (pre = []) as Epre by (apply P0; reflexivity). subst pre.
      change (Zlength (stream_of [])) with 0 in EI.
      change (Zlength (data_of [])) with 0 in EO. subst I O.
      round_start.
      forget_other_cases.
      step.
      branch; [ absurd | ].
      assert_PROP (inp = field_address (tarray tuchar nin) [ArraySubsc 0] inp) as A0.
      { entailer!. rewrite field_address_offset by auto with field_compatible.
        simpl. rewrite isptr_offset_val_zero; auto. }
      repeat apply seq_assoc1. eapply semax_seq.
      { apply semax_once_any. abbreviate_semax.
        eapply semax_loop_unroll1.
        - abbreviate_semax.
          branch; [ | absurd ].
          apply semax_once_any. abbreviate_semax.
          branch; [ ruled_out | ].
          step. step. step.
          forward;
            [ entailer!; try rewrite Hb;
              try (rewrite Int.unsigned_repr by rep_lia); rep_lia
            | ].
          rewrite Hb.
          step. step.
          rewrite (byte_next inp) by assumption.
          holds _bits (Vint (Int.repr 8)) ltac:(closed).
          holds _hold (Vlong (Int64.repr b))
            ltac:(f_equal; rewrite byte_pulled, Z.shiftl_0_r by lia; reflexivity).
          holds _have (Vint (Int.repr (nin - 1)))
            ltac:(f_equal; rewrite sub_repr; f_equal; lia).
          apply ENTAIL_refl.
        - forward. apply ENTAIL_refl.
        - abbreviate_semax.
          apply semax_loop_unroll1 with (P' := FF) (Q := FF);
            [ | apply semax_ff | apply semax_ff ].
          abbreviate_semax.
          branch; [ absurd | ].
          forward.
          apply ENTAIL_refl. }
      abbreviate_semax.
      step.
      match goal with
      | |- context [field_at shs tstate [StructField _last] ?v state] =>
          replace v with (Vint (Int.repr (Z.land b 1)))
            by (f_equal; fold_unsigned; rewrite low_bits by rep_lia; reflexivity)
      end.
      loop_once (step; step).
      holds _hold (Vlong (Int64.repr (Z.shiftr b 1)))
        ltac:(f_equal; rewrite bits_shifted by rep_lia; reflexivity).
      holds _bits (Vint (Int.repr 7)) ltac:(closed).
      repeat apply seq_assoc1. eapply semax_seq';
        [ switch_by 0
            ltac:(f_equal; fold_unsigned; rewrite low_bits by rep_lia;
                  f_equal; assumption) | ].
      all: try other_case.
      { step. forward. apply ENTAIL_refl. }
      abbreviate_semax.
      loop_once (step; step).
      holds _hold (Vlong (Int64.repr (Z.shiftr b 3)))
        ltac:(f_equal; rewrite bits_shifted by rep_lia;
              rewrite Z.shiftr_shiftr by lia; reflexivity).
      holds _bits (Vint (Int.repr 5)) ltac:(closed).
      rewrite (data_at__tarray sho tuchar m).
      change (default_val tuchar) with Vundef.
      forward.
      Exists (@nil block) b d post 1. at_place.
      change (Zlength (stream_of [])) with 0. change (Zlength (data_of [])) with 0.
      change (data_of []) with (@nil Z). cbn [map app].
      rewrite !Z.sub_0_r. change (0 + 1) with 1.
      rewrite isptr_offset_val_zero by assumption.
      entailer!. }
    { (* place 1: the lengths are read, and the data is copied *)
      round_start.
      forget_other_cases.
      loop_once (step; step).
      holds _hold (Vlong (Int64.repr 0))
        ltac:(f_equal;
              replace (Int.and (Int.repr 5) (Int.repr 7)) with (Int.repr 5)
                by closed;
              rewrite bits_shifted by rep_lia;
              rewrite Z.shiftr_shiftr by lia;
              f_equal; symmetry; apply byte_gone; lia).
      holds _bits (Vint (Int.repr 0)) ltac:(closed).
      pose (k := 0).
      holds _have (Vint (Int.repr (nin - I - 1 - k)))
        ltac:(f_equal; f_equal; unfold k; lia).
      replace (offset_val (I + 1) inp) with (offset_val (I + (1 + k)) inp)
        by (f_equal; unfold k; lia).
      change (temp _hold (Vlong (Int64.repr 0)))
        with (temp _hold (Vlong (Int64.repr (pulled l0 l1 n0 n1 k)))).
      change (temp _bits (Vint (Int.repr 0)))
        with (temp _bits (Vint (Int.repr (8 * k)))).
      needbits_by k 4.
      { Exists k. entailer!. }
      { clear k. Intros j.
        branch.
        - assert (0 <= j < 4) as J by lia.
          pose proof (len_byte l0 l1 n0 n1 j ltac:(lia) ltac:(lia) ltac:(lia)
                        ltac:(lia) J) as Bj.
          pose proof (Hlen j J) as Cj.
          repeat apply seq_assoc1. eapply semax_seq.
          { apply semax_once_any. abbreviate_semax.
            branch; [ ruled_out | ].
            assert (offset_val (I + (1 + j)) inp
                    = field_address (tarray tuchar nin)
                        [ArraySubsc (I + (1 + j))] inp) as Aj.
            { rewrite field_address_offset by auto with field_compatible.
              simpl. f_equal. lia. }
            step. step. step.
            forward; [ entailer!; try rewrite Cj; rep_lia | ].
            rewrite Cj.
            step.
            step.
            holds _have (Vint (Int.repr (nin - I - 1 - (j + 1))))
              ltac:(f_equal; rewrite sub_repr; f_equal; lia).
            rewrite (byte_next (offset_val (I + (1 + j)) inp))
              by (apply isptr_offset_val'; assumption).
            rewrite offset_offset_val.
            replace (I + (1 + j) + 1) with (I + (1 + (j + 1))) by lia.
            holds _hold (Vlong (Int64.repr (pulled l0 l1 n0 n1 (j + 1))))
              ltac:(f_equal; rewrite byte_pulled by lia; f_equal; symmetry;
                    apply pulled_next; lia).
            holds _bits (Vint (Int.repr (8 * (j + 1))))
              ltac:(f_equal; rewrite add_repr; f_equal; lia).
            apply ENTAIL_refl. }
          abbreviate_semax.
          forward.
          Exists (j + 1). entailer!.
        - assert (j = 4) as J4 by lia.
          subst j.
          forward.
          entailer!. }
      abbreviate_semax. Intros.
      replace (nin - I - 1 - 4) with (nin - I - 5) by lia.
      replace (I + (1 + 4)) with (I + 5) by lia.
      change (8 * 4) with 32.
      change (pulled l0 l1 n0 n1 4)
        with (l0 + 256 * l1 + 65536 * n0 + 16777216 * n1).
      branch;
        [ exfalso;
          match goal with
          | H : _ <> _ |- _ => apply H; apply lengths_agree; lia
          end
        | ].
      step.
      match goal with
      | |- context [field_at shs tstate [StructField _length] ?v state] =>
          replace v with (Vint (Int.repr n))
            by (f_equal; fold_unsigned; rewrite N; symmetry; apply length_low; lia)
      end.
      loop_once (step; step).
      step.
      branch; [ ruled_out | ].
      step.
      step.
      branch; [ | ruled_out ].
      branch; [ ruled_out | ].
      branch; [ ruled_out | ].
      branch; [ ruled_out | ].
      (* the input is split around the data of this block, and the output
         around the room for it *)
      rewrite (input_split3 shi nin bs pre b d post I n R inp) by assumption.
      rewrite (output_split3 sho m O n (vals (data_of pre)) outp)
        by (first [ assumption | lia | rewrite Zlength_vals; symmetry; assumption ]).
      Intros.
      forward_call (shi, sho, offset_val O outp, offset_val (I + 5) inp, n,
                    map Int.repr d).
      step. step. step. step.
      step. step.
      holds _have (Vint (Int.repr (nin - I - 5 - n)))
        ltac:(f_equal; rewrite sub_repr; reflexivity).
      rewrite (bytes_next (offset_val (I + 5) inp) n)
        by (first [ apply isptr_offset_val'; assumption | rep_lia ]).
      rewrite offset_offset_val.
      holds _left (Vint (Int.repr (m - O - n)))
        ltac:(f_equal; rewrite sub_repr; reflexivity).
      rewrite (bytes_next (offset_val O outp) n)
        by (first [ apply isptr_offset_val'; assumption | rep_lia ]).
      rewrite offset_offset_val.
      match goal with
      | |- context [field_at shs tstate [StructField _length] ?v state] =>
          replace v with (Vint (Int.repr 0))
            by (f_equal; rewrite Int.sub_idem; reflexivity)
      end.
      gather_SEP (data_at shi (tarray tuchar (I + 5)) _ inp)
                 (data_at shi (tarray tuchar n) _ (offset_val (I + 5) inp))
                 (data_at shi (tarray tuchar R) _ (offset_val (I + 5 + n) inp)).
      rewrite sepcon_assoc.
      rewrite <- (input_split3 shi nin bs pre b d post I n R inp) by assumption.
      gather_SEP (data_at sho (tarray tuchar O) _ outp)
                 (data_at sho (tarray tuchar n) _ (offset_val O outp))
                 (data_at sho (tarray tuchar (m - O - n)) _
                    (offset_val (O + n) outp)).
      rewrite sepcon_assoc.
      rewrite (output_joined3 sho m O n)
        by (first [ assumption | lia | rewrite Zlength_vals; symmetry; assumption ]).
      holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
      forward.
      Exists pre b d post 2. at_place. rewrite <- ?EI, <- ?EO, <- ?EN.
      entailer!. }
    { (* place 2: nothing is left to copy *)
      round_start.
      forget_other_cases.
      step.
      branch; [ ruled_out | ].
      step.
      forward.
      Exists pre b d post 3. at_place. rewrite <- ?EI, <- ?EO, <- ?EN.
      entailer!. }
    { (* place 3: the block is done.  Was it the last? *)
      round_start.
      forget_other_cases.
      join; [ absurd
            | forward; holds _t'53 (Vint (Int.repr 0)) ltac:(reflexivity);
              apply ENTAIL_refl
            | ].
      branch; [ ruled_out | ].
      step.
      branch.
      - (* the block was the last *)
        assert (Z.land b 1 <> 0) as NZ
          by (first [ assumption
                    | intro Z0;
                      match goal with
                      | H : _ <> _ |- _ => apply H; rewrite Z0; reflexivity
                      end ]).
        assert (post = []) as Epost.
        { destruct post; [ reflexivity | ].
          exfalso. apply NZ. apply LAST0. discriminate. }
        loop_once (step; step).
        holds _hold (Vlong (Int64.repr 0)) ltac:(closed).
        holds _bits (Vint (Int.repr 0)) ltac:(closed).
        step.
        forward.
        Exists pre b d post 4. at_place. rewrite <- ?EI, <- ?EO, <- ?EN.
        entailer!.
      - (* another block follows: its header is read, and the loop is at
           place 1 with it *)
        assert (Z.land b 1 = 0) as Z0
          by (first [ assumption
                    | apply repr_inj_unsigned; [ rep_lia | rep_lia | assumption ] ]).
        destruct post as [| [b' d'] post'];
          [ exfalso; assert (Z.land b 1 = 1) by (apply LAST1; reflexivity); lia | ].
        assert (bs = (pre ++ [(b, d)]) ++ (b', d') :: post') as BS'
          by (rewrite <- app_assoc; exact BS).
        destruct (at_block bs (pre ++ [(b, d)]) b' d' post' nin nout SB BS' NIN NOUT)
          as ((Bb' & SHb' & Dn') & _ & _ & _ & _ & R0' & RD0' & ENIN' & ENOUT').
        unfold stored_header in SHb'.
        assert (0 <= Z.shiftr b' 1 <= b') as B1' by (apply shiftr_bounds; lia).
        assert (0 <= Z.shiftr b' 3 <= b') as B3' by (apply shiftr_bounds; lia).
        pose proof (header_byte_at bs (pre ++ [(b, d)]) b' d' post' BS') as Hb'.
        rewrite (stream_snoc pre b d) in Hb', ENIN'.
        rewrite <- EI, <- EN in Hb', ENIN'.
        assert_PROP (offset_val (I + 5 + n) inp
                     = field_address (tarray tuchar nin)
                         [ArraySubsc (I + 5 + n)] inp) as A'.
        { entailer!. rewrite field_address_offset by auto with field_compatible.
          simpl. f_equal. lia. }
        repeat apply seq_assoc1. eapply semax_seq.
        { apply semax_once_any. abbreviate_semax.
          eapply semax_loop_unroll1.
          - abbreviate_semax.
            branch; [ | absurd ].
            apply semax_once_any. abbreviate_semax.
            branch; [ ruled_out | ].
            step. step. step.
            forward;
              [ entailer!; try rewrite Hb';
                try (rewrite Int.unsigned_repr by rep_lia); rep_lia
              | ].
            rewrite Hb'.
            step. step.
            rewrite (byte_next (offset_val (I + 5 + n) inp)) by (apply isptr_offset_val'; assumption).
            holds _bits (Vint (Int.repr 8)) ltac:(closed).
            holds _hold (Vlong (Int64.repr b'))
              ltac:(f_equal; rewrite byte_pulled, Z.shiftl_0_r by lia; reflexivity).
            holds _have (Vint (Int.repr (nin - (I + 5 + n) - 1)))
              ltac:(f_equal; rewrite sub_repr; f_equal; lia).
            apply ENTAIL_refl.
          - forward. apply ENTAIL_refl.
          - abbreviate_semax.
            apply semax_loop_unroll1 with (P' := FF) (Q := FF);
              [ | apply semax_ff | apply semax_ff ].
            abbreviate_semax.
            branch; [ absurd | ].
            forward.
            apply ENTAIL_refl. }
        abbreviate_semax.
        step.
        match goal with
        | |- context [field_at shs tstate [StructField _last] ?v state] =>
            replace v with (Vint (Int.repr (Z.land b' 1)))
              by (f_equal; fold_unsigned; rewrite low_bits by rep_lia; reflexivity)
        end.
        loop_once (step; step).
        holds _hold (Vlong (Int64.repr (Z.shiftr b' 1)))
          ltac:(f_equal; rewrite bits_shifted by rep_lia; reflexivity).
        holds _bits (Vint (Int.repr 7)) ltac:(closed).
        repeat apply seq_assoc1. eapply semax_seq';
          [ switch_by 0
              ltac:(f_equal; fold_unsigned; rewrite low_bits by rep_lia;
                    f_equal; assumption) | ].
        all: try other_case.
        { step. forward. apply ENTAIL_refl. }
        abbreviate_semax.
        loop_once (step; step).
        holds _hold (Vlong (Int64.repr (Z.shiftr b' 3)))
          ltac:(f_equal; rewrite bits_shifted by rep_lia;
                rewrite Z.shiftr_shiftr by lia; reflexivity).
        holds _bits (Vint (Int.repr 5)) ltac:(closed).
        replace (m - O - n) with (m - (O + n)) by lia.
        forward.
        Exists (pre ++ [(b, d)]) b' d' post' 1. at_place.
        rewrite !data_snoc, !Zlength_app, !map_app, stream_snoc.
        rewrite <- ?EI, <- ?EO, <- ?EN.
        entailer!.
    }
    { (* place 4: no check, no length, the end state: the function
         returns *)
      assert (post = []) as Epost by (apply P4; reflexivity). subst post.
      change (Zlength (stream_of [])) with 0 in ER.
      change (Zlength (data_of [])) with 0 in ERD. subst R RD.
      assert (Z.land b 1 = 1) as LB1 by (apply LAST1; reflexivity).
      replace (nin - I - 5 - n) with 0 by lia.
      replace (I + 5 + n) with nin by lia.
      replace (m - O - n) with (m - nout) by lia.
      replace (O + n) with nout by lia.
      rewrite LB1.
      replace (vals (data_of pre) ++ vals d) with (vals (data_of bs))
        by (rewrite BS, data_snoc, !map_app; reflexivity).
      round_start.
      forget_other_cases.
      step.
      branch; [ absurd | ].
      step.
      step.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      branch; [ absurd | ].
      step.
      step.
      loop_once (do 6 forward).
      step.
      branch; [ ruled_out | ].
      step.
      branch; [ | ruled_out ].
      step. step.
      branch; [ | ruled_out ].
      step.
      branch; [ ruled_out | ].
      step. step. step.
      branch; [ ruled_out | ].
      step. step. step. step.
      holds _in (Vint (Int.repr nin))
        ltac:(f_equal; rewrite sub_repr; f_equal; lia).
      holds _out (Vint (Int.repr nout))
        ltac:(f_equal; rewrite sub_repr; f_equal; lia).
      step. step. step. step. step. step.
      step.
      rewrite (Int.unsigned_repr nin) by rep_lia.
      rewrite (Int.unsigned_repr nout) by rep_lia.
      rewrite !add64_repr.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      branch; [ absurd | ].
      step.
      join; [ | absurd | ].
      { forward. apply ENTAIL_refl. }
      step.
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      join; [ absurd | | ].
      { forward. forward. holds _t'106 (Vint (Int.repr 0)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      join; [ absurd | forward; apply ENTAIL_refl | ].
      step.
      forward.
      join; [ ruled_out | forward; apply ENTAIL_refl | ].
      join; [ absurd | | ].
      { forward. holds _t'109 (Vint (Int.repr 1)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      join; [ | absurd | ].
      { forward. holds _t'110 (Vint (Int.repr 0)) ltac:(reflexivity).
        apply ENTAIL_refl. }
      branch; [ absurd | ].
      forward.
      cancel. }
  - (* the loop is never left by its end *)
    Intros. contradiction.
Qed.
