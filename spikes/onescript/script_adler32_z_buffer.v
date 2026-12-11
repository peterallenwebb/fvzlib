(** The script for [adler32_z] with a buffer that is not empty.

    This file is not compiled by itself.  [form.py] puts it after a file
    that says what the form is, by setting [TICKS], [VPROG], [FUNCTION]
    and [SPEC].

    The text is the proof of [VerifTicked.v], with its invariants written
    with [locals] and [counter], and its ticks as [tick].  Where the form
    has no ticks, what is said of the cost is still computed, and is not
    used. *)

Ltac tick := tick_form TICKS.
Ltac spent u := spent_form TICKS u.
Ltac cost_only tac := cost_only_form TICKS tac.

Lemma body_adler32_z_buffer : semax_body VPROG [] FUNCTION SPEC.
Proof.
  start_form TICKS. unfold buffer_cost in *.
  cost_only ltac:(
    assert (Hdiv : 0 <= Zlength bs / 5552 /\ 0 <= Zlength bs / 16)
      by (split; apply Z.div_pos; lia)).
  tick.
  pose proof (bytes_of_all_bytes bs) as Hbytes.
  pose proof (Zlength_bytes_of bs) as Hlen.
  pose proof (low16_range adler) as Hlow.
  pose proof (high16_range adler) as Hhigh.
  forward. forward.
  rewrite (Int.signed_repr 65535), (Int.unsigned_repr 16) by rep_lia.
  rewrite shr_high16, and_low16 by lia.
  assert_PROP (isptr buf) as Hptr by entailer!; fin.
  fwd_if
    (PROP ()
     (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr (low16 adler)));
            temp _sum2 (Vlong (Int64.repr (high16 adler)));
            temp _buf buf; temp _len (Vlong (Int64.repr (Zlength bs)))])
     (SEPx (counter TICKS gv (t - 1)
           [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
  { (* buf == Z_NULL cannot happen: the buffer is a real one *)
    exfalso. destruct buf; try contradiction.
    unfold nullval in *; simpl in *; discriminate. }
  { forward. entailer!; fin. }
  (* ---- one byte ---- *)
  fwd_if
    (PROP (Zlength bs <> 1)
     (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr (low16 adler)));
            temp _sum2 (Vlong (Int64.repr (high16 adler)));
            temp _buf buf; temp _len (Vlong (Int64.repr (Zlength bs)))])
     (SEPx (counter TICKS gv (t - 1)
           [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
  { norm_tests.
    load_byte. forward.
    rewrite byte_val, add64_repr.
    pose proof (Byte.unsigned_range_2 (Znth 0 bs)) as Hz.
    set (z0 := Byte.unsigned (Znth 0 bs)) in *.
    pose proof (Z.mod_pos_bound (low16 adler + z0) base base_pos) as Ha1.
    fwd_if
      (PROP ()
       (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr ((low16 adler + z0) mod base)));
              temp _sum2 (Vlong (Int64.repr (high16 adler)));
              temp _buf buf; temp _len (Vlong (Int64.repr (Zlength bs)))])
       (SEPx (counter TICKS gv (t - 1)
             [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
    { norm_tests. forward.
      assert (E : (low16 adler + z0) mod base = low16 adler + z0 - 65521)
        by (unfold base; symmetry; apply (Z.mod_unique _ 65521 1); rep_lia).
      rewrite E. entailer!; fin. }
    { norm_tests. forward.
      assert (E : (low16 adler + z0) mod base = low16 adler + z0)
        by (apply Z.mod_small; unfold base; rep_lia).
      rewrite E. entailer!; fin. }
    forward. rewrite add64_repr.
    set (a1 := (low16 adler + z0) mod base) in *.
    unfold base in Ha1.
    fwd_if
      (PROP ()
       (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr a1));
              temp _sum2 (Vlong (Int64.repr (sub_once (high16 adler + a1))));
              temp _buf buf; temp _len (Vlong (Int64.repr (Zlength bs)))])
       (SEPx (counter TICKS gv (t - 1)
             [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
    { norm_tests. forward.
      assert (E : sub_once (high16 adler + a1) = high16 adler + a1 - 65521)
        by (unfold sub_once, base; rewrite Z.geb_leb;
            destruct (Z.leb_spec 65521 (high16 adler + a1)); lia).
      rewrite E. entailer!; fin. }
    { norm_tests. forward.
      assert (E : sub_once (high16 adler + a1) = high16 adler + a1)
        by (unfold sub_once, base; rewrite Z.geb_leb;
            destruct (Z.leb_spec 65521 (high16 adler + a1)); lia).
      rewrite E. entailer!; fin. }
    pose proof (sub_once_range (high16 adler + a1) ltac:(lia)) as Hy.
    forward.
    Exists (sub_once (high16 adler + a1) * 65536 + a1). spent 1.
    rewrite pack_or by lia.
    entailer!; fin.
    apply spec_from_update. intros [Hh | Hn]; [|lia].
    rewrite (bytes_of_one bs) by assumption. fold z0.
    apply one_byte_update; [rep_lia | assumption]. }
  { norm_tests. forward. entailer!; fin. }
  Intros.
  (* ---- fewer than 16 bytes ---- *)
  fwd_if
    (PROP (16 <= Zlength bs)
     (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr (low16 adler)));
            temp _sum2 (Vlong (Int64.repr (high16 adler)));
            temp _buf buf; temp _len (Vlong (Int64.repr (Zlength bs)))])
     (SEPx (counter TICKS gv (t - 1)
           [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
  { norm_tests.
    fwd_loop
      (EX j : Z,
         PROP (0 <= j <= Zlength bs)
         (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                  (fst (acc (bytes_of bs) (low16 adler, high16 adler) 0 j))));
                temp _sum2 (Vlong (Int64.repr
                  (snd (acc (bytes_of bs) (low16 adler, high16 adler) 0 j))));
                temp _buf (offset_val j buf);
                temp _len (Vlong (Int64.repr (Zlength bs - j)))])
         (SEPx (counter TICKS gv (t - 1 - j)
               [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf]))))
      (PROP ()
       (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                (fst (acc (bytes_of bs) (low16 adler, high16 adler) 0
                          (Zlength bs)))));
              temp _sum2 (Vlong (Int64.repr
                (snd (acc (bytes_of bs) (low16 adler, high16 adler) 0
                          (Zlength bs)))))])
       (SEPx (counter TICKS gv (t - 2 - Zlength bs)
             [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
    - Exists 0. rewrite acc_start. entailer!; fin.
    - Intros j.
      tick.
      forward. forward.
      fwd_if
        (PROP (Zlength bs - j <> 0)
         (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                  (fst (acc (bytes_of bs) (low16 adler, high16 adler) 0 j))));
                temp _sum2 (Vlong (Int64.repr
                  (snd (acc (bytes_of bs) (low16 adler, high16 adler) 0 j))));
                temp _buf (offset_val j buf);
                temp _len (Vlong (Int64.repr (Zlength bs - j - 1)))])
         (SEPx (counter TICKS gv (t - 2 - j)
               [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
      + norm_tests. forward. entailer!; fin.
      + norm_tests. assert (j = Zlength bs) by lia. subst j.
        forward. entailer!; fin.
      + Intros. forward. forward.
        split_at sh bs buf j.
        assert (Hfa := @suffix_head_address CompSpecs bs buf j
                         ltac:(lia) ltac:(assumption)).
        do1 bs.
        merge_at sh bs buf j.
        Exists (j + 1). entailer!; fin.
    - (* reduce, pack, and return *)
      destruct (short_bounds adler (bytes_of bs) (Zlength bs) Hbytes
                  ltac:(lia) ltac:(lia)) as [Bf Bs].
      unfold base in Bf.
      set (X := fst (acc (bytes_of bs) (low16 adler, high16 adler) 0
                         (Zlength bs))) in *.
      set (S := snd (acc (bytes_of bs) (low16 adler, high16 adler) 0
                         (Zlength bs))) in *.
      fwd_if
        (PROP ()
         (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr (X mod base)));
                temp _sum2 (Vlong (Int64.repr S))])
         (SEPx (counter TICKS gv (t - 2 - Zlength bs)
               [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
      { norm_tests. forward.
        assert (E : X mod base = X - 65521)
          by (unfold base; symmetry; apply (Z.mod_unique _ 65521 1); lia).
        rewrite E. entailer!; fin. }
      { norm_tests. forward.
        assert (E : X mod base = X) by (apply Z.mod_small; unfold base; lia).
        rewrite E. entailer!; fin. }
      forward.
      rewrite (Int.unsigned_repr 65521) by rep_lia. rewrite modu_base by lia.
      forward.
      Exists (S mod base * 65536 + X mod base). spent (Zlength bs + 2).
      rewrite pack_or by apply mod_base_bounds.
      pose proof (mod_base_bounds X). pose proof (mod_base_bounds S).
      entailer!; fin.
      apply spec_from_update. intros _.
      pose proof (short_result adler (bytes_of bs) ltac:(lia)) as Rr.
      cbv zeta in Rr. unfold modpair in Rr. cbn [fst snd] in Rr.
      rewrite Hlen in Rr. exact Rr. }
  { norm_tests. forward. entailer!; fin. }
  Intros.
  (* ---- the main loop, over blocks of 5552 bytes ---- *)
  fwd_loop
    (EX b : Z, EX st : Z * Z,
       PROP (0 <= b; 5552 * b <= Zlength bs;
             block_ok adler (bytes_of bs) b st)
       (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr (fst st)));
              temp _sum2 (Vlong (Int64.repr (snd st)));
              temp _buf (offset_val (5552 * b) buf);
              temp _len (Vlong (Int64.repr (Zlength bs - 5552 * b)))])
       (SEPx (counter TICKS gv (t - 1 - 348 * b)
             [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf]))))
    (EX b : Z, EX st : Z * Z,
       PROP (0 <= b; 5552 * b <= Zlength bs; Zlength bs - 5552 * b < 5552;
             block_ok adler (bytes_of bs) b st)
       (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr (fst st)));
              temp _sum2 (Vlong (Int64.repr (snd st)));
              temp _buf (offset_val (5552 * b) buf);
              temp _len (Vlong (Int64.repr (Zlength bs - 5552 * b)))])
       (SEPx (counter TICKS gv (t - 2 - 348 * b)
             [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
  - Exists 0 (low16 adler, high16 adler).
    pose proof (block_ok_init adler (bytes_of bs)).
    entailer!; fin.
  - Intros b st.
    cost_only ltac:(
      pose proof (div_facts (Zlength bs) b 0 ltac:(lia) ltac:(lia) ltac:(lia))).
    tick.
    fwd_if
      (PROP (5552 <= Zlength bs - 5552 * b)
       (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr (fst st)));
              temp _sum2 (Vlong (Int64.repr (snd st)));
              temp _buf (offset_val (5552 * b) buf);
              temp _len (Vlong (Int64.repr (Zlength bs - 5552 * b)))])
       (SEPx (counter TICKS gv (t - 2 - 348 * b)
             [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
    + norm_tests. forward. entailer!; fin.
    + norm_tests. forward. Exists b st. entailer!; fin.
    + Intros. forward. forward.
      (* the inner loop: 347 iterations of 16 bytes each *)
      fwd_loop_continue
        (EX m : Z,
           PROP (0 <= m < 347)
           (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                    (fst (acc (bytes_of bs) st (5552 * b) (5552 * b + 16 * m)))));
                  temp _sum2 (Vlong (Int64.repr
                    (snd (acc (bytes_of bs) st (5552 * b) (5552 * b + 16 * m)))));
                  temp _buf (offset_val (5552 * b + 16 * m) buf);
                  temp _len (Vlong (Int64.repr (Zlength bs - 5552 * b - 5552)));
                  temp _n (Vint (Int.repr (347 - m)))])
           (SEPx (counter TICKS gv (t - 2 - 348 * b - m)
                 [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf]))))
        (EX m : Z,
           PROP (0 <= m < 347)
           (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                    (fst (acc (bytes_of bs) st (5552 * b)
                              (5552 * b + 16 * (m + 1))))));
                  temp _sum2 (Vlong (Int64.repr
                    (snd (acc (bytes_of bs) st (5552 * b)
                              (5552 * b + 16 * (m + 1))))));
                  temp _buf (offset_val (5552 * b + 16 * (m + 1)) buf);
                  temp _len (Vlong (Int64.repr (Zlength bs - 5552 * b - 5552)));
                  temp _n (Vint (Int.repr (347 - m)))])
           (SEPx (counter TICKS gv (t - 3 - 348 * b - m)
                 [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf]))))
        (PROP ()
         (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                  (fst (acc (bytes_of bs) st (5552 * b) (5552 * b + 5552)))));
                temp _sum2 (Vlong (Int64.repr
                  (snd (acc (bytes_of bs) st (5552 * b) (5552 * b + 5552)))));
                temp _buf (offset_val (5552 * (b + 1)) buf);
                temp _len (Vlong (Int64.repr (Zlength bs - 5552 * (b + 1))))])
         (SEPx (counter TICKS gv (t - 1 - 348 * (b + 1))
               [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
      * Exists 0. rewrite inner_count.
        rewrite Z.mul_0_r, Z.add_0_r, acc_start. entailer!; fin.
      * Intros m.
        cost_only ltac:(
          pose proof (div_facts (Zlength bs) b m ltac:(lia) ltac:(lia) ltac:(lia))).
        tick.
        split_at sh bs buf (5552 * b + 16 * m).
        do 16 (do1 bs).
        forward.
        merge_at sh bs buf (5552 * b + 16 * m).
        match goal with
        | |- context [acc (bytes_of bs) st (5552 * b) ?k] =>
            replace k with (5552 * b + 16 * (m + 1)) by lia
        end.
        Exists m. entailer!; fin.
      * (* the loop test, which counts n down *)
        Intros m.
        forward. forward.
        forward_if.
        -- norm_tests. forward. norm_tests.
           Exists (m + 1). entailer!; fin.
        -- norm_tests. forward. norm_tests.
           assert (m = 346) by lia. subst m.
           replace (5552 * b + 16 * (346 + 1)) with (5552 * b + 5552) by lia.
           entailer!; fin.
      * (* a whole block is done: reduce both accumulators *)
        match goal with H : block_ok _ _ _ _ |- _ => rename H into Hok end.
        destruct (acc_block_bounds adler (bytes_of bs) b st (5552 * b + 5552)
                    Hok Hbytes ltac:(lia) ltac:(lia)
                    ltac:(rewrite Zlength_bytes_of; lia) ltac:(lia))
          as [Bf Bs].
        forward. forward.
        rewrite (Int.unsigned_repr 65521) by rep_lia.
        rewrite !modu_base by lia.
        pose proof (block_ok_step adler (bytes_of bs) b st Hok ltac:(lia)
                      ltac:(rewrite Zlength_bytes_of; lia)) as Hnext.
        Exists (b + 1)
               (modpair (acc (bytes_of bs) st (5552 * b) (5552 * b + 5552))).
        cbn [modpair fst snd].
        entailer!; fin.
  - (* ---- after the main loop: fewer than 5552 bytes remain ---- *)
    Intros b st.
    match goal with H : block_ok _ _ _ _ |- _ => rename H into Hok end.
    fwd_if
      (EX u : Z,
       PROP (if_ticks TICKS (0 <= u <= Zlength bs / 5552 + Zlength bs / 16 + 19))
       (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                (fst (reduced_at (bytes_of bs) (low16 adler) (high16 adler)
                                 (Zlength bs)))));
              temp _sum2 (Vlong (Int64.repr
                (snd (reduced_at (bytes_of bs) (low16 adler) (high16 adler)
                                 (Zlength bs)))))])
       (SEPx (counter TICKS gv (t - u)
             [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
    + (* some bytes remain *)
      norm_tests.
      (* sixteen bytes at a time *)
      fwd_loop
        (EX m : Z,
           PROP (0 <= m; 16 * m <= Zlength bs - 5552 * b)
           (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                    (fst (acc (bytes_of bs) st (5552 * b) (5552 * b + 16 * m)))));
                  temp _sum2 (Vlong (Int64.repr
                    (snd (acc (bytes_of bs) st (5552 * b) (5552 * b + 16 * m)))));
                  temp _buf (offset_val (5552 * b + 16 * m) buf);
                  temp _len (Vlong (Int64.repr
                               (Zlength bs - 5552 * b - 16 * m)))])
           (SEPx (counter TICKS gv (t - 2 - 348 * b - m)
                 [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf]))))
        (EX m : Z,
           PROP (0 <= m; 16 * m <= Zlength bs - 5552 * b;
                 Zlength bs - 5552 * b - 16 * m < 16)
           (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                    (fst (acc (bytes_of bs) st (5552 * b) (5552 * b + 16 * m)))));
                  temp _sum2 (Vlong (Int64.repr
                    (snd (acc (bytes_of bs) st (5552 * b) (5552 * b + 16 * m)))));
                  temp _buf (offset_val (5552 * b + 16 * m) buf);
                  temp _len (Vlong (Int64.repr
                               (Zlength bs - 5552 * b - 16 * m)))])
           (SEPx (counter TICKS gv (t - 3 - 348 * b - m)
                 [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
      * Exists 0. rewrite Z.mul_0_r, Z.add_0_r, acc_start. entailer!; fin.
      * Intros m.
        cost_only ltac:(
          pose proof (div_facts (Zlength bs) b m ltac:(lia) ltac:(lia) ltac:(lia))).
        tick.
        fwd_if
          (PROP (16 <= Zlength bs - 5552 * b - 16 * m)
           (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                    (fst (acc (bytes_of bs) st (5552 * b) (5552 * b + 16 * m)))));
                  temp _sum2 (Vlong (Int64.repr
                    (snd (acc (bytes_of bs) st (5552 * b) (5552 * b + 16 * m)))));
                  temp _buf (offset_val (5552 * b + 16 * m) buf);
                  temp _len (Vlong (Int64.repr
                               (Zlength bs - 5552 * b - 16 * m)))])
           (SEPx (counter TICKS gv (t - 3 - 348 * b - m)
                 [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
        -- norm_tests. forward. entailer!; fin.
        -- norm_tests. forward. Exists m. entailer!; fin.
        -- Intros. forward.
           split_at sh bs buf (5552 * b + 16 * m).
           do 16 (do1 bs).
           forward.
           merge_at sh bs buf (5552 * b + 16 * m).
           match goal with
           | |- context [acc (bytes_of bs) st (5552 * b) ?k] =>
               replace k with (5552 * b + 16 * (m + 1)) by lia
           end.
           Exists (m + 1). entailer!; fin.
      * (* one byte at a time *)
        Intros m.
        cost_only ltac:(
          pose proof (div_facts (Zlength bs) b m ltac:(lia) ltac:(lia) ltac:(lia))).
        fwd_loop
          (EX j : Z,
             PROP (0 <= j <= Zlength bs - 5552 * b - 16 * m)
             (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                      (fst (acc (bytes_of bs) st (5552 * b)
                                (5552 * b + 16 * m + j)))));
                    temp _sum2 (Vlong (Int64.repr
                      (snd (acc (bytes_of bs) st (5552 * b)
                                (5552 * b + 16 * m + j)))));
                    temp _buf (offset_val (5552 * b + 16 * m + j) buf);
                    temp _len (Vlong (Int64.repr
                                 (Zlength bs - 5552 * b - 16 * m - j)))])
             (SEPx (counter TICKS gv (t - 3 - 348 * b - m - j)
                   [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf]))))
          (PROP ()
           (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                    (fst (acc (bytes_of bs) st (5552 * b) (Zlength bs)))));
                  temp _sum2 (Vlong (Int64.repr
                    (snd (acc (bytes_of bs) st (5552 * b) (Zlength bs)))))])
           (SEPx (counter TICKS gv (t - 4 - 348 * b - m - (Zlength bs - 5552 * b - 16 * m))
                 [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
        -- Exists 0. rewrite Z.add_0_r. entailer!; fin.
        -- Intros j. tick. forward. forward.
           fwd_if
             (PROP (Zlength bs - 5552 * b - 16 * m - j <> 0)
              (LOCALx (locals TICKS gv [temp _adler (Vlong (Int64.repr
                       (fst (acc (bytes_of bs) st (5552 * b)
                                 (5552 * b + 16 * m + j)))));
                     temp _sum2 (Vlong (Int64.repr
                       (snd (acc (bytes_of bs) st (5552 * b)
                                 (5552 * b + 16 * m + j)))));
                     temp _buf (offset_val (5552 * b + 16 * m + j) buf);
                     temp _len (Vlong (Int64.repr
                                  (Zlength bs - 5552 * b - 16 * m - j - 1)))])
              (SEPx (counter TICKS gv (t - 4 - 348 * b - m - j)
                    [data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
           ++ norm_tests. forward. entailer!; fin.
           ++ norm_tests. forward.
              replace (5552 * b + 16 * m + j) with (Zlength bs) by lia.
              entailer!; fin.
           ++ Intros. forward. forward.
              split_at sh bs buf (5552 * b + 16 * m + j).
              assert (Hfa := @suffix_head_address CompSpecs bs buf
                               (5552 * b + 16 * m + j)
                               ltac:(lia) ltac:(assumption)).
              do1 bs.
              merge_at sh bs buf (5552 * b + 16 * m + j).
              replace (5552 * b + 16 * m + j + 1)
                with (5552 * b + 16 * m + (j + 1)) by lia.
              Exists (j + 1). entailer!; fin.
        -- (* reduce both accumulators *)
           destruct (acc_block_bounds adler (bytes_of bs) b st (Zlength bs)
                       Hok Hbytes ltac:(lia) ltac:(lia)
                       ltac:(rewrite Zlength_bytes_of; lia) ltac:(lia))
             as [Bf Bs].
           forward. forward.
           rewrite (Int.unsigned_repr 65521) by rep_lia.
           rewrite !modu_base by lia.
           pose proof (tail_result adler (bytes_of bs) b st Hok ltac:(lia)
                         ltac:(rewrite Zlength_bytes_of; lia)) as Ht.
           rewrite Hlen in Ht. rewrite <- Ht. cbn [modpair fst snd].
           cost_only ltac:(
             pose proof (cost_tail (Zlength bs) b m ltac:(lia) ltac:(lia)
             ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
           Exists (4 + 348 * b + m + (Zlength bs - 5552 * b - 16 * m)).
           entailer!; fin.
    + (* no bytes remain: the input was a whole number of blocks *)
      norm_tests.
      pose proof (no_tail_result adler (bytes_of bs) b st Hok ltac:(lia)
                    ltac:(rewrite Zlength_bytes_of; lia)) as Hn.
      rewrite Hlen in Hn.
      cost_only ltac:(
        pose proof (cost_whole_blocks (Zlength bs) b ltac:(lia) ltac:(lia))).
      forward. Exists (2 + 348 * b). rewrite <- Hn. entailer!; fin.
    + (* pack the two halves and return *)
      Intros u.
      destruct (reduced_at_bounds (bytes_of bs) (low16 adler) (high16 adler)
                  (Zlength bs)) as [Rf Rs].
      set (F := reduced_at (bytes_of bs) (low16 adler) (high16 adler)
                           (Zlength bs)) in *.
      forward.
      Exists (snd F * 65536 + fst F). spent u.
      rewrite pack_or by lia.
      entailer!; fin.
      apply spec_from_update. intros _.
      pose proof (update_from_reduced adler (bytes_of bs) ltac:(lia)) as U.
      cbv zeta in U. rewrite Hlen in U. exact U.
Qed.
