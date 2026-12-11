(** The script for [syncsearch].

    This file is not compiled by itself.  [form.py] puts it after a file
    that says what the form is, by setting [TICKS], [VPROG], [FUNCTION]
    and [SPEC].

    Unlike the other scripts here, this one was not made from a proof
    that existed.  It was written for both forms from the start. *)

Ltac tick := tick_form TICKS.
Ltac spent u := spent_form TICKS u.
Ltac cost_only tac := cost_only_form TICKS tac.

(* What is left of an entailment about the counter. *)
Ltac count :=
  cost_only ltac:(try solve [ apply derives_refl
                            | apply derives_refl'; do 3 f_equal; lia
                            | lia ]).

Lemma body_syncsearch : semax_body VPROG [] FUNCTION SPEC.
Proof.
  start_form TICKS.
  cost_only ltac:(unfold syncsearch_cost in * ).
  tick.
  forward.
  forward.
  fwd_loop
    (EX i : Z, EX g : Z,
     PROP (0 <= i <= Zlength bs; 0 <= g <= Int.max_unsigned;
           sync_at got bs i g)
     (LOCALx (locals TICKS gv
            [temp _got (Vint (Int.repr g)); temp _next (Vint (Int.repr i));
             temp _have have; temp _buf buf;
             temp _len (Vint (Int.repr (Zlength bs)))])
     (SEPx (counter TICKS gv (t - 1 - i)
           [data_at shh tuint (Vint (Int.repr got)) have;
            data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf]))))
    (PROP ()
     (LOCALx (locals TICKS gv
            [temp _got (Vint (Int.repr (sync_have got (bytes_of bs))));
             temp _next (Vint (Int.repr (sync_read got (bytes_of bs))));
             temp _have have])
     (SEPx (counter TICKS gv (t - 2 - sync_read got (bytes_of bs))
           [data_at shh tuint (Vint (Int.repr got)) have;
            data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
  - (* before the loop *)
    Exists 0 got. pose proof (sync_at_start got bs). entailer!; count.
  - (* one turn *)
    Intros i g.
    tick.
    (* next < len && got < 4 *)
    fwd_if
      (PROP ()
       (LOCALx (locals TICKS gv
              [temp _t'1 (Val.of_bool ((i <? Zlength bs) && (g <? 4))%bool);
               temp _got (Vint (Int.repr g)); temp _next (Vint (Int.repr i));
               temp _have have; temp _buf buf;
               temp _len (Vint (Int.repr (Zlength bs)))])
       (SEPx (counter TICKS gv (t - 2 - i)
             [data_at shh tuint (Vint (Int.repr got)) have;
              data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
    { forward. entailer!; count.
      apply test_both; lia. }
    { forward. entailer!; count.
      apply test_first_fails; lia. }
    fwd_if
      (PROP (i < Zlength bs; g < 4)
       (LOCALx (locals TICKS gv
              [temp _got (Vint (Int.repr g)); temp _next (Vint (Int.repr i));
               temp _have have; temp _buf buf;
               temp _len (Vint (Int.repr (Zlength bs)))])
       (SEPx (counter TICKS gv (t - 2 - i)
             [data_at shh tuint (Vint (Int.repr got)) have;
              data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
    { match goal with H : typed_true _ _ |- _ => apply test_true in H end.
      forward. entailer!; count. }
    { (* the loop ends *)
      match goal with H : typed_false _ _ |- _ => apply test_false in H end.
      destruct (sync_at_stop got bs i g) as [Ehave Eread];
        [assumption | lia | assumption |].
      forward. rewrite Ehave, Eread. entailer!; count. }
    Intros.
    (* got < 2 ? 0 : 0xff *)
    fwd_if
      (PROP ()
       (LOCALx (locals TICKS gv
              [temp _t'2 (Vint (Int.repr (if g <? 2 then 0 else 255)));
               temp _got (Vint (Int.repr g)); temp _next (Vint (Int.repr i));
               temp _have have; temp _buf buf;
               temp _len (Vint (Int.repr (Zlength bs)))])
       (SEPx (counter TICKS gv (t - 2 - i)
             [data_at shh tuint (Vint (Int.repr got)) have;
              data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
    { forward. entailer!; count.
      destruct (Z.ltb_spec g 2); [reflexivity | rep_lia]. }
    { forward. entailer!; count.
      destruct (Z.ltb_spec g 2); [rep_lia | reflexivity]. }
    (* buf[next] *)
    forward; [ entailer!; apply tc_Vubyte | rewrite Znth_map by list_solve ].
    pose proof (Byte.unsigned_range_2 (Znth i bs)) as Hbyte.
    set (b := Znth i bs) in *.
    fwd_if
      (PROP ()
       (LOCALx (locals TICKS gv
              [temp _got (Vint (Int.repr (sync_step g (Byte.unsigned b))));
               temp _next (Vint (Int.repr i));
               temp _have have; temp _buf buf;
               temp _len (Vint (Int.repr (Zlength bs)))])
       (SEPx (counter TICKS gv (t - 2 - i)
             [data_at shh tuint (Vint (Int.repr got)) have;
              data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf])))).
    { match goal with H : Int.repr _ = Int.repr _ |- _ =>
        apply byte_matches in H; rename H into Hmatch end.
      forward. rewrite (sync_step_match _ _ Hmatch). entailer!; count. }
    { match goal with H : Int.repr _ <> Int.repr _ |- _ =>
        apply byte_differs in H; rename H into Hdiffers end.
      forward. rewrite Znth_map by list_solve. fold b.
      forward_if.
      { match goal with H : typed_true _ _ |- _ => apply byte_nonzero in H;
          rename H into Hnonzero end.
        forward. rewrite (sync_step_other _ _ Hdiffers Hnonzero).
        entailer!; count. }
      { match goal with H : typed_false _ _ |- _ => apply byte_zero in H;
          rename H into Hzero end.
        forward. rewrite (sync_step_zero _ _ Hdiffers Hzero).
        entailer!; count. } }
    forward.
    Exists (i + 1) (sync_step g (Byte.unsigned b)).
    pose proof (sync_at_next got bs i g ltac:(assumption) ltac:(lia)
                  ltac:(lia)).
    pose proof (sync_step_range g (Byte.unsigned b) ltac:(lia)).
    entailer!; count.
  - (* after the loop *)
    cost_only ltac:(
      pose proof (sync_read_range got (bytes_of bs)) as Hread;
      rewrite Zlength_bytes_of in Hread).
    forward. forward.
    all: spent (sync_read got (bytes_of bs) + 2); entailer!; count.
Qed.
