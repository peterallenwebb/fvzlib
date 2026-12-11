(** The script for the internal combine function.

    This file is not compiled by itself.  [form.py] puts it after a file
    that says what the form is, by setting [TICKS], [GUARDS], [VPROG],
    [GPROG], [FUNCTION] and [SPEC].

    The text is the proof of [Combine.v], with the tick of
    [CombineTicked.v] and the guard of [CombineGuarded.v] each as one
    step that does nothing where the form has no tick or no guard. *)

Ltac tick := tick_form TICKS.
Ltac at_guard tac := guard_form GUARDS tac.
Ltac spent u := spent_form TICKS u.
Ltac cost_only tac := cost_only_form TICKS tac.

Lemma body_combine_internal : semax_body VPROG GPROG FUNCTION SPEC.
Proof.
  start_form TICKS. unfold combine_internal_cost in *.
  tick.
  pose proof (low16_range adler1) as L1. pose proof (low16_range adler2) as L2.
  pose proof (high16_range adler1) as H1'. pose proof (high16_range adler2) as H2'.
  fwd_if
    (PROP (0 <= len2)
     (LOCALx (locals TICKS gv [temp _adler1 (Vlong (Int64.repr adler1));
            temp _adler2 (Vlong (Int64.repr adler2));
            temp _len2 (Vlong (Int64.repr len2))])
     (SEPx (counter TICKS gv (t - 1) [])))).
  { (* a negative length: the manual promises nothing *)
    rewrite !Int64.signed_repr in * by rep_lia.
    forward. eapply exp_right. spent 1. entailer!.
    apply Adler32Facts.adler32_combine_spec_negative. lia. }
  { rewrite !Int64.signed_repr in * by rep_lia. forward. entailer!. }
  Intros.
  (* The guard: if (len2 < 0) goto fvz_undefined.  The length is known to
     be non-negative here, so the jump cannot be taken.  This is the proof
     that the remainder below never sees a negative operand. *)
  at_guard ltac:(
    (* [idtac] first, or Ltac would run the match here and now *)
    idtac;
    match goal with
    | Hlt : Int64.lt _ _ = true |- _ =>
        unfold Int64.lt in Hlt;
        destruct (zlt _ _) as [Hz|]; [|discriminate Hlt];
        rewrite (Int64.signed_repr len2) in Hz by rep_lia;
        (* the zero in the test is a computed constant: evaluate it *)
        match type of Hz with
        | context [Int.signed ?c] =>
            let v := eval vm_compute in (Int.signed c) in
            change (Int.signed c) with v in Hz
        end;
        rewrite Int64.signed_repr in Hz by rep_lia; lia
    end).
  (* len2 %= BASE.  VST asks that this signed remainder is not the one
     overflowing case, the most negative value by minus one.  The divisor is
     65521, so it is not. *)
  forward.
  { entailer!.
    match goal with
    | H : _ /\ Int.repr 65521 = Int.mone |- _ =>
        destruct H as [_ H]; apply (f_equal Int.unsigned) in H;
        rewrite Int.unsigned_repr, Int.unsigned_mone in H by rep_lia; rep_lia
    end. }
  forward. forward. forward. forward. forward. forward.
  (* restate every machine value as a mathematical integer *)
  pose proof (Z.mod_pos_bound len2 base base_pos) as Hrem.
  assert (Hb : base = 65521) by reflexivity.
  rewrite !(Int.unsigned_repr 65521), !(Int.signed_repr 65535),
          !(Int.unsigned_repr 16), !(Int.signed_repr 1) by rep_lia.
  rewrite mods_base by rep_lia.
  rewrite (Int64.unsigned_repr (len2 mod base)) by rep_lia.
  rewrite (Int.unsigned_repr (len2 mod base)) by rep_lia.
  rewrite !and_low16, !shr_high16 by lia.
  rewrite mul64_repr.
  assert (Hprod : 0 <= len2 mod base * low16 adler1 <= Int64.max_unsigned)
    by (split; [nia | assert (len2 mod base * low16 adler1 <= 65521 * 65536) by nia; rep_lia]).
  rewrite modu_base by assumption.
  repeat first [rewrite add64_repr | rewrite sub64_repr].
  set (v1 := low16 adler1 + low16 adler2 + 65520).
  replace (low16 adler1 + (low16 adler2 + 65521 - 1)) with v1
    by (subst v1; lia).
  set (v2 := (len2 mod base * low16 adler1) mod base
             + high16 adler1 + high16 adler2 + 65521 - len2 mod base).
  replace ((len2 mod base * low16 adler1) mod base
           + (high16 adler1 + high16 adler2 + 65521 - len2 mod base))
    with v2 by (subst v2; lia).
  pose proof (mod_base_bounds (len2 mod base * low16 adler1)) as Hp.
  assert (Hv1 : 0 <= v1 <= 200000) by (subst v1; lia).
  assert (Hv2 : 0 <= v2 <= 300000) by (subst v2; lia).
  assert (E1 : v1 = low16 adler1 + low16 adler2 + 65520) by reflexivity.
  assert (E2 : v2 = (len2 mod base * low16 adler1) mod base
                    + high16 adler1 + high16 adler2 + 65521 - len2 mod base)
    by reflexivity.
  clearbody v1 v2.
  (* if (sum1 >= BASE) sum1 -= BASE; *)
  fwd_if
    (PROP ()
     (LOCALx (locals TICKS gv [temp _sum1 (Vlong (Int64.repr (sub_once v1)));
            temp _sum2 (Vlong (Int64.repr v2))])
     (SEPx (counter TICKS gv (t - 1) [])))).
  { norm_tests. forward. norm_value.
    rewrite (sub_once_ge v1) by lia. entailer!; fin. }
  { norm_tests. forward. rewrite (sub_once_lt v1) by lia. entailer!. }
  pose proof (sub_once_bounds v1 ltac:(lia)) as Hs1.
  (* if (sum1 >= BASE) sum1 -= BASE; *)
  fwd_if
    (PROP ()
     (LOCALx (locals TICKS gv [temp _sum1 (Vlong (Int64.repr (sub_once (sub_once v1))));
            temp _sum2 (Vlong (Int64.repr v2))])
     (SEPx (counter TICKS gv (t - 1) [])))).
  { norm_tests. forward. norm_value.
    rewrite (sub_once_ge (sub_once v1)) by lia. entailer!; fin. }
  { norm_tests. forward.
    rewrite (sub_once_lt (sub_once v1)) by lia. entailer!. }
  (* if (sum2 >= 2 * BASE) sum2 -= 2 * BASE; *)
  fwd_if
    (PROP ()
     (LOCALx (locals TICKS gv [temp _sum1 (Vlong (Int64.repr (sub_once (sub_once v1))));
            temp _sum2 (Vlong (Int64.repr (sub_twice v2)))])
     (SEPx (counter TICKS gv (t - 1) [])))).
  { norm_tests. forward. norm_value.
    rewrite (sub_twice_ge v2) by lia. entailer!; fin. }
  { norm_tests. forward. rewrite (sub_twice_lt v2) by lia. entailer!. }
  pose proof (sub_twice_bounds v2 ltac:(lia)) as Hs2.
  (* if (sum2 >= BASE) sum2 -= BASE; *)
  fwd_if
    (PROP ()
     (LOCALx (locals TICKS gv [temp _sum1 (Vlong (Int64.repr (sub_once (sub_once v1))));
            temp _sum2 (Vlong (Int64.repr (sub_once (sub_twice v2))))])
     (SEPx (counter TICKS gv (t - 1) [])))).
  { norm_tests. forward. norm_value.
    rewrite (sub_once_ge (sub_twice v2)) by lia. entailer!; fin. }
  { norm_tests. forward.
    rewrite (sub_once_lt (sub_twice v2)) by lia. entailer!. }
  forward.
  eapply exp_right. spent 1. entailer!.
  (* entailer! has already replaced v1 and v2 by what they stand for *)
  apply combine_spec_from_values. lia.
Qed.
