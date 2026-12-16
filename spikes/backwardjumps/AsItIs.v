(** * The same script, on [inflate_fast] as clightgen gives it

    The contract is the one of [FastLink.v], and the script is the one
    that proves it there, as far as it goes.  Here the function still has
    its two jumps.  Nothing in this file is proven: the trial is given up
    where it stops.

    - VST's tactic for the next statement stops at the label [dolen].
    - VST has a rule for a label, and with that rule applied by hand the
      script goes on, through the first round, to the jump.
    - There it stops.  VST's rule for a jump lets a proof pass one only
      from a state that cannot be reached: see [semax_Sgoto_inv], which
      is quoted in [spikes/transfer/Transfer.v]. *)

Require Import VST.floyd.proofauto.
Require Import Loopify LoopsMade FastLink.
Require Import inffast_clight.

Goal semax_body Vprog [] f_inflate_fast inflate_fast_link_spec.
Proof.
  start_function.
  repeat step.
  assert_PROP (isptr inp /\ isptr outp /\ isptr lcode) as PTR by entailer!.
  destruct PTR as (Pin & Pout & Pcode).
  assert_PROP (field_compatible (tarray tcode 3) [] lcode) as Ftab by entailer!.
  match goal with
  | |- semax _ ?P (Ssequence (Sloop _ _) _) _ =>
      forward_loop P continue: (PROP (False) LOCAL () SEP ())
        break: (PROP (False) LOCAL () SEP ())
  end.
  - entailer!.
  - apply semax_if_seq. forward_if; [ | lia ].
    assert_PROP (inp = field_address (tarray tuchar n) [ArraySubsc 0] inp) as A0.
    { entailer!. rewrite field_address_offset by auto with field_compatible.
      simpl. rewrite isptr_offset_val_zero; auto. }
    assert_PROP (offset_val 1 inp
                 = field_address (tarray tuchar n) [ArraySubsc 1] inp) as A1.
    { entailer!. rewrite field_address_offset by auto with field_compatible.
      reflexivity. }
    step. step. step. step. step. step. step.
    rewrite (byte_next inp) by assumption.
    rewrite (byte_next (offset_val 1 inp))
      by (apply isptr_offset_val'; assumption).
    rewrite offset_offset_val. change (1 + 1) with 2.
    step. step. step.
    step.
    holds _here (offset_val 4 lcode) ltac:(clear - Pcode; closed_from lcode).
    (* the label: the tactic stops *)
    lazymatch goal with
    | |- semax _ _ (Ssequence (Slabel _dolen _) _) _ => idtac
    end.
    Fail forward.
    (* past the label, by the rule for one *)
    apply semax_seq_Slabel. apply semax_Slabel.
    assert (Eop1 : offset_val 0 (offset_val 4 lcode)
                   = field_address (tarray tcode 3)
                       [StructField _op; ArraySubsc 1] lcode).
    { rewrite field_address_offset by auto with field_compatible.
      rewrite offset_offset_val. reflexivity. }
    assert (Ebits1 : offset_val 1 (offset_val 4 lcode)
                     = field_address (tarray tcode 3)
                         [StructField _bits; ArraySubsc 1] lcode).
    { rewrite field_address_offset by auto with field_compatible.
      rewrite offset_offset_val. reflexivity. }
    assert (Eval1 : offset_val 2 (offset_val 4 lcode)
                    = field_address (tarray tcode 3)
                        [StructField _val; ArraySubsc 1] lcode).
    { rewrite field_address_offset by auto with field_compatible.
      rewrite offset_offset_val. reflexivity. }
    step. step. step. step. step. step.
    forward_if; [ lia | ].
    forward_if; [ absurd | ].
    forward_if; [ | absurd ].
    step. step.
    (* the jump: the tactic stops *)
    lazymatch goal with
    | |- semax _ _ (Sgoto _dolen) _ => idtac
    end.
    Fail forward.
Abort.
