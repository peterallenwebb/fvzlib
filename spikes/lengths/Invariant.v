(** * An invariant for the loop of NEEDBITS, taken from the state

    The loop of NEEDBITS pulls bytes until the buffer holds enough bits.
    The proofs of the spikes before unrolled it, which serves where it
    goes round once.  Here it is given an invariant.

    The state of a proof inside [inflate] has more than a hundred
    variables and more than twenty pieces of memory, and the loop changes
    four of the variables.  So the invariant is not written down.  The
    proof first writes those four values by a number [k] that is 0, and
    this tactic then takes the state as it stands and makes [k] a
    variable: the invariant is that state for some [j] from 0 to [n],
    and the state after the loop is that state at [n].

    The loop is the [while] loop of the macro, inside the loop that runs
    once.  VST's tactic for a loop does the rest: it asks that the state
    before is the invariant, and that the body keeps it. *)

Require Import VST.floyd.proofauto.
Require Import Returning.

Ltac needbits_by k n :=
  repeat apply seq_assoc1;
  match goal with
  | |- semax _ (PROPx ?Ps (LOCALx ?Ls (SEPx ?Ss))) _ _ =>
      let F := eval pattern k in
                 (PROPx ((0 <= k <= n) :: Ps) (LOCALx Ls (SEPx Ss))) in
      match F with
      | ?G k =>
          let Inv := eval cbv beta in (EX j : Z, G j)%assert in
          let Done := eval cbv beta in (G n) in
          apply semax_seq with Done;
          [ apply semax_once_any; abbreviate_semax;
            forward_loop Inv break: Done
          | ]
      end
  end.

(** ** Branches that numbers with variables rule out

    [absurd] of [spikes/inflatestep] computes, or uses arithmetic on
    hypotheses that are already about numbers.  Here an equation or an
    order between two machine numbers is first made one between
    numbers. *)
Ltac unsigned_hyps :=
  repeat match goal with
         | H : context [Int.unsigned (Int.repr ?x)] |- _ =>
             rewrite (Int.unsigned_repr x) in H by rep_lia
         end.
Ltac int_absurd :=
  exfalso;
  first [ match goal with
          | H : Int.repr _ = _ |- _ => apply repr_inj_unsigned in H; rep_lia
          end
        | match goal with
          | H : Int.repr _ = _ |- _ => apply repr_inj_signed in H; rep_lia
          end
        | unsigned_hyps; rep_lia ].
