(** * A life of the function with a dictionary, with every rule

    [the_function_lives] and [the_raw_function_lives] of
    [DLifeMeets.v] say [dlives] and [rlives]: the life with [dmeets]
    and [rmeets] of what was done.  Here the same lives with every
    rule of the two drafts, 25, 26 and 27 with them: [dlives_obliged]
    and [rlives_obliged] of [DLife.v].

    A life with every rule is a life with the first rules:
    [obliged_lives].

    The two theorems are the collaborator's, from the review of
    2026-12-30. *)
From Stdlib Require Import List.
Require InflateStream.
Require Import DWhole DObligations DRawObligations DMeets DLife DLifeMeets.
Require DDelivers.
Import ListNotations.

Lemma lives_with_less (good less : list did -> Prop) l :
  (forall t, good t -> less t) -> lives_with good l -> lives_with less l.
Proof.
  unfold lives_with. intros W H. destruct (dstate_granted l); [|exact H].
  destruct H as [A [B C]]. exact (conj A (conj (W _ B) C)).
Qed.

Theorem obliged_lives l :
  (dlives_obliged l -> dlives l) /\ (rlives_obliged l -> rlives l).
Proof.
  split; apply lives_with_less; intros t H; exact (proj1 H).
Qed.

Theorem the_function_lives_obliged t s :
  druns (dstart InflateStream.Zlib_wrapped) t s -> dlives_obliged (life_of t s).
Proof.
  intro R. destruct (the_function_lives _ _ R) as [A [_ C]].
  exact (conj A (conj (DDelivers.the_function_is_obliged _ _ R) C)).
Qed.

Theorem the_raw_function_lives_obliged t s :
  druns (dstart InflateStream.Raw) t s -> rlives_obliged (life_of t s).
Proof.
  intro R. destruct (the_raw_function_lives _ _ R) as [A [_ C]].
  exact (conj A (conj (DDelivers.the_raw_function_is_obliged _ _ R) C)).
Qed.
