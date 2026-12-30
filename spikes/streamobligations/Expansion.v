(** The bound on what is written does not follow from the obligations.

    [expands_within] says that no more than 1,032 bytes are written for
    each byte used.  It is kept apart from [obliged].  This shows that
    it has to be: there are calls that are [obliged] and write more.

    The calls are one call of a raw stream, given the four bytes [four]
    of [BadData.v], which begin no stream and whose first block is not
    of the reserved type.  It uses the four, returns [Z_DATA_ERROR],
    and writes any bytes at all that it has room for: [possible].  With
    4,129 bytes written for the four used the bound is broken:
    [exceeds].  Obligation 2 says nothing, for no stream begins with
    the four; 25 and 26 say nothing of a call that refuses; 27 is of
    the reserved type only.

    This is of the text of the obligations, by an example made by hand.
    It says nothing of what zlib writes, or the function of step 4: of
    the function the bound is proven, for every input.  It is the
    owner's limit of 2026-12-29, that the text says nothing of what is
    written with the refusal of other bad data, seen from the side of
    the bound.  A caller that relies on the bound, as the proof that a
    loop ends on any input does, has to be given it beside [obliged].

    The proofs are the collaborator's, from the review of 2026-12-30,
    as given. *)
From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From fvzlib.format Require Import Bytes.
Require Import InflateStream CaseFacts Cases BadData.
Import ListNotations.

Definition reported (o : list Z) : event :=
  (given_with four (length o),
   {| ret := Z_DATA_ERROR; used := 4; written := o; asked := false;
      total_in := 4; total_out := length o; adler := 0%Z |}).

Theorem possible o : all_bytes o -> obliged Raw [reported o].
Proof.
  intro B. split; [|split].
  - apply meets_by_each. cbn [each_from]. split; [split | exact I].
    + unfold reported. never.
      * apply Nat.le_refl.
      * exact B.
      * intros more0 data H. exfalso. exact (no_stream_begins_with_four more0 data H).
      * within.
      * intros _. exact four_begin_nothing.
      * change (length o = length (o ++ [])). now rewrite app_nil_r.
    + unfold reported. always. raw_headers. intros Hg.
      split; [end_not_in_hand (@nil Z) [5; 224; 147; 0]%Z
             | split; [check21 | no_data_yet]].
  - intros [|e h] c a rest U E; cbn [app] in E.
    + inversion E; subst. intros _ [H | H]; discriminate H.
    + destruct h; discriminate.
  - intros [|e h] c a rest E; cbn [app] in E.
    + inversion E; subst. intros _ _ P b more0 -> E' R.
      change (four = b :: more0) in E'. inversion E'; subst.
      discriminate R.
    + destruct h; discriminate.
Qed.

Theorem exceeds : exists t, obliged Raw t /\ ~ expands_within t.
Proof.
  set (o := repeat 0%Z (S (1032 * 4))).
  exists [reported o]. split.
  - apply possible. unfold o, all_bytes. apply Forall_forall. intros x H. apply repeat_spec in H. subst. unfold is_byte. lia.
  - intro X. specialize (X [] (reported o) [] eq_refl).
    change (length (o ++ []) <= 1032 * 4) in X.
    rewrite app_nil_r in X. unfold o in X. rewrite repeat_length in X.
    exact (Nat.nle_succ_diag_l _ X).
Qed.
