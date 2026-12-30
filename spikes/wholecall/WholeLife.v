(** * A life of the function is one a caller may rely on, with every obligation

    [life_lives] of [WholeUncompress.v] says [S.lives] of any calls of
    the function, ended.  [S.lives] says [S.meets] of the calls, which
    was the whole of the obligations when it was written, and is not
    now: 25, 26 and 27 are not in it.  The collaborator's review of
    2026-12-30 showed a life that [S.lives] takes and that breaks 27,
    and [S.lives_obliged] was written for it.

    **Any calls of the function, ended, are a life with every
    obligation, and stay within the bound on what is written:**
    [life_lives_obliged].  Of a zlib stream and of a raw one.  The
    bound is said beside it because it is not among the obligations
    and does not follow from them: [Expansion.v] of
    [spikes/streamobligations].

    [replay] and the proof are the collaborator's, from that review,
    with the statement put as [S.lives_obliged]. *)
From Stdlib Require Import List.
Require Import Whole WholeMeets WholeRaw WholeUncompress WholeObliged.
Require InflateStream.
Import ListNotations.

(** Calls that were made one after another are a run from the start. *)
Lemma replay k es st : ran k es st ->
  forall cs ys, run st cs = Some ys ->
    run (start k) (map fst es ++ cs) = Some (es ++ ys).
Proof.
  intros H. induction H as [|h s c a s' H IH A]; intros cs ys E.
  - exact E.
  - rewrite map_app, <- app_assoc, <- app_assoc.
    apply IH. cbn [app map run fst]. rewrite A, E. reflexivity.
Qed.

Theorem ran_obliged k es st : ran k es st -> S.obliged k es.
Proof.
  intro R.
  pose proof (replay _ _ _ R [] [] eq_refl) as H. rewrite !app_nil_r in H.
  exact (run_obliged _ _ _ H).
Qed.

Theorem life_lives_obliged k es st : ran k es st ->
  S.lives_obliged k (life_of es st) /\ S.expands_within es.
Proof.
  intro R. split; [split|].
  - exact (life_lives _ _ _ R).
  - exact (ran_obliged _ _ _ R).
  - pose proof (replay _ _ _ R [] [] eq_refl) as H. rewrite !app_nil_r in H.
    destruct k; [exact (run_expands _ _ H) | exact (raw_run_expands _ _ H)].
Qed.
