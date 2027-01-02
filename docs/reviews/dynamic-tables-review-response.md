# The review of the three spikes about a dynamic block's tables: what stands, and what was done

Written on 2027-01-02 by the assistant, for the owner.

On the morning of 2027-01-02 local `main` stood at `2aca761`, eight
commits ahead of the remote, and three branches stood above it, each
one commit on the one before and none merged or pushed:
`inflate-table-fed` at `a262426`, `table-lookup` at `7209fe7` and
`tables-asked` at `3430172`. No one but the assistant had read what the
three hold.

[The review](dynamic-tables-review.md) is of all four. The owner gave
it with the words "Collaborator's recommendations. Take them as my own
if there are no mistakes in them". The assistant read each finding
against the files, ran the review's cases and compiled its proofs.
**It found no mistake in the review:** each of the four findings is as
the review says.

**So the review's recommendations are the owner's decisions.**

- **To push `main`** once the checker's gap is closed and its test and
  the audits it bears on are run again, without waiting for the three
  spikes.
- **To keep all three spikes, and to merge the three branches in
  order,** each after its corrections, with the commits kept apart and
  one `make full` on the three together.
- **To go on path by path,** with the conditions a dynamic header
  begins and ends with said once for all its paths, and the loop of the
  case CODELENS as the next proof.
- **To keep the earlier positions:** the transformation for the
  `switch`, the contracts of the builder, and the five designs whose
  readings are owed.

**No reading is taken here as done.** The review says so of itself:
"None of this records an owner reading as completed." **And the words
are a word to push `main` as it is with the checker's fix, not the
three spikes:** the review asks for a full check before "publishing
the combined work" and does not say to publish it, so that push is
asked of the owner.

## 1. A comment could hide a result from the check

**The finding is right.** `tools/check_axioms.py` reads a Rocq file
with its comments taken out, and took them out leaving nothing where
they stood. Rocq reads `Lemma(* c *)name` as two words; the checker
read `Lemmaname`, which is no declaration. So a lemma written that way
was not among the results the checker knew, and an audit that did not
print it passed.

- **Tried, as the review says.** With the review's two cases added to
  the checker's own test, the checker as it was takes both: 31 of 33
  cases as they should be. One is a contract's proof on a further
  axiom, not printed; the other a result not printed where every result
  is asked for, with a comment inside a comment as the only space.
- **The fix is the review's, in one place.** A space now stands where
  a comment began. The checker's own test has 33 cases, and all 33 are
  as they should be.
- **Nothing in the tree was hidden this way.** The assistant made the
  review's comparison again: for each of the 576 tracked Rocq files at
  the tip of the three branches, the results proven, the modules and,
  for the 50 audit files, the sentences, read by the checker as it was
  and as it is. They are the same for every file. These three are all
  the checker reads of a file's text, so no audit's result can differ.
- **What stays by hand,** in the review's words: "the explicit manual
  review of proofs ending a `Definition` or `Instance` and of the
  subjects assigned to `ExecutionAudit.v`."

This is on `main`, in one commit. Findings 2 to 4 are of the three
branches, and what was done with each is added to this document on the
branch it is of.

## Checks

- **On `main`, on the tree that was committed but for these figures,**
  hashed the same before and after: `make mainline`, exit 0 in 902
  seconds, "all checks passed". In it the checker's own test, 33 of 33
  cases as they should be, and the audits of `proofs/`.
- **The spikes' audits were not run again for this commit.** The
  comparison above shows the checker reads the same from every tracked
  Rocq file, and they are run in the full check of the three branches
  together.
- **After it,** the quick checks, `make check numbers claim`, passed on
  the tree with these figures written in.
