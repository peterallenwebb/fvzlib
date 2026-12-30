# The review of `main` and the two branches of 2026-12-30: what stands, and what was done

Written 2026-12-30 by the assistant, for the owner.

On the morning of 2026-12-30 local `main` was six commits above the
remote, with the seventh review's changes, and two branches were off
it, each one commit: `tables-of-codes`, the tables of `inflate_table`
as a spike, and `dictionary-reserved`, obligation 27 after a
dictionary. No review had seen either branch.

[The review](milestone-4-branches-review.md) is of all three. It is
the eighth review of Milestone 4. The owner gave it with the words
"Here is a review from our collaborator. Take the recommendations and
decisions as my own, unless you have a strong objection." The
assistant has none. It read each finding against the files, and each
is as the review says. So the review's recommendations are the owner's
decisions.

**The assistant did not run the review's cases on the tests as they
were.** It read the code, which does what the review says, corrected
it, and then ran the review's cases on the corrected tests.

## In short

- **`main` is pushed,** as the review authorized: the six commits, to
  `432cfee`.
- **Both faults in the tests stand, and are corrected.** The tables
  test passed with every result taken out of its decode rows. The
  dictionary trial's rule made wrong about memory could be met by no
  answer, and the trial took a row cut short. The review's cases are
  now refused, each run here.
- **No difference between the model or the function and zlib was
  found,** by the review or by the corrected tests. Each finding is of
  the assistant's tests, of the draft texts or of its documents.
- **No fault of zlib's is among the review's findings,** and in the
  work done on them no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.
- **A life with every obligation has a name:** `lives_obliged`, and
  with a dictionary `dlives_obliged` and `rlives_obliged`. The
  function is proven to have each. `lives`, `dlives` and `rlives` say
  the first rules only, and are kept for the proofs that stand on
  them.
- **The bound of 1,032 does not follow from the obligations.** The
  review's example is kept, proven. The bound stays apart, and a
  caller that relies on it is to be given it.
- **The review's proofs are taken in,** from its five files, into
  three spikes: the obligations, the dictionary and the tables.
- **The two branches are brought together on one branch,
  `milestone-4-eighth-review`, corrected there, and checked together:**
  `make full` with all 37 spikes, and the tables test on 100,000
  lists.
- **The five readings are still the owner's.** The review recommends
  keeping all five designs, and says: "These are review
  recommendations. The owner's own readings remain open."

## 1. The decisions

| | The review | As decided, and done |
|---|---|---|
| `main` at `432cfee` | "**Yes, authorize a normal push of these six commits** if the remote still points at `a19858e`" | The remote was at `a19858e`. Pushed on 2026-12-30. The mainline run that the push started on the remote had not begun when this was written, three and a half hours after the push: it was still waiting for a runner. |
| `dictionary-reserved` | "**Keep the rule and fix the test before merging.** I would merge this one first" | The rule is kept, as the third part of each draft. The trial is corrected: section 3 |
| `tables-of-codes` | "**Keep the spike and harden its comparisons before merging.** Keep it in the top-level `SPIKES` list" | Kept, and in the list. The test is corrected: section 2 |
| The merge | "Preserve both entries in chronological order and check the automatically combined README for both rows. Run each corrected spike, the tables long test and one `make full` on the combined candidate with all 37 spikes" | Done on one branch: both entries of the history are kept, the tables' first; the top guide has both rows. The checks are below |
| The lives | "Keep the weaker predicates for existing proofs. Give clients a named conjunction" | Section 4 |
| The bound | Keep it separate and explicit, with the example | Section 5 |
| The five readings | Keep all five designs | Section 7. The readings are the owner's still |

## 2. The tables test

**The finding.** The review kept the names of 95 decode rows and took
away every word after each. The test "printed zero for all four
outcomes, claimed that every code gave its entry, passed all eight
altered answers and exited **0**". It counted rows and summed what
was there.

**It stands.** `test.py` as it was summed the words of each row and
never asked that a row have them.

**What is done.** Nothing is compared until it is shown to be an
answer.

- **A row for each list it is owed for,** under that list's name, in
  order, for tables, work areas, decode rows and reckonings.
- **A table has the entries it says.** A decode row has its words,
  numbers that are numbers, yes or no where that is asked, 50 draws
  among its six outcomes, the places not written that zlib's table
  has, and none of its three counts of what is wrong above nought.
- **A wrong version's answers are checked the same way** before a
  difference is credited to it. So are the eight answers made wrong.
- **The test spoils its own good answers 22 ways,** and each has to
  be refused as no answer: a row missing, twice, cut short, under
  another name, none at all; and the review's case.
- **The review's case, run on the corrected test, fails it,** with
  exit status 1.
- **The lists that `inflate`'s own calls do not pass are counted and
  named** as tests of the builder: another root, no code for the end
  of a block, a code length above 7 bits. The generator is not changed, so
  the lists are those of the first runs.

**The first long run was good.** The review replayed its saved rows
with stricter checks and found no difference. The run here is new:
see the checks.

## 3. The dictionary trial

**The findings.** Three, and each stands.

- **The rule made wrong about memory asked for no request and for
  one request at once.** No answer meets that, so that it broke
  showed nothing.
- **A row cut short was taken,** and a stray byte of data was not
  looked at.
- **No script gave a call with no input between the dictionary and
  the data,** and a zlib stream was given whole after its dictionary
  whatever the cut.

**What is done.**

- **The rule made wrong now asks for one request,** where the rule
  asks for none. An answer made wrong the same way is added. The rule
  refuses it in every script; that wrong rule takes it in every
  script.
- **Every row is first checked to be the trial's,** with
  `dtrial.well_formed` as the review asked, and further: one answer
  to each call, the data as long as the calls say they wrote, one
  dictionary and it taken, a zlib stream asking for it at its sixth
  byte, and the rule speaking exactly once. A row that is not stops
  the run and is reported apart from a rule that fails.
- **Every row is spoiled four ways, and each is reported:** a call
  dropped from the end, a stray byte of data, the dictionary refused,
  an answer twice.
- **The scripts keep the cut after the dictionary, and each is run
  again with two calls that give no input there.** 47,988 scripts,
  where there were 23,994.
- **The function is run on the trial's scripts,** which it was not
  before. It has one window with a dictionary, of 15 bits, so it is
  compared on the 5,580 scripts that ask for that.

## 4. A life with every obligation

**The finding.** `lives` says `meets` of the calls, and `dlives` and
`rlives` say `dmeets` and `rmeets`. Rules 25, 26 and 27 were joined to
`obliged`, `dobliged` and `robliged` after those were written. The
review proved that `lives` takes a life whose one call breaks
obligation 27.

**It stands, and what the assistant had written was wrong by it:**
the lives were described as lives the drafts accept, with no word
that the drafts had grown.

**What is done.**

- **`lives_obliged`** in `spikes/streamobligations/InflateStream.v`:
  `lives`, and `obliged` of the calls. The review's example is
  `a_life_that_lives_and_is_not_obliged` in `BadData.v`.
- **The function has it,** with the bound beside:
  `life_lives_obliged` of `spikes/wholecall/WholeLife.v`, which is
  the assistant's proof and has had no review.
- **`dlives_obliged` and `rlives_obliged`** in
  `spikes/dictionary/DLife.v`, and the function has both:
  `spikes/dictionary/DLifeObliged.v`, the review's proofs.
- **`lives`, `dlives` and `rlives` are kept,** as the review asked,
  for the proofs that stand on them.

## 5. The bound

**The finding.** `obliged` does not give `expands_within`. The review
made a raw call that uses four bytes that begin no stream, reports
`Z_DATA_ERROR`, and writes 4,129 bytes; it is `obliged`.

**It stands.** It is of the text, and is not what zlib or the
function does. The text says nothing of what is written with a
refusal, but for a first block of the reserved type. That is within
the owner's decisions of 2026-12-25 on bad data.

**What is done.**

- **The example is kept, proven:** `exceeds` of
  `spikes/streamobligations/Expansion.v`, the review's proof.
- **The design says it:** the bound is proven of the function, for
  every input; it is not proven of zlib's C; it does not follow from
  the obligations; a caller that relies on it is to be given it
  beside `obliged`.
- **`life_lives_obliged` gives the two together.**

## 6. The texts corrected

- **"1 to 24" was the wrong numbering.** `meets` is obligations 0 to
  10, 13 and 15 to 24. Corrected in the Rocq comments, the two
  guides and the design.
- **"To be established" was out of date** for the bound. It is
  proven of the function, and is to be established of the C.
- **A comment in `InflateStream.v` named the wrong obligations:** the
  end is 3 and 16, bad data is 5, and 6 is a dictionary.
- **The exclusions of both drafts for a dictionary now name rule 27,**
  and the design's ninth exit criterion says it is said after a
  dictionary.
- **"Nothing is said" was too broad** of a raw stream given a
  dictionary at another time than its start. Such a stream is free,
  `RFree`: its bounds, counters and memory are said, and no more.

## 7. The five readings

The review recommends keeping all five designs. They stay the
owner's to read.

| | The reading | The review | Done on it |
|---|---|---|---|
| 1 | The obligations in Rocq, and the two relations for `uncompress2` | Keep; the lives and the bound as above | Sections 4 and 5 |
| 2 | The two drafts for a dictionary | Keep the phases and the third part; say `RFree` precisely | Sections 3, 4 and 6 |
| 3 | Step 3, two calls | Keep the limited scope | Nothing to change |
| 4 | The short reader and the whole call | Keep the split | Nothing to change |
| 5 | `AnyWindow.v` | Keep as the tested model of step 5; "Carry an explicit domain predicate for further theorems" | `taken` of `spikes/callbycall/Taken.v`, with two theorems under it. See "Done without asking" |

## 8. The tables: the proofs and the words

- **The count theorem is stated narrowly.** The guide said the
  loop's count holds "from any state". `make_count` has conditions,
  and where a table is built it concludes nothing. It is enough to
  rule out a refusal for want of room, and the guide now says that.
- **What is returned fits:** `built_fits` and `combined_size` of
  `spikes/tables/Returned.v`, the review's proofs: 852, 592, and
  1,444 together.
- **The three small proofs are taken in** as
  `spikes/tables/Review.v`: the guard for literals, the generator's
  four entries, and the code-length list of no codes.
- **The refusals as a predicate:** `refused` and `refusal_exact` of
  `spikes/tables/Refused.v`, the review's. It is the predicate of the
  scratch proof about zlib's C.
- **Six wrong versions for the new files** fail, each in a named
  proof. One of them stops at an earlier step than the one that
  needs what was changed, and the guide says so.
- **A line's trailing space in `Fixed.v`** is gone.

## 9. The scratch proof about zlib's C

The review rebuilt the scratch proof that `inflate_table` returns -1
where the model's two checks refuse, and asked that it stay scoped to
its contract. It is not in the repository.

- **`c.sh` in scratch now takes the compiler's exit status directly,**
  and `wrong.sh` asks each wrong version for a named error and an
  exit status of 1. Run so on 2026-12-30: the proof compiles with exit
  status 0, on the six allowed axioms, and each of the four wrong
  versions stops with exit status 1 and the error named for it.
- **Two of the four wrong versions there stop because the proof's
  text no longer fits the statement,** and not for what they say.
  Not replaced.

## What the assistant had said that was not so

- **That the tables test passed, as evidence that a lookup decodes.**
  It would have passed with no result in any decode row. The review's
  replay shows the run was good.
- **That a rule made wrong about memory broke the dictionary trial.**
  It could not have held.
- **That the trial's scripts covered the stream "cut in two at every
  place".** After the dictionary a zlib stream was given whole.
- **That `lives`, `dlives` and `rlives` are lives the drafts
  accept.** They say the first rules only.
- **That the bound "is not established".** It is proven of the
  function; what is open is the C.
- **"1 to 24".** The numbering has gaps.
- **That the loop's count holds "from any state".** Stated too
  broadly.
- **That the tables' lists have "the longest lengths that zlib's
  callers give".** Some are lists that `inflate` does not pass.

## Done without asking

- **One branch for both.** The review said to merge the dictionary's
  branch first. Both are brought together on
  `milestone-4-eighth-review`, by a merge with the history's two
  entries kept in order, corrected there, and checked once together.
- **`Taken.v` in `spikes/callbycall`,** with two wrong versions. The
  review asked that further theorems carry a predicate for the window
  settings; the sixth and seventh reviews had asked for the predicate.
  It was in scratch, and is brought in.
- **The review's five proof files are taken in as given,** under the
  spikes' own names, with entries in the audits. **Wrong versions
  were written for them and for the whole call's life:** six for the
  tables, one for the whole call, one for the dictionary.
- **`WholeLife.v` in `spikes/wholecall`:** the function's life with
  every obligation. The review asked for the name; the proof of the
  function is the assistant's.
- **The function is compared inside `reserved.py`.**
- **The design is edited:** the numbering, the bound, the lives, and
  the ninth exit criterion.

## Not done

- **The dictionary spike's long trial, `trial-all`,** was not run.
- **`safe` is not tied to the steps of `make`,** and how the
  consumers read the entries they can reach is not proven. The review
  names both as next.
- **Nothing more of zlib's C:** the other direction of the refusals,
  a table built, and a return of 1.
- **No argument that the refused cases stand for every refusal.**
- **The timings of step 5 were not repeated.**
- **Nothing is sent to zlib's maintainers.**

## Checks

- **The full check passed on the final tree of code,** hashed the same
  before and after: `make full`, exit 0 in 8,352 seconds, all 37
  spikes built. In it:
  - `spikes/streamobligations`: 178 results audited, each on no axiom;
    9,693,075 checks of the rules against zlib, none broken.
  - `spikes/tables`: all 62 wrong versions fail as they should; 79
    results audited, each on no axiom; the test passed on 21,018
    lists, with all 26 wrong versions of the program told from zlib,
    all 8 answers made wrong refused and all 22 spoiled answers
    refused as no answers.
  - `spikes/wholecall`: all 42 wrong versions fail as they should; 243
    results audited, each on no axiom.
  - `spikes/callbycall`: all 11 wrong versions fail; 26 results
    audited, each on no axiom; the test passed on its samples of
    the set and of the refused cases, one case in 16 of each;
    `reserved.py` passed on 135,936 schedules.
  - `spikes/dictionary`: all 120 wrong versions fail as they should;
    462 results audited, each on no axiom; every trial passed.
    `reserved.py`: the rule spoke once and held in each of 47,988
    scripts; the function answers the 5,580 with a window of 15 bits
    as zlib does; the three wrong rules break the check, in 27,036,
    47,988 and 47,988 scripts; the four wrong answers are each refused
    in all 47,988; the four ways of spoiling a row are each reported
    in all 47,988.
  - `spikes/shortread`, which the others stand on: all 57 wrong
    versions fail; 264 results audited, each on no axiom.
- **The tables test on 100,000 lists passed after the full check,** on
  the same tree: `make -C spikes/tables test-all`, exit 0 in 2,032
  seconds; 105,018 lists, 71,969 tables, 3,598,450 bit strings drawn,
  none different.
- **Before the full check,** on the tree as it then was: each new
  proof file compiled, each new wrong version failed as it should,
  and the two corrected tests passed on smaller runs. The review's
  case against the tables test, every result taken out of the decode
  rows, was run against the corrected test and fails it.
- **The review's cases were not run against the tests as they were.**
  The code was read, and the review's account agrees with it.
- **The documents were written from those outputs,** this section
  after the two runs. The quick checks, `make check numbers claim`,
  passed on the tree with them.
- **Not run:** the dictionary spike's `trial-all`; `test-all` and
  `test-refused` of `spikes/callbycall` on this tree, which passed on
  the tree of the seventh review; each changed spike's own build
  apart from the full check. On the remote, nothing but the push of
  `432cfee`.

## For the owner

1. **The five readings,** as before. The review's recommendation is
   to keep each design.
2. **Whether the merged `main` is pushed.** The review's
   authorization was of the six commits to `432cfee`, which are
   pushed.
