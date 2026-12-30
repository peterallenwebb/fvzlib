# The review of the branch `milestone-4-delivers`: what stands, and what was done

Written 2026-12-29 by the assistant, for the owner.

In the night of 2026-12-28 and the early hours of 2026-12-29 the
assistant made four commits on the branch `milestone-4-delivers`,
while the owner was away: the proof that the function meets rules 25
and 26; a caller's loop with a dictionary; each case of set 1 run
again with every request for memory refused; and the window's size
checked by the case alone.

[The review](milestone-4-delivers-review.md) is of that branch, at
`989b11c`. The owner gave it with the words "Incorporate the following
review notes, and take the recommendations as my own decisions unless
you find significant issues with them:". The assistant found none.
It read each finding against the files, and each is as the review
says; the review's two proofs are written out here and compile. So
the review's recommendations are the owner's decisions.

**The assistant did not run the three faults in the tests on the
tests as they were.** It read the code, which does what the review
says, corrected it, and then ran the review's cases on the corrected
tests.

## In short

- **The three faults in the tests stand, and are corrected.** The
  review's cases are now refused, each run here.
- **No difference between the function and zlib was found,** by the
  review or by the corrected tests. Each finding is of the assistant's
  tests, of the draft text or of its documents.
- **No fault of zlib's is among the review's findings on the
  branch,** and in the work done on them no zlib crash, out-of-bounds
  access, hang or sanitizer report was found.
- **Rules 25 and 26 are joined to the obligations and to both drafts
  for a dictionary.** What a run must meet is now one statement,
  `obliged`, and the function is proven to meet it.
- **One obligation more, 27,** for a first block of the type the
  format keeps back. The review gave it as a candidate "with a proof
  still owing". It was tried against zlib at every window first, and
  the proof is done.
- **The bound on what is written after a dictionary has no 1,031 in
  it.** The proof is the review's.
- **Refusals of memory stay a test beside set 1.** The decisions on
  exit criteria 3 and 4 stand.
- **`spikes/streamobligations/InflateStream.v` is changed,** which is
  text the owner had decided: 25, 26 and 27 are in it.
- **No file of the specification changed.**
- **The tables of codes are not in this change.** By the decision they
  become a spike of their own after the streaming work.

## 1. The decisions

| The question | The owner's decision, in the review's words | What was done |
|---|---|---|
| The trial of the loop | "Require exactly one answer per script" | Done: see 2 |
| The kept runs | "Add their refusal replays" | Done: see 3 |
| The window check | "Calculate the window from the bytes actually consumed" | Done: see 4 |
| Rules 25 and 26 | "Adopt the correction to rule 25 and integrate rules 25 and 26" | Done, in all three texts: see 5 |
| Bad data | "Reconsider the bad-data decision", with "a narrow additional obligation that excludes this behavior for a reserved first block type" | Obligation 27: see 6 |
| The bound after a dictionary | "Remove the extra 1,031 from the dictionary expansion bound" | Done: see 7 |
| Refusals of memory | "Keep refusal testing alongside set 1. Retain the existing milestone decisions" | Kept so. Nothing of set 1, its number or exit criteria 3 and 4 is changed |
| The tables | "Promote the table work to a separate spike. Prioritize proving the 852- and 592-entry capacity bounds" | Recorded in the design and the README as the work after the streaming work. Not begun in the tree: see "Not done" |

## 2. The trial of the loop with a dictionary

**The finding.** `loop.py` paired the function's rows with zlib's
without holding them to the same count, and `rules.py` joined whatever
rows it was given. A function that read its input and printed nothing
passed, with 356 loops and 85,412 calls reported and nothing compared.

**What was done.**

- **One row for each script, in order and under its name,** in each
  batch, and in the first run that finds the call which asks for the
  dictionary. The count of comparisons has to be the count of scripts
  whenever a function is given.
- **Five ways of spoiling the function's rows each fail the trial,**
  at every build: none at all, the last one missing, one too many, two
  exchanged, and one under another's name. A program that reads its
  input and prints nothing, put in the function's place, fails the
  trial too: that was run once, by hand.
- **The runner of `life.py`** held rows to their count and not to
  their names. It holds them to both. The review did not ask for this.

## 3. The kept runs, with every request refused

**The finding.** Ten of the 16 kept runs are granted a window. The run
of refusals took the kept runs as they are, and eight of the ten have
no case like them among the refused. And the file of cases was written
before the cases were changed, so what was kept was not what was run;
the check of what the cases show was skipped for that run.

**What was done.**

- **The 16 go twice:** as they are, and as copies named
  `kept/NAME/refused` with every request refused. The run fails unless
  each kept run that was granted a window is refused it by the same
  call in its copy, and each other copy answers as the kept run did.
  All 16 agree with zlib, in both builds, and with the function.
- **What is run is kept:** `spikes/callbycall/REFUSED.json` has the
  count of the cases made from set 1, 245,608, their 2,087,555 calls,
  and the SHA-256 of those cases in order. The digest is the one the
  review made for itself. The run fails if a case is lost or is still
  granted a request.
- **The run has a list of what its cases must show,** and fails
  without each.
- **The wrong versions.** Eight are asked to differ from zlib on the
  refused cases, and do. Five are reported as not told on that sample,
  and are not asked to be. The sample is drawn from the refused cases
  without the kept runs. The 13 stay in the set's own test, where each
  is told.

## 4. The window's size, by the header as it was given

**The finding.** A caller may change bytes no call has used. The check
read the header from the input as the case first has it. In the
review's case the first call is given nothing and the second a header
changed to name 1K: zlib and the function ask for 1,024 bytes, the
check refused that row, and took it with 32,768 put in.

**What was done.**

- **The check makes each call's bytes as the driver does,** keeps the
  two that were used as the header, and at a setting of 0 takes no
  request before a header zlib takes has been used. What the cases are
  counted to show uses the same header.
- **Each stream is followed as not yet asked, granted or refused,**
  whatever the allocator's answers. A first `Z_MEM_ERROR` comes with a
  request; a call that asks has written something; none asks twice;
  and what is given back is held to that. The review found that the
  checks took "no memory" with no request and a grant followed by a
  second request.
- **The check is tried at each run** on 8 rows made right and 20 made
  wrong, the review's case among them: its row with 1,024 is taken,
  and with 32,768 it is refused.
- **No saved row of the two whole runs is refused by the corrected
  check,** zlib's or the function's: 327,566 cases of set 1 and
  245,624 run again, as they were saved before this change.

## 5. Rules 25 and 26, in the texts

- **Without a dictionary:** the two rules are in
  `spikes/streamobligations/InflateStream.v`, as `delivers`, with the
  correction to 25. `Delivered.v` is removed. The obligations are
  `obliged`: `meets`, `delivers` and `refuses_reserved`.
- **With a dictionary:** `ddelivers` is in `DObligations.v` and
  `rdelivers` in `DRawObligations.v`. The drafts whole are `dobliged`
  and `robliged`.
- **The function meets each whole:** `run_obliged` of
  `spikes/wholecall/WholeObliged.v`, and `the_function_is_obliged` and
  `the_raw_function_is_obliged` of `spikes/dictionary/DDelivers.v`.
- **"Recheck the witnesses against the combined statements."** Each of
  zlib's 30 kept runs is shown to be a run of the function, call for
  call, by computation, and so to be `obliged`. A check in the build
  fails if a kept run has no such lemma. The run with the identifier,
  the part of a stored block and the three runs that keep data back
  are kept, each still proven refused.
- **The stale comment** in `WholeDelivers.v` is corrected.

## 6. Bad data: obligation 27

**The review's finding.** On `78 9c 07` a decoder can return the right
`Z_DATA_ERROR` at once and write two bytes of its own. It meets the
obligations, the life, the bound and both rules of delivery. So a rule
of the return value alone does not shut it out. The assistant had
written out two other decoders, one that never reports the block and
one that writes bytes and reports later, and had asked the owner
whether to say when bad data is reported.

**It stands.** The review's run is written out and proven here:
`reports_and_invents_accepted` of
`spikes/streamobligations/BadData.v`.

**The rule,** the review's: at the start of a raw stream, or after a
header that zlib takes and that names no dictionary, when the first
byte of the Deflate data is in hand and its block type is the one the
format keeps back, the call uses up to that byte and no more, writes
nothing, asks for no window, and returns `Z_DATA_ERROR`.

- **Tried against zlib before it was written,** as the owner's rule
  asks. The review had tried 3,072 schedules at 32K. Here: 135,936
  schedules at 17 settings of kind and window, every such byte, the
  header and the byte cut every way, three sizes of room, three flush
  values, the allocator granting and refusing. It held of each, in
  both builds, and the function answers the same. Three rules made
  wrong and five answers made wrong are each refused. The trial is
  `spikes/callbycall/reserved.py`, and the build runs it.
- **It is in the text,** as `refuses_reserved`, and is part of
  `obliged`.
- **It refuses all three decoders,** each proven: `never_reports_refused`,
  `invents_refused`, `reports_and_invents_refused`. zlib's own run on
  those bytes is proven to keep it.
- **The function keeps it:** `run_refuses_reserved` of
  `spikes/wholecall/Reserved.v`. The review said the proof was owing.
- **"For ever" is gone from the design.** What is proven of the
  decoder that never reports is three calls: two that return `Z_OK`,
  and one given nothing that returns `Z_BUF_ERROR`.

**Limits.**

- **27 is of the first block only, and of one kind of bad data.** When
  other bad Deflate data is reported is still the function's to say,
  by the review's words: "Keep exact general error timing in the
  function."
- **Nothing general is said of what is written before an error.** The
  review: that "needs a relation to the successfully decoded items".
- **Not after a dictionary.** The two drafts for a dictionary do not
  have 27.

## 7. The bound after a dictionary

- **`within_from`** of `spikes/wholecall/WholeExpands.v` carries what
  was there before apart, as the review's proof does. With nothing
  there before it is the bound that was.
- **`DExpands.v`:** after a dictionary the function writes no more
  than 1,032 bytes for each byte used since.
- **`DCaller.v`:** each loop is allowed more than `1033 * n` calls of
  `inflate`. A loop that uses up its allowance returned only `Z_OK`:
  `calls_that_went_on`.
- **It is a bound that is enough, of the function.** Nothing says it
  is the least, and nothing is said of the C.

## 8. The trace of the manual

The review counted 97 entries and found none missing. Three notes said
too much, and are corrected in `trace/inflate.toml`:

- **`Z_FINISH`:** it turns an answer that would be `Z_OK` into
  `Z_BUF_ERROR`. A request for a dictionary or an error is still
  returned.
- **Obligation 16:** its conditions are said, that a call is made and
  that memory is not refused.
- **Obligation 10:** it is of the counters after each call. Nothing is
  said of them at `inflateInit`.

**Nothing is sent to zlib's maintainers.** The review: "I would send
nothing upstream now."

## What the assistant had said that was not so

- **"The 16 kept runs go with it as they are"** was said as if that
  covered them. Eight had no refusal like them.
- **That the trial of the loop compared the function with zlib at
  every build.** It did, in the runs recorded; nothing made it.
- **That the window check "reads nothing the driver makes".** It read
  a header the caller could have changed.
- **"For ever",** of a decoder that never reports a bad block. Three
  calls were proven.
- **"The 1,031 is the proof's, and may not be zlib's."** It was the
  proof's, and is gone.

## Done without asking

- **`InflateStream.v` changed.** The decision was to join 25 and 26,
  and to exclude the review's decoder by an obligation. The wording of
  27 in Rocq is the assistant's, from the review's sentence.
- **27 is joined to `obliged`,** where the review called it a
  candidate. The proof it said was owing is done, and the trial at
  every window was made first.
- **The 30 kept runs checked against `obliged` by generated lemmas,**
  and the build's check that none is left out.
- **The copy of the review in the tree leaves out its section on the
  tables in scratch,** and one sentence of the summary given to the
  owner. The copy says so.
- **The runner of `life.py`.**

## Not done

- **The tables as a spike.** The review: "Promote the model to a
  separate spike after the streaming work", with the room a table
  needs proven first. It is the next work, and nothing of it is in
  this change.
- **A Rocq predicate for the window settings that are taken.**
  `AnyWindow.v` still takes any number.
- **An argument that the refused cases stand for every refusal.** The
  review asks for one of the changes of decoding that depend on the
  window, before that is claimed. It is not claimed.
- **27 after a dictionary.**
- **The owner's five readings.**

## Checks

- **The full check passed on the final tree of code,** hashed the same
  before and after: `make full`, exit 0 in 8,257 seconds, all 36
  spikes built. In it:
  - `spikes/streamobligations`: 175 results audited, each on no axiom;
    9,693,075 checks of the rules against zlib, none broken.
  - `spikes/wholecall`: all 41 wrong versions fail as they should; 241
    results audited, each on no axiom.
  - `spikes/dictionary`: all 110 wrong versions fail as they should;
    437 results audited, each on no axiom; every trial passed,
    `held.py` with rules 25 and 26 in 36,812 scripts and 2,541,487
    calls among them.
  - `spikes/callbycall`: all 9 wrong versions fail; 23 results
    audited; the test passed, with the refused cases beside the set;
    `reserved.py` passed on 135,936 schedules at 17 settings, with
    three wrong rules and five wrong answers each breaking the check.
- **Each changed spike's own build passed before that,** on the tree as
  it then was: `streamobligations` in 95 seconds, `wholecall` in 342
  and `dictionary` in 943. `spikes/callbycall` was built by the full
  check and not apart from it.
- **The whole of set 1 passed after the full check,** on the same
  tree: `make -C spikes/callbycall test-all`, exit 0 in 2,647
  seconds; 327,566 cases, 2,784,461 calls of zlib, none different.
- **The whole of the refused cases passed after that:** `make -C
  spikes/callbycall test-refused`, exit 0 in 1,304 seconds; the
  245,608 cases made from set 1 and the 32 kept runs, 2,087,613 calls
  of zlib, none different, none lost and none still granting. 160,193
  come to a request for memory and 85,432 to none.
- **The timing of step 5 differs from run to run.** The 2,988 fixed
  inputs took 22.3 seconds in the full check and 10.7 seconds in the
  run of the whole set, each timed once. The limit is 60.
- **The documents were written from those outputs,** this section after
  the three runs. The quick checks, `make check numbers claim`, passed
  on the tree with them.
- **Not run:** nothing was run on the remote. Nothing is pushed.

## For the owner

1. **The reading of the obligations in Rocq,** now `obliged`: 25, 26
   and 27 are new to the text since the owner last decided it.
2. **The reading of the two drafts for a dictionary,** now `dobliged`
   and `robliged`.
3. **Step 3, the two functions, and `AnyWindow.v`:** as before.
