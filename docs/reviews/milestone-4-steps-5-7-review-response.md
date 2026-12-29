# The review of steps 5 and 7: what stands, and what was done

Written 2026-12-28 by the assistant, for the owner.

In the night of 2026-12-27 the assistant made two branches while the
owner was away: step 5, the test call by call, in `spikes/callbycall`;
and above it step 7, the drafts of the obligations for a dictionary,
in `spikes/dictionary`. A reader that the assistant started had found
that a decoder may keep data back in the middle of a stream and meet
every obligation, those the owner had decided among them.

[The review](milestone-4-steps-5-7-review.md) is of those two
branches. The owner gave it with the words "Please address the
following review issues provided by our collaborator, and unless you
have serious objections, take the recommendations as my own
decisions:". The assistant had none: it ran the review's script here,
and every finding it could run came out as the review says. So the
review's recommendations are the owner's decisions.

## In short

- **Every finding the assistant could run stands.** The review's three
  Rocq files are closed here, its six changed answers passed the
  trials as they were, and its runs of zlib came out as it says.
- **No fault of zlib's is among the findings.** No crash,
  out-of-bounds access, hang or sanitizer report. Each finding is of
  the draft text, of the assistant's tests or of its documents.
- **Step 5 is merged into local `main`,** as the review said.
- **Step 7's tests are corrected, and the window is bounded,** which
  the review asked for before it is merged.
- **Two new rules for data that must have been written are drafts in
  Rocq,** 25 and 26, tried against zlib first. **The function is not
  proven to meet them,** and they are not yet part of what a run must
  meet. Exit criterion 1 stays open.
- **Output that waits is written with `Z_FINISH` too:** in the
  obligations and both drafts, with the proofs.
- **A raw stream given a dictionary at another time than the start
  keeps its bounds, its counters and its memory.**
- **`spikes/streamobligations/InflateStream.v` is changed,** which is
  text the owner had decided: obligation 13 is of every flush value.
  Nothing else of it is changed.
- **No file of the specification changed.**

## 1. The decisions

| The question | The owner's decision, in the review's words | What was done |
|---|---|---|
| Data kept back | "Add a common obligation requiring delivery through completed blocks whenever room permits" | Rules 25 and 26, as drafts: see 2 |
| Dictionary drafts | "Keep the phase-based structure and the stored-block proof technique" | Kept. The relations stay in the spike |
| Raw dictionaries | "Initially guarantee decoding with one dictionary supplied before the first call. Preserve basic resource and accounting guarantees thereafter" | The data promise is as it was. The rest is new: see 5 |
| Stream lifetime | "Keep the separate relation and explicitly require at most one successful window allocation" | Done: see 4 |
| `Z_FINISH` | "Extend the draining guarantee to it" | Done, in all four settings: see 3 |
| Exit criteria 3 and 4 | "Accept both under the existing fixed-input benchmark" | Recorded in the design. The timing is corrected: see 7 |
| Same place | "Retain as an empirical investigation. Drop it as a theorem required for the milestone" | Recorded in the design, with the review's words for it |
| Zero-room read-ahead | "Keep as an explicit limitation and regression test for now" | Kept: `reads_ahead_accepted` of `StillAdmitted.v`, and the kept runs of step 5 |

## 2. Data that must have been written: rules 25 and 26

**The review's finding.** The rule the assistant had tried, of blocks
ended by a flush, was the wrong shape: neither the flush value of the
call nor a pattern of bytes in the input says where a block ends. The
review's rule is of whole blocks, by the format's own relation for a
block. **And it found a second wrong decoder,** which that rule lets
by: given `78 9c 01 04 00 fb ff 77 78`, a stored block that says four
bytes with two of them come, and room for 64, it uses all nine and
writes nothing. zlib writes `wx`. `uncompress2` then reports no bytes
written where zlib reports two.

**What is written,** in `spikes/streamobligations/Delivered.v`, as a
draft beside the obligations:

- **25, whole blocks** (`delivered`). At a call that goes on, for
  every run of whole blocks that are not the last at the head of the
  Deflate bytes used so far: the data of those blocks and all that is
  written begin alike, and either all of that data is written or the
  call filled its room.
- **26, a stored block so far** (`stored_delivered`). The same, of
  whole blocks followed by the head of a stored block, with lengths
  that agree, and the bytes of it used so far.
- **`delivers`** says both of every call of a run. It is of every
  flush value. It is not said of a call that returns `Z_DATA_ERROR`:
  the review said to keep that a separate decision.
- **After a dictionary,** `spikes/dictionary/KeptBackRules.v` says the
  same with the dictionary as history, for a zlib stream and a raw
  one.

**Proven,** on no axiom:

- The run that keeps back a flushed block meets the obligations and
  is refused by 25: with no dictionary, with one on a zlib stream,
  and with one on a raw stream.
- The review's run of the stored block meets the obligations and 25,
  and is refused by 26: `partial_stored_meets`,
  `whole_blocks_let_it_by`, `a_stored_block_so_far_refuses_it`.
- What it costs a client is kept as a result:
  `nothing_written_is_allowed`.

**Tried against zlib first,** by the owner's rule: `held.py`, written
anew. 36,812 scripts and 2,541,487 calls of pristine zlib, zlib
streams and raw ones, with a dictionary and without. 25 held at each
of 841,669 checks and 26 at each of 705,212. Each of four rules made
wrong breaks the check. Where the blocks end is worked out by a
decoder written for the trial, and checked on every stream.

**Not done, and the main thing left:**

- **The function is not proven to meet 25 or 26.** The review said so
  of its own proposal, and said to try the rules in the spike before
  the trusted text changes. It is tested to: the function's answers
  are compared with zlib's call by call.
- **25 and 26 are not in `meets`.** They are a relation beside it,
  `delivers`. Putting them in changes every proof that a run meets the
  obligations, and is better done with the proof that the function
  meets them.
- **Data inside a block with codes is not promised** until the block
  is whole. The review said to list it as a limit.
- **No review has seen the rules as they stand in Rocq.** The review
  gave them in a file of its own; the text here is the assistant's.

**The trial the assistant had written was wrong in two ways,** and the
review found both. It began two bytes early on a zlib stream with no
dictionary, at 1,890 of 15,120 flush boundaries. And it stopped at the
first `Z_STREAM_END` without checking that the stream had ended. The
214,065 checks reported before were of that trial. It is replaced.

## 3. Output that waits, with `Z_FINISH`

Obligation 13 was of `Z_NO_FLUSH` and `Z_SYNC_FLUSH`. It is now of
every flush value: in `InflateStream.v`, and in both drafts for a
dictionary.

- **Proven of the function,** in all four settings: a zlib stream and
  a raw one with no dictionary, in `spikes/wholecall`; and with a
  dictionary, in `spikes/dictionary`.
- **Tried against zlib first.** The trial of the obligations has a law
  for it, which held 68 times. With a dictionary it held
  70 times of a zlib stream and 70 of a raw one.
- **The review's limit stands:** this is of data all of which has been
  used. It says nothing of data kept back before then, which is 25
  and 26.

## 4. The life of a stream: one window at most

**The review's finding.** After a first dictionary and a call, a
second dictionary given to a raw stream may claim a second window, and
the draft then asks for two to be given back. Proven by the review,
and zlib does not: the second asks for nothing.

- **`lives_with` now says that the window is granted once at most.**
  A request that was refused may be followed by one that is granted.
- **Counts are promised, and not order,** as the review advised. The
  order is in the function and its test.
- **Proven:** the function meets it for both kinds of stream. The
  review's run is refused: `a_second_window`. **And a run that the
  rules for a raw stream take is refused by the life of a stream
  alone:** memory refused at the start, then two dictionaries each
  granted a window. `the_rules_let_it_by` and
  `and_the_bound_refuses_it`.
- **Not done:** the other direction of "with no dictionary it says
  what `lives` says", which the review asked for if the two are said
  to be the same. The README says only the direction that is proven.

## 5. A raw stream, after a dictionary at another time

**The review's finding.** After a dictionary given at any time but the
start, the raw draft said nothing more at all: not the bounds, not the
counters, not the memory.

**What the draft now says** of such a stream, which it calls free:

- **Of a call of `inflate`:** it asks for no memory; it returns one of
  four codes; it uses no more than it was given and writes no more
  than there was room for; and the counters grow by what was used and
  written.
- **Of a stream refused memory:** it stays so. A dictionary that is
  then granted returns `Z_OK`. Every later call of `inflate` returns
  `Z_MEM_ERROR`, uses nothing, writes nothing and counts nothing. The
  review's words: "A successful setter after a memory error cannot
  revive the decoder."
- **Of a dictionary given:** what it returns and whether it asks for
  memory, by where the stream stands and what the allocator answers.
- **Of the data: nothing,** as before.

**Tried against zlib first:** `free.py`, 2,880 scripts and
34,872 calls. Every rule held, and each of four made wrong breaks
the check. **Proven:** the function meets the draft as it now stands.
Eleven more runs are proven refused.

**Not said, and listed in the draft:** that a raw stream which is over
stays over after such a dictionary; which code a call returns by its
flush value; where a call stops. A bound on a caller's loop is in
neither draft.

## 6. The tests of step 7

| The review | What was done |
|---|---|
| **`after.py` took a wrong `adler` after a dictionary, and a byte of output too many** | The trial reads `adler` after each dictionary given, and requires the data to be as long as the calls say |
| **It took a changed result of a dictionary given, and a request for memory after a refusal** | What a dictionary returns and whether it asks is worked out from where the stream stands and what the allocator answers, before the answer is looked at |
| **Its check of what a call leaves unread tried three next bytes, and counted a wrong check as a pass** | All 256 next bytes are tried. The data is compared with what is known up to the changed check, and what is left out is counted apart |
| **`life.py` took a missing answer** where the grants still balanced | Each thing done must have its answer, of its kind, before anything is counted |
| **Add runs that are wrong:** a second window after real output, nothing at the first flush, the stored block, `Z_FINISH` with room | `probes.py`: zlib's own answers, each changed in one way, each refused by the trial that reads it. Eleven: the review's six and five more |
| **Keep the two streams made by hand** as tests that waiting for a bit is right | Kept: `wordings.py` |
| **A dictionary given can change `adler`, move a pointer or write a byte, and the drafts cannot see it** | The program that runs zlib now fails if `inflateSetDictionary` moves either pointer, changes a count or `adler`, or writes into guarded buffers. Proven of the function: `setter_keeps_what_is_seen`. **The drafts still cannot say it;** it is owed to the contract of the C |
| **Keep a fact of the function that a refused dictionary changes nothing** | `a_refused_dictionary_changes_nothing` of `DMeets.v`: a dictionary refused, where none is asked for or as not the one asked for, leaves the function's state as it was and asks for no memory |
| **The plain proof of data kept back is of the first call and one empty call after; the two with a dictionary are of any number** | Said so in the spike's README |

## 7. Step 5

| The review | What was done |
|---|---|
| **Merge as an exploration** | Merged into local `main`, which is `a859d81` |
| **The timing was of 2,986 inputs, and the design called them "of at most 3,000 bytes"** | The timing is of all 2,988 fixed inputs, both of no bytes among them, and prints what it is of. 10.7 seconds, timed once. The design's sentence is corrected |
| **All 4,209 inputs of the set take 100.8 seconds** | Recorded. By the owner's decision the minute is of the fixed inputs |
| **Check that each row is whole before the counts** | The test does, for zlib's rows and the notes beside them |
| **"The same place": the 93,736 are groups; say what was observed** | Said, with the review's words and its two runs that show why every request must be granted |
| **Adding cases makes a new set number** | Said |
| **For every place a request can be refused, make each run again with its first request refused** | **Done on 2026-12-29,** on the branch `milestone-4-delivers`: each case of set 1 whose answers were drawn as granted or as a mix, again with every request refused. 245,608 cases, none different. It is beside the set, which keeps its number |
| **Compare the window's size and what is given back on their own. Check the window asked for at the edge** | **Done on 2026-12-29,** on the branch `milestone-4-delivers`: each row is checked by the case alone, in zlib's rows and in the function's, and zlib alone is asked which window settings it takes. `AnyWindow.v` still takes any number: nothing in Rocq says which are taken |

## What the assistant had said that was not so

- **That a rule of blocks ended by a flush "held of zlib 214,065
  times".** The trial began two bytes early at 1,890 boundaries, and
  took a stream that ended early. The rule itself was the wrong one.
- **That the function takes "10.5 seconds for all 2,986 fixed inputs
  of at most 3,000 bytes".** The inputs timed were not those.
- **That 93,736 "places" were tried.** They are groups of runs.
- **That all the drafts still left out was a bound on a caller's
  loop.** They left out the data of whole blocks, a second window,
  and everything of a raw stream after a later dictionary.
- **That the trials of the drafts refuse wrong answers.** Six passed.

## Done without asking

- **25 and 26 are kept apart from `meets`,** in a file of their own.
  The review said to try them in the spike first; where exactly was
  the assistant's choice.
- **The rule for a dictionary given to a free raw stream is tighter
  than the review asked:** it says the code and that no memory is
  asked for, where the review asked for bounds, counters and what a
  refusal leaves.
- **`probes.py`,** and five changed answers beyond the review's six.
- **The guards in the C program that runs zlib** around
  `inflateSetDictionary`.
- **`the_rules_let_it_by`:** a run the raw rules take and the life of
  a stream refuses, to show the bound is not a consequence of them.

## Not done

- **The proof that the function meets 25 and 26.**
- **25 and 26 as clauses of `meets`.**
- **A bound on a caller's loop after a dictionary.**
- **The data of a raw stream given a dictionary at another time than
  the start,** which the owner's decision puts off.
- **A contract for what `inflateSetDictionary` leaves of the stream's
  fields.** It is the C contract's to say.
- **Step 5's wider test of refusals was done on 2026-12-29, on a
  branch:** the runs made again with every request refused, the
  window's size and what is given back checked on their own, and the
  window at the edge. What is left of it is in Rocq: `AnyWindow.v`
  takes any number for the window.
- **The owner has not read** the obligations in Rocq, the drafts for a
  dictionary, or the functions.

## Checks

- **The full check passed on the final tree of code,** hashed the same
  before and after: `make full`, exit 0 in 7,094 seconds, all 36
  spikes built. In it:
  - `spikes/streamobligations`: 133 results audited, each on no axiom;
    9,693,075 checks of the rules against zlib, none broken.
  - `spikes/wholecall`: all 32 wrong versions fail as they should; 121
    results audited.
  - `spikes/dictionary`: all 96 wrong versions fail as they should; 364
    results audited, each on no axiom; every trial passed, `held.py`,
    `free.py` and `probes.py` among them.
  - `spikes/callbycall`: all 9 wrong versions fail; 23 results
    audited; the test passed with the check that each row is whole.
- **Each changed spike's own build passed before that,** on the tree as
  it then was: `dictionary` in 513 seconds, `streamobligations` in 74,
  `wholecall` in 261 and `callbycall` in 411. One lemma and the
  documents were added after them; the full check ran with both.
- **The dictionary trials on every script passed:** 576 seconds; the
  rules in 5,132 scripts and 3,125,566 calls; the function against
  zlib in 7,639 scripts and 428,397 calls, none different.
- **The timing of step 5 differs from run to run.** The 2,988 fixed
  inputs took 10.7 seconds in the spike's own build and 13.1 seconds
  in the full check, each timed once. The limit is 60.
- **The documents were written from those outputs,** this section after
  the full check. The quick checks, `make check numbers claim`, passed
  on the tree with them.
- **Not run:** nothing was run on the remote. Nothing is pushed.

## For the owner

1. **Whether step 7 is merged into `main`, and whether `main` is
   pushed.** Step 5 is in local `main`. Nothing after `19142ce` is on
   the remote.
2. **Whether the proof that the function meets 25 and 26 is next.**
   Exit criterion 1 waits on it, and on the collaborator's reading of
   the two rules as they stand in Rocq.
3. **The readings:** the obligations in Rocq, with 13 as it now
   stands and the two new rules; step 3's contract; the function; and
   the drafts for a dictionary.
