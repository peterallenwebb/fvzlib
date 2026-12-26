# Milestone 4: the record, day by day

Milestone 4 is the streaming model: what `inflate` does when it is
called piece by piece. Its design is
[docs/design/milestone-4.md](../design/milestone-4.md), which is a draft
and not fixed.

Each entry is written on the day it describes. Read it as a record of what
was known on that day. For the present state see the
[README](../../README.md#milestone-4-the-streaming-model).

## 2026-12-25

**Evening: the plan is drafted, after the least clear question is tried
against zlib.**

- **What was asked.** With Milestone 3 closed and the owner's review of
  the Milestone 2 specification done, the assistant asked "Shall I
  start drafting the plan for the streaming model in scratch?" The
  owner answered: "Yes, start".
- **The owner's decisions were read first:** the order of 2026-12-19,
  the five decisions of 2026-12-25 on the review of the specification,
  what Milestone 2 left for this milestone, and the risk the design of
  Milestone 3 recorded.
- **The least clear question was tried before the plan was written.**
  Whether what one call of `inflate` does depends only on how far the
  stream has been read, the input given and the room. Three trial
  programs, outside the tracked tree, against pristine zlib 1.4 on the
  fixed inputs of the differential test: 1,129 zlib streams and 1,859
  raw ones.
- **What they found** is in the design, under
  [What was tried before it was written](../design/milestone-4.md#what-was-tried-before-it-was-written).
  In short:
  - With the 32K window no way of calling changed the end, and the
    fast loop changes nothing a caller can see.
  - Smaller windows break that on exactly the two inputs whose
    distance exceeds their header's window.
  - A distance too far back is reported only when there is room for a
    byte. This was not expected.
  - zlib and the Milestone 2 decoder report an error at the same
    prefix on all but 68 of 51,870 prefixes.
- **Two things the assistant got wrong in the trials.**
  - One of its own laws was wrong: it expected a distance too far back
    to be reported whatever the room. The trial showed otherwise, and
    that is the third finding.
  - A later change to the trial program read a byte from the wrong
    buffer, and the address checker reported it. The read was in the
    trial program, not in zlib. It was mended and the trial run again.
- **The first draft** was a plan in two layers, a short trusted
  relation of five rules and an exact tested function, with seven
  steps and ten decisions for the owner. The assistant asked whether
  the owner adopted its ten recommendations.

**Night: the collaborator's review, and the owner's decisions.**

- **The owner gave the draft to the collaborator,** and gave the
  assistant [the review](../reviews/milestone-4-plan-review.md),
  asking: "Does it change your view of how we should proceed?"
- **It did, on four points.** The assistant ran the review's runs again
  and each came out as it states.
  - Three of the five rules were false or too loose. One is false of
    raw streams, and the assistant's trials had never tested it. Two
    were contradicted by the assistant's own findings in the same
    draft.
  - Progress does not follow from the rules as they stood.
  - Allocation has to be an input of the model.
  - The second relation for `uncompress` is better written early. The
    assistant had recommended the opposite.
- **What did not change:** the two layers, the two-call proof held to
  three days, and the least clear steps first.
- **What was asked.** "Do you adopt the collaborator's recommendations
  on the ten decisions as your decisions?"
- **The owner's answer.** "Yes, adopt them". The ten are in the design,
  under [Decisions made](../design/milestone-4.md#decisions-made). The
  tenth approves the milestone "following revision".
- **The revision is written,** as `docs/design/milestone-4.md`. It is
  the assistant's, the owner has not read it, and it is not fixed.
  What changed from the first draft:
  - The five rules are replaced by fourteen obligations, with two
    histories kept apart from zlib's counters.
  - Progress is a theorem about a caller's loop that is written down,
    and an exit criterion of its own.
  - The function takes the allocator's answers, and says what is asked
    and what is freed.
  - The first trial's conclusion is stated as what it shows, and the
    stronger proposition as a hypothesis.
  - The obligations and the second relation for `uncompress` are the
    next thing delivered, before the two-call proof.
  - `inflateSetDictionary` has a step and an exit criterion of its own.
- **The revised obligations were tried against zlib before they were
  written down,** on the same inputs. Draining, the bound on calls of
  the caller's loop, the bound of 1,032 bytes written for each byte
  used, and no refusal when input and room are given: none broke. The
  bound on calls held in each of 17,928 loops and was met exactly in
  some. The first draft's second rule broke 89 times on raw streams.
- **One thing is new for the owner to decide:** what is promised of
  output already written when a stream turns out bad. It is in the
  design under
  [Open, for the owner](../design/milestone-4.md#open-for-the-owner),
  with the assistant's recommendation.
- **Limits.** The trials compare zlib with itself, but for the
  comparison of prefixes. The inputs are short. The trial programs are
  not in the repository, and the test of step 5 is to take their place.
  The allocation trials are two streams.
- **No zlib crash, out-of-bounds access, hang or interpreter report
  was found.** The third finding is about which error is reported, and
  not about memory.
- **No proof, no statement and no file of the specification changed.**
- **Checks.** The quick checks (`make check numbers claim`) on the tree
  with the new documents.

**Later: step 2, the obligations in Rocq; a review that broke the first
text; the owner's decisions; and the text revised.**

- **What was asked.** With the design pushed, the assistant asked "Shall
  I start step 2 in scratch: the obligations and the second `uncompress`
  relation in Rocq, with decoders that are wrong on purpose?" The owner
  answered: "Yes, start".
- **The first text** was written outside the tracked tree: the
  obligations, a second relation for `uncompress2`, a caller's loop and
  the loop of `uncompr.c` proven from the obligations, nine runs of
  zlib proven to meet them, ten wrong runs proven to fail, and a guide
  that ended with seven questions for the owner.
  - **Writing the client early did what the review of the plan said it
    would.** The proof that the loop of `uncompr.c` meets the second
    relation could not be done from the design's obligations. Two were
    added for it, 15 and 16, and 7 was made to say more.
  - Each new rule was run against zlib before it was written down:
    330,428 checks, none broken.
- **The owner gave it to the collaborator,** and gave the assistant
  [the review](../reviews/milestone-4-obligations-review.md) with these
  words: "Here's some feedback on the GUIDE.md from our collaborator.
  You can take their decisions as my own."
- **What the review found.** It rebuilt the work and its trial, and both
  came out as reported. Then it proved, in Rocq, that the first text
  let through:
  - a decoder that answers every request for a dictionary with "bad
    data";
  - an `uncompress2` that gives back lengths which are not those of the
    calls;
  - a decoder that writes `bb` for `aa` where the check is wrong;
  - a request for the window made up at a bad header, with "no memory"
    as the answer;
  - a call that stops with input and room to spare.
- **The assistant compiled those proofs against the first text. All ten
  were closed.** The findings are about the text. None is a fault of
  zlib's.
- **The owner's decisions,** by the words above, are the review's:
  go on to the two-call proof of step 3; keep this work as a spike;
  revise the two trusted texts before they are accepted. And its
  answers to the seven questions, which are in the design under
  [Decisions made](../design/milestone-4.md#decisions-made).
- **The text was revised,** and is
  [spikes/streamobligations](../../spikes/streamobligations/README.md).
  - New obligations: 17, where a call stops; 18 and 19, the two headers
    that have an answer of their own.
  - 15 is now said of the Deflate data inside a zlib stream, so it
    holds whatever stands where the check goes.
  - 7 asks that a call which asks for memory has written something.
  - `meets` guards each call by its own input and the input before it.
  - The bound of 1,032 is out of the obligations. Obligation 12 is out
    too, since it follows from 9 and 17.
  - The life of a stream says which piece `inflateEnd` gives back.
  - A third text, `Uncompress2Calls.v`, says what the two lengths of
    `uncompress2` are, and a theorem carries it to the second relation.
- **Each new rule was tried against zlib before it went into the text,**
  on the inputs of the differential test: 1,129 zlib streams and 1,859
  raw ones, 4,487,689 checks in all. None of the rules broke.
- **One guess of the assistant's about zlib was wrong.** It expected the
  loop of `uncompr.c`, on a stream whose check is spoiled, to answer
  "buffer error" whenever the room is short. Where the check is cut
  off, zlib uses all the input with output pending and the answer is
  "bad data". The trial caught it three times. It was a guess about
  zlib and not a rule of the text, and the trial now records what zlib
  does.
- **The review's five wrong decoders each fail the revised text,** as
  theorems. Fifteen wrong runs fail in all, eleven runs of zlib meet
  the obligations with the lives of their streams, and 61 results are
  audited and rest on no axiom.
- **What the review asked for and was not done.**
  - Reading notes for the manual's four entries.
  - A list of requests for memory and their answers. The frees are
    listed by piece; the requests are still one answer for
    `inflateInit2` and one for each call.
  - A proof of the bound of 1,032.
  - A loop for lengths that do not fit an `unsigned`.
  - That a loop as a program reaches a stop. It needs the function.
- **Limits.**
  - The revised text has not been reviewed, and the owner has read
    neither text. The three files are drafts and not accepted.
  - The review's proofs and its C checks are not in the repository. The
    proofs are about the first text, which was never committed. The
    assistant did not run the C checks.
  - Nothing is about zlib's C. That zlib's calls meet the obligations
    is on test.
  - One run of zlib that is written out, a stream given a byte at a
    time, is not proven to meet the obligations.
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** The trial and the program that writes the runs are built
  with the address and undefined-behaviour checkers.
- **Done without asking.** The draft design was brought into step with
  the revised text. The review's request to do so is among what the
  owner adopted.
- **No file of the specification, no proof outside the new spike and no
  claim changed.** The top `Makefile` names the new spike, and
  `.gitignore` the file its program writes.
