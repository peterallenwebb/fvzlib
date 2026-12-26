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
