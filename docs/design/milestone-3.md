# Milestone 3: the foundations of the proofs of inflate

Proposed on 2026-12-19 and adopted the same day, with the nine decisions
recorded under [Decisions made](#decisions-made). This file is the
specification of the milestone. The README has a summary.

It was proposed as seven questions about the proof of `inflate`. The
owner took four of them for this milestone, the ones that sit under
everything else, and put the streaming model between them and the other
three.

## The rule it is written under

On 2026-12-19, asking for this proposal, the owner said:

> From this point on, if we should plan to reduce long term risks by
> seeking out the most unclear and risky steps, and doing them first.

and asked that the proposal be

> informed by a consideration of what we have done so far, what the
> obstacles have been, and what they reveal about the remaining risks
> and difficulties.

So this file does three things before it sets the milestone out. It
says what has been done, what stood in the way, and what that shows
about what is left. The milestone is then a list of questions, the most
unclear and the most costly to be wrong about first.

**The ranking of the risks is the drafter's judgement.** The facts
under it are from the record and from zlib's source, and each says
where it is from. The owner changed the order, and the order below is
the owner's.

## Where the plan stood

The specification of Milestone 2 names two things to come after it:
the streaming model, which is `inflate` called piece by piece, and
after that the first C proof of an inflate function. The README lists
decisions that must be settled before that proof. The retrospective of
Milestone 2 asks that the plan for the next milestone say when each is
settled.

This milestone does not follow that order. The section
[What this changes in the plan](#what-this-changes-in-the-plan) says
why.

## What has been done

| | What exists | What it rests on |
|---|---|---|
| Milestone 1, closed 2026-11-26 | `adler32.c`: five functions proven memory safe and proven to return what the manual promises, for zlib 1.4 with one patch, on x86-64 Linux. One finding, F0001. A statement about executions for one client program. Cost bounds for the functions with a counter added | CompCert's semantics of C. The statement about executions holds under two hypotheses about external calls and rests on eleven axioms. No function has a termination theorem |
| Milestone 2, closed 2026-12-19 | What decompressing a whole input should give: a relation for Deflate and the zlib stream, decoders proven to decode exactly what the relation allows, zlib's own acceptance set with four differences from the RFC, a specification of `uncompress`, a differential test in every build and a campaign of ten million inputs | A reading of the RFCs that only its author has reviewed. Evidence about zlib, and no proof about zlib's C |
| Seventeen spikes, the last on 2026-12-19 | A way to prove contracts inside `inflate` with VST. Contracts for the header and the lengths of a stored block, for a whole stream of stored blocks in one call, and for one error. Those contracts tied to the specification. An invariant for the loop of the function | Three transformations of the code of which nothing is proven. A contract for `memcpy` that is assumed. Contracts no one has read. Nine of the 33 cases of the function are entered, and no compressed block is decoded |

The spikes are exploratory. The record cites none of them.

## What the obstacles have been

Each is in the record. The file named is where it is said.

### The verifier refuses constructs that zlib uses

- **A jump.** A function with a `goto` that can be reached has no VST
  contract at all. `inflate` has 37 jumps and `inflateBack` 21, all
  forward. `inflate_fast` has two that go backward.
  [spikes/transfer](../../spikes/transfer/README.md),
  [spikes/forwardjumps](../../spikes/forwardjumps/README.md).
- **A statement that copies a structure.** There are 18, in `inflate`,
  `inflateBack` and `inflate_table`. VST refuses the function before a
  proof can start, and its development branch does too.
  [spikes/structcopies](../../spikes/structcopies/README.md).
- **A function with a variable number of arguments.** `gzprintf`. VST
  does not allow one to be defined.
  [spikes/forwardjumps](../../spikes/forwardjumps/README.md).
- **Smaller ones that were got past.** The macros written
  `do { } while (0)`, a `switch` on a computed value, and VST's notation
  for a contract, which takes 22 variables.

### What was done about them is not proven

- **Each construct was taken out by a transformation of the code.**
  There are three: one for forward jumps, one for structure copies, one
  for backward jumps. Nothing is proven of any. Two have no ledger
  entry. [T0001](../../ledger/T0001-goto-elimination.md) is the entry
  for the first, and it is stated in prose only.
- **T0001 as stated does not cover `inflate`.** The removal refuses the
  function until its side condition is weakened, and the weaker
  condition "is an argument and not a proof".
- **The split of structure copies is stricter than the copy.** The
  split function gets stuck on a field that was never written, where
  the copy does not. So its proofs need that zlib only copies entries
  that were written. "That may be true of zlib. It is not known."
- **So every contract about `inflate` is about a function that zlib
  does not compile.** What could carry a result back is a theorem that
  a transformation keeps behaviour, and then a statement about
  executions of a whole program.

### Results rest on things that are assumed

- **The contract for `memcpy`** is assumed, and the axiom check does
  not show it. [spikes/storedcopy](../../spikes/storedcopy/README.md).
- **`updatewindow`, `inflate_table`, `inflate_fast` and the checksum
  call have no contract.** Every spike keeps to calls that do not reach
  them.
- **The stream's two allocation functions** have contracts "that can
  never be used to call them".
- **No function has a termination theorem.** A cost bound is proven
  for code with a counter added. The theorem that carries it to the
  code as shipped is stated and has not been tried. The README calls it
  "the larger risk".
  [T0002](../../ledger/T0002-tick-instrumentation.md).
- **A statement about executions exists for one program,** the client
  of `adler32.c`. Nothing is proven about how contracts from two files
  are put together.

### Estimates were wrong, in both directions

- **Sizes.** A proof said to take "a few hundred lines" took 888. The
  campaign took 13 hours where 6.5 were said. The extracted decoders
  were hoped to be a thousand times faster and are six.
- **Where a step would stop.** In the later spikes the place named
  beforehand as the likely stop was more often wrong than right, and
  several steps that were expected to stop went through at the first
  trial. The history has each.
- **What that shows.** A guess about where the difficulty lies is weak
  evidence. A test is better.

### Criteria were met as worded with the question still open

- **Milestone 1's main question was answered "only in part".** It was
  whether a contract can be carried back to the original function, and
  it was needed "before we invest in inflate".
- **In Milestone 2 three criteria were unmet with every check
  passing,** and three more were left for the owner to say.

### The proofs are large for what they prove

- **Memory.** The proof of five easy cases of `inflate` holds 9.7 GB.
  The machine in continuous integration has 16.
- **Time.** One contract takes up to seven minutes. The full check
  takes 41 minutes here and from 57 to 88 there.
- **Size of the subject.** `inflate` is 681 lines. With its jumps
  removed it has 5014 statements, 153 loops and 38 copies of its
  cleanup code. "The size is not an obstacle to starting. Whether it is
  one to proving is not known."
- **Repetition.** The proofs with a counter and with guards repeat the
  plain ones. Three spikes go over the copy of one block with the same
  steps, copied.

### No one else has read it

- **The specification,** 903 lines of trusted reading, has been read
  only by its author.
- **The contracts of the spikes** are unread, and for most nothing
  shows that the precondition can be met.

## What the obstacles reveal

1. **The least proven part of the method is its foundation.** Each
   result about `inflate` stands on transformations that nothing
   connects to the code zlib compiles. More results on that foundation
   add to what would be lost if it fails.
2. **The work went where it was working.** Stored blocks, whole
   streams, one call, no window. The parts of `inflate` that are hard
   are the ones not touched: the decoding tables, the window, the fast
   loop, allocation, and a call that leaves before the end.
3. **The claim needs things no step has tried.** Termination of the
   code as shipped. One theorem that links the files. Memory and the
   functions the caller supplies.
4. **Cost grows with each step,** and one limit is close: a proof of
   9.7 GB on a machine with 16.
5. **Predictions have not been reliable.** That is a reason to find
   out early, by a test, whatever would change the plan.

## The risks that remain

Ordered by the drafter's judgement of how unclear each is and how much
would be lost if it went badly. "If the answer is no" is the fallback
the record already names, where it names one.

| | Risk | What is unclear | What rests on it | If the answer is no |
|---|---|---|---|---|
| A | **A result cannot be carried back to the code zlib compiles** | Whether the three transformations keep behaviour, and what the proofs cost. Whether zlib only copies table entries that were written. T0001 is in prose, and its estimate is "several hundred lines" | Every C result about `inflate`, `inflateBack`, `inflate_table` and `inflate_fast` | A patch to the source, which the README accepts for the first target. The result is then about a patched zlib |
| B | **A proof of the whole of `inflate` does not fit** | How memory and time grow with the cases. Five easy cases hold 9.7 GB, and 24 cases are not entered. Nothing has been tried to check a function's proof in pieces | Any contract for `inflate` that covers every call | Not known. This is the risk with no fallback in the record |
| C | **The decoding tables cannot be tied to the specification** | `inflate_table` is 266 lines with tables inside tables. One contract is proven, for lengths that are all zero. And the room for the tables, 1444 entries, rests on an exhaustive search by a program in zlib's distribution | Every compressed block. That `inflate` takes every stream the specification allows | The room becomes an assumption that the claim names |
| D | **The window and allocation cannot be proven** | Nothing has been tried. The allocation functions come from the caller, and the threat model lets them fail at any call. `updatewindow` is called when a call writes output and leaves before the end of the blocks | Every call that leaves before the end. That nothing leaks and nothing is used after it is freed | Not known |
| E | **The fast loop cannot be proven** | It has the third transformation. It keeps margins of 6 bytes of input and 258 of output by pointers, and its two backward jumps end only because of what the tables hold. Coverage in Milestone 2 found 37 lines of the fast path that its tests cannot reach | Most of the decoding of any real stream | The slower path of `inflate` decodes the same, so a patch could leave it out; that would not be the zlib that ships |
| F | **Termination cannot be said of the code as shipped** | The theorem is stated and untried. It "may need more side conditions than it has". Estimated at one to two thousand lines | An objective of the claim: every exported function terminates | The claim does not cover termination, as now |
| G | **The files cannot be linked into one theorem** | One client exists, for one file. It needs two hypotheses and eleven axioms. Which client each file gets is an open decision | The headline claim, which is to be one linked theorem | Per-file claims, which the objectives rule out |
| H | **The rest of the library holds a construct no one has looked at with the verifier** | The survey of constructs counted one check only. Reading the source for this proposal found unions read by another member than was written, in the compressor's trees; a comment in `deflate.c` that says uninitialised memory is read by design; a buffer of bytes read a word at a time in `crc32.c`; and calls to the operating system in the file layer | "Every line accounted for", for the fourteen files not yet done | A function is excluded with a stated reason, which the method allows |
| I | **The streaming model is larger or more open than expected** | The manual's text for `inflate` is long, and the short text for `uncompress` already left two choices to the owner. The relation between zlib's state and a place in a stream has not been written | The final statement about `inflate` called piece by piece | More decisions for the owner. This kind of work has been done once, in Milestone 2 |
| J | **The gap between the verifier's C and ISO C stays open** | About a hundred items are open. The tool meant to close the rest has never been run on zlib, and its cost is unknown | That the proofs hold for any conforming compiler | The gap is listed as open in the claim |
| K | **The specification or a contract is wrong** | No one but the author has read either | Everything proven against them | Rework. The earlier it is found the less there is |

A and B come first because every proof about `inflate` rests on them
and neither has been tested. C, D and E are the parts of the decoder
that the spikes went round. F and G are what the claim needs and no
step has tried. H is cheap to look into and could change the scope. I
is real, but it is the kind of risk this project has already met and
come through. J and K are known and have their own places in the
record.

**This milestone takes A, B, F and H,** and the part of G that one
contract carried to a statement about executions needs. C, D and E
come after the streaming model, by the owner's decision.

## The question the milestone answers

**Do the foundations hold? Can a proof the size of `inflate`'s be
checked in pieces, can a result be carried back to the code that zlib
compiles, and can termination be said of that code; and what does the
rest of the library hold that the verifier refuses?**

It is answered by taking four of the risks above as questions, in
order, and getting for each an answer that the build checks.

**An answer of no is a result.** A question is answered when there is
a theorem, or when there is a recorded obstruction with the smallest
example that shows it and the decision it forces. Either changes the
plan less the earlier it comes.

Nothing in this milestone decodes more than the spikes do. What it
produces is the knowledge of whether the proofs that follow can stand,
and the theorems they would stand on.

## Scope

### In

- **Checking a large proof in pieces.**
- **A survey of the other fourteen files with the verifier,** to find
  what it refuses. No proof of them.
- **Carrying a result back to the code as compiled:** the theorem for
  forward jumps, the theorem for structure copies, and one contract
  taken through to a statement about executions.
- **Termination of the code as shipped.**
- **zlib 1.4 as built on the first target,** as before.

### Out, and why

| Left out | Why | Where it goes |
|---|---|---|
| The streaming model as a specification | The owner's decision: after the foundations and before the parts of the decoder | The milestone after this one |
| The decoding tables, the window and its allocation, the fast loop | The owner's decision: after the streaming model | After the streaming model. They are questions 4, 5 and 6 below |
| A contract for `inflate` that covers every call | It needs the streaming model and the three questions after it | Later |
| The gzip header and CRC-32 | Out of Milestone 2 as well. Nothing in the zlib path needs them | Later |
| `inflateBack`, `inflateSync`, `inflateCopy` and the rest of the API | Not needed to answer the question | Later |
| Compression, and the file layer | Only surveyed here | After inflate |
| Closing the gap to ISO C with a second tool | Known, and not what decides whether the method works | Its own step |

## The questions, in order

They keep the numbers they were proposed with. This milestone has
questions 1, 2, 3 and 7. Each has a length of time, in days on which
the question is worked on, set by the owner.

### 1. Can the proof of a function as large as `inflate` be checked in pieces?

**Two days.**

- **Why first.** It is risk B, the one with no fallback, and it is
  cheap to test. Every later proof about `inflate` costs less if the
  answer is yes.
- **What is tried.** The contract of
  [spikes/storedblocks](../../spikes/storedblocks/README.md) proven
  again from lemmas that are each checked alone: one for each case of
  the `switch`, and one for the cleanup code, used at each of its
  copies that the proof passes.
- **What is measured.** The most memory any one check holds, and the
  time of each.
- **What counts as yes.** Both of two things. No one check holds more
  than 5.5 GB. That was the limit of the build for a proof not counted
  as large when the question was set, and the build's own limit has
  since been lowered to 4 GB. And the largest check does not grow when
  a case is added:
  the error path of
  [spikes/badlengths](../../spikes/badlengths/README.md) is added to
  the proof in pieces, and the measurement is made again.

### 2. What does the rest of the library hold that the verifier refuses?

**Two days.**

- **Why second.** It is risk H. It is cheap, and it is about the whole
  project, not this milestone: a construct that rules out a function
  is better known now.
- **What is tried.** Every function of the fourteen files not yet
  done, as the default build compiles it, is given to the verifier's
  first check. What it refuses, and the constructs named under risk H,
  are counted by a tool.
- **What it gives.** A table: each function starts, or is refused for
  a named reason.

### 3. Can a result be carried back to the function that zlib compiles?

**Fifteen days, in three parts of about five, with a report to the
owner at the end of each part.**

- **Why third.** It is risk A. Everything proven about `inflate` so
  far, and everything the later questions would prove, stands on it.
  It is the longest, and the two before it are short and could change
  what it is worth.
- **Part one: the removal of forward jumps.** T0001 stated in Rocq,
  with a condition that covers `inflate`, and proven: the transformed
  function behaves as the original.
- **Part two: the structure copies.** That the split keeps behaviour
  where the split function does not get stuck, proven. And whether
  zlib only copies entries that were written, for the four copies in
  `inflate_table` first.
- **Part three: one contract taken all the way.** A contract of the
  stored-block family carried to a statement about executions of a
  program that calls `inflate` as zlib compiles it. That takes a
  client, VST's soundness theorem, and the two theorems above, and it
  names every assumption it leaves, `memcpy` among them.
- **If a theorem cannot be had in its time.** By the owner's decision,
  a patch to zlib's source is an acceptable answer only where it is
  local and mechanical and leaves the control flow as it is. That
  covers the structure copies: eighteen statements, each written as
  copies of three fields. It does not cover the jumps, where a patch
  would change how the main loop of `inflate` is left. There the
  transformation is named as an assumption in the claim, and the
  question goes back to the owner.
- **What it settles.** Open decisions 2, 3 and 5 of the README: when
  the transformation theorems are taken up, what client a file gets,
  and what to do about structure copies.

### 7. Can termination be said of the code as shipped?

**Ten days.**

- **Why here.** It is risk F. It is the same kind of work as question
  3, a theorem that a change to the code keeps its behaviour, and it
  sits under an objective of the claim that no function meets today.
- **What is tried.** The theorem that erasing the counter keeps
  behaviour, proven, with whatever side conditions it turns out to
  need. Then the cost bound of one function of `adler32.c` carried to
  a bound on the steps of the function as shipped.
- **What it settles.** Open decision 1 of the README needs it: how to
  stop writing each proof several times is only worth settling if the
  proofs with a counter lead to a theorem.

### After the streaming model: questions 4, 5 and 6

They are not in this milestone. They are kept here as they were
proposed, so that the plan after it has them.

- **4. Do the tables that `inflate_table` builds decode exactly the
  specification's codes?** Risk C. A model of the table in pure Rocq
  with a theorem that it decodes exactly the specification's code;
  whether the room zlib allows, 852 and 592 entries, can be proven
  enough; and `inflate_table` proven to build the model's table.
- **5. Can the window and its allocation be proven?** Risk D.
  Contracts for the two allocation functions that can be used, with
  failure allowed; `updatewindow` proven; a stored block decoded
  across two calls of `inflate`.
- **6. Can the fast loop be proven?** Risk E. The obligation of the
  transformation for backward jumps; a contract for `inflate_fast`
  with its margins; that the two loops made from its jumps end. It
  settles open decision 6 of the README. Whether a patch is acceptable
  there is to be decided there.

## Exit criteria

Worded after the lessons of the first two milestones: each names a
check, and what would count as not met.

| | What will exist | How it is checked | Not met if |
|---|---|---|---|
| 1 | The stored-blocks contract proven from separately checked pieces, with the memory and time of each recorded, before and after one more case is added | `make full`, which prints what each check held | The answer is given without both measurements. The answer is yes only if no check holds more than 5.5 GB and the largest check does not grow when the case is added |
| 2 | A table of every function of the fourteen files: started by the verifier, or refused for a named reason | A tool in `make full` that fails if a function is in neither list | A function is left out, or a reason is given that the tool does not test |
| 3 | The theorem for forward jumps, the theorem for structure copies, and one contract carried to a statement about the code as compiled | The assumption audit, with every assumption of the statement printed | A part is answered in prose. A part is answered by a patch that changes control flow. For a part answered no: there is no recorded example of what stands in the way |
| 4 | The erasure theorem, and one function's cost bound carried to the code as shipped | The assumption audit | The theorem is proven only for a toy |
| 5 | For each open decision of the README that a question bears on, the decision made or put to the owner with the evidence | The README's list of open decisions | A question is answered and its decision is not put |
| 6 | Each answer written up as the spikes are: what was said beforehand, what was found, the limits | The history, and a README for each | An answer of no has no write-up |
| 7 | The statement of each foundation theorem read by the owner | The history records the day | A foundation theorem is in `proofs/lib` and its statement has not been put to the owner |

A criterion is met by an answer of no as much as by an answer of yes,
if the answer is recorded as the table asks.

Criteria 1 to 4 are for questions 1, 2, 3 and 7 in that order.

## How the work is run

- **In order:** questions 1, 2, 3, 7. A question is not started before
  the one before it is answered or stopped.
- **A length of time for each,** as set above: 2, 2, 15 and 10 days.
  When one is spent without an answer the work stops, and the owner
  decides: more time, a narrower question, or the fallback. The
  lengths are guesses. The record gives little to set them by:
  estimates have been wrong by a factor of two and more.
- **Beforehand.** Before each question the expected answer and the
  expected place of difficulty are written down, as in the spikes, and
  compared afterwards.
- **What enters the record, by kind.**
  - The theorems for forward jumps, for structure copies and for
    erasing the counter are foundations. Each goes in `proofs/lib`
    with a ledger entry, and its statement is put to the owner to
    read.
  - The tool and the table of question 2 go with the other checks, in
    `tools/` and `audit/`.
  - The rest stays in `spikes/` until its contract has been read. That
    includes the one contract carried through: it shows that the
    method reaches the compiled code, and is not yet the first C proof
    of an inflate function that the record speaks of.
- **Wrong versions.** Each contract and each theorem is tried against
  versions that should fail, as now. A version that is only weaker is
  said to be so.
- **Findings.** The rule of 2026-12-02 holds: a change that reveals a
  possible vulnerability in zlib is not pushed unless the remote is
  private first. Part two of question 3 looks at whether zlib copies
  entries that were never written. That is a place where a finding may
  come.
- **The machine in continuous integration** stays as it is until
  question 1 is answered. Until then the build keeps every proof that
  holds more than 4 GB apart from the others where memory is short.
  If the answer to question 1 is no, what to do about the machine goes
  back to the owner.

## What is not promised

- **That `inflate` is proven.** This milestone finds out whether its
  proofs can stand, and builds what they would stand on.
- **That every question is answered yes.** An answer of no on
  questions 1 or 3 changes the method.
- **Anything about the streaming model, the tables, the window or the
  fast loop.**
- **Anything about the other files,** beyond the table of question 2.
- **That the lengths of time are right.**

## Risks to the milestone itself

- **Question 3 may be larger than fifteen days.** It has three parts,
  and the first statement about executions in Milestone 1 "held five"
  surprises. The report at the end of each part is where that shows.
- **A question may have no answer within its time.** That is what the
  length of time is for.
- **Answers come from one author.** The same author wrote the spikes
  and this file, and would write the answers. The statements of the
  foundation theorems are few and short, and the owner reads each.
- **The streaming model will be specified before any proof has needed
  the state between two calls of `inflate`.** That evidence was to
  come from question 5, which is now after it. The specification may
  have to be reopened then. The owner's order stands; this is recorded
  so that it is not a surprise.

## What this changes in the plan

**The earlier order** was the streaming model, and then the first C
proof of an inflate function.

**The order now,** by the owner's decision of 2026-12-19:

1. **This milestone:** the foundations. Questions 1, 2, 3 and 7.
2. **The streaming model.** `inflate` called piece by piece, as a
   specification.
3. **The parts of the decoder:** the tables, the window and the fast
   loop. Questions 4, 5 and 6.

**Why the foundations come before the streaming model.** Its risk is
of a known kind: Milestone 2 was that kind of work. Whether any proof
against it can be carried back to the code, or fits in a machine, has
not been tested, and under the owner's rule that comes first.

**Why the streaming model comes before the parts of the decoder.** The
proposal put the parts of the decoder first. The owner chose the
middle course: the risks that could undo the method are taken first,
and the specification is in place before the proofs that will be
proven against it.

**The decisions that must come before the first C proof of an inflate
function** each get a place:

| Open decision of the README | Settled by |
|---|---|
| 1. How to stop writing each proof several times | After question 7, which says whether the proofs with a counter lead anywhere |
| 2. When to take up the transformation theorems | Now: question 3 |
| 3. What client each file gets | Question 3, which needs one for `inflate` |
| 5. What to do about structure copies | Question 3 |
| 6. The backward jumps of `inflate_fast` | Question 6, after the streaming model |

## Carried in from Milestone 2

- **The review of the specification.** On closing Milestone 2 it was
  set as due before the specification of the next milestone is fixed.
  Adopting this file, the owner moved that: it is due before the
  specification of the streaming model is fixed. None of the four
  questions here is proven against the specification of Deflate, and
  the streaming model is.
- **Whether to report the four differences,** after that review.
- **The other points of reading note Z3.**
- **The weakness of the fixed set,** to the completion of the project.

## Decisions made

All nine were decided by the owner on 2026-12-19, taken one by one.
Each was put with the choices and a recommendation. The answer is in
the owner's words.

| | Question | Decision |
|---|---|---|
| 1 | Whether the milestone is the seven questions with the streaming model after, the streaming model first, or a middle course | "Middle course." Questions 1, 2 and 3 first, then the streaming model, then questions 4, 5 and 6. The recommendation had been all seven first |
| 2 | Which questions are in the milestone, and in what order; and where question 7 goes | "Yes, 1, 2, 3, 7." |
| 3 | The length of time for each question | "Yes, set them." 2, 2, 15 and 10 days, with question 3 reported at the end of each of its three parts |
| 4 | What counts as yes for question 1 | "Yes, both." No check holds more than 5.5 GB, and the largest check does not grow when a case is added |
| 5 | Whether a patch to zlib's source is an acceptable answer when a theorem cannot be had | "Yes, by kind of patch." Acceptable where it is local and mechanical and leaves the control flow as it is. Otherwise the transformation is named as an assumption in the claim, and the question goes back to the owner |
| 6 | Whether the answers enter the record or stay spikes | "Yes, by kind." The foundation theorems and the survey enter the record. The rest stays in `spikes/` until read |
| 7 | What to do about the machine in continuous integration | "Yes, leave and tighten." It stays as it is until question 1 is answered, and the build keeps proofs over 4 GB apart from the others where memory is short |
| 8 | Whether the rule of the riskiest steps first is written into the README | "Yes, add it." Under "How we will work" |
| 9 | Whether this file is fixed before the review of the specification or after | "Yes, fix now." Fixed on 2026-12-19, and the review is due before the specification of the streaming model is fixed |

## Order of work

1. Question 1, the proof in pieces. Two days.
2. Question 2, the survey with the verifier. Two days.
3. Question 3, back to the code as compiled. Fifteen days: the jumps,
   the structure copies, one contract taken all the way, with a report
   after each.
4. Question 7, termination. Ten days.
5. The open decisions put to the owner, the retrospective, and
   closing.

The plan for the streaming model is written when this milestone
closes, and the owner's review of the specification comes before that
plan is fixed.
