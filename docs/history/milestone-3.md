# Milestone 3: the record, day by day

Milestone 3 is the foundations of the proofs of `inflate`. Its
specification is [docs/design/milestone-3.md](../design/milestone-3.md).
It was proposed and adopted on 2026-12-19. How it came to be proposed,
and the nine decisions made with it, are in
[the record of Milestone 2](milestone-2.md) under that day.

Each entry is written on the day it describes. Read it as a record of what
was known on that day. For the present state see the
[README](../../README.md#milestone-3-the-foundations-of-the-proofs-of-inflate).

The questions the entries refer to by number are in the specification.

## 2026-12-19

- **The tightened build rule had its first run where memory is short.**
  The run in continuous integration on the commit that adopted the
  milestone passed in 74 minutes, against 90 for the run before. The
  five large proofs were built one at a time, in the order the Makefile
  gives. It had been said beforehand that the run would be slower, and
  it was faster. One run does not separate that from the variation
  between machines.
- **Question 1 was begun, and has an answer of yes.** The question is
  whether the proof of a function as large as `inflate` can be checked
  in pieces. It was given two days and took one. The work is
  [spikes/pieces](../../spikes/pieces/README.md).
  - **What was said beforehand.** A yes on the first criterion, less
    sure of the second, and about two in three that both hold.
    Difficulty was expected in three places: saying a case as a lemma,
    cases that fall through, and the check that joins the pieces, which
    still handles the whole function and might hold as much as the
    proof does now.
  - **What was built.** The cases of the `switch` over the mode and the
    cleanup code are taken out of the function by Rocq. Eleven lemmas
    are proven for nine cases, and one for the cleanup code, each in a
    check of its own. The contract of `spikes/storedblocks` is proven
    again from them.
  - **The first criterion is met.** No check holds more than 2.4 GB,
    against 5.5 GB. The lemmas for the cases hold under 1 GB each and
    take from 3 to 16 seconds. The cleanup code holds 2.2 GB and takes
    232 seconds. The contract as one proof holds 9.7 GB.
  - **The second criterion is met, and not as first built.** A
    contract for lengths that do not agree was proven from the same
    pieces and one new lemma, and the largest check stayed the same.
    But a proof that joins the pieces with the places of the loop
    inside it grows with them: 1.6 GB with one place, 2.0 GB with
    five, and 2.4 GB with its `Qed`. So each place of the loop was made
    a lemma about the whole body of the loop. Then the joining proof
    holds 1450 MB with one place and 1455 MB with five, and 1.6 GB with
    its `Qed`.
  - **The error path was added as a second contract, not into the
    first proof.** The stream of the first contract has no block with
    wrong lengths. The second contract is less general than that of
    `spikes/badlengths`: `flush` is `Z_FINISH` and there is no wrapper.
    Whether this is what the criterion asked is for the owner to say.
  - **Ten wrong versions fail.** Two contracts, three lemmas with a
    wrong statement, three with a wrong step, one false fact about
    which case runs into which, and one joining proof given the wrong
    lemma. They were tried by hand and are not kept.
  - **What was so of what was said.** The first criterion: so. The
    second: so, after the change above. Saying a case as a lemma: half
    so, with one stop on the form of the function's body. Cases that
    fall through: not so, the fact is proven by computing. The joining
    check holding as much as the whole proof: not so.
  - **What cost the most time was not foreseen.** A proof that tried
    each of eight lemmas until one fitted ran for over two hours before
    it was stopped by hand: where a lemma does not fit, Rocq compares
    the two statements at length. Every use now names its lemma. A
    joining proof given the wrong place lemma was then tried on
    purpose, and failed in 94 seconds.
- **Three things were added that the question did not ask for.**
  - **The place lemmas,** as said above. Without them the answer to the
    second criterion would have rested on two joining proofs of
    different contracts.
  - **`tools/compile_each.py`** compiles the files of a directory one
    at a time and prints the seconds and the memory of each. The spike
    is built with it, and fails if a file holds more than 5500 MB.
  - **The joining proof with the places inside** is kept beside the one
    that names its place lemmas, for the comparison. It takes about two
    minutes of the full check.
- **The build.** `pieces` is named in `SPIKES`. It is not among the
  large ones: it holds 2.4 GB at most. It reads `spikes/storedblocks`
  and `spikes/badlengths`, so it is built after both, and takes about
  twelve minutes.
- **Limits.**
  - **Nine cases of 33, and the easy ones,** when the answer was
    reported. The cases done had at most 240 statements, and the
    largest not tried 671. Two paths through that one were tried later
    the same day, as said below.
  - **The pieces fix much:** `flush` as `Z_FINISH`, no wrapper, no
    window. The cleanup lemma is for two modes and goes through the
    code once for each of eight paths. With more left free there are
    more paths.
  - **With `Qed`, a joining proof was measured at one size only.**
  - **The code before the loop is not a piece.** Each joining proof
    goes through it.
  - **It rests on the assumed contract for `memcpy` and on the two
    transformations,** of which nothing is proven.
  - **No one has read the contracts.** By the owner's decision the work
    stays in `spikes/` until they have been read.
  - **The measurements are of one machine on one day.**
- **The answer was reported, and the largest case was tried the same
  day.** It was put to the owner that the two criteria are met as
  worded, that the yes rests on nine easy cases, and that the largest
  case be tried before the question is judged answered. The owner said
  to start.
  - **What was said beforehand.** That it fits, at under 2 GB if the
    cost grows as over the cases done. That the path where the input
    runs out would show what is held with a piece of that size in the
    goal. That it may stop at the state in that mode, which no spike
    had described.
  - **What was built.** The case that reads the code lengths, of 671
    statements, is taken out of the function. A lemma is proven for
    each of two paths through it, and one for the cleanup code in that
    mode.
  - **What was found.** Where no input is left the function returns
    `Z_BUF_ERROR`: 25 seconds and 1.1 GB. Where the last length is
    read and there is no end-of-block code, the case ends by a `break`
    with the mode BAD: 53 seconds and 1.5 GB. The cleanup lemma takes
    57 seconds and holds 1.5 GB.
  - **The path named beforehand measures little.** It leaves the loop
    at the first read, and the rest of the case is dropped at the first
    step. The second path was added for that reason, without being
    asked for. It goes once through the body of the loop and through
    the code after it to the first error exit.
  - **Nine wrong versions fail,** the slowest after 69 seconds. One is
    false only where the length stored is at place 256.
  - **What was so of what was said.** That it fits: so, for two paths.
    What the first path would show: half so. The stop at the state:
    not so. It stopped six times, each small, and the two lemmas were
    proven in under an hour.
  - **Limits.** Two paths, not the case. Neither goes through a repeat
    code, another turn of the loop, or the calls that build the tables.
    What a proof of the whole case holds is not known. The lemmas are
    used in no contract, and nothing shows that a call can meet their
    preconditions. The table is any table.
  - **The build.** The spike now has 27 checks and takes about fifteen
    minutes of the full check, which takes 55 here. No check holds more
    than 2.4 GB.
- **Whether question 1 is answered is the owner's to say.** Three
  things wait on that: whether the error path as a second contract is
  what the second criterion asked, what is done about the machine in
  continuous integration, and the reading of the contracts.
- **Questions 2, 3 and 7 are not begun.**
