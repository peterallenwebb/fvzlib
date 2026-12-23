# Spike: first steps inside inflate

Run on 2026-12-15 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

Three spikes made forms of the inflate functions that VST accepts. For
`inflate` that form is the function with its jumps removed and its
structure copies split: 5049 statements. VST's start worked on it, and no
step had been taken past the start.

The question was whether a proof can go from the start of `inflate`,
through the `switch` over the mode, through one copy of the code at
`inf_leave`, to a return.

## The answer

**Yes, in two corners where nothing is decoded.**

1. **The `switch` is not the obstacle it was feared to be.** VST takes
   it in about 20 seconds and gives one goal for each of its 33 cases.
   The 32 that are not the mode's are closed by a tactic of five lines,
   in a quarter of a second.
2. **A case can run on into the next.** VST lays the following cases out
   as code that follows, and a proof steps from one into the other.
3. **A `break` out of the `switch` goes round the loop of the function.**
   The loop was unrolled once by a rule VST has, with the state between
   the two times written out.
4. **The loops that run once are passed by one small rule,** proven
   here, with no state written down.
5. **The copy of the code at `inf_leave` goes through,** to its return.
   It has fourteen tests on the way. A second device, also with no state written
   down, joins the two branches of a test.
6. **The call of `inflateStateCheck` needed a contract,** and one is
   proven for that function as it is.

## What was built

| File | Contents | Result |
|---|---|---|
| `Steps.v` | A rule for a loop that runs once, and the tactics | The rule is proven |
| `Contracts.v` | Three contracts, and the proof for `inflateStateCheck` | Proven, in 7 seconds |
| `EndState.v` | `inflate` called at its end state | Proven, in about a minute and a half |
| `LastBlock.v` | `inflate` called after the last block of a raw stream | Proven, in about two minutes |
| `AxiomAudit.v` | What the four results rest on | The six allowed axioms, each |

The function is `f_inflate_split` of `spikes/structcopies`. It is not
copied.

## The two corners

**At the end state.** `inflate` is called when the mode is already DONE,
and there is no window.

- It answers `Z_STREAM_END`.
- It sets the data type to the bits held, and 64 more if the last block
  has been seen. Everything else is as it was.
- The proof passes the call, the checks of the two buffers, the macro
  that loads the stream, the `switch`, and the cleanup code in the case
  of DONE. 93 lines.

**After the last block of a raw stream.** The mode is TYPE, the
last-block flag is set, the stream has no check, and there is no window.
This is the state a raw stream is left in when its last block has been
decoded.

- It drops the bits beyond a whole byte, sets the mode to DONE, and
  answers `Z_STREAM_END`.
- The proof goes round the loop of the function twice.
  - The first time the mode is TYPEDO. The case aligns to a byte, sets
    the mode to CHECK, and leaves the `switch` by a `break`.
  - The second time the mode is CHECK. That case runs on into the case
    of LENGTH, and that one into the case of DONE, where the cleanup
    code returns.
- 130 lines.

**Three wrong contracts fail.** For the second corner, one that keeps
the bits and one that answers 0. For the first, one that always adds 64
to the data type. The script stops at the last step each time. They
were tried by hand and are not kept.

## What the proofs needed

- **A rule for a loop that runs once.** The macros of `inflate.c` are
  written `do { ... } while (0)`, and clightgen gives each as a loop
  that ends in a `break`. `semax_once` says such a loop does what its
  body does. The state after it is taken from the end of the body. It
  is used five times here.
- **A way to join a test.** The state after a test is taken from the
  first branch that reaches its end, and the other branch has to reach
  the same. Used seventeen times. Where both branches are live, the
  value they leave has to be written in one form: that happened twice.
- **The other cases put out of the way.** Each goal of the `switch`
  carries one fact for every case before it. Left in place, those facts
  made arithmetic run for minutes.
- **A contract for `inflateStateCheck`.** It compares the two function
  pointers of the stream with null. For that the contract has to say
  they are functions. It says so with a contract for each that can never
  be used to call them.
- **The first field of each structure owned,** so that a pointer to the
  structure may be compared with null.
- **Care with computing.** A tactic that computed on a fact with a
  variable in it did not come back. It is now kept to facts without
  one.

## Limits

- **The contracts do not keep what the two buffers hold.** They ask for
  both buffers whole, with a byte or more in each, and give them back
  with nothing said of their bytes. So a caller loses what it knew of
  them, and a call with no input left is not covered. The C reads and
  writes no byte on these two paths. "Everything else is as it was"
  is so of the C and of the fields, not of the buffers. Found by the
  review of 2026-12-23.
- **Nothing is decoded in either corner.** No byte of input is read and
  none of output is written. 29 of the 33 cases are not entered.
- **There is no window in either corner.** With one, the cleanup code
  calls `updatewindow`, which has no contract. So the second corner is
  the state after a stream that was decoded in one call with room for
  all of it, or one that wrote nothing before.
- **The proofs rest on two transformations of which nothing is proven:**
  the removal of jumps, with its side condition weakened, and the split
  of the structure copies. The function proven is not the one zlib
  compiles. `inflateStateCheck` is proven as it is.
- **The contracts are ours, and no one has read them.** They give the
  stream and the state field by field. The modes are numbers in them.
  Nothing shows that the preconditions can be met, beyond the wrong
  postconditions that were refused.
- **Two of the 23 places where a case runs on are passed,** and one of
  the 38 copies of the cleanup code, the same one in both corners.
- **The rule for a loop that runs once does not cover a body that
  returns.** Many of the macros hold a copy of the cleanup code, which
  does. None of those was passed. A later spike
  made the rule general and passed two: see
  [spikes/needbits](../needbits/README.md).
- **The loop of the function has no invariant.** It was unrolled once,
  and the state between was written by hand: 16 lines.
- **Nothing is said of termination.**
- **Each trial is slow.** One run of a proof takes a minute and a half
  to two minutes, and most changes mean a new run.
- **It adds to the full check.** Its own files take a little under four
  minutes, and it builds two other spikes once more first. The full
  check took 25 minutes with it, against 24 the time before: the rest of
  the check varies by about as much as this adds.
- **One target and one configuration.**
- **Few wrong versions were tried:** three contracts, and no wrong
  function.

## What was said beforehand

- **That the `switch` was where it was most likely to stop, slow or
  needing help case by case.** Not so. The slowness met was in closing
  the other cases the wrong way, and in a tactic of ours.
- **That the loops that run once would need a small rule, used many
  times.** So, for the plain ones: one rule, used five times.
- **That the cleanup code would go through, with long conditions.** So.
  It took the device that joins a test.
- **That it was not known whether a proof would reach the return.** It
  does, in both corners.
- **That the call would need a contract of its own.** So. It was not
  said that the contract would have to speak of function pointers.
- **Nothing was said of a second corner.** The first was found short of
  what the question asked about cases that run on, and the second was
  added for that.

## What it means

- **A proof inside `inflate` is workable with VST as it is,** on the
  form the three transformations give. The size of the function did not
  stop it: the start takes 6 seconds and a step under a second.
- **The work ahead is in the cases, and in what they call.** Each case
  that decodes will need contracts for `updatewindow`, `inflate_table`
  and `inflate_fast`, an invariant for the loop of the function, and the
  rule for a loop that runs once made to cover a body that returns.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `Steps.v` | `semax_once`, and the tactics the proofs share |
| `Contracts.v` | The contracts, and `body_inflateStateCheck` |
| `EndState.v` | `body_inflate_done` |
| `LastBlock.v` | `body_inflate_last` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/structcopies`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/inflatestep
```

It builds `spikes/structcopies` and `spikes/forwardjumps` first. Together
they take about five minutes.
