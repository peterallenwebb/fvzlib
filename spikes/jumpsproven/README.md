# Spike: the removal of forward jumps, proven

Run on 2026-12-21 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

This is part one of question 3 of
[Milestone 3](../../docs/design/milestone-3.md). It was given five days
and was done the day it was begun.

The theorem itself is not here. It is a foundation, and is in
[proofs/lib](../../proofs/lib/README.md): `Jumps.v`, `JumpsSound.v` and
`ClightDeterminate.v`. Its ledger entry is
[T0001](../../ledger/T0001-goto-elimination.md). This directory holds
what was done with it.

## The question

`inflate` and `inflateBack` leave their main loop by `goto`. VST has no
rule for one. Every contract the spikes prove for `inflate` is about a
function made from it by a removal of jumps, of which nothing was
proven. T0001 stated what was owed in prose, for a check that refuses
`inflate`.

Part one asked for T0001 stated in Rocq, with a condition that covers
`inflate`, and proven: the function without jumps behaves as the
original.

## The answer

**Yes. The theorem is proven, for a removal that checks two things more
than the one the spikes used, and `inflate` passes them.**

1. **If the program without jumps never goes wrong, the program as
   written never goes wrong.** `jumps_removed`. And whatever the program
   as written does, the other does: `jumps_removed_behaviour`. Both are
   about any program, in CompCert's semantics of Clight.
2. **It joins to VST.** `jump.c` is a small whole program, two of whose
   functions leave a loop by a jump. The program without the jumps is
   verified in VST, and so never goes wrong. By the theorem the program
   as clightgen translates it, jumps and all, never goes wrong:
   `written_never_goes_wrong`, in `Join.v`.
3. **The removal that is proven gives the functions the spikes use.**
   For `inflate` it computes `f_inflate_leave` of
   [spikes/forwardjumps](../forwardjumps/README.md), which every later
   spike starts from. For `inflateBack` likewise. `Real.v`.
4. **The check that was "an argument and not a proof" is enough.** The
   code at the label may hold a `break` or a `continue` that a loop of
   its own takes. It was weakened to that on 2026-12-15 so that
   `inflate` would pass.
5. **Two checks were added.** The proof could not be had without them.
   Neither changes what the removal computes, and `inflate` and
   `inflateBack` pass both.

**No program with `inflate` in it has been taken through the theorem.**
That is part three. And the functions the spikes prove contracts for
have also had their structure copies split, which is part two.

## The two checks that were added

- **The label is the first of its name.** The removal looks for the
  label on the sequence that is the function's body. A jump in Clight
  goes to the first label of that name anywhere in the body. If a
  statement before the label had a label of the same name inside it, the
  jump would go there, and the removal would put in a copy of other
  code. C does not allow two labels of one name in a function, so no
  function clightgen gives can fail this. The theorem is about any
  Clight, and has to ask.
- **No jump is left.** So every jump of the function went to the one
  label. A function with a jump to a second label is refused. The
  theorem could be made to cover it and is not: VST could not prove the
  function afterwards in any case.

These were found by reading the removal against CompCert's `find_label`
before the proof was begun, and the proof then needed both. They are a
gap in the project's own removal, not in zlib.

## How the proof goes

- **A simulation.** The program as written follows each step of the
  program without jumps. Where that runs a copy of the code at the
  label, the program as written first jumps to the label, and then runs
  the code there.
- **The two then differ in what waits.** In the program as written, what
  waits after the code at the label is the end of the function. In the
  other it is the rest of the loop the copy was put in. The proof keeps,
  for the statement now running, whether it can come to its end, be left
  by a `break`, or be left by a `continue`. The two programs may differ
  in what waits only where it can do none of the three. The code at the
  label is such code: that is what the checks `closed` and
  `always_returns` give.
- **The direction.** The simulation goes from the program without jumps
  to the program as written. What is wanted goes the other way. CompCert
  turns one into the other where the first program is receptive and the
  second determinate. It proves Clight receptive, for the other of its
  two semantics, and does not prove it determinate.
  `ClightDeterminate.v` proves both.

## What was tried against it

**Ten wrong versions of the removal, each compiled against the proof.**
Nine fail, each at the place that needs what was taken away. One passes.

| | What was changed | The proof |
|---|---|---|
| W1 | No check that the code at the label is `closed` | Fails: the body is not shown to match |
| W2 | No check that it returns on every path | Fails: nothing shows the code cannot come to its end |
| W3 | No check that the label is the first of its name | Fails: nothing shows where a jump goes |
| W4 | No check that no jump is left | Fails: a jump to another label has no match |
| W5 | `closed` allows a `break` that leaves | Fails, in `closed_stays` |
| W6 | `closed` allows a `continue` in the second part of a loop | **Passes** |
| W7 | A loop counts as returning | Fails, in `returns_no_end` |
| W8 | `closed` allows a jump | Fails, in `closed_match` |
| W9 | `closed` allows a `continue` that leaves | Fails, in `closed_stays` |
| W10 | A `switch` counts as returning | Fails, in `returns_no_end` |

- **W6 shows a check that is stricter than it need be.** Clight has no
  step for a `continue` in the second part of a loop. Both programs are
  stuck there alike, so the theorem holds without the check. It is kept:
  the removal then accepts no more than the one the spikes used.
- **W1 to W4 at first failed for a reason of no weight.** The proof took
  the four checks apart by naming all four, so it failed as soon as one
  was missing, before any use of it. That line was rewritten to take
  apart whatever checks there are, and the four were run again. The
  table is the second run.
- **The wrong versions are not kept.** Each is one change to `Jumps.v`.

**Four functions that the removal must refuse, in `Wrong.v`.** Each is
written by hand as Clight, fails one check and passes the other three,
and is refused. What would go wrong with each is said there in words. No
function there is run, and no pair of programs is shown to behave
differently.

## What was said beforehand

Said to the owner before the work began, on 2026-12-21.

- **That the answer would be yes, with conditions somewhat stricter
  than the removal checked.** So. Two checks were added.
- **That the direction would be the most unclear point,** and that
  CompCert's way from one direction to the other needs Clight to be
  determinate, which had not been looked up. So: CompCert does not prove
  it. Not so that it was hard: the proof of it is 197 lines and was
  done first, in a few tries.
- **That the code at the label, run somewhere else, would be hard.**
  Less than expected. Once the proof kept the three ways a statement can
  be left, each step of Clight was a line or two.
- **That the removal checked too little,** for a second label of the
  same name. So, and a second gap of the same kind was found: a jump to
  another label.
- **That the theorem would be about programs, as the theorem for guards
  is, and that its 888 lines were the pattern.** So. The three files are
  1574 lines.
- **That it might stop at the direction, if it could not be had without
  assuming something.** It did not stop. The direction is had with no
  new axiom.

## Limits

- **No program that has `inflate` in it is taken through the theorem.**
  `inflate.c` has no `main`, and the theorem is about a whole program.
  What is shown for `inflate` is that the removal applies to it, and to
  the whole of `inflate.c` as a list of definitions.
- **The functions with contracts are one more transformation away.**
  The spikes prove contracts for `inflate` with its jumps removed and
  its structure copies split. Nothing is proven of the split. (Since
  then: it was proven on 2026-12-22, under a premise about memory. See
  [spikes/copiesproven](../copiesproven/README.md). And one small
  client of `inflate` was taken through both theorems that day: see
  [spikes/inflateclient](../inflateclient/README.md).)
- **One small program.** `jump.c` is ours. Its two functions have the
  label in the two places the removal tells apart: with a statement
  after it, as in `inflate` and `inflateBack`, and last.
- **The statement about `jump.c` is that it does not get stuck,** and
  that it behaves as the program without jumps. The values it computes
  are not in it. It holds under the two hypotheses about external calls
  that `proofs/lib/Soundness.v` takes.
- **The converse is not stated.** That every behaviour of the program
  without jumps that is not a wrong one is a behaviour of the program as
  written. It was proven and taken out again: CompCert's theorem for it
  rests on an axiom of choice that the audit does not allow.
- **Backward jumps are not covered.** `inflate_fast` is refused.
- **The owner has not read the statement.** The theorem is a foundation,
  and its statement is to be read by the owner.
- **One target and one configuration.** The theorem is about Clight and
  does not depend on either. What is computed for `inflate` is for the
  flags of `proofs/zlib.mk`.

## Files

| File | What it holds |
|---|---|
| `jump.c` | The small program: `count_down` and `meet`, each with a jump out of a loop, and a `main` that calls each twice |
| `Join.v` | The program without jumps, shown to be what the removal computes; a contract and a proof for each of its three functions; the whole of it verified; and the two theorems about the program as written |
| `Real.v` | `inflate` and `inflateBack` held to the four checks; the functions the proven removal computes for them; `inflate_fast` refused |
| `Wrong.v` | A function the removal accepts and four it must refuse |
| `AxiomAudit.v` | 25 results with what each rests on |

## Building

```
make -C spikes/jumpsproven
```

It needs the pinned toolchain, including VST, and the patched zlib
tree. It builds `proofs/lib` and `spikes/forwardjumps` first. The four
files take under a minute together.

**What it rests on.** The results about executions rest on the six
axioms of `audit/allowed-axioms.txt` and the five of
`audit/execution-axioms.txt`. The theorem itself uses four of the six
and two of the five, and not VST.
