# Spike: a `break` at the end of a `switch`, proven to keep behaviour

Run on 2026-12-31 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

It was done in the night of 2026-12-30 while the owner was away, and is
on the branch `inflate-table-proven`. **Nothing here is text to be
trusted. The theorem's statement is the assistant's, and no one else
has read it or the proof.**

## The question

[spikes/tableproven](../tableproven/README.md) found that VST cannot
take zlib's `inflate_table` through its `switch` for distance codes.
The last case of that `switch` runs off the end with no `break`, and
VST's rule for a `switch` gives no way out of a case that does. With a
`break` added, the proof goes through.

A `break` at the end of the last case of a `switch` plainly changes
nothing. Can that be proven of CompCert's semantics, for any program,
so that no line of zlib has to change?

## The answer

**Yes.**

1. **The transformation:** `end_program which p`, in `EndSwitch.v`. In
   the functions that `which` names, the last case of a `switch` is
   given a `break` where it does not already end by leaving. Every
   other function is left as it was.
2. **The theorem:** `switches_ended_behaviour`, in `EndSwitchSound.v`.

   ```
   Theorem switches_ended_behaviour which p :
     never_goes_wrong (end_program which p) ->
     forall beh,
     program_behaves (semantics2 p) beh ->
     program_behaves (semantics2 (end_program which p)) beh.
   ```

   If the changed program never goes wrong, then whatever the program
   as written does, the changed program does. And so the program as
   written never goes wrong: `switches_ended`.
3. **It changes nothing where no `switch` runs off its end:**
   `nothing_to_end` and `function_as_it_was`, in `Count.v`.
4. **zlib has 12 `switch`es, and 9 of them run off the end,** as
   `InZlib.v` counts. `inflate`, `inflateBack` and `inflate_table` have
   one each.
5. **It makes the function that the table spike proves:**
   `ended_is_the_transformation`, in `Applied.v` of
   [spikes/tableproven](../tableproven/README.md).
6. **A small whole program is taken through it:**
   `written_never_goes_wrong`, in `Join.v`. `last.c` has a `switch` of
   the shape of zlib's. VST verifies the program with that `switch`
   ended, and the theorem carries that to the program as written.
7. **It rests on nothing new.** 36 results are audited: 25 on no
   axiom, and 11 on the six allowed axioms and the five that results
   about executions may use.

## The transformation

- **What ends by leaving:** `leaves`. A statement whose last statement
  is a `break`, a `return`, a `continue` or a jump. It is read off the
  text. It answers no for a statement that always leaves in a way it
  does not see, such as an `if` whose two arms both return, and such a
  case is given a `break` that is never reached.
- **What is changed:** the last case of each `switch` in a named
  function, where `leaves` answers no. The case becomes the case and
  then a `break`.
- **What is not:** every other case, every `switch` whose last case
  leaves, and a `switch` with no case.

## Where zlib has such a `switch`

`InZlib.v` counts over zlib as
[spikes/forwardjumps](../forwardjumps/README.md) translates it. For
each function with a `switch`: how many it has, and how many have a
last case that does not end by leaving.

| Function | `switch`es | Run off the end |
|---|---|---|
| `inflate` | 2 | 1 |
| `inflateBack` | 2 | 1 |
| `inflate_table` | 1 | 1 |
| `inflate_fast` | 0 | 0 |
| `deflateBound_z` | 1 | 1 |
| `gz_open` | 1 | 1 |
| `gz_fetch` | 1 | 0 |
| `zlibCompileFlags` | 4 | 4 |

- **The one in `inflate` is its `switch` on the type of a block,** at
  line 729 of `inflate.c`. It ends with a `default` that sets the mode
  to `BAD` and runs off the end. That it is this one is read from the
  source; the count says only that there is one.
- **No proof of that part of `inflate` has been tried here.**

## How the proof is made

It has the shape of the two transformations in `proofs/lib`, the
removal of jumps and the split of structure copies.

- **The changed program takes the lead.** Each of its steps is one
  step of the program as written, or is one of the steps that the added
  `break` costs. In those the program as written waits, and a measure
  goes down, so it cannot wait for ever: `step_sim`.
- **The steps in which it waits are of four kinds.** Entering the
  sequence that the added `break` ends; leaving the case's last
  statement with the `break` still to run; a `break` inside the last
  case, which passes over the added one; and a `continue` there, which
  does the same.
- **CompCert turns the simulation round.** The changed program is
  receptive and the program as written is determinate, by
  `ClightDeterminate.v` of `proofs/lib`. So what the program as written
  does, the changed program does, where it does not go wrong.
- **A function not named is related to itself.** The relation carries
  a flag that says which kind of function is running.

## The small program

`last.c` is ours and not zlib's. Its function `choose` has two cases
that end with a `break` and a last case that does not, as the `switch`
of `inflate_table` has.

- **VST cannot take `choose` as written.** The wrong version
  `the-function-as-written-given-to-vst` gives it to the proof, which
  stops in the last case.
- **With the `switch` ended it is verified,** and so is `main`, which
  calls it once for each case: `ended_verified`. `main` has no
  `switch` and is left as it was: `main_as_it_was`.
- **So the program as written never goes wrong,** and whatever it does
  the program with the `break` does: `written_never_goes_wrong`,
  `written_behaves_as_ended`. Both are under the two hypotheses about
  external calls that `proofs/lib/Soundness.v` takes.
- **The contract of `choose` asks for a value that a case names.** For
  any other value the `switch` is left with no case run, and VST's rule
  gives no way out of that either. The transformation does not help
  there: it adds no `default`. The wrong version
  `a-value-that-no-case-names-allowed` shows the proof stop.

## Wrong versions that have to stop a proof

`wrong.py` makes 8, each by one change, and each has to fail inside the
named proof with the named error.

| What is made wrong | Stops |
|---|---|
| Every case ended with a `break`, so that none runs on into the next | `end_cases_cons` |
| The last case ended with a `continue` | `end_cases_one` |
| An assignment said to end by leaving | `written_runs_off_the_end` |
| No step counted as one in which the program as written waits | `step_sim` |
| The added `break` not known to be inside a `switch` | `find_label_end` |
| The theorem without its premise that the changed program never goes wrong | `switches_ended_behaviour` |
| The small program's function as written, given to VST | `body_choose` |
| A value that no case names, allowed in the small program's contract | `body_choose` |

**What that shows and does not.**

- The first two stop at the first lemma that says what the
  transformation does to the cases, which is early. They show that the
  proof is of this transformation, and not that a simulation was looked
  for and not found.
- The third does not stop the theorem's proof, and should not. A case
  that is given no `break` is as it was, so the theorem holds whatever
  `leaves` answers. What it stops is the small program: the last case
  of `choose` is such an assignment, gets no `break`, and VST cannot
  take it.

## Limits

- **No one but the assistant has read the theorem or the proof.**
- **It is in a spike.** It is not in `proofs/lib`, has no ledger entry,
  and no claim stands on it.
- **The whole programs taken through it are small and ours.** One is
  here. The other is in the table spike: `inftrees.c` with a `main`
  after it that asks for a distance table. No program with `inflate`
  in it is taken through.
- **The theorem has a premise:** that the changed program never goes
  wrong. That is what a proof in VST of the whole changed program
  gives.
- **A `switch` with no `default`, taken for a value that no case
  names, is not helped.** VST's rule gives no way out there either, and
  the transformation adds no `default`. A contract has to rule such
  values out, as the table spike's does by naming the three kinds of
  code.
- **Every `switch` of a named function that runs off its end is
  changed,** and not one chosen among them.
- **The count is of the default build,** as
  [spikes/forwardjumps](../forwardjumps/README.md) translates it.
- **It is about Clight as `clightgen` gives it,** with CompCert's
  `semantics2`, as the other two are.

## What it means

**The `switch` of `inflate_table` need not cost a patch.** Of the three
ways the table spike left open, the first works: a transformation,
proven, that changes no line of zlib.

**The same will be met in `inflate`.** Its `switch` on the type of a
block runs off the end too, and so do most of zlib's.

**Whether to take it is for the owner.** Taken into `proofs/lib` it
would be a third transformation there. The theorem would be text to be
read, and it would need a ledger entry, as
[T0001](../../ledger/T0001-goto-elimination.md) and
[T0004](../../ledger/T0004-structure-copies.md) are for the other two.

## For the owner to read

Nothing here is trusted text. If it is taken up:

1. `leaves`, `end_stmt`, `end_cases` and `end_program` in
   `EndSwitch.v`, 62 lines.
2. `switches_ended_behaviour` and `switches_ended` in
   `EndSwitchSound.v`, 7 lines of statement.

## Files

| File | What it holds |
|---|---|
| `EndSwitch.v` | The transformation |
| `EndSwitchSound.v` | The simulation and the theorem |
| `Count.v` | The count of what it changes, and that it changes nothing else |
| `InZlib.v` | The count over zlib's functions |
| `last.c`, `Join.v` | A small whole program with a `switch` of zlib's shape, and the theorem applied to it |
| `wrong.py` | The wrong versions that have to stop a proof |
| `AxiomAudit.v` | What each result rests on |

## Building

In the toolchain container, after `make check` at the top:

```
make -C spikes/switchended
```

It builds `proofs/lib` and the spike it reads, compiles the files,
checks that the 8 wrong versions fail, and checks the axioms. Its own
files take under a minute and hold 1.2 GB.
