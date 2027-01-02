# Spike: a `break` at the end of a `switch`, proven to keep behaviour

Run on 2026-12-31 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

It was done in the night of 2026-12-30 while the owner was away, and is
on the branch `inflate-table-proven`. **Nothing here is text to be
trusted. The theorem's statement is the assistant's. The collaborator
reviewed the branch on 2027-01-01, rebuilt the spike, and found no flaw
in the proof or in the direction of the simulation. The owner has not
read the theorem or accepted it.** The review is
[docs/reviews/inflate-table-review.md](../../docs/reviews/inflate-table-review.md),
and what was done with it is in
[the response](../../docs/reviews/inflate-table-review-response.md).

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

   **This is one direction, and it is the one that carries safety
   back.** Under the same premise the other direction holds too, so
   the two programs have the same behaviours:
   `same_behaviours_if_ended_safe`, which the collaborator proved in the
   review. See ["What the theorem says"](#what-the-theorem-says).
3. **It changes nothing where no `switch` runs off its end:**
   `nothing_to_end` and `function_as_it_was`, in `SwitchCount.v`.
4. **zlib has 12 `switch`es, and in 9 of them the last case does not
   end by leaving,** as `InZlib.v` counts. `inflate`, `inflateBack` and
   `inflate_table` have one each. The count is of the text, and does
   not say that a run can reach the end of any of them. See
   ["Where zlib has such a `switch`"](#where-zlib-has-such-a-switch).
5. **It makes the function that the table spike proves:**
   `ended_is_the_transformation`, in `Applied.v` of
   [spikes/tableproven](../tableproven/README.md).
6. **A small whole program is taken through it:**
   `written_never_goes_wrong`, in `Join.v`. `last.c` has a `switch` of
   the shape of zlib's. VST verifies the program with that `switch`
   ended, and the theorem carries that to the program as written.
7. **It rests on nothing new, and each result is held to its own
   list.** All 58 lemmas, theorems and examples are audited. 48 are not
   about how a program runs, and are checked against the six allowed
   axioms alone: 41 rest on no axiom and 7 on the six, the two proofs
   in VST among them. 10 are about executions, and may also rest on the
   five that such results may use. See ["The audit"](#the-audit).

## What the theorem says

- **`never_goes_wrong p`:** every behaviour of `p` is one that does
  not go wrong. So `p` does not fail to start and does not get stuck.
  It may run for ever. It is the premise of CompCert's theorem about
  the code it compiles.
- **`switches_ended_behaviour`:** given that the changed program never
  goes wrong, every behaviour of the program as written is a behaviour
  of the changed program. That is an inclusion, in the direction that
  brings a property of all the changed program's behaviours back to
  the program as written.
- **`same_behaviours_if_ended_safe`:** under the same premise, a
  behaviour is one of the program as written if and only if it is one
  of the changed program. It rests on the same axioms as the theorem
  above.
- **What neither says.** Nothing about a program whose changed version
  can go wrong. Nothing about what is in memory along the way: a
  behaviour is the events and how the run ends. And the equivalence is
  of this one step. The table spike's client goes through this step
  and the split of structure copies, and its theorem there is still
  the one inclusion.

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

| Function | `switch`es | Last case does not end by leaving |
|---|---|---|
| `inflate` | 2 | 1 |
| `inflateBack` | 2 | 1 |
| `inflate_table` | 1 | 1 |
| `inflate_fast` | 0 | 0 |
| `deflateBound_z` | 1 | 1 |
| `gz_open` | 1 | 1 |
| `gz_fetch` | 1 | 0 |
| `zlibCompileFlags` | 4 | 4 |

- **The 9 are counted from the text, and are what the transformation
  changes.** They are not 9 ways a run is known to take. `leaves`
  reads only a case's last statement, so a last case whose two arms
  both leave is counted: `counted_though_it_cannot_run_off`.
- **The four of `zlibCompileFlags` cannot be reached on this target.**
  Each is a `default` for the size of a type, after cases for 2, 4 and
  8. On x86-64 Linux the four sizes are 4, 8, 8 and 8, so a case
  before the `default` is always taken. That is read from the source
  and the target; it is not proven here.
- **The one in `inflate` is its `switch` on the type of a block,** at
  line 729 of `inflate.c`. It ends with a `default` that sets the mode
  to `BAD` and runs off the end. That it is this one is read from the
  source; the count says only that there is one.
- **No file is left out of the count.** `InZlib.v` counts 8 of the 15
  files one by one, and the other 7 have no `switch`:
  `in_the_other_files`. `units.py` checks at each build that those 15
  are every file that spike translates, so a file added there is not
  left uncounted. Only the statement of an example counts a file. A
  name in a comment once did, as the second review showed; it does not
  now, and the script tries six changed copies of the count at each
  build.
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
  there: it adds no `default`, and such a value selects nothing in the
  changed program as in the one written: `still_no_case_for_it`. The
  wrong version `a-value-that-no-case-names-allowed` shows the proof
  stop.

## Wrong versions that have to stop a proof

`wrong.py` makes 10, each by one change, and each has to fail inside the
named proof with the named error.

| What is made wrong | Stops |
|---|---|
| Every case ended with a `break`, so that none runs on into the next | `end_cases_cons` |
| The last case ended with a `continue` | `end_cases_one` |
| An assignment said to end by leaving | `written_runs_off_the_end` |
| No step counted as one in which the program as written waits | `step_sim` |
| The added `break` not known to be inside a `switch` | `find_label_end` |
| The theorem without its premise that the changed program never goes wrong | `switches_ended_behaviour` |
| The same behaviours, without that premise | `same_behaviours_if_ended_safe` |
| A file with a `switch` said to have none | `in_the_other_files` |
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
- **A premise taken away shows little.** The two versions that take
  the premise from a theorem stop because the proof's text no longer
  fits the statement. That shows the proof uses the premise. It does
  not show that the theorem is false without it, and no program is
  given here for which it is.
- Each of the ten shows that one script fails. None shows that no
  other proof could be found.

## The audit

The axioms are checked in two files, in one run. The build fails unless
every lemma, theorem and example of the spike is printed in one of the
two, once, and the spike holds no other audit file.

| File | What it prints | Checked against |
|---|---|---|
| `AxiomAudit.v` | 48 results that are not about how a program runs: the transformation's lemmas, the count, and the small program's two contracts and whole verification in VST | The six allowed axioms alone |
| `ExecutionAudit.v` | 10 results about executions: the step of the simulation and the lemma about an external call under it, the two simulations, the three theorems, and the three statements about `last.c` | The six, and the five of `audit/execution-axioms.txt` |

- **Before the review both were one file, checked against the eleven.**
  A proof in VST that used one of the five would have passed. None
  did: the collaborator checked each result, and the split now holds
  them to it.
- **`tools/check_axioms.py` now refuses the proof of a contract that
  rests on one of the five,** in any directory, and tests itself on
  that at each build.
- **After the second review the check of what is printed is stricter.**
  The collaborator showed five ways it could pass with a result left
  out or counted twice: a print in an audit file that is never
  compiled, a file that only mentions another, a `Local Lemma`, a
  module inside a file, and a result printed in both files. No result
  of this spike was left out: the collaborator checked each against
  Rocq's own index. Each of the five is now refused, and is a case of
  the checker's own test.
- **What is proven is still found in the text of the files.** A proof
  that ends a `Definition` is not found that way, and is printed by
  hand where it matters.

## Limits

- **The owner has not read the theorem.** The collaborator has
  reviewed it and rebuilt the proof. That is a review of the work, and
  not the owner's acceptance of a statement to be trusted.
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
  code. Where a caller that is allowed can miss every case, that needs
  an answer of its own, such as a `default` added by a transformation
  that is proven too.
- **The count is of the text.** It says how many `switch`es the
  transformation changes, not how many a run can fall out of.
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
block has a last case that runs off the end too.

**The collaborator recommends taking it,** leaving zlib unchanged and
keeping distance codes: into `proofs/lib`, with a ledger entry, after
the owner has read the statements. A patch of one line would be a
difference from zlib's source to keep up, and would leave the same to
do in `inflate`. Leaving distances out would drop a case this already
handles.

**Whether to take it is still for the owner,** and so is the reading.
Taken into `proofs/lib` it would be a third transformation there. The
theorem would be text to be read, and it would need a ledger entry, as
[T0001](../../ledger/T0001-goto-elimination.md) and
[T0004](../../ledger/T0004-structure-copies.md) are for the other two.
The entry would say which functions are named, that the semantics is
`semantics2`, the premise, the direction of the theorem, what the
audit allows, and the order in which it is used with T0004. Where the
removal of jumps is used with it, as in `inflate`, that the three go
together has to be checked again.

## For the owner to read

Nothing here is trusted text. If it is taken up:

1. `leaves`, `end_stmt`, `end_cases` and `end_program` in
   `EndSwitch.v`, 62 lines.
2. `switches_ended_behaviour` and `switches_ended` in
   `EndSwitchSound.v`, 7 lines of statement, and
   `same_behaviours_if_ended_safe` after them, 5 lines.

## Files

| File | What it holds |
|---|---|
| `EndSwitch.v` | The transformation |
| `EndSwitchSound.v` | The simulation and the theorem |
| `SwitchCount.v` | The count of what it changes, that it changes nothing else, and two examples of what the count does not show |
| `InZlib.v`, `units.py` | The count over zlib's functions, and the check that every translated file is counted |
| `last.c`, `Join.v` | A small whole program with a `switch` of zlib's shape, and the theorem applied to it |
| `wrong.py` | The wrong versions that have to stop a proof |
| `AxiomAudit.v`, `ExecutionAudit.v` | What each result rests on: those held to the six axioms, and those about executions |

## Building

In the toolchain container, after `make check` at the top:

```
make -C spikes/switchended
```

It builds `proofs/lib` and the spike it reads, checks that the count
names every translated file, compiles the files, checks that the 10
wrong versions fail, and checks the axioms twice. Its own files take
about a minute and hold 1.2 GB.
