# Spike: the proof of `inflate`, checked in pieces

Run on 2026-12-19 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

This is question 1 of
[Milestone 3](../../docs/design/milestone-3.md). It was given two days
and took one. The largest case of the `switch` was tried later the same
day, after the answer had been reported: see
[The largest case](#the-largest-case).

(Since then: thirteen files of this spike are copied, with a second
share for the state, into [spikes/initclient](../initclient/README.md),
where `inflate` is proven from them for a contract that also starts
from the mode `HEAD`. The contract proven here is a case of that one.
Both are checked.)

## The question

`spikes/storedblocks` proves a contract for `inflate` over five easy
cases of its `switch`. The check takes about seven minutes and holds
9.7 GB. The function has 33 cases, and most are harder. A proof of the
whole function as one check does not fit a machine.

The question was whether the proof can be checked in pieces: a lemma
for each case of the `switch` and one for the cleanup code, each
checked alone, and the contract proven from them.

**What counts as yes was set by the owner beforehand.** Both of two
things.

1. No one check holds more than 5.5 GB.
2. The largest check does not grow when a case is added: the error
   path of `spikes/badlengths` is added in pieces, and the measurement
   is made again.

## The answer

**Yes to both. The second holds only where each place of the loop is a
lemma too.**

1. **No check holds more than 2.4 GB.** There are 27 checks. The
   largest piece is the cleanup code, at 2.2 GB. The lemmas for the
   nine easy cases hold under 1 GB each.
2. **The contract of `spikes/storedblocks` is proven again from the
   pieces,** by a check of 69 seconds and 1.6 GB. As one proof it takes
   445 seconds and 9.7 GB.
3. **With the error path added, the largest check is the same.** A
   contract for lengths that do not agree is proven from the same
   pieces and one new lemma. Its new checks hold 0.6 to 1.4 GB.
4. **A proof that joins the pieces grows with the places it joins,
   unless each place is a lemma.** With the places of the loop inside
   the joining proof, one place holds 1.6 GB and five hold 2.0 GB, and
   2.4 GB with its `Qed`. With each place a lemma, one place holds
   1450 MB and five hold 1455 MB, and 1.6 GB with its `Qed`.
5. **Two paths through the largest case fit.** The case that reads the
   code lengths has 671 statements, almost three times the largest of
   the nine. A lemma for each of two paths through it is checked in
   25 and 53 seconds, and holds 1.1 GB and 1.5 GB. They are two
   paths, not the case.

**The error path was added as a second contract, not into the first
proof.** The stream of the first contract has no block with wrong
lengths, so that proof never passes the error path. On 2026-12-20 the
owner accepted that: the second criterion is met by the owner's word.

**It rests, as before, on a contract for `memcpy` that is assumed,** and
on two transformations of which nothing is proven.

## What each check cost

From one build of this directory alone, on a machine with 16 processors
and 61 GB. `make` prints these lines.

| Check | Contents | Seconds | MB at most |
|---|---|---|---|
| `Pieces` | The cases and the cleanup code, taken out of the function | 2 | 516 |
| `State` | The state at a case, and the rules for using a piece | 1 | 616 |
| `CaseType` | Case TYPE | 3 | 636 |
| `CaseTypedo` | Case TYPEDO: a stored header read, and the last block done | 14 | 954 |
| `CaseStored` | Case STORED, lengths that agree | 14 | 919 |
| `CaseStoredBad` | Case STORED, lengths that do not agree | 16 | 924 |
| `CaseCopy` | Cases COPY_ and COPY | 11 | 906 |
| `CaseCheck` | Cases CHECK and LENGTH | 6 | 715 |
| `Cleanup` | The cleanup code, on eight paths | 232 | 2182 |
| `JoinInside` | Stored blocks: the places inside the joining proof | 125 | 2353 |
| `BlocksInv` | Stored blocks: the invariant by place | 1 | 615 |
| `BlocksPlace0` to `BlocksPlace4` | Stored blocks: once round the loop from each place | 6 to 10 | 702 to 813 |
| `JoinBlocks` | Stored blocks: the proof that names the five | 69 | 1622 |
| `WrongSpec` | Wrong lengths: the contract and the invariant | 1 | 617 |
| `WrongPlace0` to `WrongPlace2` | Wrong lengths: once round the loop from each place | 5 | 684 to 687 |
| `JoinWrong` | Wrong lengths: the proof that names the three | 81 | 1411 |
| `Largest` | The largest case, taken out of the function | 0 | 481 |
| `CleanupShort` | The cleanup code where the input has run out, on two paths | 57 | 1522 |
| `CodelensState` | The largest case: what it reads of the state | 4 | 682 |
| `CodelensNoInput` | The largest case: no input is left | 25 | 1112 |
| `CodelensNoEnd` | The largest case: the last code length, and no end-of-block code | 53 | 1514 |

The first 22 rows are from the build before the largest case was
added, which took 730 seconds with its check of the axioms. The last
five are from a build of all 27 later the same day. In the full check
the 27 and the check of the axioms take 879 seconds, one after another.
A file that holds more than 5500 MB fails the build.

**How a joining proof grows.** These were measured by hand on versions
with places left out, which are not kept. Only the last row is printed
by the build.

| Stored blocks | Places inside, MB | Each place a lemma, MB |
|---|---|---|
| The code before the loop only | 1201 | 1201 |
| With one place | 1629 to 1655 | 1450 |
| With three places | not measured | 1450 |
| With five places | 2018 | 1455 |
| With five places and `Qed` | 2353 | 1622 |

For the second contract: 1309 MB for the code before the loop, 1364 MB
with its three place lemmas, 1411 MB with `Qed`. With the places
inside, measured by hand, it held 1775 MB with `Qed`.

## How a piece is made

**A piece is a statement that Rocq takes out of the function.** No
statement is copied by hand.

- `Pieces.v` computes the cases of the `switch` over the mode from the
  body of `f_inflate_split`, and gives nine of them names. The cleanup
  code is what is left of the case DONE after it sets the answer.
- A fact for each case says what runs when the mode is that case: the
  case, then the cases after it. A case that does not end by a `break`
  or a `return` runs on into the next. Each fact is proven by
  computing.

**A lemma about a piece says how the piece can end.** There are four
ways: by running on, by a `break`, by a `continue`, by a `return`. The
lemma gives the state for each, and "never" for those the case does not
take.

- The state is one definition, `loop_at`: what the variables of
  `inflate` hold and what memory is owned. What does not change on
  these paths is fixed, and what does is an argument.
- The lemma is proven in the context of the whole function, so it can
  be used inside a proof about the function.

**A piece is used by one rule.** `use_piece` takes the lemma for a
case and the code that follows the case. The state before has to give
the lemma's. Each way of ending has to give what is asked there.

**The `switch` is taken by a rule of its own.** VST's tactic for a
`switch` makes a goal for each of the 33 cases, and each carries the
rest of the function. `switch_runs` takes the one case the mode names.

**A place of the loop is a lemma about the whole body of the loop.**
From the state of the invariant at one place, once round the loop ends
in the invariant again, or returns what the contract says. The joining
proof goes through the code before the loop, gives the loop its
invariant, and names a lemma for each place.

## The two contracts

**Stored blocks.** The contract of `spikes/storedblocks`, as it is
there, proven twice: with the places inside the joining proof
(`JoinInside.v`) and with each place a lemma (`JoinBlocks.v`).

**Wrong lengths.** New here, and less general than the contract of
`spikes/badlengths`.

- **Before.** The input is the header byte of a stored block, last or
  not, four bytes whose two numbers do not add up to 65535, and any
  bytes after. The mode is TYPE, no bits are held, there is no window
  and no wrapper. The argument `flush` is `Z_FINISH`.
- **After.** The function answers `Z_DATA_ERROR`. Five bytes are
  counted as read and none as written. The mode is BAD, the message is
  the program's string, and the bit buffer holds the 32 bits of the
  two numbers.
- **What is less general.** In `spikes/badlengths` the arguments
  `flush` and `wrap` are any values. Here they are `Z_FINISH` and 0,
  because the pieces fix them. Two things more, found by the review of
  2026-12-23: the bytes after the five are integers here, where there
  they are any values, defined or not; and the state's field `length`
  is asked for here and given back with nothing said of it, where
  there it is left with the caller.

It uses the lemma for the case TYPEDO and the lemma for the cleanup
code as the first contract does. Only the lemma for the case STORED is
new, and it shares its first half with the other lemma for that case
by copying.

## The largest case

**Tried after the answer was reported, at the owner's word.** The yes
above rested on nine easy cases. The largest case not tried had 671
statements against 240, and what one check holds for it was not known.

**The case.** It is the case of mode 16198, CODELENS. It reads the code
lengths of a block with its own codes, in a loop, and then builds the
two tables by calls to `inflate_table`. `Largest.v` takes it out of the
function as the nine were taken, and proves by computing that it runs
on into the next case, and that the first copy of the cleanup code in
it is the same statement as the others.

**The state.** `CodelensState.v` adds to `loop_at` what the case reads:
how many lengths are read, how many there are, the table that decodes
them, the lengths read so far. The table is any table of the right
type, somewhere in memory.

**Two lemmas, each for one path.**

- **No input is left** (`CodelensNoInput.v`). A length is still to be
  read. The entry of the table for the bits held asks for more bits
  than are held, and there is no input. The function returns
  `Z_BUF_ERROR`, with the mode as it was and the local copies written
  back. The lemma uses a lemma for the cleanup code in this mode
  (`CleanupShort.v`), at the copy inside the case, by the same rule as
  the others.
- **The last length, and no end-of-block code**
  (`CodelensNoEnd.v`). One length is still to be read. The bits held
  are enough for the entry, and the entry is a length below 16. The
  case drops the entry's bits and stores the length, and the loop
  ends. The length at place 256 is 0, so the case stores the message,
  sets the mode to BAD, and ends by a `break`.

**What each goes through.** The first leaves the loop at the first
read: the rest of the case is dropped at the first step and never gone
through. So it measures little more than holding the piece. The second
was added for that reason. It goes through the body of the loop once,
with the three branches for the repeat codes in the goal until the test
that passes them by, then through the loop's test again, and through
the code after the loop to its first error exit.

| | Statements | Seconds | MB at most |
|---|---|---|---|
| The largest of the nine cases, two lemmas (`CaseTypedo`) | 240 | 14 | 954 |
| The largest case, no input left | 671 | 25 | 1112 |
| The largest case, the last length | 671 | 53 | 1514 |
| The cleanup code in this mode, two paths | 94 | 57 | 1522 |

**They are used in no contract.** No proof here reaches this case: the
two cases before it, TABLE and LENLENS, are not done. So nothing shows
that a call can meet the precondition of either lemma.

## Nineteen wrong versions fail

Ten for the two contracts and their pieces, and nine for the largest
case. They are not kept.

**For the largest case.** Each was compiled with a limit of fifteen
minutes. All nine failed, the slowest after 69 seconds.

- A lemma that the function answers 0 where no input is left: what the
  cleanup lemma returns is not what is claimed.
- A lemma that the function leaves where the bits held are enough for
  the entry: the branch that leaves cannot be taken.
- A lemma that the mode is left as it was after the last length:
  it cannot be closed.
- A lemma given that the length at place 256 was 0 before the store,
  not after it: the read of that place cannot be decided. This one is
  false only where the length stored is at place 256.
- A lemma that the entry's bits are not dropped: it cannot be closed.
- A lemma that the loop ends where another length is still to be read:
  the branch that ends it cannot be taken.
- A cleanup lemma that answers -3: it cannot be closed.
- A fact that the case runs on into another than the next: computing
  does not give it.
- A fact that the copy of the cleanup code is the whole case DONE:
  computing does not give it.

**For the two contracts and their pieces.** They were tried by hand.

- A contract that answers `Z_BUF_ERROR`: the joining proof stops at its
  last step, where what the place lemma returns is to be the
  contract's.
- A contract that counts four bytes as read: the lemma for the last
  place cannot be closed.
- A place lemma that takes the `switch` to the case STORED while the
  mode is TYPEDO: it stops there.
- A place lemma that uses the lemma for the case TYPEDO on the case
  STORED: the lemma is about another statement and does not apply.
- A lemma for the case STORED that says the mode is set to DONE: it
  cannot be closed.
- A cleanup lemma that says the function returns 0 where the answer
  was 1: it cannot be closed.
- A fact that the case TYPE runs on into the case STORED: computing
  does not give it.
- A place lemma that uses the lemma for lengths that agree, given that
  they do not: it is refused.
- A joining proof that gives one place the lemma for another: the
  lemma does not apply. It failed in 94 seconds.
- A place lemma that says the loop is next at a place it does not
  reach: it stops where the state is to be the invariant's.

None of the nineteen was only weaker than the right version.

## What stood in the way

**It stopped more than twenty times. One stop took over two hours, and
the rest were small.**

- **A wrong lemma tried before the right one ran for over two hours.**
  The proof that joins the eight cleanup lemmas tried each in turn
  until one fitted. Where a lemma does not fit, Rocq unfolds both
  statements and compares them at length. The process was stopped by
  hand, and how long one such failure takes was not measured. The
  proof now names the lemma for each case.
- **The cleanup code as one lemma held 4.7 GB** at its `Qed`, with its
  eight paths in one proof. As eight lemmas it holds 2.2 GB.
- **The body of the function as VST keeps it is half evaluated.** The
  first search for the `switch` found nothing. The pieces are taken
  from the body evaluated as VST's own first step evaluates it, and
  one fact says the two are the same.
- **The loop's body begins with an empty statement.** VST drops it and
  puts one at the end before it shows the body. The first place lemmas
  were about one form and the joining proof had the other, and the
  mismatch was found only by comparing the parts one by one. One rule
  now relates the two forms.
- **The case TYPE runs on into TYPEDO with the mode still TYPE.** The
  lemmas for TYPEDO first fixed the mode. It is now an argument.
- **The rest were names and forms:** four names that are words of
  VST's or already in use, a notation that needed an import, two scopes,
  a fact about the lengths written two ways, a bound the cleanup code
  needs so that an addition does not overflow, and a return condition
  that VST's tactic for entailments does not take.

It did not stop at the idea. Every stop was in how a rule, a statement
or a step was written.

**The largest case stopped six times, each small.** Its two lemmas
were proven in under an hour.

- **VST writes an entry of the table with other implicit arguments**
  than the hypothesis about it has, so a rewrite with the hypothesis
  found nothing. A tactic now finds the entry as VST writes it.
- **A name given to the entry's place was put back** by VST's tactic
  for entailments, which uses any equation it finds. The equation is
  now cleared once it has been used.
- **A tactic that read the three fields hid which read failed.** It
  was written out until the reads went through.
- **A test that is the last statement of the loop's body** is not taken
  by the tactic for a test with code after it. An empty statement is
  put after it.
- **The rest were a scope and the form of a fact** about a shift that
  was already in the form needed.

## Limits

- **Ten cases of 33.** Nine are the easy ones, of 1 to 240 statements.
  The tenth is the largest, of 671, and it is entered on two paths
  only. Neither goes through a repeat code, a second turn of the loop
  that reads another length, or the calls that build the tables. The
  two next largest, of 326 and 280, are not tried.
- **What a proof of the whole of the largest case holds is not known.**
  A path costs what it goes through. A lemma for every turn of the
  loop, with an invariant, was not tried, and the tables it builds are
  question 4 of the milestone, which comes later.
- **The lemmas for the largest case are used in no contract.** Nothing
  shows that a call can meet their preconditions. The table is any
  table: nothing ties it to what `inflate_table` builds. The two
  lemmas copy their first steps as text.
- **The pieces fix much.** `flush` is `Z_FINISH`, there is no wrapper
  and no window, and the stream's own fields do not change before the
  cleanup. A piece for the general case has more arguments and more
  paths.
- **The cleanup lemma is for two modes,** DONE and BAD, with `flush` as
  `Z_FINISH`, no window, and some input read. It goes through the
  code eight times, once for each path. A second lemma is for the mode
  CODELENS where all the input is read and nothing is written, on two
  more paths. The cleanup code has tests on
  the window, on `flush` and on the mode that this fixes. With those
  free there are more paths, and whether one lemma for each path stays
  small enough is not known.
- **The error path is a second contract.** One proof that passes both
  the good blocks and a bad one was not made. It needs new facts about
  a stream that ends in a bad block.
- **With `Qed`, a joining proof was measured at one size only.** The
  figures for one, three and five places are without `Qed`.
- **The code before the loop is not a piece.** Each joining proof goes
  through it, at 1.2 to 1.3 GB and about a minute. It could be a lemma.
- **The steps of a case are still copied.** The two lemmas for the
  case STORED share their first half as text. The steps are also in
  `spikes/storedblocks` and the spikes before it.
- **It rests on the assumed contract for `memcpy`** of
  `spikes/storedcopy`, which is unproven and unread, and which the
  axiom check does not show.
- **It rests on two transformations of which nothing is proven:** the
  removal of jumps and the split of the structure copies. The pieces
  are pieces of the transformed function. With the jumps removed, the
  cleanup code is in the function 37 times, and one lemma serves every
  copy because the copies are the same statement.
- **The contracts are ours, and no one has read them.** Nothing shows
  that the precondition of the second can be met, beyond the wrong
  versions that failed. Its input is a list of numbers, and the
  precondition is met only where each is a byte.
- **Nothing is said of termination.**
- **The measurements are of one build on one machine.** Memory was
  within 2 percent between builds on the same day. Time varied more.
- **It adds to the full check:** about fifteen minutes, of which two are
  `JoinInside`, kept only for the comparison.
- **One target and one configuration.**

## What was said beforehand

- **A yes on the first criterion.** So: 2.4 GB against 5.5 GB.
- **Less sure of the second, and about two in three that both hold.**
  Both hold, the second not as first built. With the places inside the
  joining proof it grew by about 100 MB a place.
- **That it would be hard to say a case as a lemma: to name the piece
  without copying it by hand, and to say where the case leaves to.**
  Half so. Naming the piece stopped once, on the half-evaluated body.
  Saying where a case leaves to did not stop: four ways of ending, each
  with a state.
- **That cases that fall through would be hard.** Not so. The fact
  that one case runs on into the next is proven by computing. One stop
  came from it: the mode that TYPEDO is entered with.
- **That the check that joins the pieces still handles the whole
  function and may hold as much as the proof does now.** Not so: 1.6 GB
  against 9.7 GB. It grew with its places until they were made lemmas.
- **Nothing was said of what cost the most time:** the two hours in a
  lemma that did not fit, and the two forms of the loop's body.

Of the largest case, said before it was tried:

- **That it fits, at under 2 GB if the cost grows as it did over the
  cases done.** So, for the two paths: 1.1 GB and 1.5 GB.
- **That the path where the input runs out would show what is held
  with a piece of that size in the goal.** Half so. That path drops the
  rest of the case at its first step. The second path was added to
  carry more of the case through.
- **That it may stop at the state in that mode, with the table in
  memory, which no spike had described.** Not so. The state is seven
  more things owned, and the one stop there was in how VST writes an
  entry.

## What it means

- **The cost of a check follows the size of the statement it goes
  through, not the size of the function.** A case of 100 to 240
  statements is checked in seconds and under 1 GB, inside a function
  of 5049. A path through the case of 671 is checked in under a minute
  and 1.5 GB.
- **Two paths through a large case were each a check of its own.**
  Whether every path of such a case can be, and its loop, is not shown.
- **A proof of `inflate` can be a list of lemmas:** one for each case,
  one for each place of the loop, and a proof that names them and
  stays the same size.
- **A wrong lemma has to fail fast.** A proof that tries lemmas until
  one fits can run for hours. Every use here names its lemma.
- **A case can be worked on alone,** in seconds. In
  `spikes/storedblocks` a trial of one case took two minutes.
- **The machine in continuous integration holds every check here** with
  room to spare. The owner's decision of 2026-12-19 left that machine
  as it is until this question was answered.
- **The decisions were the owner's, on 2026-12-20.** The question is
  answered yes, the second criterion by the owner's word. The machine
  in continuous integration stays as it is. The contract that question
  3 carries through, and the contract for `memcpy`, are read by the
  owner before part three of that question; this work stays in
  `spikes/`.

## Files

| File | Contents |
|---|---|
| `Pieces.v` | `mode_cases`, the nine cases, `cleanup`, `loop_body`, and what runs from each mode |
| `State.v` | `loop_at`, `returned`, the rules `use_piece`, `use_returning_piece`, `use_whole`, `use_returning_whole`, `once_round`, `switch_runs` and `with_gvars`, and the tactics |
| `CaseType.v` to `CaseCheck.v` | Eleven lemmas for nine cases |
| `Cleanup.v` | Eight lemmas for the paths of the cleanup code, and `cleanup_returns` over them |
| `JoinInside.v` | `body_inflate_stored_blocks_in_pieces` |
| `BlocksInv.v`, `BlocksPlace0.v` to `BlocksPlace4.v`, `JoinBlocks.v` | The invariant by place, five place lemmas, and `body_inflate_stored_blocks_by_places` |
| `WrongSpec.v`, `WrongPlace0.v` to `WrongPlace2.v`, `JoinWrong.v` | The second contract, its invariant, three place lemmas, and `body_inflate_wrong_lengths` |
| `Largest.v` | `case_codelens`, what runs from its mode, and that the copy of the cleanup code in it is `cleanup` |
| `CleanupShort.v` | Two lemmas for the cleanup code in the mode CODELENS, and `cleanup_short` over them |
| `CodelensState.v` | `lengths_at`, and the tactics that read an entry of the table |
| `CodelensNoInput.v`, `CodelensNoEnd.v` | `codelens_no_input` and `codelens_no_end` |
| `AxiomAudit.v` | Prints what 38 of the results rest on |
| `Makefile` | Builds `spikes/storedblocks` and `spikes/badlengths`, then these files one at a time with the cost of each, and checks the axioms |

The cost of each file is printed by `tools/compile_each.py`, which is
new with this spike.

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/pieces
```

It builds `spikes/storedblocks` and `spikes/badlengths` first, and what
they depend on. `make full` builds each spike once: there this one
takes about fifteen minutes.
