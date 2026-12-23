# Spike: backward jumps

Run on 2026-12-15 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

`inflate_fast` of `inffast.c` has two jumps, to the labels `dolen` and
`dodist`, and both go backward. A VST proof cannot pass a jump. The
removal of [T0001](../../ledger/T0001-goto-elimination.md) copies code
forward, and does not apply: the spike on
[forward jumps](../forwardjumps/README.md) checked that.

The question was whether a transformation on the Clight can turn the two
jumps into loops, and whether VST then works on the result: at the
start, and in a proof that goes round one of the loops.

## The answer

**Yes to both, and nothing is proven about behaviour.**

1. **The transformation.** The code at a label becomes the body of a
   loop that ends in a `break`, so it runs once unless something sends it
   round again. A jump to the label becomes `continue`.
2. **It needs a flag.** The code at each label has `break` statements
   that leave the loop of the function. Inside the new loop they would
   leave only the new loop. So each first sets a flag, and the flag is
   tested after the new loop.
3. **It applies to `inflate_fast`,** with the label that is inside the
   other taken first. Its side conditions are checked by Rocq.
4. **VST accepts the result and starts on it.**
5. **A proof goes round a made loop.** One contract is proven for the
   function with its loops made. The proof passes the `continue` that
   was the jump to `dolen`, goes round once, and leaves by a `break` that
   sets the flag. It reaches the return.
6. **No catch like the last spike's was found.** None of the statements
   that the transformation adds can get stuck. That is argued here, and
   not proven.
7. **On the function as it is, the same script stops.** First at the
   label. With VST's rule for a label applied by hand, at the jump.

## What was built

| File | Contents | Result |
|---|---|---|
| `Loopify.v` | The transformation, and its side conditions | Computes |
| `LoopsMade.v` | It is run on `inflate_fast` | 11 statements that Rocq computes |
| `FastLink.v` | A contract for `inflate_fast` with its loops made | Proven |
| `AsItIs.v` | The same script on `inflate_fast` as clightgen gives it | Stops at the label, and then at the jump. Nothing is proven. |
| `AxiomAudit.v` | What 10 of the results rest on | 9 closed. The contract rests on the six allowed axioms. |

The translated zlib and the counting functions are those of
`spikes/forwardjumps`. They are not copied.

## The transformation

```
  L:                            leave = 0;
    ... goto L; ...             for (;;) {
    ... break; ...                ... continue; ...
                                  ... leave = 1; break; ...
                                  break;
                                }
                                if (leave) break;
```

The code at the label is the labelled statement and what follows it in
its block.

| `inflate_fast` | As clightgen gives it | With its loops made |
|---|---|---|
| Statements | 308 | 325 |
| Jumps | 2 | 0 |
| Labels | 2 | 0 |
| Loops | 7 | 9 |
| `break` | 11 | 15 |
| `continue` | 0 | 2 |
| Temporaries | 101 | 103 |
| VST's first check | Accepts | Accepts |

- **The flags.** The flag for `dodist` is cleared once and set in two
  places. The flag for `dolen` is cleared once and set in three: the two
  breaks of its own code, and the test of the first flag, which is a
  `break` in the code at `dolen`.
- **Five side conditions are checked by Rocq,** for each label.
  - The label is found once.
  - The code at it has no label. Then no jump from elsewhere lands inside
    the new loop, past the statement that clears the flag.
  - The code at it has no `continue` that would leave it. One would be
    caught by the new loop.
  - No jump to the label is left afterwards. A jump from outside the
    code, or from a loop inside it, is not rewritten, so this says there
    was none.
  - The flag is a new name.
- **The order matters.** The code at `dolen` holds the label `dodist`. So
  `dolen` first is refused, and `dodist` first is accepted. Both are
  checked.
- **The made function is the one the transformation gives.** As in the
  two spikes before, it is computed so that names stay names, and Rocq
  checks that it equals what the transformation function returns.

## Whether there is a catch

The split of the last spike was stricter than the copy it replaced. No
such thing was found here.

- **The argument.** The transformation adds four kinds of statement: a
  temporary is set to a constant, the temporary is tested, `break`, and
  `continue`. In Clight each of these has a step wherever it stands in
  the made function. So the function with loops gets stuck where the
  function with jumps does, and nowhere else. The jump and the `continue`
  both go on with the code at the label, and with the same code after
  it.
- **It is an argument.** No theorem says it, and no ledger entry is
  written.
- **The side conditions carry it.** Each of them rules out a shape where
  the meaning would change. None of those shapes is in `inflate_fast`.
- **What a proof must give that the C does not show:** an invariant for
  each made loop. In C the code at `dolen` reads as straight code with a
  jump in it.
- **Nothing here is about termination.** VST proves none. The made loop
  ends when the entry it looks at is not a link. That rests on what the
  tables hold, and was not examined.

## The contract that was proven

`body_inflate_fast_link` in `FastLink.v`. It is for the function with its
loops made.

- **Before.** The input is `n` bytes, at least 6, and the first is 1 and
  the second 0. The output is room for `m` bytes, at least 258. No bits
  are held. The length table has three entries and one root bit. Entry 1
  is a link: one bit used, one more bit to index a second table that
  begins at entry 2. Entry 2 is the end of the block, one bit used. The
  stream and the state are given field by field, and only the fields
  that the function touches on this path.
- **After.** The function has returned. One byte of input is used: the
  input pointer has moved on by one and the count is `n - 1`. Six bits
  are held, all zero. The mode is the one that looks for the next block.
  The output and everything else are as they were.
- **What the proof passes.** The copy of the state into local variables.
  The loop of the function, once. The read of two bytes. The first
  lookup, which finds the link. The made loop at `dolen`: the first
  round ends in the `continue` that was `goto dolen`, and the second
  finds the end of the block, sets the mode, sets the flag and breaks.
  The test of the flag, which leaves the loop of the function. Then the
  end of the function: unused bits handed back, the counts of input and
  output computed from differences of pointers, and the state stored.
- **Size.** 160 lines of proof for about 50 lines of C, with 12 small
  lemmas beside it. The file compiles in about a minute and a half.
- **Four wrong versions fail.** They were tried by hand and are not kept.
  - A contract with 7 bits held and not 6: the script stops at the last
    step.
  - A contract with a count of `n - 2`: the same.
  - A transformation that makes the jump a `break`: the script stops in
    the first round, where the `continue` should be.
  - A transformation that does not flag a `break`: the script stops in
    the second round, at the `break` that should set the flag.

What the proof needed that has nothing to do with the loops:

- **Facts about pointers into a buffer.** The end of `inflate_fast`
  compares two pointers into the input, and two into the output, and
  takes their differences. The 12 lemmas are about that. Any proof of
  the function will need them.
- **An address for each field of a table entry,** as in the last spike.
- **Tests with code after them.** Each is split with the rest of the
  code taken into both branches. That writes no state for the place
  where the branches join. It works here because one branch is always
  ruled out, or the function ends soon after. A proof of the whole
  function will have to write those states.

## The function as it is

`AsItIs.v` runs the same script, with the same contract, on
`inflate_fast` as clightgen gives it.

- **VST's tactic for the next statement stops at the label `dolen`.**
- **VST has a rule for a label.** With it applied by hand the script goes
  on through the first round, to the jump.
- **At the jump it stops.** VST's rule for a jump lets a proof pass one
  only from a state that cannot be reached. That was found by the first
  [spike](../transfer/README.md).

Nothing in that file is proven. It records where the trial stops.

## Limits

- **The contract does not ask what `inflate_fast` asks at its entry.**
  `inffast.c` asks that the mode is `LEN` and that `start` is at least
  the room in the output. The contract takes any mode and any `start`.
  With a `start` that does not fit, the C forms a pointer before the
  output, which ISO C does not define and CompCert's semantics does.
  zlib's own caller keeps to what is asked. Found by the review of
  2026-12-23.
- **It does not keep what the output holds,** though the C writes
  none. And "reads one byte" is one byte used: two are read and one
  is given back. Found by the same review.
- **Nothing is proven about behaviour.** There is no ledger entry for the
  transformation, and none was written. The function with loops is not
  the function zlib compiles.
- **The contract covers one corner.** It is ours, and no one has read it.
  The table is not one that `inflate_table` is shown to make. Nothing
  shows that the precondition can be met, beyond the two wrong
  postconditions that were refused.
- **The loop made at `dodist` is not passed.** A wrong transformation
  there would not be noticed by this proof.
- **Most of the function is not reached under the contract:** no
  literal, no length, no distance, no copy from the window or from the
  output. The loop of the function is passed once, and no invariant is
  written for it.
- **One function.** The transformation was run on nothing else. No other
  function of the library has a backward jump. `inflate_fast` has no
  `switch`, so what the transformation does inside one was not run.
- **A patch was not tried.** The two jumps could be written as loops in
  the C source, at the cost the README gives for patches.
- **One target and one configuration.**
- **Few wrong versions were tried:** four, by hand.
- **It lengthens the full check** by about three minutes.

## What was said beforehand

- **That wrapping the code at the label in a loop would not do as it
  stands, because of the breaks.** So.
- **That the transformation would need a flag or some other device, and
  would be less simple than the split.** So for the flag. It has more
  side conditions than the split and an order to keep. It is about the
  same size.
- **That Rocq would not be slow on a function of 308 statements.** So:
  the transformation is computed in a second.
- **That there might be a catch of the same kind as the last one.** None
  was found.
- **That at most a few proof steps would be taken.** More was done: a
  contract for one corner is proven to its return.
- **That a proof cannot pass a jump.** So, and it was not said that VST's
  tactic stops earlier, at the label.
- **Nothing was said of the pointers at the end of the function.** They
  took 12 lemmas and more of the time than the loops did.

## What it means for the decision

- **A transformation is workable.** It is computed by a small function,
  its side conditions are checked, VST accepts the result, and a proof
  has gone round a made loop.
- **It would be a third unproven obligation,** beside T0001 and the
  split. `inflate_fast` would rest on this one alone: it has no forward
  jump and no structure copy.
- **No catch is known.** An obligation for it might hold in both
  directions. That is not proven.
- **The alternatives were not weighed here.** That is for the owner.

## Files

| File | Contents |
|---|---|
| `Loopify.v` | The transformation `loop_function`, and its side conditions |
| `LoopsMade.v` | `inflate_fast` with its loops made, the conditions checked, the counts |
| `FastLink.v` | The contract, the lemmas about pointers, and the proof |
| `AsItIs.v` | The same script on the function with its jumps |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/forwardjumps`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/backwardjumps
```

It builds `spikes/forwardjumps` first. Together they take about three
minutes.
