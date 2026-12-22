# Spike: structure copies

Run on 2026-12-15 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

VST refuses a function with a statement that copies a whole structure.
The spike on [forward jumps](../forwardjumps/README.md) found 18 such
statements in zlib: seven in `inflate`, seven in `inflateBack` and four in
`inflate_table`. What to do about them is open decision 5 of the README.

The question was whether a transformation on the Clight can take them
out, and whether VST then works on the result: at the start, and in a
proof that goes through one.

## The answer

**Yes to both, with one catch and nothing proven about behaviour.**

1. **A newer VST would not help.** 2.17 is the latest release, and VST's
   development branch refuses a structure copy with the same words.
2. **The transformation is small.** A copy `a = b` becomes loads of the
   three fields of `b` into three new temporaries, and stores of those
   into the fields of `a`. One statement becomes six.
3. **VST's first check accepts the three functions once split,** and its
   start works on each. For `inflate` that is with its jumps removed as
   well: a form of the real function, and no longer a probe.
4. **A proof goes through a split copy.** One contract is proven for
   `inflate_table`, for a code whose lengths are all zero. The proof
   passes three loops and two of the four copies, and reaches a return.
5. **The catch: the split is stricter than the copy.** A copy moves
   bytes whatever they are. A store of a field has no step in Clight if
   the value is undefined. So the split function gets stuck where it
   copies a field that was never written, and the function as it was
   does not.

## What was built

| File | Contents | Result |
|---|---|---|
| `Split.v` | The transformation, and its side conditions | Computes |
| `SplitMade.v` | It is run on the three functions | 11 statements that Rocq computes |
| `SplitStart.v` | VST's first check on the three, and its start on `inflate` and `inflateBack` | One statement that Rocq computes, and two starts |
| `TableZero.v` | A contract for `inflate_table`, split | Proven |
| `AxiomAudit.v` | What 9 of the results rest on | 8 closed. The contract rests on the six allowed axioms. |

The translated zlib, the removal of jumps and the counting functions are
those of `spikes/forwardjumps`. They are not copied.

## The split

| | `inflate_table` | `inflate`, jumps removed | `inflateBack`, jumps removed |
|---|---|---|---|
| Copies | 4 | 7 | 7 |
| Statements before | 240 | 5014 | 1224 |
| Statements after | 260 | 5049 | 1259 |
| Temporaries added | 3 | 3 | 3 |
| VST's first check | Accepts | Accepts | Accepts |
| `start_function` | Starts, in the proof | Starts, in 5 seconds | Starts, in 1 second |

- **All the loads come before all the stores.** So the copy reads what
  was there before it wrote anything.
- **Three side conditions are checked by Rocq,** for each of the three
  files. The fields the split copies are the members of the structure,
  in order, each loaded and stored by value. The structure has no
  padding: it is four bytes, and its fields are one, one and two. The
  new temporaries are not names the function already has.
- **The made function is the one the transformation gives.** As in the
  spike before, it is computed so that names stay names, and Rocq checks
  that it equals what the transformation function returns. Here that
  took a detour: which statements are copies is computed first, as a
  list, and the split is then done by that list.

## The catch

`SplitMade.undefined_is_not_stored` is the fact: the cast that Clight
makes when it stores into a field of type `unsigned char` or `unsigned
short` has no result for an undefined value.

- **What it means for an obligation.** "The split function never gets
  stuck, so the original behaves the same" can hold. The other
  direction cannot. T0001 is stated in the first direction, and a ledger
  entry for the split would have to be too.
- **What it means for a proof.** A VST proof of the split function must
  show that every field it copies has been written. In the contract
  proven here it has: `here` is filled just before it is copied.
- **Whether zlib always copies entries that were written** was not
  examined. `inflate` copies entries of the decoding tables that
  `inflate_table` made, or of the fixed tables. (Since then: it was
  tested on 2026-12-22, and not proven. See
  [spikes/writtenentries](../writtenentries/README.md).)

## The contract that was proven

`body_inflate_table_zero` in `TableZero.v`. It is for the function with
its copies split.

- **Before:** the lengths are `n` zeros, for any `n`. The caller's table
  pointer points at room for two entries. The root is any number.
- **After:** the function returns 0. The two entries are each an
  operation of 64, one bit, and value 0. The table pointer has moved on
  by two entries. The root is 1. The lengths are as they were.
- **What the proof passes.** The loop that clears the counts. The loop
  that counts the lengths, where the count of length zero wraps as a
  16-bit number. The loop that looks for the longest length in use, and
  finds none. Then lines 126 to 133 of `inftrees.c`: the entry is built
  and copied to the table twice.
- **Size.** 248 lines of proof for about 20 lines of C. It compiles in
  28 seconds.
- **Two wrong contracts fail.** With an operation of 65 in place of 64,
  and with the table pointer moved by one entry and not two, the proof
  stops at the last step of the returning branch. They were tried by
  hand and are not kept.

What the proof needed that a proof with no copy would not:

- **An address for each field of each entry.** VST would not store
  through the pointer into the table until it was given, for each of the
  six stores, an equation saying where that field is in the table.
- **The table's value tidied after the stores.** VST leaves it as stores
  upon stores, and it has to be rewritten into two entries.

Neither is caused by the split as such. A store into a field of an array
entry through a pointer needs them wherever it comes from.

## Limits

- **Nothing is proven about behaviour.** There is no ledger entry for
  the split, and none was written. The split function is not the
  function zlib compiles.
- **The contract covers one corner.** Every length is zero. It is ours,
  and no one has read it. It says nothing of `work`, which the function
  does not use on this path. The rest of the function is not reached
  under the contract, and nothing is shown of it.
- **Two of the four copies of `inflate_table` are passed.** The two that
  store into a table at a computed index are not, and none of the 14 in
  `inflate` and `inflateBack`.
- **No proof step was taken in `inflate` or `inflateBack`.** They start.
  The limits of the spike on forward jumps stand. A later spike took
  steps in `inflate`: see [spikes/inflatestep](../inflatestep/README.md).
- **The patch and the change to VST were not tried.** A patch to the
  three source files would take the copies out with no transformation
  and no obligation, at the cost the README gives for patches.
- **What was learned of newer VST is from its public pages,** read on
  2026-12-15: the first page of its releases, its list of changes, and
  the file of its development branch that makes the check. No newer VST
  was installed.
- **One target and one configuration.**
- **Few wrong versions were tried:** two contracts. No wrong split was
  tried against the proof.

## What was said beforehand

- **That the argument depends on the structure having no padding, which
  Rocq can check.** So: it has none, and that is checked.
- **That the new temporaries might clash with what VST expects.** Not
  so. VST takes them as it takes clightgen's.
- **That a newer VST might already support such copies.** Not so.
- **That a few proof steps would be taken on `inflate_table`.** More was
  done: a contract for one corner is proven to its return.
- **Nothing was said of the catch.** It was found while writing the
  transformation.

## What it means for the decision

- **A transformation is workable.** It is computed by a small function,
  its side conditions are checked, VST accepts the result, and a proof
  has gone through it.
- **It would be a second unproven obligation,** beside T0001, and the
  three functions would rest on both.
- **It asks more of the proofs than the copy does:** that what is copied
  was written. That may be true of zlib. It is not known.
- **The alternatives were not weighed here.** That is for the owner.

## Files

| File | Contents |
|---|---|
| `Split.v` | The transformation `split_function`, and its side conditions |
| `SplitMade.v` | The three functions split, the side conditions checked, the catch |
| `SplitStart.v` | VST's first check, and its start on `inflate` and `inflateBack` |
| `TableZero.v` | The contract and its proof |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/forwardjumps`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/structcopies
```

It builds `spikes/forwardjumps` first. Together they take a little over a
minute.
