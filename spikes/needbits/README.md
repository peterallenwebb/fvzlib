# Spike: reading input inside inflate

Run on 2026-12-16 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

The spike on [first steps inside inflate](../inflatestep/README.md)
proved two contracts for `inflate` in which no byte of input is read. It
recorded that its rule for a loop that runs once does not cover a body
that returns.

Every case of `inflate` that decodes begins with the macro `NEEDBITS`.
It is a loop that runs once, around a `while` loop, around the macro
`PULLBYTE`. That one is a loop that runs once too, and it holds a copy
of the code at `inf_leave`, which returns.

The question was whether a proof can pass `NEEDBITS`: where it finds no
input and the function returns, and where it reads a byte and the
function goes on.

## The answer

**Yes to both. One byte is read and the header of a block is decoded.**

1. **The rule for a loop that runs once is made general,** and proven.
   Its body may end, break, continue or return.
2. **`inflate` with no input answers `Z_BUF_ERROR`.** The proof passes
   `NEEDBITS` into `PULLBYTE`, where the copy of the cleanup code runs
   and returns.
3. **`inflate` with one byte of input reads the header of a stored
   block.** The proof passes `NEEDBITS` with the read, stores the
   last-block flag, takes the inner `switch` on the type of the block,
   goes round the loop of the function, and returns from a second
   `NEEDBITS` that finds no more input.
4. **No loop needed an invariant, and no state between was written
   down.** Each loop is unrolled by a rule VST has, and the states in
   between are taken from the proof as it goes.
5. **One thing VST's tactics do not do:** take a `switch` on a value
   that is computed. `inflate` switches on two bits of its bit buffer.
   VST's rule for a `switch` covers it, applied by hand.

## What was built

| File | Contents | Result |
|---|---|---|
| `Returning.v` | The general rule for a loop that runs once, and a tactic for a `switch` on a computed value | The rule is proven |
| `NoInput.v` | `inflate` called with no input | Proven, in about a minute and a half |
| `StoredHeader.v` | `inflate` called with one byte, the header of a stored block | Proven, in about three minutes |
| `AxiomAudit.v` | What the three results rest on | The six allowed axioms, each |

The function is `f_inflate_split` of `spikes/structcopies`. The steps
and the contract for `inflateStateCheck` are those of
`spikes/inflatestep`. Nothing is copied.

## The two corners

**No input.** The mode is TYPE, the last block has not been seen, fewer
than three bits are held, and no byte of input is available. There is
no window.

- The function answers `Z_BUF_ERROR`.
- It sets the mode to TYPEDO, as it does on every call from TYPE, and
  the data type to the bits held. Nothing else is changed.
- 87 lines.

**One byte, the header of a stored block.** The mode is TYPE, the last
block has not been seen, no bits are held, and one byte is available.
The byte is 0: a block that is not the last, of the stored type. The
argument `flush` is not `Z_FINISH`. There is no window.

- The function answers `Z_OK`.
- It reads the byte and counts it as used. It clears the last-block
  flag and sets the mode to STORED. No bits are held afterwards.
- The proof goes round the loop of the function twice.
  - The first time the mode is TYPEDO. `NEEDBITS(3)` pulls the byte: its
    `while` loop is passed once with the read, and left on its second
    test. The flag is stored, a bit is dropped, and the inner `switch`
    takes the case of a stored block. Two more bits are dropped, and a
    `break` leaves the outer `switch`.
  - The second time the mode is STORED. The bits are aligned to a byte.
    `NEEDBITS(32)` finds no byte, and the copy of the cleanup code in
    it returns.
- 150 lines.

**Three wrong versions fail.** They were tried by hand and are not kept.

- A contract for the first corner that answers `Z_OK`: the script stops
  at the last step.
- A contract for the second that leaves the mode at TYPEDO: the same.
- A contract for the second whose byte is 2, a block of the fixed type:
  the script stops at the read, where the bits held are not what it
  says.

## What the proofs needed

- **The general rule, `semax_once_any`.** It is used six times, and the
  rule of the last spike seven times more, where the body only ends.
- **VST's rule that unrolls a loop once,** used three times: for the
  loop of the function, and twice for the `while` loop of `NEEDBITS`.
  The states after each time round are left open and filled in by the
  proof.
- **VST's tactic for a `while` loop,** used where the loop is entered
  once and left by a return.
- **`switch_on`,** for the `switch` on the type of the block. It gives
  VST's rule the value, and lays the cases out as VST's tactic does.
- **Values tidied by computing.** After each group of statements on the
  bit buffer, what is held is rewritten to a plain number. That works
  because the byte is fixed. With a byte that is not fixed it would
  take facts about bits.

## Limits

- **The contracts do not keep what the output holds.** An output of a byte
  or more that can be written is asked for, and is given back with
  nothing said of its bytes. The C writes none here, and would take a
  call with no room in the output the same way. So "nothing is
  written" is so of the C, and is not in what is proven. Found by the
  review of 2026-12-23.
- **One byte, and it is fixed.** The second corner is for the byte 0.
  The other 31 headers of a stored block that is not the last, and the
  other types of block, are not covered. A later spike covers every
  header of a stored block: see
  [spikes/headerbits](../headerbits/README.md).
- **Still nothing is written to the output,** and no table is built.
  The case of STORED is entered and left at its first `NEEDBITS`.
- **There is no window in either corner,** as before: with one, the
  cleanup code calls `updatewindow`, which has no contract.
- **Unrolling is not an invariant.** It serves where the number of
  times round is known. A loop that copies or decodes will need one.
- **The proofs rest on two transformations of which nothing is
  proven:** the removal of jumps and the split of the structure copies.
- **The contracts are ours, and no one has read them.** Nothing shows
  that the preconditions can be met, beyond the wrong postconditions
  that were refused.
- **5 of the 33 cases have now been entered,** in this spike and the
  last, and 2 of the 38 copies of the cleanup code are passed here.
- **Nothing is said of termination.**
- **Each trial is slow.** The second proof takes three minutes to run.
- **It adds to the full check:** its files take a little under five
  minutes.
- **One target and one configuration.**
- **Few wrong versions were tried:** three contracts, and no wrong
  function.

## What was said beforehand

- **That the rule could be made general, and the first corner would
  reach its return.** So.
- **That the second corner would stop somewhere after the read.** Not
  so. It reaches a return, through a second round of the loop.
- **That an invariant would be needed for the `while` loop.** Not so.
  It was unrolled.
- **That VST would not be slow.** So for each step. The proofs take one
  and a half and three minutes.
- **Nothing was said of the `switch` on a computed value,** which VST's
  tactic refuses.

## What it means

- **The control flow of `inflate` is within reach.** Macros that
  return, `while` loops, the outer and the inner `switch`, and the loop
  of the function have all been passed: by two rules proven in these
  spikes, two of VST's applied by hand, and a handful of tactics.
- **What has not been met is data.** No proof here says what a decoded
  byte is, and none relates the function to the specification of
  Milestone 2. The contracts say what happens to the state in one
  corner each.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `Returning.v` | `semax_once_any`, `switch_on`, and a fact about a pointer moved on by one |
| `NoInput.v` | The contract and `body_inflate_no_input` |
| `StoredHeader.v` | The contract and `body_inflate_stored` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/inflatestep`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/needbits
```

It builds `spikes/inflatestep` first, and what that depends on, and takes
about ten minutes. `make full` builds each spike once: there this one
takes a little under five.
