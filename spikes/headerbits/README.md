# Spike: any header of a stored block

Run on 2026-12-17 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

The spike on [reading input inside inflate](../needbits/README.md)
proved that `inflate`, given one byte, reads the header of a stored
block. The byte was fixed at 0. Its proof computes what the bit buffer
holds after each group of statements, and that works only because the
byte is a number.

A header of a stored block is any byte whose two type bits are 00.
There are 64 of them: the last-block flag either way, and five bits
above the type that `inflate` drops when it aligns to a byte.

The question was whether the same proof holds for all 64, with the byte
a variable, and what it takes in place of computing.

## The answer

**Yes. One contract is proven for the 64 bytes.**

1. **Six small facts about bits take the place of computing.** Three
   are about numbers and three about what the machine computes: what a
   pulled byte adds to the buffer, what a shift leaves, and what the
   low bits are.
2. **The inner `switch` is given its value with a proof.** The value is
   the two type bits, and the precondition says they are 0. The tactic
   of the last spike computed the value, and with a variable that does
   not come back.
3. **The last-block flag is no longer known,** so its test in the
   cleanup code has two branches that can be taken. Both are, in one
   proof, and they end in one state.
4. **The rest of the proof is unchanged:** the same rules, the same
   unrolling of the loops, no invariant.

## What was built

| File | Contents | Result |
|---|---|---|
| `Bits.v` | The facts about bits, a tactic for a `switch` whose value is proven, and what a header of a stored block is | Six facts proven, and that 64 bytes are such headers |
| `StoredHeaders.v` | `inflate` called with one byte, any header of a stored block | Proven, in about two and a half minutes |
| `AxiomAudit.v` | What the eight results rest on | The contract on the six allowed axioms, the other seven on none |

The function is `f_inflate_split` of `spikes/structcopies`. The rules
and tactics are those of `spikes/inflatestep` and `spikes/needbits`.
Nothing is copied but the script of the proof, which is changed in the
three places above.

## The contract

**Before.** The mode is TYPE, the last block has not been seen, no bits
are held, and one byte is available. The byte `b` is under 256 and its
bits 1 and 2 are 0. The argument `flush` is not `Z_FINISH`. There is no
window.

**After.**

- The function answers `Z_OK`.
- The byte is read and counted as used.
- The last-block flag is bit 0 of `b`.
- The mode is STORED, and no bits are held.
- The data type is 64 if the flag is set, and 0 if not.

With `b` at 0 this is the contract of the last spike.

**Four wrong versions fail.** They were tried by hand and are not kept.

- A contract that leaves the flag clear whatever the byte: the script
  stops at the last step.
- A contract whose data type is 0 whatever the byte: the same.
- A contract that says nothing of the type bits: the script stops at
  the inner `switch`.
- A contract whose byte may be as large as 511: the script stops at the
  read.

## What the proof needed

- **`byte_pulled`, `bits_shifted` and `low_bits`,** for the macros
  `PULLBYTE`, `DROPBITS` and `BITS`. After each, what the buffer holds
  is rewritten as a number made from `b`: `b`, then `b` shifted by 1,
  then by 3, then nothing.
- **Bounds on those numbers,** stated once at the start.
- **`switch_by`,** which gives VST's rule for a `switch` its value and
  a proof that the expression has it.
- **A change to both branches of the flag's test,** so that the
  temporary they set holds the same expression of `b` in each.
- **That the byte is under 256,** at the read. With the byte fixed this
  was computed and not seen.

The proof is 186 lines, against 150 for the fixed byte, and takes about
as long to run.

## Limits

- **The contract does not keep what the output holds.** An output of a byte
  or more that can be written is asked for, and is given back with
  nothing said of its bytes. The C writes none here, and would take a
  call with no room in the output the same way. So "nothing is
  written" is so of the C, and is not in what is proven. Found by the
  review of 2026-12-23.
- **Still one byte of input, and one type of block.** 64 of the 256
  bytes are covered. The fixed and dynamic types build tables, and the
  fourth type is an error. None is covered.
- **Still nothing is written to the output.** The case of STORED is
  entered and left at its first `NEEDBITS`.
- **There is no window,** as before.
- **The facts about bits have been used on one path only:** one byte
  pulled into an empty buffer. A buffer that holds bits of several
  bytes has not been met. A later spike meets one, and gives its loop
  an invariant: see [spikes/lengths](../lengths/README.md).
- **The contract is in its own words.** What a header of a stored block
  is, is said here by two operations on the byte. It is not said by the
  definitions of the Milestone 2 specification, and nothing relates the
  two. A later spike restates it by those definitions: see
  [spikes/speclink](../speclink/README.md).
- **The proof names one temporary by its number,** `_t'104`, which
  clightgen chose. Another translation may number it otherwise.
- **Unrolling is not an invariant.** A loop that copies or decodes will
  need one.
- **The proof rests on two transformations of which nothing is
  proven:** the removal of jumps and the split of the structure copies.
- **The contract is ours, and no one has read it.** That 64 bytes meet
  its condition on the byte is proven. Nothing shows that the rest of
  the precondition can be met, beyond the wrong versions that were
  refused.
- **No new case of the function is entered:** still 5 of 33.
- **Nothing is said of termination.**
- **It adds to the full check:** its files take about two and a half
  minutes.
- **One target and one configuration.**
- **Few wrong versions were tried:** four contracts, and no wrong
  function.

## What was said beforehand

- **That it would go through, with five to ten small facts about
  bits.** So: six.
- **That the inner `switch` was where it was most likely to stop.** So.
  A trial did not come back from there.
- **That the flag would add a branch, in one proof with a split
  there.** So.
- **That the proof would run longer than the three minutes of the fixed
  byte, perhaps five.** Not so. It takes about as long.
- **Nothing was said of the read,** which needs the byte to be under
  256.

## What it means

- **Computing was a convenience, not a need.** Where the last proof
  computed, this one rewrites by a fact, and there were few places.
- **The values in `inflate` can be followed as numbers made from the
  input.** That is what a contract stated by the specification would
  need. It has been done for one byte.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `Bits.v` | Six facts about bits, `switch_by`, `stored_header`, and that there are 64 such bytes |
| `StoredHeaders.v` | The contract and `body_inflate_stored_any` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/needbits`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/headerbits
```

It builds `spikes/needbits` first, and what that depends on, and takes
about twelve minutes. `make full` builds each spike once: there this one
takes about two and a half.
