# Spike: the lengths of a stored block

Run on 2026-12-17 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

The proofs of the spikes before end where the lengths of a stored block
begin. After the header, `inflate` needs 32 bits and finds no input.

Two limits were recorded there.

- The facts about bits had been used for one byte pulled into an empty
  buffer.
- No loop had an invariant. Each was unrolled, which serves where the
  number of times round is small and known.

With four more bytes of input `inflate` goes on: the `while` loop of
`NEEDBITS(32)` goes round four times, and the buffer holds four bytes.

The question was whether a proof can pass that, and whether the loop
can be given an invariant without writing the whole state down.

## The answer

**Yes to both. One contract is proven for a call with five bytes.**

1. **The loop has an invariant, and no state is written down.** The
   proof writes the four values that the loop changes by a number `k`
   that is 0. A tactic then takes the state as it stands and makes `k`
   a variable. VST's tactic for a loop takes the result.
2. **A byte is pulled at a place that is a variable.** The body of the
   loop is gone through once, for the byte at place `j`.
3. **The check of the lengths is passed.** The two halves of the 32
   bits are the length and its complement, and seven facts say so.
4. **`inflate` stores the length and sets the mode to COPY.** With no
   input left there is nothing to copy, and it answers `Z_OK`.

## What was built

| File | Contents | Result |
|---|---|---|
| `LengthBytes.v` | What the buffer holds after each of the four bytes, and the facts for the check | Ten facts proven, on no axioms |
| `Invariant.v` | `needbits_by`, the tactic that takes an invariant from the state | A tactic |
| `StoredLengths.v` | `inflate` called with five bytes: a header of a stored block and its lengths | Proven, in about three and a half minutes |
| `AxiomAudit.v` | What the eleven results rest on | The contract on the six allowed axioms, the other ten on none |

The function is `f_inflate_split` of `spikes/structcopies`. The rules,
the tactics and the facts about bits of the spikes before are used as
they are. The first half of the script is that of
`spikes/headerbits`.

## The contract

**Before.** The mode is TYPE, the last block has not been seen, no bits
are held, and five bytes are available.

- The first, `b`, is any header of a stored block.
- The next two, `l0` and `l1`, are a length `l0 + 256 * l1` that is
  not 0.
- The last two, `n0` and `n1`, are its complement: the two numbers add
  up to 65535.

The argument `flush` is not `Z_FINISH` and not `Z_TREES`. There is no
window.

**After.**

- The function answers `Z_OK`.
- The five bytes are read and counted as used.
- The last-block flag is bit 0 of `b`.
- The stored length is `l0 + 256 * l1`.
- The mode is COPY, and no bits are held.
- Nothing is written to the output.

**Five wrong versions fail.** They were tried by hand and are not kept.

- A contract that leaves the mode at STORED: the script stops at the
  last step.
- A contract whose stored length is the complement: the same.
- A contract that does not say the two numbers add up to 65535: the
  script stops at the check of the lengths.
- A contract that allows a length of 0: the script stops where
  `inflate` tests whether there is anything to copy.
- An invariant that counts four bits to a byte: the script stops in the
  body of the loop, at its first step.

## The invariant

After `j` of the four bytes:

- `4 - j` bytes are left;
- the next byte is at place `1 + j` of the input;
- the buffer holds `8 * j` bits;
- those bits are `pulled l0 l1 n0 n1 j`: nothing, then `l0`, then
  `l0 + 256 * l1`, and so on.

Nothing else changes in the loop: no other variable, and no memory.

**How it is given.** Just before the loop the four values are 4, the
place 1, 0 bits and 0. The proof rewrites each as above with `k` in the
place of `j`, where `k` is 0. `needbits_by k 4` then takes the whole
state, makes `k` a variable, and gives VST's tactic the state for some
`j` from 0 to 4 as the invariant and the state at 4 as what holds after
the loop.

**What VST then asks.**

- That the state before the loop is the invariant at 0. One line.
- That the body keeps it. If fewer than 32 bits are held, a byte is
  pulled and the four values are put back in the invariant's form at
  `j + 1`. If not, `j` is 4.

## What the proof needed

- **`needbits_by`.**
- **Three facts about a byte at a place that is a variable:** which
  byte of the input it is, that it is under 256, and what the buffer
  holds once it is pulled. Each is proven by cases on the place.
- **`byte_pulled` of `spikes/headerbits`,** used as it is, now for a
  buffer that is not empty.
- **Seven facts for the check and the stored length.** That the low 16
  bits are the length and the bits above are the complement. That the
  exclusive or of a number of 16 bits with 65535 is 65535 less the
  number, which is proven by a check of all 65536 pairs of bytes. Two
  facts about what the machine computes, and two that put these
  together in the form the function has them.
- **Branches ruled out by arithmetic** on machine numbers that have
  variables in them, where the proofs before computed.
- **The loaded byte named by conversion.** A rewrite by the fact that
  says which byte it is does not match, since VST's term and ours
  differ in an argument that is not shown.

The proof is 279 lines, against 186 for the header alone.

## Limits

- **The contract does not keep what the output holds.** An output of a byte
  or more that can be written is asked for, and is given back with
  nothing said of its bytes. The C writes none here, and would take a
  call with no room in the output the same way. So "nothing is
  written" is so of the C, and is not in what is proven. Found by the
  review of 2026-12-23.
- **The lengths are read, and no data is copied.** The copy calls
  `zmemcpy`, which has no contract. A later spike assumes one, and
  proves a contract through the copy: see
  [spikes/storedcopy](../storedcopy/README.md).
- **A length of 0 is left out.** `inflate` then goes back for the next
  block, which is another path.
- **A wrong complement is left out.** That path ends in an error. A
  later spike goes that way: see
  [spikes/badlengths](../badlengths/README.md).
- **`flush` is not `Z_TREES`.** With it `inflate` leaves before the
  case of COPY.
- **The facts about the bytes in the loop are proven by cases.** There
  are four places, and what the buffer holds is defined by cases too.
  That does not grow to a loop that goes round a number of times that
  is not fixed.
- **The invariant is taken from the state because the loop changes
  only four variables.** A loop that writes memory will need the
  changed memory said too.
- **The contract is in its own words.** The length is said by its two
  bytes. It is not said by `number_bits 16` of the specification, and
  nothing relates the two.
- **The proof names temporaries by their numbers,** as before.
- **There is no window,** as before.
- **The proof rests on two transformations of which nothing is
  proven:** the removal of jumps and the split of the structure copies.
- **The contract is ours, and no one has read it.** Nothing shows that
  the precondition can be met, beyond the wrong versions that were
  refused.
- **Two more cases of the function are entered:** COPY_ and COPY. That
  makes 7 of 33.
- **Nothing is said of termination.**
- **It adds to the full check:** its files take about three and a half
  minutes.
- **One target and one configuration.**
- **Few wrong versions were tried:** four contracts and one invariant,
  and no wrong function.

## What was said beforehand

- **That the invariant was where it was most likely to stop.** Not so.
  VST's tactic took the invariant at the first trial.
- **That the check of the lengths would need two or three new facts
  about bits.** Not so: seven.
- **That the proof would be the longest so far, perhaps five minutes.**
  The longest, and three and a half minutes.
- **Nothing was said of where it did stop.** Three places, each small:
  the arithmetic of the contract needed its scope said; inside the loop
  the macro is followed by one more statement; and the rewrite of the
  loaded byte did not match.

## What it means

- **A loop inside `inflate` can have an invariant at the cost of a few
  lines,** where it changes only variables.
- **The pattern holds for the next reads.** The other calls of
  `NEEDBITS` pull one or two bytes into a buffer that may hold bits
  already. The same tactic and `byte_pulled` should serve.
- **What has not been met is a loop that writes memory,** and a
  function that is called.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `LengthBytes.v` | `pulled`, the facts about the four bytes, the complement, and the check as the function makes it |
| `Invariant.v` | `needbits_by`, and branches ruled out by arithmetic |
| `StoredLengths.v` | The contract and `body_inflate_lengths` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/headerbits`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/lengths
```

It builds `spikes/headerbits` first, and what that depends on, and takes
about fifteen minutes. `make full` builds each spike once: there this
one takes about three and a half.
