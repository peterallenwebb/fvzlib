# Spike: a stream of several stored blocks

Run on 2026-12-18 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

`spikes/loopinvariant` gives the loop of the function an invariant, for
a stream that is one stored block. Its five places are a chain: no case
goes back to an earlier place, and the body has five cases for five
times round. It proves nothing that the unrolled proof did not.

With several blocks the loop goes round a number of times that depends
on the stream, and after a block that is not the last it is at the
lengths again. No unrolling serves.

Two more things had not been met.

- A place in the input that is not fixed. So far the header is the
  first byte and the data starts at the sixth. Now each block starts
  where the ones before end.
- An array split in three. So far the copy took the end of the input
  and the start of the output.

The question was whether the invariant carries a count of the blocks
done, and a case that goes back.

## The answer

**Yes. One contract is proven, for one call that decodes a raw stream
of any number of stored blocks.**

1. **The invariant says the stream is split around one block:** the
   blocks before it are done, and the blocks after it are to come. It
   says at which of five places the loop is with that block.
2. **One case goes back.** When a block that is not the last is done,
   the header of the next is read in the same time round, and the loop
   is at the lengths again, with the block just done among the blocks
   before.
3. **The counts and the pointers are said by how long the blocks before
   are.** A byte is read at a place that is such a length plus a small
   number.
4. **Each array is split in three for the copy:** what is before, the
   data of this block, and what is after.
5. **The output holds the data of all the blocks, in order.**

**It rests, as before, on a contract for `memcpy` that is assumed,** and
on two transformations of which nothing is proven.

## What was built

| File | Contents | Result |
|---|---|---|
| `Blocks.v` | A stream as a list of blocks, where the bytes of one block are, the arrays split in three, and two streams as examples | Twenty-two facts and two examples proven |
| `StoredBlocks.v` | `inflate` called once with a raw stream of stored blocks | Proven, in about six minutes |
| `AxiomAudit.v` | What eleven of the results rest on | Seven on no axioms, four on the six allowed |

The function is `f_inflate_split` of `spikes/structcopies`. The contract
for `memcpy`, the rules, the tactics and the facts of the spikes before
are used as they are. The steps inside each case are those of
`spikes/loopinvariant`, with the places in the input and the output
moved on by the blocks before.

## The contract

**The stream.** A list of blocks, each a header byte and its data.

- Each header is a byte whose bits 1 and 2 are 0: a stored block.
- Bit 0 of the header, the last-block flag, is set on the last block
  and on no other.
- Each block's data is not empty, and no longer than 65535 bytes.
- The bytes of a block are its header, its length in two bytes, low
  byte first, the complement of the length in two bytes, and its data.
- There is at least one block.

**Before.** The mode is TYPE, the last block has not been seen, no bits
are held, there is no window, and the stream has no check: it is raw.
The memory holds the bytes of the stream, whose number fits in 32 bits.
There is room for `m` bytes of output, and `m` is at least the number
of bytes of data. The argument `flush` is `Z_FINISH`.

**After.**

- The function answers `Z_STREAM_END`.
- The output holds the data of all the blocks, in order. Nothing is
  said of the bytes beyond.
- The whole stream is counted as read, and the data as written.
- The mode is DONE, the last-block flag is set, and no bits are held.

**Two streams as examples.** One block of two bytes is the seven bytes
1, 2, 0, 253, 255, 72, 105. Two blocks of three bytes and of one are
fourteen bytes. Both meet the conditions, which shows that the
conditions on the stream can be met.

**Five wrong versions fail.** They were tried by hand and are not kept.

- A contract whose output is the data of the blocks in the wrong order:
  the proof stops at the last step.
- A contract that does not ask for room for the data: it stops in the
  case of place 1, where `inflate` tests whether the length is more
  than the room.
- A stream whose headers may be of any type of block: it stops in the
  case of place 0, at the `switch` on the type.
- A stream where a block before the last may have the last-block flag:
  the fact that says such a block has no flag cannot be proven, and
  the proof of the function needs that fact.
- An invariant where the block that is done does not join the blocks
  before: the proof stops at the end of the case of place 3, where the
  state is to be the invariant with the next block.

## The invariant

**The stream is split:** the blocks before, this block, the blocks
after. Write `I` for the number of bytes of the blocks before, `O` for
the number of bytes of their data, and `n` for the number of bytes of
this block's data.

| Place | With this block | Mode | Input read | Output written |
|---|---|---|---|---|
| 0 | Its header is to be read. It is the first | TYPEDO | 0 | 0 |
| 1 | Its header is read: its lengths are to be | STORED | `I + 1` | `O` |
| 2 | Its data is copied | COPY | `I + 5 + n` | `O + n` |
| 3 | It is done | TYPE | `I + 5 + n` | `O + n` |
| 4 | It was the last, and it is done | CHECK | `I + 5 + n` | `O + n` |

At place 1 the output holds the data of the blocks before. From place 2
it holds this block's data too.

**The ways on.**

- From 0 to 1, from 1 to 2 and from 2 to 3, with the same block.
- From 3 to 4, if the block was the last. Then no block is after it.
- From 3 to 1 with the next block, if it was not. The block joins the
  blocks before.
- At 4 the function returns.

**What is left out,** as in `spikes/loopinvariant`: every temporary
that a case sets before it uses it.

## What the proof needed

- **The facts of `Blocks.v`.** Where the header byte and the four bytes
  of the lengths of a block are in the stream. What the flag of a
  block says about the blocks after it. The lengths of the stream and
  of its data when the list is split. The two arrays split in three
  and put together again.
- **The invariant,** about fifty lines, and ten definitions by place.
- **The case of place 3, with two ways on.** The steps that read a
  header are written twice: once for the first block and once for a
  later one.
- **Each case tried alone.** With an invariant the cases do not depend
  on each other, so one could be tried while the others were set
  aside. A trial took about two minutes, against six for the whole.

The proof is 504 lines, against 370 for one block. `Blocks.v` is 295
lines.

**It stopped nine times, each on a small thing.**

- **Three times at the read of a byte at a place that is not fixed.**
  VST reads a byte of the stream through the list as it is built, and
  asks that the number there is under 256. The fact had to be about
  the numbers of the stream, and was first written about the values in
  memory.
- **Twice on a type written two ways.** A block was a named type in the
  facts and a pair in the contract, and a rewrite did not match. The
  name is now only a way of writing the pair.
- **Twice on names that are words of VST's,** `PRE` and `POST`.
- **Twice in the facts about the output split in three,** on how the
  size of an array is rewritten where the type of its contents depends
  on it.

In the proof of the function it did not stop at the invariant, at the
use of the arrays split in three, or at any step from one place to the
next.

## Limits

- **Stored blocks only.**
- **No empty block.** An empty stored block is a block of Deflate, and
  `inflate` takes it. The contract leaves it out, and the proof does
  not go that way.
- **Only a whole stream in one call,** with `flush` as `Z_FINISH`, all
  the input there and room for all the output, as before.
- **The contract is in its own words.** The stream is a list of blocks.
  Nothing here relates it to `deflate_as` of the specification.
  `spikes/specstream` did that for one block, and it does not carry
  over without an argument over the specification's series of blocks.
  A later spike makes that argument, in one direction: see
  [spikes/specblocks](../specblocks/README.md).
- **It rests on the assumed contract for `memcpy`** of
  `spikes/storedcopy`, which is unproven and unread, and which the
  axiom check does not show.
- **It rests on two transformations of which nothing is proven:** the
  removal of jumps and the split of the structure copies.
- **The contract is ours, and no one has read it.** The two examples
  show that its conditions on the stream can be met. Nothing shows
  that the rest of the precondition can be.
- **The steps for one block are now in three proofs:** unrolled, by an
  invariant for one block, and here. They are copied, not shared.
- **The invariant is for stored blocks.** Other kinds of block need
  more places and more cases.
- **Nothing is said of termination.** The invariant has no measure
  that goes down.
- **The proof names temporaries by their numbers,** as before.
- **There is no window,** as before.
- **It adds to the full check:** its files take about six minutes.
- **One target and one configuration.**
- **Few wrong versions were tried:** two contracts, two streams and
  one invariant.

## What was said beforehand

- **That it would most likely stop at the places in the input and the
  output: a byte read at a place that is a sum, and the arrays split
  in three.** Half so. It stopped three times at the read of the byte,
  on the form of the fact. The arrays split in three stopped twice in
  their own facts, and went through at the first trial where the
  function uses them.
- **That the facts by cases would not carry over, and a hundred or two
  hundred lines of facts about lists would be needed.** So. The fact
  about the four bytes of the lengths is still by cases, on a place
  from 0 to 3 after the blocks before.
- **That the invariant's form would hold.** So.
- **That it would be about as slow as the last proof, five or six
  minutes.** So: about six.
- **Nothing was said of the two other kinds of stop,** the type
  written two ways and the names.

## What it means

- **An invariant with a case that goes back does what unrolling could
  not.** The number of times round is no longer in the proof.
- **The cost of the proof is by case, not by block:** six minutes for
  any number of blocks, against five for one.
- **Trying cases alone made the work quicker,** and should as the
  number of cases grows.
- **The specification's words are a step away.** The stream here is a
  list of blocks, and the specification's is a series of blocks said
  by rules. Joining them needs an argument along the list.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `Blocks.v` | `stream_of`, `data_of`, `stored_blocks`, the facts, and the two examples |
| `StoredBlocks.v` | The contract, the definitions by place, and `body_inflate_stored_blocks` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/storedcopy`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/storedblocks
```

It builds `spikes/storedcopy` first, and what that depends on, and takes
about twenty-eight minutes. `make full` builds each spike once: there
this one takes about six.
