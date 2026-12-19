# Spike: a stream of stored blocks, in the specification's words

Run on 2026-12-18 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

`spikes/storedblocks` proves a contract for one call of `inflate` that
decodes a raw stream of any number of stored blocks. It says the stream
in its own words: a list of blocks, each a header byte and its data.

The specification says a stream by rules. `blocks r bits out out' rest`
reads a series of blocks from the bits, with `out` the output before
them and `out'` the output after, and `deflate_as` is that from no
output to the end of the stream.

`spikes/specstream` joined the two for one block. For several, nothing
did.

The question was whether the contract can be said with the
specification's `deflate`: for a stream of stored blocks that the
specification accepts, `inflate` writes what the specification says the
stream stands for.

## The answer

**Yes, in one direction, and with the stream still named as a list of
blocks.**

1. **A fact joins the two wordings.** The bytes of a list of stored
   blocks are a Deflate stream of the specification, under any reading,
   and stand for the data of the blocks. The argument goes along the
   list.
2. **The contract in the specification's words follows from the one
   already proven.** Before, it asks that the stream is a Deflate
   stream that stands for `data`, under the reading of RFC 1951 or
   under zlib's. After, the output holds `data`.
3. **Nothing is asked about what the blocks hold.** That `data` is the
   data of the blocks follows from the fact, and from the record's
   theorems that a stream stands for one data only. This is the first
   contract about `inflate` that uses those theorems.
4. **Two streams are shown to be Deflate streams of RFC 1951:** the
   seven bytes of one block and the fourteen of two, from
   `spikes/storedblocks`.

**It went through at the first trial, in both files.**

**It rests on what the earlier contract rests on:** a contract for
`memcpy` that is assumed, and two transformations of which nothing is
proven.

## What was built

| File | Contents | Result |
|---|---|---|
| `BlocksStream.v` | The bytes of a list of stored blocks as a Deflate stream of the specification, and two streams as examples | Eight facts and two examples proven |
| `WholeBlocks.v` | The contract for `inflate` in the specification's words, derived | Proven |
| `AxiomAudit.v` | What nine of the results rest on | Seven on no axioms, two on the six allowed |

## The contract

**Before.**

- `deflate stream data` or `zlib_deflate stream data`: the bytes are a
  Deflate stream and stand for `data`, as RFC 1951 has it or as zlib
  1.4 reads it.
- `stream` is the bytes of a list `bs` of stored blocks:
  `stored_blocks bs` of `spikes/storedblocks`, which asks that each
  block has a header of a stored block and data that is not empty, and
  that only the last has the last-block flag.
- The memory holds `stream`, whose number of bytes fits in 32 bits, and
  there is room for `m` bytes of output, where `m` is at least the
  length of `data`.
- The rest is as in `spikes/storedblocks`: the mode is TYPE, no bits
  are held, there is no window, the stream has no check, and `flush`
  is `Z_FINISH`.

**After.**

- The function answers `Z_STREAM_END`.
- The output holds `data`. Nothing is said of the bytes beyond it.
- The whole of `stream` is counted as read, and the length of `data` as
  written.
- The mode is DONE.

**Four wrong versions fail.** They were tried by hand and are not kept.

- A contract whose output is the data reversed: the derivation stops at
  its last step.
- A contract that does not ask that the list is of stored blocks: the
  derivation stops where the data of the stream is to be shown to be
  the data of the blocks. That shows this derivation cannot be used. It
  does not show that `inflate` is wrong on such a stream.
- The fact with the data of the blocks in the wrong order: its proof
  stops at the first step along the list.
- The bits of a block with the complement before the length: the proof
  stops at its last step, where the two sides are compared.

## The fact

**`stored_blocks_stream`.** If `stored_blocks bs`, and the bytes of
`stream_of bs` are bytes, then
`deflate_as r (stream_of bs) (data_of bs)`, for any reading `r`.

**How it is proven.**

- **The bits of one block.** The bytes of a block are its header, four
  bytes of lengths, and its data. Their bits are the last-block flag,
  `number_bits 2 0`, a pad of five bits, the length as
  `number_bits 16`, its complement as `number_bits 16`, and the bits of
  the data. That is by the facts of `spikes/speclink` about a header
  byte and of `spikes/specstream` about two bytes as a number of 16
  bits, used as they are.
- **Along the list.** Stated for any output before the blocks: the
  blocks of the list take the output `out` to `out` followed by their
  data. The last block is the specification's rule for a last block.
  A block before it is the rule for a block followed by more, and what
  follows it is whole bytes, which the rule for a stored block asks.
- **The whole stream** is that from no output, with nothing left after
  the last block.

**The same, asked of the data alone.** `stored_blocks_are_streams`: if
the data of the blocks are bytes, the bytes of the stream are bytes,
and the fact holds.

## The derivation

- **VST's rule for a contract that asks more and promises less,** as
  in `spikes/speclink` and `spikes/specstream`.
- **`stream_stands_for`.** From `deflate stream data`, with `stream`
  the bytes of stored blocks: `data` is the data of the blocks. The
  fact gives that the stream stands for the data of the blocks, and
  `deflate_unique` of the record gives that it stands for nothing
  else. The same with `zlib_deflate_unique`.

The fact and what it needs are about 130 lines. The derivation is 30.

## Limits

- **The stream is still named in the contract's own words.** Beside
  `deflate stream data`, the precondition asks that `stream` is the
  bytes of a list of stored blocks. The specification has no word for
  "every block is stored". For one block the condition was said by the
  specification's bits; for several it is not.
- **One direction only.** The contract's streams are streams of the
  specification. That a stream of the specification whose blocks are
  all stored is one of the contract's is not shown, and as it stands
  is not so: `stored_blocks` leaves out a block with no data, which is
  a block of Deflate.
- **Two readings, not any.** The derivation uses the theorem that a
  stream stands for one data only, which the record has for the
  reading of RFC 1951 and for zlib's. The fact itself holds under any
  reading.
- **It rests on the assumed contract for `memcpy`** of
  `spikes/storedcopy`, which is unproven and unread, and which the
  axiom check does not show.
- **It rests on two transformations of which nothing is proven:** the
  removal of jumps and the split of the structure copies.
- **Only a whole stream in one call,** with `flush` as `Z_FINISH`, all
  the input there and room for all the output, as before.
- **A raw stream.** Nothing is said of the zlib wrapper or its check.
- **Only one direction about `inflate`.** It says what `inflate` does
  with a stream. It does not say that what `inflate` accepts is a
  stream.
- **The specification has been read only by its author.** The owner's
  review of it is planned, with a guide, and has not been made. The
  contract leans on the specification, and now on its theorems too.
- **The contract is ours, and no one has read it.**
- **Nothing is said of termination.**
- **One target and one configuration.**
- **Few wrong versions were tried:** two contracts and two facts. Two
  of the four fail early, for a reason that shows little.

## What was said beforehand

- **That it would most likely stop at the induction's statement.** Not
  so. It did not stop at all. The statement for any output before the
  blocks was written at the start, and it served.
- **That the pieces for one block would serve as they are.** So.
- **That it would be under 200 lines, and under a minute in the full
  check.** The first not quite: about 230 lines in the two files,
  beside the statement of the contract. The second so: about half a
  minute.
- **That the precondition would keep the list of blocks.** So.

## What it means

- **The link for a family of streams that is not bounded cost a little
  more than the link for one block,** and no work in VST beyond one
  use of its rule.
- **The record's theorems about the specification are of use in a
  contract about the C code.** Uniqueness let the contract ask nothing
  about what the stream holds.
- **A contract for the code in its own words first, then a fact that
  joins the wordings,** has now served three times.
- **To drop the list from the precondition, the specification would
  need a way to say which blocks a stream has.** That is a question
  for the specification, not for this spike.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `BlocksStream.v` | `block_bits`, `blocks_of_stored`, `stored_blocks_stream`, `stored_blocks_are_streams`, and the two examples |
| `WholeBlocks.v` | The contract, `stream_stands_for`, `blocks_stream_sub` and `body_inflate_blocks_stream` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/storedblocks`, and the files of `spikes/speclink` and `spikes/specstream`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the specification
and the patched zlib tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/specblocks
```

It builds `spikes/storedblocks` first, and what that depends on, and
takes about half an hour. `make full` builds each spike once: there
this one takes about half a minute.
