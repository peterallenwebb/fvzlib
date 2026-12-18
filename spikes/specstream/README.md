# Spike: a whole stream, in the specification's words

Run on 2026-12-17 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

`spikes/storedcopy` proves a contract for one call of `inflate` that
decodes a whole stream and says what is written. The contract says the
stream in its own words: a header byte with two conditions on it, two
bytes of a length, two of its complement, and the data.

The specification says a stream differently. `deflate_as r bytes data`
holds when the bits of the bytes are a series of blocks that stands for
`data`. A stored block there is a pad, the length as `number_bits 16`,
its complement as `number_bits 16`, and the bits of the data.

Nothing related the two. `spikes/speclink` had related one fact, about
the header byte.

The question was whether the contract can be said with
`deflate_as`: for a stream that the specification accepts, `inflate`
writes what the specification says the stream stands for.

## The answer

**Yes, for the one kind of stream the contract covers.**

1. **A fact joins the two wordings,** in pure Rocq. A stream of the
   specification whose first block is stored and is the last is five
   bytes and then its data, and the five bytes meet the conditions of
   the contract. It holds under any reading.
2. **The contract in the specification's words follows from the one
   already proven.** The function is not gone through again.
3. **The other direction holds too.** Every stream the earlier contract
   takes, whose data are bytes, is such a stream of the specification.
   So nothing is lost by the new wording.

**It rests on what the earlier contract rests on:** a contract for
`memcpy` that is assumed, and two transformations of which nothing is
proven.

## What was built

| File | Contents | Result |
|---|---|---|
| `StoredStream.v` | The two wordings of a stream that is one stored block, joined in both directions | Seven facts proven. The audit prints five, each on no axioms |
| `WholeStream.v` | The contract for `inflate` in the specification's words, derived; and the earlier contract's streams as streams of the specification | The contract proven, on the six allowed axioms; the fact about the streams on none |
| `AxiomAudit.v` | What the eight results rest on | Six on no axioms, two on the six allowed |

`StoredStream.v` uses the specification and the record's facts about
bits. It uses nothing of VST and nothing of zlib.

## The contract

**Before.**

- `deflate_as r stream data`: under the reading `r`, which may be any,
  `stream` is a Deflate stream and stands for `data`.
- The bits of `stream` begin with `true :: number_bits 2 0`: the first
  block has BFINAL set and is of type 0. That is how the rules of
  `blocks` begin a stored block that is the last.
- `data` is not empty.
- The memory holds `stream`, and there is room for `m` bytes of output,
  where `m` is at least the length of `data`.
- The rest is as in `spikes/storedcopy`: the mode is TYPE, no bits are
  held, there is no window, the stream has no check, and `flush` is
  `Z_FINISH`.

**After.**

- The function answers `Z_STREAM_END`.
- The output holds `data`. Nothing is said of the bytes beyond it.
- The whole of `stream` is counted as read, and the length of `data` as
  written.
- The mode is DONE.

**Six wrong versions fail.** They were tried by hand and are not kept.

- A contract that allows empty data: the derivation stops where the
  data must be shown not to be empty.
- A contract whose output is the data reversed: the derivation stops at
  its last step.
- Three contracts for other streams: a first block that is stored and
  not the last, a first block with fixed codes, and any stream at all.
  On each the fact about the stream's bytes does not apply, and the
  derivation stops there. That shows this derivation cannot be used for
  them. It does not show that `inflate` is wrong on them.
- The fact itself, with the length said to be the complement: its proof
  stops at the last arithmetic.

No weaker version was tried. `spikes/storedcopy` found that a contract
that says less is proven as readily, and that holds here too.

## The fact

**From the specification's words.** `stored_stream_bytes`: if
`deflate_as r bytes data`, and the bits of `bytes` begin with
`true :: number_bits 2 0`, then `bytes` is `b`, `l0`, `l1`, `n0`, `n1`
and then `data`, where

- the bits of `b` are `true`, `number_bits 2 0` and a pad;
- each of the five is a byte, and so is each of `data`;
- the length of `data` is `l0 + 256 * l1`;
- `l0 + 256 * l1` and `n0 + 256 * n1` add up to 65535.

**How it is proven.**

- The rules of `blocks` and `block_body` leave one case: one stored
  block.
- Nothing follows the block. What is left after the last block is
  under eight bits, and after a stored block it is whole bytes.
- So the number of bits is 3, the pad, 32 and eight for each byte of
  data, and it is eight for each byte of the stream. The pad has five
  bits, and the stream has five bytes more than the data.
- The bits are then split byte by byte, since each byte has eight.
- Two bytes whose bits are `number_bits 16 n` are `n`, low byte first.
  That is by the record's facts about the value of bits.
- The bits of the data are the bits of the last bytes of the stream, so
  those bytes are the data, by a fact of the record.

**And back.** `bytes_stored_stream`: five such bytes and then the data
are such a stream.

## What the derivation needed

- **VST's rule for a contract that asks more and promises less,** as
  in `spikes/speclink`.
- **The fact, used before the earlier contract's values are given.**
  In `spikes/speclink` the values were at hand. Here the five bytes come
  out of the fact, so the conditions are taken out first.
- **The header byte's two wordings,** from `spikes/speclink`.
- **The length of a list said two ways.** The specification counts with
  natural numbers, and the contract with integers.

The fact and what it needs are about 130 lines. The derivation is 30.

**It stopped four times, each on a small step.** A tactic took an
equation apart further than was meant. Arithmetic did not see through
the definition of a byte. In the other direction, a rewrite was not
needed, and a list of five bytes had to be built by hand. None was on
the argument about the pad.

## Limits

- **One kind of stream:** one stored block, the last, with data that is
  not empty. The conditions for that are part of the contract, beside
  `deflate_as`.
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
  contract now leans on the specification.
- **The contract is ours, and no one has read it.**
- **No check of every pair of bytes was run.** It was expected to
  serve, and it would have been slow: the specification's numbers are
  natural numbers in unary. How slow was not measured.
- **Nothing is said of termination.**
- **One target and one configuration.**
- **Few wrong versions were tried,** and three of the six fail only
  because the fact does not apply.

## What was said beforehand

- **That it would most likely stop at the fact.** It stopped there
  four times, each small, and went through. The argument about the pad
  and the bytes went through at the first trial.
- **That the fact would take one or two hundred lines.** So: about 130.
- **That two bytes as a number of 16 bits would go through by a check
  of all 65536 pairs.** Not so. No check was run: the record's facts
  about the value of bits serve.
- **That the derivation was known ground.** So.
- **That it would add under a minute to the full check.** So: about
  half a minute.
- **That the other direction was a fallback.** It was not needed as
  one, and is proven as well.
- **The specification was called reviewed.** That was not right: it
  has been read only by its author.

## What it means

- **This is the first statement here of the kind the project is
  after:** the specification says the stream stands for this data, and
  `inflate` writes this data. It is for one kind of stream, and on the
  assumptions above.
- **The link cost no work in VST.** It is pure Rocq over the
  specification, and one use of VST's rule.
- **The same shape should serve as more is proven of `inflate`:** a
  contract in its own words first, then a fact that joins the wordings.
- **What stands before a wider statement is in the function, not in
  the link:** other kinds of block, several blocks, a call that leaves
  before the end, and the window.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `StoredStream.v` | `stored_stream_bytes`, `bytes_stored_stream`, and the facts they need |
| `WholeStream.v` | The contract, `stored_stream_sub`, `body_inflate_stored_stream` and `copy_streams_are_streams` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/storedcopy` and the files of `spikes/speclink`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the specification
and the patched zlib tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/specstream
```

It builds `spikes/storedcopy` first, and what that depends on, and takes
about twenty-three minutes. `make full` builds each spike once: there
this one takes about half a minute.
