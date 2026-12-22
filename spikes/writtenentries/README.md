# Spike: whether zlib copies only table entries that were written

Run on 2026-12-22 on the project's first target, x86-64 Linux, in the
toolchain container, with CompCert 3.18. Exploratory. Not part of
`make check`. It is run by `make full`.

This is the other half of part two of question 3 of
[Milestone 3](../../docs/design/milestone-3.md). **It is a test and not
a proof.** Nothing here is Rocq.

## The question

The split of a structure copy, ledger entry
[T0004](../../ledger/T0004-structure-copies.md), is stuck on a field
that was never written, where the copy is not. So a VST proof of a
split function has to show that every field it copies has been written.
`inflate`, `inflateBack` and `inflate_table` copy entries of the
decoding tables eighteen times. Whether every entry they copy has been
written had not been looked at. The plan asked for it, "for the four
copies in `inflate_table` first", and named it as a place where a
finding might come.

## The answer

**On every stream tried, yes. No finding came. Nothing is proven.**

1. **`inflate_table`, by reading.** Each of its four copies copies its
   variable `here` into a table. On every path to each of the four, the
   three fields of `here` are assigned first. That is read from the
   source. No tool here checks it.
2. **`inflate` cannot copy a field that was never written, for a reason
   that has nothing to do with `inflate_table`.** `inflateInit2_` sets
   the whole of its state to zero, and the tables are in the state. So
   every entry of them holds bytes that were written, whatever
   `inflate_table` did or did not write. The other tables `inflate`
   reads are the fixed ones, which are constants. This was not in the
   record. It was found here because three damaged decoders were not
   caught in `inflate`: see below.
3. **`inflateBack` has no such help.** `inflateBackInit_` sets nothing
   to zero. There an entry that is copied must be one that
   `inflate_table` wrote. On every stream tried, it was.
4. **The same holds for `inflate` with the help taken away.** With the
   tables of `inflate` made undefined again just after `inflateInit2_`
   has set them to zero, `inflate` still copied only entries that were
   written, on every stream tried.

## What was run

`rewrite.py` makes a copy of the decoder from the patched tree in which
each of the eighteen copies is written field by field, as the split
writes it. `test.c` decodes each stream four ways with it: by `inflate`,
fed whole and then a byte at a time with seven bytes of room, and by
`inflateBack`, fed whole and then a byte at a time. CompCert's
interpreter runs the test. It stops with "Undefined behavior" where a
value that was never written is stored. The same test is built by gcc
and run as an ordinary program, and the interpreter has to give the same
result for every stream.

- **31 valid streams.** 28 made by Python's zlib: stored, fixed and
  dynamic blocks, with and without the zlib wrapper, at several levels
  and strategies. And three made by hand,
  because zlib's compressor never sends a block with no distance code,
  or with one code only, and three of the four copies of `inflate_table`
  are reached only for such a block. Each valid stream has to decode to
  what it was made from: 74 931 bytes in all.
- **Damaged streams.** Valid streams with bits changed, bytes replaced,
  or cut short; headers of dynamic blocks made of random bits; and
  seven made by hand that send a symbol for which the table has no
  code. Of these the test asks only that nothing undefined is done and
  that the two ways of feeding agree.
- **Every one of the eighteen copies is reached.** Measured once, by
  gcov, on the run of 638 streams: the least, the two copies for a block
  with no code at all, 28 times each.

**Run once on 2026-12-22: 31 valid streams and 607 damaged, both as the
decoder is and with the tables of `inflate` undefined after init.** No
undefined step in either, and every result as the ordinary program's.
A little over four minutes each, five interpreters at once. Of the 607,
`inflate` refused 318 as bad data, ran out of input or of room on 138,
and decoded 151 to their end.

**Run by `make`, and so by `make full`: 31 valid and 207 damaged, with
the tables of `inflate` undefined after init.** That is the stricter of
the two. About three minutes, two interpreters at once, 1.5 GB each at
most. The 207 are the first of the 607.

## What was tried against it

**Six damaged decoders, each run both ways.** Each is the decoder's copy
with one change to `inflate_table`. `damaged.py` makes and runs them,
and `make` checks the table below.

| | What was changed | As the decoder is | Tables of `inflate` undefined after init |
|---|---|---|---|
| D1 | No code at all: the value of the entry is not set | Stops, in `inflate_table` | Stops, in `inflate_table` |
| D2 | An entry is written at one place and not at each place it belongs | Stops, in `inflateBack` | Stops, in `inflate` |
| D3 | A code of one bit: the value of the other entry is not set | **Does not stop** | **Does not stop** |
| D4 | The entry that points to a second table is given no value | Stops, in `inflate_fast` | Stops, in `inflate_fast` |
| D5 | A code of one bit: the other entry is not written | Stops, in `inflateBack` | Stops, in `inflate` |
| D6 | No code at all: the second entry is not written | Stops, in `inflateBack` | Stops, in `inflate` |

- **D2, D5 and D6 are what showed point 2.** As the decoder is, each is
  caught in `inflateBack` and passes `inflate`, both ways of feeding.
  The entries they leave unwritten are zero in `inflate`. That is why
  the second way of running was added.
- **D3 leaves nothing unwritten.** The variable still holds the value of
  the last code that was put in the table. So it shows nothing, and it
  is kept to say so: the assignment of the value before the last of the
  four copies is not needed for the copy to be defined.
- **D4 is not about a copy.** `inflate_fast` copies no entry. It reads
  them through a pointer. The interpreter stops there too, on the use of
  a value never written.
- **The damaged decoders are tried on a short list**: seven valid
  streams and the seven damaged ones made by hand.

## What it means for the proofs

- **A proof about `inflate` can take "every entry holds a value" from
  how the state is made.** In the configuration of `proofs/zlib.mk` the
  zeroing is a call to `memset`. So it would rest on a contract for
  `memset`, assumed as the one for `memcpy` is. The record did not name
  `memset` before.
- **A proof about `inflateBack` cannot.** It needs to say which entries
  `inflate_table` wrote: the whole of the first table, and the whole of
  each second table. That is a property of `inflate_table` that no
  contract here states.
- **None of this is needed for the stored blocks**, which use no table.

## What was said beforehand

Said to the owner on 2026-12-22, before the owner left the machine for
some hours: that this half could be tested with CompCert's interpreter,
"which calls a copy of an unwritten field undefined once the copy is
written field by field".

- **So.** It does. D1, D2, D5 and D6 show it.
- **Not foreseen: that for `inflate` the test would be empty.** Its
  state is set to zero, so nothing in its tables is unwritten. The
  damaged decoders showed it.
- **Not foreseen: the first version of the test could catch almost
  nothing.** It gave every run the same memory. What one run wrote was
  there for the next, so only the first run of all could have met an
  entry never written. It was found before anything was recorded, and
  each run now has memory of its own.
- **Not foreseen: the interpreter keeps what freed memory held.** One
  given all the streams was killed after ten minutes. It is now given a
  few streams at a time.
- **The plan said a finding might come here.** None did.

## Limits

- **A test.** 638 streams, and 238 in the run that is repeated. That
  zlib copies only entries that were written is proven for no input.
- **Point 1 and point 2 are read from the source.** Nothing checks
  either. Point 2 also rests on the tables being read only through
  pointers into the state or into the fixed tables, which is read from
  the source as well.
- **The copy written field by field in C is not the split of
  `proofs/lib/Copies.v`.** It is a macro, and what CompCert makes of it
  is not held to the split function.
- **The interpreter follows CompCert C, in one order of evaluation.**
  The theorems of this project are about Clight.
- **Not the configuration of `proofs/zlib.mk`.** The test is one file,
  built with `Z_SOLO`, `NO_GZIP` and `NO_MEMCPY`: no gzip header is
  decoded, and zlib's own loops stand in for `memcpy` and `memset`.
- **What is not run.** `inflateCopy`, `inflateSync`, `inflatePrime`,
  `inflateSetDictionary`, a state used for a second stream, and any
  window but 32 KiB for `inflateBack`.
- **The streams are few.** The damaged ones are drawn at random from
  one seed, and a quarter of them still decode to an end. Which streams
  the seed gives depends on the Python and the zlib of the container,
  since Python's zlib makes the valid ones.
- **The count of how often each copy is reached was measured once**, by
  hand, and is not repeated by `make`.
- **One target.**

## Files

| File | What it holds |
|---|---|
| `rewrite.py` | Makes the decoder's copy: the eighteen copies field by field, the tables of `inflate` undefined after init where asked, and guards on three headers. Fails if it does not find 4, 7 and 7 copies |
| `gen.py` | Makes the streams, from one seed |
| `test.c` | Decodes each stream four ways, each run with memory of its own |
| `run.py` | Runs the test by gcc and in the interpreter, a few streams at a time, and holds one to the other |
| `damaged.py` | The six damaged decoders, and what is expected of each |

## Building

```
make -C spikes/writtenentries
```

It needs the pinned toolchain and the patched zlib tree. What it makes
goes to `build/writtenentries`. About four minutes.
