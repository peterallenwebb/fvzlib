# Where zlib 1.4 and RFC 1951 differ: Deflate

Written 2026-12-03, as part of [Milestone 2](milestone-2.md). This is the
table of differences that section 4 of its specification asks for, as far
as it goes today.

There are two definitions of which bytes are a Deflate stream:

- **`deflate`,** in `spec/format/Deflate.v`. RFC 1951 as the
  [reading notes](deflate-reading-notes.md) decided to read it.
- **`zlib_deflate`,** in `spec/format/DeflateZlib.v`. What zlib 1.4
  accepts, in its default configuration.

Both are the same relation, `deflate_as`, given a *reading*: a record of
four choices. The two readings differ in all four, and in nothing else.
Each row below is one field of the record.

## The table

| | RFC 1951 | zlib 1.4 | So zlib accepts | In the manual |
|---|---|---|---|---|
| R1a | The literal and length code is a Huffman code. Read as: its lengths are full, leaving no code unused. The one exception the RFC names is for distance codes. | Also accepts a single code of one bit, when it is the code for the end of the block | More | No |
| R1b | "One distance code of zero bits means that there are no distance codes used at all (the data is all literals)." Read as: exactly one length, and it is zero. | Accepts any number of distance code lengths that are all zero | More | No |
| R2 | "5 Bits: HDIST, # of Distance codes - 1 (1 - 32)" | Rejects a dynamic block that declares more than 30, with "too many length or distance symbols" | Less | Not as such. See below. |
| R4 | Length code 284 has 5 extra bits and stands for 227 to 257. Code 285 stands for 258. | Accepts code 284 with all five extra bits set, as length 258 | More | No |

The specification asks which of the two the acceptance set for zlib
follows. In every row it follows zlib: `zlib_deflate` is what zlib
accepts, right or wrong.

**None of the four is a safety matter, as far as was seen.** In R2 zlib
refuses a stream. In the other three it decodes one more stream, to data
that `zlib_deflate` defines. The build with the address and
undefined-behavior checkers reports nothing on any case for them.

### R2 and the manual

`zlib.h` says of the format only that a deflate stream "is itself
documented in RFC 1951". It does not say that zlib takes fewer distance
codes than the RFC's field allows.

It does name a build option. Under `zlibCompileFlags`:

> 20: PKZIP_BUG_WORKAROUND -- slightly more permissive inflate

In `inflate.c` the test for more than 30 distance codes, and for more than
286 literal and length codes, is compiled only when that option is not
defined. So the manual says that a more permissive inflate can be built.
It does not say what the default refuses.

## In the ledger

The specification of the milestone says that a difference the manual
does not document goes in the ledger. By the table that is all four, and
since 2026-12-07 each has an entry. The entries are of a class of their
own, D for difference. They are not filed as findings, since none is
known to be a fault of zlib.

| | Entry |
|---|---|
| R1a | [D0001](../../ledger/D0001-inflate-literal-code-of-end-of-block-only.md) |
| R1b | [D0002](../../ledger/D0002-inflate-distance-code-lengths-all-zero.md) |
| R2 | [D0003](../../ledger/D0003-inflate-more-than-30-distance-codes.md) |
| R4 | [D0004](../../ledger/D0004-inflate-length-code-284-as-258.md) |

Each gives the text of the RFC, the lines of zlib's source, the input
that shows the difference with what each decoder answers, and where the
definitions state it.

## Where each row is stated

| | The field of the reading | The lemma that says exactly how the fields differ |
|---|---|---|
| R1a | `is_literal_code` | `literal_codes_differ` |
| R1b | `is_distance_code` | `distance_codes_differ` |
| R2 | `most_distance_codes` | `most_distance_codes_differ` |
| R4 | `length_values` | `length_values_differ` |

The lemmas are in `spec/format/DeflateZlibFacts.v`. Each is an
equivalence, or for R2 two numbers. For example `length_values_differ`
says that zlib's table gives a symbol and its extra bits a value exactly
when the RFC's table does, or when the symbol is 284, the extra bits are
31 written in five bits, and the value is 258.

## What follows for streams

`common` is the RFC's reading with at most 30 distance codes. It is also
zlib's reading without its three leniencies. The theorem
`common_is_both` says that a stream under `common` is a stream under
both readings, with the same data. In words:

- an RFC stream in which no dynamic block declares more than 30 distance
  codes is a stream for zlib;
- a stream for zlib that uses none of the three leniencies is an RFC
  stream.

It follows from `deflate_as_more`: a reading that allows more, field by
field, has more streams.

## What shows each row

| | An input, in `tests/differential/deflate_cases.txt` | What the build checks |
|---|---|---|
| R1a | `dynamic_end_only` | zlib decodes it. It is a stream under zlib's reading: `zlib_takes_end_only`. It is not an RFC stream, for any data: `rfc_has_no_end_only`. |
| R1b | `dynamic_two_distance_lengths_zero` | The same: `zlib_takes_two_zero_distances`, `rfc_has_no_two_zero_distances` |
| R2 | `dynamic_31_distance_codes`, `dynamic_32_distance_codes` | zlib rejects both. Each is an RFC stream: `rfc_takes_31_distance_codes`, `rfc_takes_32_distance_codes`. Neither is a stream under zlib's reading: `zlib_has_no_31_distance_codes`, `zlib_has_no_32_distance_codes`. |
| R4 | `length_284_all_bits` | zlib decodes it. It is a stream under zlib's reading: `zlib_takes_284_for_258`. It is not an RFC stream: `rfc_has_no_284_for_258`. |

The examples named are in `spec/format/DeflateZlibTests.v`.

**So each difference is real,** in the definitions: for each row there
are bytes that are a stream under one reading and proven not to be under
the other. `zlib_takes_more` and `zlib_takes_less`, in
`spec/format/DeflateStreamFacts.v`, say that neither reading has all the
streams of the other. This was added on 2026-12-04, when the second
direction of the theorem about the decoder was proven.

## Why this is thought to be the whole list

It is evidence, not proof.

- **In every full build,** the decoder under zlib's reading and zlib
  itself agree on each of the 1851 inputs of the fixed set, with no
  exception: on whether the input is decoded, to what data, and from how
  many bytes.
- **Outside the build,** `tools/explore_deflate.py` made 108,218 streams
  by small changes to the seeds of the fixed set. On every one, zlib and
  a decoder with these four differences agree. That run used a decoder
  kept as test code. It was repeated on one of the two sets of inputs
  with the definition of `DeflateZlibFacts.v`, and
  [the record](../history/milestone-2.md) has the result.
- **In a campaign of ten million inputs,** run on 2026-12-06 and
  2026-12-07, zlib and the decoder under zlib's reading differed on
  none. zlib and the decoder under the RFC's reading differed on 3974,
  each accounted for by rows of this table.
  [The record](../history/milestone-2.md#2026-12-07) has the counts.

## Not differences

Two places were found where zlib and the RFC's decoder refuse the same
bytes at different points. Neither changes which bytes are a stream.

- **A block with no code for its end.** zlib rejects it when it has read
  the code lengths. No rule of the relation rejects it, but such a block
  cannot end, so no stream has one.
- **An empty code length code.** The RFC's reading rejects it as not
  full. zlib reads on, takes every code length to be zero, and then
  rejects the block for having no code for its end.

## The zlib stream

The table is about the compressed data. Around it a zlib stream has a
header of two bytes and a checksum, which RFC 1950 defines. Since
2026-12-04 there are two definitions of that too, in
`spec/format/ZlibStream.v`:

- **`zlib_stream`,** the header and checksum of RFC 1950 around a Deflate
  stream as RFC 1951 has it.
- **`zlib_1_4_stream`,** the same around a Deflate stream as zlib reads
  it.

Both are one relation, `zlib_stream_as`, given a reading of Deflate. So
they differ in the four rows of the table and in nothing else. The
examples `zlib_1_4_takes_284_for_258` and `rfc_takes_31_distance_codes`
in `spec/format/ZlibTests.v` show one row each way.

**No difference is known in the header or the checksum.** As `inflate.c`
reads, zlib asks that the two bytes of the header be a multiple of 31,
that the method be 8, that the window be no more than 32K, and that the
last four bytes be the Adler-32 of the data. That is what the RFC asks.

**A test now bears on this, beside the reading.** Since later on
2026-12-04 every full build gives zlib streams to zlib and to both
decoders. The part of `make differential` that does it is
`tools/zlib_differential.py`.

- **Every pair of header bytes is tried,** all 65,536, each before the
  same short stream. zlib and both decoders answer the same for every
  pair: 32 are a header and the stream is decoded, 34 are a header that
  names a dictionary, and 65,470 are invalid.
- **On every other input of the set** the decoder for `zlib_1_4_stream`
  and zlib agree: on whether the bytes are decoded, to what data, from
  how many bytes, and on what dictionary is needed. No case is an
  exception.
- **The four rows of the table are there again,** each as a zlib stream,
  and zlib and the RFC's reading differ on them as the table says.

That is a test of a fixed set. It is evidence that the reading of
`inflate.c` is right, and not a proof.

zlib has one more rule that it does not use as built. Under
`INFLATE_STRICT` it rejects a distance greater than the window the header
names. Neither definition has that rule: see reading note Z1.
The test has a stream whose header names a window of 256 bytes and whose
data has a distance of 300. zlib 1.4, in each of its three builds, decodes
it, as both definitions say.

## What is missing

- **The converse of `common_is_both`:** that bytes which are a stream
  under both readings, for the same data, are a stream under `common`.
  The theorem about the decoder is now proven in both directions, and
  this does not follow from it at once: it needs two runs of the decoder
  on the same bytes to be compared.
- **A proof that `zlib_deflate` is what zlib accepts.** That would be a
  proof about zlib's C, which is a later milestone.
- **The search of the manual was of `zlib.h` only,** for the words that
  name these things. The FAQ and the other files of zlib's `doc`
  directory were searched for the same words and say nothing of them.
- **zlib with a window other than 32K.** The test of the zlib stream
  calls `inflateInit` and `uncompress`, which ask for 32K. With
  `inflateInit2` and a smaller window, or a window of 0, zlib treats the
  header otherwise. That is not tested and not specified.
- **Windows smaller than 32K, preset dictionaries, and the gzip wrapper**
  are outside the definitions.
