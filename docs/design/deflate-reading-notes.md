# Reading RFC 1951: what it leaves open

Written 2026-12-02, as the first step of
[Milestone 2](milestone-2.md), before any definition was written.

Sections 1.4, 1.5, 2 and 3 of RFC 1951 were read sentence by sentence, and
each sentence has an entry in `trace/deflate.toml`. This file lists the
places where the reading did not settle what the format is. Each is a
question the Layer 1 definition has to answer, and most are places where a
decoder has to choose.

For each, "zlib 1.4" says what its source does, as read from `inflate.c`
and `inftrees.c` of the pinned release in the default configuration.
When this was written none of it had been tested. R5 was settled later the
same day. **On 2026-12-03 what is said of zlib under R1, R2, R4, R6, R7
and R8 was seen by running it,** on the cases of
`tests/differential/deflate_cases.txt`, in every full build. Each case
there names the note it is for. On the cases tried, nothing that was read
turned out otherwise. For R9, zlib counts the same bytes used as the
model for each stream with bytes after it. R3 has no case of its own, and
the cases do not try every clause of the others.

Nothing here is a finding about zlib. A decoder that rejects a stream the
RFC allows, or accepts one it leaves undefined, is a difference to record.
It is not a defect in the sense of the ledger until it is checked.

## Summary

| | Question | RFC | zlib 1.4, as read |
|---|---|---|---|
| R1 | May a code leave codes unused, or use one twice? | Allows one case of an unused code. Silent on the rest. | Rejects every over-full set. Accepts an unused code only when the longest code is one bit, and never for the code-length code. |
| R2 | How many distance codes may a dynamic block declare? | 1 to 32 | 1 to 30 |
| R3 | How long may a code be? | Not stated in one place | 15 bits, and 7 for the code-length code |
| R4 | Is length code 284 with all extra bits set valid? | The table stops one short of it | Accepted, as length 258 |
| R5 | In what order are extra bits read? | Two sentences that seem to disagree | Least significant bit first |
| R6 | What does a repeat mean with nothing before it, or past the end? | Silent | Rejected |
| R7 | What if a symbol that "will never occur" occurs? | Silent | Rejected |
| R8 | Must NLEN be the complement of LEN? | Stated as a fact | A mismatch is rejected |
| R9 | Where does a stream end? | After the last block. Silent on the bits left in its byte. | Ignores them |
| R10 | Is the overview right about every block? | It describes a dynamic block only | Not applicable |
| R11 | What length has a code-length symbol whose length is not sent? | Silent | Zero |
| R12 | Are BTYPE and the fixed distance codes numbers or codes? | Written as numerals, and as "5-bit codes" | BTYPE a number, least significant bit first. The distance codes Huffman codes. |

R2 is the one place where the reading shows zlib and the RFC apart. R1
and R4 are places where the RFC is open and zlib has chosen.

## What was decided

On 2026-12-02 the project's owner decided R1, R2 and R4 the same way: the
relation follows the RFC's text as literally as it can be read, and the
acceptance set of zlib records where zlib differs. The relation is
`spec/format/Deflate.v`.

| | In the relation | So zlib 1.4, as read |
|---|---|---|
| R1 | A code is full: it leaves no code unused and asks for none twice. A distance code may also be a single code of one bit, or exactly one code length that is zero. | Accepts more: a literal and length code of one symbol, and any number of distance lengths that are all zero |
| R2 | Up to 32 distance codes | Accepts less: at most 30 |
| R4 | Code 284 stands for 227 to 257 only | Accepts more: 258 as well |

The other seven were settled by the reading itself, each as its section
says.

R11 and R12 were added on 2026-12-09. They are two places where the
relation had already chosen and no note said so. A reading of the text by
models found them:
[the record](../reviews/deflate-specification-model-reading.md), D1 and
D2. Neither has been put to the project's owner as a decision. In each
the relation does the one thing that makes zlib's own streams decode.

Since 2026-12-03 the right-hand column is a definition too. The relation
takes a reading, and `spec/format/DeflateZlib.v` has the one zlib
follows. [deflate-differences.md](deflate-differences.md) is the table
of where the two differ.

## R1. Codes that are not full, and codes that are over-full

**What the RFC says.** Section 3.2.1 calls the codes Huffman codes, which
it defines as optimal prefix codes. An optimal code for two or more
symbols leaves no code unused. Section 3.2.7 then allows one exception:

> If only one distance code is used, it is encoded using one bit, not zero
> bits; in this case there is a single code length of one, with one unused
> code.

It also allows a distance code with no symbols at all, "the data is all
literals".

**What is open.**

- **Over-full.** Code lengths such as (1, 1, 1) ask for more codes of a
  length than exist. The algorithm of section 3.2.2 would give two symbols
  the same code. The RFC does not say such lengths are invalid.
- **Not full, other than the one case.** A literal and length code with a
  single symbol. A code-length code with a single symbol. A distance code
  with lengths (2, 2, 2). The RFC does not say.

**zlib 1.4, as read.** `inflate_table` in `inftrees.c` rejects an
over-full set of lengths for all three codes. It accepts a set that is not
full only if the longest code is one bit, and for the code-length code it
never does. It accepts a set with no symbols at all, and reports an error
only when a code from it is needed.

**In the relation.** A list of lengths is a code when it is full: it
takes up the whole space of codes, no less and no more. That is `full`. A
distance code may instead be one of the two cases the RFC names, read as
they are written:

- `single_code`: exactly one length is not zero, and it is one;
- `no_code`: there is exactly one length, and it is zero. "One distance
  code of zero bits" is read as one code, not as several. A block that
  declares five distance codes, all of length zero, is not covered by the
  sentence.

zlib accepts more than this in two ways. It accepts a literal and length
code with a single symbol of one bit, which is a block that holds nothing
but its own end. And it accepts any number of distance lengths that are
all zero.

**What "used" is taken to mean.** Added on 2026-12-25, by the owner's
decision, from the collaborator's review of the specification
([what stands](../reviews/milestone-2-specification-review-response.md)). The RFC's sentence is about one distance
code being "used". The definition looks at the lengths a block gives,
and not at the symbols it goes on to use. So a block that gives two
distance symbols a code of one bit each, and uses only one of them, has
a full code and is a block: both readings and zlib take it, and it is
the fixed case `review_two_distance_codes_one_used`. Nor does the
definition ask that a code suit how often each symbol occurs. The
reviewer read the sentence the other way first, and agrees with this
reading.

## R2. The number of distance codes

**What the RFC says.** Section 3.2.7:

> 5 Bits: HDIST, # of Distance codes - 1 (1 - 32)

Section 3.2.6 says of the fixed code that "distance codes 30-31 will never
actually occur in the compressed data". Section 3.3 says a compliant
decompressor "must accept the full range of possible values defined in the
previous section".

**zlib 1.4, as read.** `inflate.c` rejects a dynamic block that declares
more than 30 distance codes, with the message "too many length or distance
symbols". The test is compiled unless `PKZIP_BUG_WORKAROUND` is defined,
and the default configuration does not define it.

**So.** A dynamic block that declares 31 or 32 distance codes, and gives
codes 30 and 31 a length, is inside the range the RFC states. zlib rejects
it. This is a candidate for the table of differences, on the side of zlib
accepting less. It is not a safety matter: zlib refuses a stream.

For the count of literal and length codes the two agree. The field can
express 257 to 288, the RFC gives the range as 257 to 286, and zlib
rejects more than 286.

## R3. The longest code

Section 3.2.1 says the codes "must not exceed certain maximum code
lengths" and gives no number. The algorithm of section 3.2.2 uses
`MAX_BITS` and does not define it.

The numbers follow from section 3.2.7. A code length for the literal,
length and distance codes is a symbol from 0 to 15, so 15 is the longest.
A code length for the code-length code is a 3-bit integer, so 7 is the
longest.

## R4. Length code 284 with all five extra bits set

The table of section 3.2.5 gives code 284 five extra bits and the lengths
227 to 257. Five bits have 32 values, and 227 to 257 is 31 lengths. The
32nd value would be length 258, which the table gives to code 285 with no
extra bits.

The RFC does not say whether code 284 with extra bits 11111 is valid.

**zlib 1.4, as read.** The table in `inftrees.c` gives code 284 the base
227 and five extra bits, and nothing checks the sum. So it is accepted,
and stands for length 258.

**In the relation.** The table is followed. Code 284 with all its extra
bits set stands for nothing, so a stream that uses it is not a stream.
This is a row in the table of differences, on the side of zlib accepting
more. A test in `spec/format/DeflateTests.v` shows that this is the only
row of either table that does not use all its extra bits.

## R5. The order of extra bits

Section 3.1.1:

> Data elements other than Huffman codes are packed starting with the
> least-significant bit of the data element.

Section 3.2.5, of the extra bits of a length:

> The extra bits should be interpreted as a machine integer stored with
> the most-significant bit first, e.g., bits 1110 represent the value 14.

Read as rules about packing, these disagree. The reading taken here is
that the first is the rule, since extra bits are a data element and not a
Huffman code, and that the second says only how the written string "1110"
is read as a number, with the most significant digit on the left, as
section 3.1 says of all its diagrams.

**zlib 1.4, as read.** It reads extra bits as a number whose first bit is
the least significant, which is the first rule.

**Settled, later on 2026-12-02.** Streams made by zlib's own compressor
that use extra bits, for lengths and for distances, were decoded by the
model, and the relation gives each the data it was made from. Had the
order been the other way the data would have differed. The tests are
`zlib_far` and `zlib_run` in `spec/format/DeflateDecodeTests.v`.

**From the RFC alone, for the repeat bits.** Added on 2026-12-09, from
the same reading by models. Section 3.2.7 has an example for symbol 16,
at lines 704 to 707 of `references/rfc1951.txt`:

> Example: Codes 8, 16 (+2 bits 11), 16 (+2 bits 10) will expand to 12
> code lengths of 8 (1 + 6 + 5)

The second repeat is of 5, so "10" stands for two: three and two more.
That is the written string read as a numeral, most significant digit on
the left, as this note takes section 3.2.5 to mean. It does not say in
which order the two bits lie in the stream. Section 3.1.1 says that.

## R6. Repeats in the list of code lengths

Symbol 16 means "Copy the previous code length 3 - 6 times". The RFC says
that repeats may run from the literal and length lengths into the distance
lengths. It does not say:

- what symbol 16 means as the very first symbol, when there is no previous
  length;
- what a repeat means when it would give more lengths than the HLIT +
  HDIST + 258 the block declares.

**zlib 1.4, as read.** Both are rejected, with "invalid bit length
repeat".

**For the definition.** Both are to be invalid. No other reading gives
them a meaning.

## R7. Symbols that "will never actually occur"

Literal and length values 286 and 287 have codes in the fixed code, and
distance codes 30 and 31 have codes in the fixed code and may be given
them in a dynamic one. The RFC says each "will never actually occur in the
compressed data". It does not say what a decoder does when one occurs.

**zlib 1.4, as read.** The decoding tables in `inftrees.c` give these
symbols no valid entry, so decoding one is an error.

**For the definition.** A stream in which one occurs is to be invalid.

## R8. LEN and NLEN

> NLEN is the one's complement of LEN.

The RFC states it as a fact about the format and does not say what a
decoder does when it is false. Under the reading that the format is
exactly what the RFC describes, such bytes are not a stream.

**zlib 1.4, as read.** Rejected, with "invalid stored block lengths".

The bits skipped before LEN are "ignored", so they may have any value.

## R9. Where a stream ends

A stream ends with the block whose BFINAL bit is set. That block need not
end at the end of a byte. The RFC does not say what the remaining bits of
its last byte hold, and says nothing of bytes after it, which are outside
the format.

**For the definition.** The decoder reports how many bytes were used,
counting the last byte in part as a whole byte. The remaining bits may
have any value. The zlib wrapper of RFC 1950 then puts its trailer at the
next byte.

## R10. The overview is loose

Section 2 says:

> Each block consists of two parts: a pair of Huffman code trees that
> describe the representation of the compressed data part, and a
> compressed data part.

That is true of a dynamic block. A fixed block does not carry its codes,
and a stored block has none. Section 2 also says each block "is compressed
using a combination of the LZ77 algorithm and Huffman coding", which a
stored block is not.

Section 3 is exact where section 2 is loose, and the definition follows
section 3. The entries for these sentences in the trace file say so.

## R11. Code-length symbols whose length is not sent

Added on 2026-12-09. A dynamic block sends HCLEN + 4 lengths for the
code-length alphabet, in the order 16, 17, 18, 0, 8, and so on. HCLEN + 4
is from 4 to 19, and the alphabet has 19 symbols. The RFC does not say
what length the symbols have whose lengths are not sent.

**zlib 1.4, as read.** `inflate.c`, lines 817 and 818, sets them to
zero.

**In the relation.** Zero, which means the symbol has no code.
`code_length_code` in `Deflate.v` says so. No other reading lets a block
send fewer than 19 lengths, and zlib's own compressor does.

## R12. BTYPE, and the fixed distance codes

Added on 2026-12-09. R5 is about extra bits. Two more things are written
in the RFC in a way that could be read either as a number or as a code.

- **BTYPE.** Section 3.2.3 says "next 2 bits BTYPE" and lists the types
  as 00, 01, 10 and 11. BTYPE is not a Huffman code, so by section 3.1.1
  it is packed from its least significant bit. A dynamic block, "10", has
  the bits 0 and then 1 in the stream.
- **The fixed distance codes.** Section 3.2.6 says "Distance codes 0-31
  are represented by (fixed-length) 5-bit codes". The section begins "The
  Huffman codes for the two alphabets are fixed". So they are Huffman
  codes of five bits each, packed from the most significant bit, and not
  numbers of five bits.

**In the relation.** As above. BTYPE is `number_bits 2 btype`. The fixed
distance code is the code of the lengths `repeat 5 32`.

**zlib 1.4.** The same, as read. Streams made by zlib with fixed and with
dynamic blocks decode under the relation, in the fixed set of every full
build. Read the other way they would not.

## RFC 1950 and the manual

Section 2 of RFC 1950 and the manual's text for `uncompress` were read the
same way on the same day, and are traced in `trace/zlib.toml`. The zlib
stream was defined from section 2 on 2026-12-04, in
`spec/format/ZlibStream.v`, and `uncompress` was specified from the
manual's text later that day, in `spec/api/Uncompress.v`. Two questions
came up in the reading, Z1 and Z2, and two more when the specification
was written, Z3 and Z4.

### Z1. Does the window size in the header limit the distances?

RFC 1950 says CINFO "is the base-2 logarithm of the LZ77 window size,
minus eight". It does not say that a stream whose header gives a window of
1K may not contain a distance of 2K. RFC 1951 has no notion of a window
smaller than 32K: its only rule is that a distance cannot reach back past
the start of the output.

**zlib 1.4, as read.** With the default window of 32K it does not compare
distances with the window size in the header. The comparison is compiled
only under `INFLATE_STRICT`, which the default configuration does not
define.

**For the definition.** Decided on 2026-12-04: for now the definition
does not limit distances by the window in the header, under either
reading. It then says no more than the RFC says, and agrees with zlib as
built. `distance_beyond_the_header_window` in `spec/format/ZlibTests.v` is
a stream whose header names a window of 256 bytes and whose data has a
distance of 300. The question is to be looked at again when windows
smaller than 32K are specified.

**zlib 1.4, as run.** Later on 2026-12-04 that stream was put in the fixed
set of `make differential`, as `distance_beyond_the_header_window` in
`tests/differential/zlib_cases.txt`. zlib decodes it, in each of the three
builds, through `inflate` after `inflateInit` and through `uncompress`.
Those ask for a window of 32K. What zlib does when the caller asks for a
smaller window, or for the window of the header, was not run.

**A question the note did not weigh.** Added on 2026-12-09, from the
reading by models, S2 of its record. Section 2.3 of RFC 1950 says a
compressor "must produce streams with correct CMF", and a decompressor
"must check CMF, FLG, and ADLER32". Is a CMF that names a window of 256
bytes "correct" for data with a distance of 300? If it is not, such
bytes are no stream as the RFC has it, and `zlib_stream` takes too much.
The decision above stands until the owner looks at it again.

**With a smaller window, the answer depends on where the caller
pauses.** Added on 2026-12-25, by the owner's decision, from the
collaborator's review of the specification, its finding F1
([what stands](../reviews/milestone-2-specification-review-response.md)). What is said above of zlib holds for the
window of 32K. The question left open above, what zlib does when asked
for a smaller window, was run:

- **The stream.** Fourteen bytes. The header names a window of 256
  bytes. The data is 257 bytes, then a length of 3 at a distance of
  257.
- **With the window of 32K,** which `inflateInit` and `uncompress` ask
  for, zlib takes it however the caller pauses.
- **Asked by `inflateInit2` for a window of 256 bytes,** by 8 or by 0
  for the header's own, the same zlib takes it when it is given whole,
  and answers "invalid distance too far back" when the first call has
  7 or 8 bytes of input, or room for 257, 258 or 259 bytes of output.
  The reviewer found it and the assistant ran it again.
- **Why.** Within one call a copy can reach output that the call has
  written. Between calls zlib keeps as much history as the window it
  was asked for.

The decision of 2026-12-04 stands for `zlib_stream` and `uncompress`.
For what comes next the owner decided on 2026-12-25: the first claim
about `inflate` is for the window of 32K only; the streaming model
keeps apart the window the header names, the window the caller asked
for, the history kept and the output of the present call; and that the
result does not depend on where the caller pauses is claimed only with
a condition that enough history is kept.

### Z2. What `uncompress2` reports when it fails

The manual says that on return `*sourceLen` "is the number of source bytes
consumed". It does not say whether that holds when the function returns
an error, nor what `*destLen` is then.

**zlib 1.4, as read.** `uncompr.c` sets both in every case, to what was
consumed and what was produced up to the point of the error. A stream
that needs a preset dictionary is reported as a data error.

**Corrected on 2026-12-09.** "In every case" is not exact. Two returns
set neither: `uncompr.c` line 38, for a null pointer, and line 52, when
`inflateInit` fails. And the manual's two sentences have no condition:
"On exit, *destLen is the actual size of the uncompressed data", "On
return, *sourceLen is the number of source bytes consumed". So what is
open is whether they hold on an error, as the first paragraph says, and
not whether the manual speaks of the values at all.

**zlib 1.4, as run.** Since 2026-12-04 the fixed set of `make
differential` gives every input of its zlib streams to `uncompress2`,
with room to spare, and to `uncompress`, with room for exactly the data
where the input is decoded. They return `Z_OK` exactly where
`inflate` decodes, with the same data from the same number of bytes, and
`Z_DATA_ERROR` everywhere else: for invalid input, for input that ends
too soon, and for a header that names a dictionary. The two values on
failure are not looked at, and no call has too little room.

**For the definition.** Decided by the project's owner on 2026-12-04,
when `uncompress` was specified in `spec/api/Uncompress.v`: the relation
promises the two
values when the result is `Z_OK`, and nothing of them otherwise. That is
all the manual clearly promises.

**zlib 1.4, with too little room.** Later the same day the calls were made
with several amounts of room. On every one of the calls that returned
`Z_BUF_ERROR`, 1551 of them in the set as it is on 2026-12-06, `*destLen`
on return was the room. That is seen and is not
in the relation.

**Not "in every case".** Added on 2026-12-25, by the owner's decision,
from the collaborator's review of the specification, its findings F2
and F4 ([what stands](../reviews/milestone-2-specification-review-response.md)). The note says above that
`uncompr.c` sets both lengths in every case. Three things qualify it:

- **A first allocation that fails.** `uncompress2_z` returns before it
  sets either length, so both are left as the caller gave them. If the
  second allocation fails, the one for the window, zlib has already
  written output and reports it. The reviewer made the allocations
  fail. The assistant read the source for it and did not run it.
- **One variable for both lengths.** `uncompress2` writes the length
  used and then the length written. Given one variable for both, a call
  that succeeds leaves only the second in it. The manual does not say
  the two must differ. Run by the reviewer and again by the assistant.
- **The length pointers are read before any check** in `uncompress2`
  and `uncompress`. That they point at lengths is the caller's to
  ensure, and the C contract has to say so.

The decision above stands for the relation. The owner decided on
2026-12-25 that a second, stronger relation is to be written beside it
for the claim about the C: what a failed call reports, "memory error"
only where an allocation failed, and two lengths that are apart.

### Z3. A source that is not a stream, and little room

The manual has `Z_DATA_ERROR` "if the input data was corrupted or
incomplete" and `Z_BUF_ERROR` "if there was not enough room in the output
buffer". For a source that is both bad and given little room it does not
say which is returned. And it does not say how much room is enough for a
source that has no uncompressed data to measure the room by.

**zlib 1.4, as run.** 3070 different calls on 648 sources, in the fixed
set of `make differential` as it is on 2026-12-06. On the sources that
begin with no stream, 952 calls returned `Z_DATA_ERROR` and 884
`Z_BUF_ERROR`. Both happen for input
that ends too soon and for invalid input:

- **Input that ends too soon.** zlib decodes until it needs room that it
  does not have. If it stops with input left over it returns
  `Z_BUF_ERROR`. If it has taken in all the input it returns
  `Z_DATA_ERROR`, even when the room is full as well.
- **Invalid input.** zlib returns `Z_BUF_ERROR` if the room runs out
  before it reaches what is wrong, and `Z_DATA_ERROR` otherwise. Room for
  everything before the fault is not always enough to reach it. For a
  distance that goes back too far, zlib needs room for one more byte
  before it finds the distance wrong: `deflate_distance_at_start` with no
  room, and `deflate_distance_too_far` with room for one byte, return
  `Z_BUF_ERROR`.
- **A header that names a dictionary** is a data error, whatever the room.
- **With room for 65,536 bytes,** more than any of these sources could
  need, no call on a source that begins with no stream returned
  `Z_BUF_ERROR`.

**For the definition.** On 2026-12-04 the project's owner decided the
rule: the relation is to allow what zlib is seen to do, and to promise no
more than the manual says. As written under that rule, for a source that
begins with no stream the relation allows `Z_DATA_ERROR` or `Z_BUF_ERROR`,
whatever the room, and never `Z_OK`. That allows what is seen. It is less
than the manual says, since it does not promise a data error for bad input
when there is plenty of room. Layer 1 has no notion of how much a bad
input decodes to, so the relation has nothing to measure "enough room"
by. A stronger rule is possible for input that ends too soon: a data
error whenever there is room for the data of some stream that the input
begins. It is not in the relation. Whether this is the right relation
under the rule, and whether to add the stronger one, were for the owner to
confirm.

**Confirmed on 2026-12-19.** The owner confirmed the relation as it is
written, with nothing added now. The stronger rule is not added. It and
the three things below stay open here.

**Three more things for the owner, from the reading by models of
2026-12-09.** None is decided, and the relation is as it was.

- **The destination, when the source is no stream.** The manual says "In
  the case where there is not enough room, uncompress() will fill the
  output buffer with the uncompressed data up to that point." That
  sentence is not kept to valid streams. For a source that begins with no
  stream the relation says nothing of the destination. Saying it would
  need the data that a beginning of a stream stands for, which Layer 1
  does not have.
- **A source with no header.** For a source of fewer than two bytes, or
  one whose first two bytes are no header, a data error could be promised
  with the definitions there are. zlib, as read, checks the header before
  it asks for any room.
- **A header that names a preset dictionary.** The manual's entry for
  `uncompress` says nothing of it. Such bytes are neither "corrupted" nor
  "incomplete". The relation counts them as beginning no stream, so it
  asks for one of the two errors. zlib gives a data error. That the
  relation asks for an error at all is a choice, made in the writing.

**What zlib reports in seven calls.** Added on 2026-12-25, by the
owner's decision, from the collaborator's review of the specification,
its finding F3 ([what stands](../reviews/milestone-2-specification-review-response.md)). The fixed set now makes
3164 calls. The reviewer's seven, which the assistant ran again with
the same results; the lengths are what was written and what was used:

| Source | Room | Result | Written | Used |
|---|---|---|---|---|
| Nothing | 10 | data error | 0 | 0 |
| A stream for `aa`, cut after five bytes | 1 | data error | 1 | 5 |
| The same, cut after six | 1 | buffer error | 1 | 5 |
| The whole stream | 1 | buffer error | 1 | 5 |
| The stream with a wrong checksum | 1 | buffer error | 1 | 5 |
| The same | 2 | data error | 2 | 10 |
| A header that asks for a dictionary | 10 | data error | 0 | 6 |

So zlib says more than the relation asks: an empty source and a
dictionary are data errors whatever the room, and in the 5,802 calls of
the reviewer's that answered "buffer error" the destination was full
and input was left. A function that answers "buffer error" for an
empty source with room to spare meets the relation. The points above
stay undecided for the relation. The second, stronger relation that
the owner decided on 2026-12-25 is where they are to be said.

### Z4. Bytes after the stream

The manual says that `uncompress` "decompresses the source buffer". It
does not say what happens if the source holds a stream and then more
bytes. For `uncompress2` it says that `*sourceLen` on return "is the
number of source bytes consumed", which only has a use if that can be
fewer than all of them. RFC 1950 says that "any data which may appear
after ADLER32 are not part of the zlib stream."

**zlib 1.4, as run.** Both functions return `Z_OK` for a stream with bytes
after it, and `uncompress2` reports the length of the stream.

**For the definition.** As written on 2026-12-04, the relation is stated
for a source that begins with a stream. Bytes after it change nothing.
For `uncompress` that promises more than the manual clearly does. This
choice was made in the writing. The other choice is to promise nothing
for `uncompress` when bytes follow the stream. Both were put to the
project's owner on 2026-12-19, who kept the relation as it is written.

**One more choice in the same place.** Added on 2026-12-09. For
`uncompress2` the relation says that on `Z_OK` the number of bytes
consumed is exactly the length of the stream. The manual's words, "the
number of source bytes consumed", do not say that no byte after the
stream is consumed. zlib's code agrees with the relation, and its own
comment says that `source + *sourceLen` "points to the first unused
input byte". This too was chosen in the writing, and the owner kept it
on 2026-12-19.

## What the reading did not question

These the RFC states outright, and zlib 1.4 agrees with each as read.

- **Block type 11** is "reserved (error)".
- **A distance "cannot refer past the beginning of the output stream".**
- **A copy may overlap its own output.** Length 5 at distance 2 after X, Y
  gives X, Y, X, Y, X.
- **Every compressed block has a code for symbol 256,** since the block
  ends with it. zlib checks this before decoding the block.
- **Numbers of more than one byte are stored least significant byte
  first.** Only LEN and NLEN are such numbers.

## A correction to the specification of the milestone

The specification, written before this reading, listed three checks of
zlib "whose agreement with the RFC is not obvious". After the reading:

| Check | After reading the RFC |
|---|---|
| The counts of codes in a dynamic block | Agrees for literal and length codes. Differs for distance codes: R2. |
| The end-of-block code | Agrees |
| Incomplete codes | The RFC is open, and zlib has chosen: R1 |

Length code 284, R4, was not on that list.
