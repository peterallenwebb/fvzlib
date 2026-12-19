# Milestone 2: the inflate reference model

Proposed on 2026-12-02 and adopted the same day, with the eight decisions
recorded under [Decisions made](#decisions-made). This file is the
specification of the milestone. The README has a summary.

Before this, the README said only:

> Build the executable model of inflate, including its precise acceptance
> set, and fuzz zlib 1.4 against it. This has value without any C proof and
> may surface real discrepancies.

That is a direction. This file turns it into a scope and a set of exit
criteria that each name what will exist and how it is checked. The lesson
from Milestone 1 was that criteria met "as worded" left its main question
partly open, so each criterion below also says what would count as not
met.

## The question the milestone answers

**For every sequence of bytes, what should decompressing it give?**

The answer has to be exact: this output, or rejected, or incomplete. It
has to come from the documents, not from zlib. And it has to be compared
with what zlib 1.4 actually does, on enough inputs that a disagreement
would have shown.

Nothing here proves anything about C. What it produces is the
specification that the C proofs of inflate will later be proven against,
and evidence about whether zlib meets it.

## Scope

### In

- **The Deflate format, RFC 1951.** Stored, fixed and dynamic blocks.
- **The zlib wrapper, RFC 1950.** The two-byte header and the Adler-32
  trailer. The Adler-32 work of Milestone 1 plugs in here, and its one
  pending traceability sentence is resolved.
- **Decoding a whole input in one go.** A function from a sequence of
  bytes to an outcome.
- **zlib 1.4 as built on the first target,** with a window of 32K, which
  is what `inflateInit` and `uncompress` use.

### Out, and why

| Left out | Why | Where it goes |
|---|---|---|
| The gzip wrapper, RFC 1952, and CRC-32 | A second checksum and a larger header. Nothing in the zlib path needs them. | A later milestone |
| Calling `inflate` piece by piece: partial input, partial output, the flush modes | It needs an abstract stream state, which is Layer 2 work of its own and larger than this milestone | The milestone after this one |
| Preset dictionaries | The model will say "needs a dictionary" and stop | With the streaming model |
| Windows smaller than 32K | A dimension of its own. It changes which distances are accepted. | Later |
| `inflateBack`, `inflateSync`, `inflatePrime`, and the rest of the API | Not needed to say what a stream decodes to | Later |
| Compression | zlib's own `deflate` is used to make test inputs. Nothing is specified about it. | After inflate |
| Any C proof | By design | The milestone after the streaming model |

## What will be built

### 1. The format as a relation

A Layer 1 definition of which bytes encode which data, written to be read
beside RFC 1951. It follows the RFC's own order: bits packed into bytes,
blocks, the three block types, code lengths to codes, lengths and
distances.

This is the trusted reading. It is what a reviewer compares with the RFC.

The zlib wrapper was added on 2026-12-04, in `spec/format/ZlibStream.v`,
to be read beside section 2 of RFC 1950. The trusted reading is then
three files: `Deflate.v`, 485 lines, `DeflateZlib.v`, 77, and
`ZlibStream.v`, 189. They rest on the definitions of a byte and of
Adler-32 from Milestone 1. The window size that the header names does
not limit the distances in the compressed data, for now: reading note Z1.

### 2. An executable decoder

A Layer 1 function that takes bytes and returns one of:

| Outcome | Meaning |
|---|---|
| Decoded | The data, and how many bytes of input were used |
| Invalid | No stream begins with these bytes |
| Incomplete | The input ended before the stream did, and nothing wrong was found in the bytes that were there |
| Needs a dictionary | A zlib header that names a preset dictionary |

Invalid and incomplete do not say the same kind of thing.

- **Invalid is about the format.** No stream begins with these bytes,
  however they are continued.
- **Incomplete is about how far the decoder read.** It does not say that
  the bytes can be continued into a stream. What must hold is the other
  way round: every beginning of a stream, short of the whole, is answered
  incomplete.

Both statements belong with the second direction of the theorem below,
and are to be proven with it.

Both were proven on 2026-12-04, of the decoder for the RFC's reading and
of the one for zlib's: `invalid_begins_no_stream` and
`beginning_incomplete`, in `spec/format/DeflateStreamFacts.v`. They rest
on a fact about the decoder alone, that the answers decoded and invalid
do not change when bytes are added.

So for bytes that begin no stream and that end early, the documents do
not fix which of the two the answer is. The decoder fixes it, by where it
looks. zlib does the same, and need not look in the same places.
`uncompress`, as its source reads, reports a data error for both.

As first written, incomplete meant that the bytes are the start of at
least one valid stream. That was changed on 2026-12-03. The wording was
this file's own, and came from neither RFC nor the manual. To meet it, a
decoder must decide, wherever the input can end, whether any continuation
is valid. The decoder did not, and neither does zlib 1.4:
[the record](../history/milestone-2.md#2026-12-03) has three inputs.

### 3. A theorem that ties the two

The decoder returns "decoded" with some data exactly when the relation
says those bytes encode that data. One direction says the decoder is
right. The other says it misses nothing, which needs the fact that a
prefix code can be read in only one way.

This is the Deflate counterpart of what Milestone 1 did for Adler-32,
where two readings of the RFC were proven equal. It is also the largest
single piece of the milestone.

### 4. Two acceptance sets, and how they differ

The README already decided that inflate gets two: the streams the RFC
allows, and the streams zlib accepts. This milestone makes both exact and
proves how they relate.

RFC 1951 was read sentence by sentence on 2026-12-02, and what it leaves
open is in [deflate-reading-notes.md](deflate-reading-notes.md). Read
beside the source of zlib 1.4, and not yet tested, it gives these places
to start from:

| Where | RFC 1951 | zlib 1.4, as read |
|---|---|---|
| The number of distance codes a dynamic block declares | 1 to 32 | Rejects more than 30 |
| A code that leaves codes unused | Allowed for a distance code with one symbol. Silent otherwise. | Accepted when the longest code is one bit, but never for the code-length code |
| Length code 284 with all its extra bits set | The table stops one short of it | Accepted, as length 258 |

As first written, this section listed three checks of zlib whose agreement
with the RFC had not been looked at. The reading notes say what became of
each.

On 2026-12-03 each row of this table was seen by running zlib, and is a
named difference in `tests/differential/deflate_cases.txt`. The second row
is two there: a literal and length code that is one code of one bit, and
several distance code lengths that are all zero. That file is where the
table of differences begins. It is not yet the table this section
promises, which is to come with a theorem.

Later on 2026-12-03 the acceptance set of zlib was written. The relation
of `spec/format/Deflate.v` takes a *reading*, a record of the four
choices, and there are two readings: the RFC's, and zlib's in
`spec/format/DeflateZlib.v`. The table is
[deflate-differences.md](deflate-differences.md), which also says what
is proven of it and what is still missing.

Each place where the two do differ becomes a line in a table with three
columns: what the RFC says, what zlib does, and which of the two the
acceptance set for zlib follows. A difference that the manual documents
is a leniency. One that it does not is a finding for the ledger.

On 2026-12-07 the ledger got its four entries, D0001 to D0004, one for
each row of the table. They are of a class of their own, for
differences, beside the findings: none of the four is known to be a
fault of zlib, and the entries do not say that one is.

### 5. A specification of `uncompress`

A Layer 2 relation for `uncompress` and `uncompress2`, in terms of the
decoder. They are the manual's one-shot interface, so they can be
specified without the streaming state:

- success, with the data and its length, when the source is a complete
  zlib stream and the destination is large enough;
- a data error when the source is "corrupted or incomplete";
- a buffer error when there is not enough room;
- for `uncompress2`, the number of source bytes consumed.

This gives the model a real function of the library to be compared with,
and gives a later milestone its contract for `uncompr.c`.

Written on 2026-12-04, in `spec/api/Uncompress.v`: 152 lines of trusted
reading, with two relations, `uncompress_spec` and `uncompress2_spec`.
Three things about it were not settled by this section:

- **It is stated with zlib's reading of the stream,** `zlib_1_4_stream`,
  and not the RFCs'. It is to be the contract for zlib's function.
- **`Z_MEM_ERROR` is allowed for any call.** This layer has no allocator.
- **For a source that begins with no stream it allows a data error or a
  buffer error,** whatever the room. Reading notes Z2, Z3 and Z4 say what
  the manual leaves open and what was chosen.

`spec/api/UncompressFacts.v` has the two theorems the criterion asks for,
and a function that computes whether what a call gave back meets the
relation. The differential test runs it on what zlib gives back.

### 6. Traceability

RFC 1951 is in `references/`. It was copied on 2026-12-02 from the `doc`
directory of the pinned zlib tree, where the RFC 1950 already in
`references/` is found byte for byte. Every sentence of its section 3, the
detailed specification, and of section 2 of RFC 1950, gets an entry in a
traceability file. So does the manual's text for `uncompress` and
`uncompress2`. The other sections of RFC 1951 are each either traced or
listed as left out with the reason.

The tracing was done on 2026-12-02, before any definition was written.
`trace/deflate.toml` has an entry for each sentence of sections 1.4, 1.5,
2 and 3 of RFC 1951, and `trace/zlib.toml` for section 2 of RFC 1950 and
for the two functions. The header of each lists what is left out.

On 2026-12-07 the last two entries that were pending for this milestone
were covered. Both are in section 3.2.1 of RFC 1951: the sentence that
defines a prefix code by a binary tree, and the example beside it.
`spec/format/PrefixTree.v` writes the sentence down, in 59 lines. The
relation does not use it, so it is not part of the trusted reading that
says which bytes are a stream. `full_code_is_a_tree`, in
`PrefixTreeFacts.v`, ties it to the relation: the codes of a full list of
code lengths are the codes of such a tree. Since 2026-12-09 the converse
is proven too, `tree_lengths_are_full`: the lengths of the codes of any
such tree are full. The thirteen entries still pending each name a later
milestone.

Later that day the check was made to enforce the clause of criterion 6
that it had not tested. Every pending entry now names what it waits for,
from a list in `trace/waits.toml`, and `check_trace.py` fails if that
work is closed. Each run prints how many entries wait for each piece of
work. So closing this milestone includes marking it closed in that list,
and the check then fails if a sentence still waits for it.

### 7. A differential test against zlib

The harness of Milestone 1, extended. A C program runs zlib on each input
and records what it returned. The model is evaluated on the same input,
and the two must agree.

**What is run on the zlib side:**

- `uncompress2`, the one-shot function;
- `inflate` on the whole input, as a zlib stream and as a raw Deflate
  stream;
- `inflate` on the same input cut at random places, with the output
  buffer cut too. The result must not depend on the cuts. This is a test
  of chunking independence, not a proof, and is evidence for the
  milestone after this one;
- `puff`, the reference decoder that ships in zlib's `contrib`, on raw
  Deflate. A third opinion costs little, and where `puff` and `inflate`
  disagree the model has to say which is right.

All of it on three builds, as in Milestone 1: pristine, patched, and
patched with the compiler's address and undefined-behavior checkers. A
report from a checker is a finding whatever the model says.

**Where the inputs come from:**

| Source | What it exercises |
|---|---|
| Streams made by zlib's `deflate`, at every level and strategy, from varied data | Valid streams of the kinds seen in practice |
| Those streams with bits flipped, bytes cut off, and pieces spliced | Streams that are nearly valid |
| A generator written from the relation | The corners: the longest codes, a distance code with one symbol, incomplete and over-full codes, the largest counts, distances at the edge of the window, stored blocks with a wrong length |
| Hand-written cases | One for each row of the table of differences, and one for each error zlib can report |

**Two tiers,** because evaluating a decoder inside Rocq is slow:

- **In every full build:** a fixed set of a few thousand inputs, evaluated
  by Rocq itself, as the Adler-32 test is. Nothing new is trusted.
- **In a campaign, run on request:** the decoder extracted to OCaml and run
  on millions of inputs. Extraction is trusted for this, which is
  acceptable for evidence and would not be for a proof. The two tiers are
  tied by running the extracted decoder on the fixed set and requiring the
  same answers.

As of 2026-12-06 the fixed set has two parts, 1851 inputs of raw Deflate
and 1109 of the zlib stream, and beside them every pair of header bytes
and 3070 calls of `uncompress` with a given amount of room.
Of the list above, `uncompress2` and `inflate` on a zlib stream are
run. Since 2026-12-05 each input is also cut at places drawn at random,
with the output buffer cut too, in two ways, and zlib answers the same.
Eight streams are built by a program, `tools/deflate_built.py`: four for
parts of zlib that the others did not reach, and four, since 2026-12-06,
for parts of the reference decoders that the mutants of section 8 showed
no input to pin down. They are made on purpose and are
not a generator written from the relation.

Since later on 2026-12-06 the set has the second row of the table above:
300 of the Deflate streams and 150 of the zlib streams with small
changes, drawn once by `tools/nearly_valid.py`, which also makes the
campaign's inputs. Such an input expects what zlib answers. If zlib
decodes it, the other decoders must decode it to the same data from the
same number of bytes, and if not, none may decode it. And the first row
is now as written, for the zlib stream: zlib makes the streams at each
level from 0 to 9 with each of its five strategies, where it was five
levels and one strategy. The beginnings of the new streams are left out,
to keep the time down. The streams of raw Deflate are the seventeen of
`DeflateVectors.v` as before, at three levels and four strategies.

Later again that day the set got the third row, the generator:
`tools/deflate_generated.py`. It makes a stream by taking the rules of
`Deflate.v` one at a time and choosing at random wherever a rule leaves a
choice, and it works out the data from the same choices, by no decoder.
The fixed set has 264 of its streams, the same in every build: 96 that
are streams under both readings, 16 of those cut short, 120 that break
one rule each, of fifteen rules, and 32 that show one of the four known
differences. zlib, `puff` and both of our decoders answer every one as
the generator expects. So the generator found no fifth difference. It is
Python that follows the Rocq rules as we read them. Nothing derives it
from the relation, and nothing proves that it makes only streams or can
make every stream. The test ties it down: the reference decoder is
proven to decode exactly the streams of the relation, and it answers
each generated stream as the generator says.

Whether criterion 7 is met was for the owner to say. On 2026-12-19 the
owner said that it is, "while recording it as a potential weakness to
follow up on project completion". By its words it is:
the fixed set has inputs from each of the four sources, the harness runs
it on three builds of zlib and on `puff`, no decoder disagrees outside
the table of differences, and the checkers report nothing. What the
words do not show: the streams "at every level and strategy" are those
of the zlib stream, and raw Deflate has the seventeen of
`DeflateVectors.v`. The generator is by our reading of the rules. It
makes nothing large, so the edge of the window is reached only by the
streams built on purpose. And the set is 1851 and 1109 inputs, which is
a few thousand as the text above says, and no more.

The extracted decoder exists since later on 2026-12-04, in
`tests/extracted/`, and the two tiers are tied as said above, in every
full build. The tie is made the strong way round. The extracted program
is run on every input of the fixed set, and Rocq's kernel then checks
that the Rocq decoder gives the exact answer the program printed. So the
tier inside Rocq does not rest on extraction.

It is slower than was hoped: between about 0.3 and 50 milliseconds for an
input, and 146 inputs a second on the Deflate part of the fixed set, which
is about six times as fast as inside Rocq. Ten
million inputs of that kind would take about 19 hours on one processor.
Mapping Rocq's numbers to machine integers was tried outside the build
and gains a factor of two. The time goes into the decoder's own handling
of lists. How the campaign of criterion 8 is to be run is therefore
open: on several processors, on shorter inputs, or with a faster decoder
proven equal to this one.

On 2026-12-05 the campaign got its runner, `tools/campaign.py`, which
uses all the processors, and a pilot of one million inputs was run with
it. The pilot took 55 minutes, which is 305 inputs a second on a machine
with 8 cores. [The record](../history/milestone-2.md#2026-12-05) has
what the pilot found.

The recorded run that criterion 8 asks for was made on 2026-12-06 and
2026-12-07: ten million inputs, with seed 1, in 46,765 seconds. That is
13 hours, and 214 inputs a second. No input stopped a program of zlib's
side. zlib and the decoder of zlib's reading differed on none. Each of
the 3974 differences between zlib and the decoder of the RFCs' reading
is accounted for by R1a, R1b, R2 or R4, so the run found no fifth.
[The record](../history/milestone-2.md#2026-12-07) has the count, the
sources, the time and the disagreements. The run was made with the
extracted program as it was on that day. On 2026-12-08 the
decoder's table of codes was made faster, with a proof that it is the
same table. So the Rocq decoders are the same functions as the ones the
campaign's program was extracted from, and the program is another.

The campaign was therefore run again on 2026-12-08, with the program as
it now is: the same ten million inputs, 8 processes at a time, in
16,617 seconds. That is 4 hours and 37 minutes, and 602 inputs a
second. Every count in its report is the count of the first run, and
the 3974 inputs behind the differences are the same inputs.
[The record](../history/milestone-2.md#2026-12-08) sets the two runs
side by side. It adds no input: what is new is the program the inputs
went through. Why the first run took 2.8 times as long is not found.
The faster table and the smaller number of processes account for a
factor of about 1.4.

Whether criterion 8 is met was for the owner to say. On 2026-12-19 the
owner said that it is: repeats count. Ten million inputs
went through the extracted decoder, the run is recorded, and no
disagreement is unexplained. But 7,971,108 of the inputs have different
bytes and the rest repeat one of those. The criterion fails if the run
is shorter than ten million, and it does not say whether a repeat
counts. Four more things the words do not show. The inputs are changes
to 333 seeds and stay near them. Of the five million zlib streams zlib
decoded 17,104, since a change nearly always breaks the header or the
checksum. The two reports and the inputs behind the 3974 differences
are kept in `tests/campaign` since 2026-12-08, and a full build checks
that those files agree with one another. Since 2026-12-09 it also gives
those inputs to zlib and to the decoders again, and fails unless each is
answered as the record says and the same known difference accounts for
it. The inputs on which the campaign found the two to agree are not
kept, and no build runs them. And outside the fixed set nothing ties the
program to the Rocq decoders but extraction.

### 8. Checks on the test itself

A test that never fails proves little. Two measurements say how strong it
is.

- **Coverage of zlib.** The fixed set is run against a build of zlib that
  records which lines ran. Every place where `inflate.c`, `inffast.c` or
  `inftrees.c` reports an error is either reached or listed with the
  reason these calls cannot reach it, and so is every other line of
  those three files.
- **Mutants of the model.** Small changes are made to the decoder: a
  table entry, a bound, a comparison. Each changed decoder has to disagree
  with zlib on at least one input of the fixed set. A mutant that agrees
  everywhere is either the same function or a hole in the test, and is
  listed with which.

As first written, every place that reports an error had to be reached,
and only other lines could be listed with a reason instead. The owner
changed that on 2026-12-05. Of the 25 such places, six cannot be reached
by the calls this milestone covers. Four are for gzip, which is
[out of scope](#out-and-why): `inflate` looks for a gzip header only if
the window bits ask for one, and `inflateInit`, `uncompress` and the test
never do. Two are compiled only if `INFLATE_STRICT` is defined, and are
not in zlib as built. To reach the four the test would have to call
`inflate` for gzip, with no model of gzip to compare its answers with.
What the change costs: that a listed place cannot be reached is a
person's reading of the source, and no check shows it.

Coverage was first measured on 2026-12-05, with
`tools/coverage_inflate.py`, outside the build. The fixed set reaches 645
of the 1026 lines of the three files. Of the 381 it does not reach, 317
are in code that these calls cannot run, and 64 are lines they could run:
15 that inputs of the campaign reach, among them three places where the
fast path reports an error, and 49 that neither reaches.
[The record](../history/milestone-2.md#2026-12-05) has the list.

Later the same day the fixed set was given what it lacked: `inflate`
called with the input and the room in pieces, streams built to fill the
window and to use the longest codes, and bad data long enough to be met
in the fast path. It now reaches 709 lines, and the 317 it does not
reach are the ones sorted as code these calls cannot run. Of the 25
places that report bad data it reaches 19. Four are about gzip and two
are not compiled.

Later again that day the check was written, for coverage:
`tools/coverage_differential.py`, a part of `make differential`. The 317
lines are listed in `tests/differential/inflate_unreached.txt`, each with
a reason, and the build fails if a line is not reached and not listed, or
is listed and reached. The reasons are by reading, and nothing checks
that a listed line cannot be reached. The four places that report an
error only for gzip are listed and not reached. As the criterion was
first written that fell short of it. As it was changed the same day, it
does not.

The mutants were first run that evening, with
`tools/check_model_mutants.py`, which is `make model-mutants` and is not
a part of `make full`: it takes about 40 minutes. It changes the definitions
the four decoders are computed with, in the seven files that have any,
tables and codes of `Deflate.v` among them. It extracts each changed set
to OCaml and judges the program's answers on the fixed set as the
differential test judges those of the real one. Of 1024 mutants, Rocq
refuses 22 and writes the same program for 124. Of the 878 left, the
fixed set kills 602 and 276 survive.
[`audit/mutants-model.toml`](../../audit/mutants-model.toml) lists the
276: 96 as the same decoders and 180 as holes, and the check fails if a
survivor is not listed or a listed mutant is killed.

So the check that criterion 9 asks for exists, for both halves. We do
not record the criterion as met. Its words ask that a survivor be listed
as the same function or as a hole, and a list of holes of any length
would meet them. The 180 holes are faults of the fixed set that are
known and not mended: rows of the two tables that no input uses, the
literal 255, a dynamic block with 287 literal and length codes, and
more. [The record](../history/milestone-2.md#2026-12-05) has them. And
which survivors are the same decoders is our reading, which nothing
checks.

On 2026-12-06 the holes were mended. The fixed set got four built
streams, which use every literal, every row of the two tables at its
smallest and its largest value, and a code length code with codes of
seven bits, and nine cases written by hand. And the test now fixes what
our decoders answer where an input is not decoded: a case that expects
invalid has both answer invalid, unless it says that they answer
incomplete. Before, such a case let them answer either. The fixed set
now kills 777 of the 878 and 101 survive. 96 are the ones listed as the
same decoders. The other 5 differ only for input with a number in it
that is not a byte. The test writes its inputs in hexadecimal and cannot
give one. The build catches all five without it: with each in place, a
proof or a test vector of `spec/format` fails.
[The record](../history/milestone-2.md#2026-12-06) has the detail.

On 2026-12-08 the decoder's table of codes was changed. It had called
`Deflate.code` for every symbol, which works in numbers held as a count
and took two milliseconds for a code of 15 bits. It now works in binary
numbers, in `DeflateDecode.v`, and `code_table_is` proves that the table
is the one `Deflate.code` gives. `Deflate.v` did not change, and no
theorem's statement did. The mutants were run again: of 1036, Rocq
refuses 23 and writes the same program for 133, and of the 880 left the
fixed set kills 779. The 101 that survive are 96 listed as the same
decoders and the same 5 holes. One thing is lost and one gained. A
change to `next_code`, `code_value` or `code` of `Deflate.v` no longer
changes the decoders, so the fixed set no longer tests those three
definitions through the mutants. `code_bits` left the decoders too, and
the tool makes no change to it. And the codes are now computed in two
ways, which a proof ties and of which one is tested against zlib. The
changes were tried against the proofs the same day, once and by hand:
the nine that the tool makes and Rocq accepts as definitions, and one to
`code_bits`. Each makes a proof fail in at least two files, and for
each one of those is `code_table_is` or a lemma under it. A failed proof
is the proof as written. It does not show the theorem false.

Whether criterion 9 is met was for the owner to say. On 2026-12-19 the
owner said that it is. By its words it is:
every line of the three files is reached or listed, and every surviving
mutant is listed as the same function or as a hole. Three things are
known that the words do not show. The reasons a line cannot be reached,
and the arguments that 96 mutants are the same decoders, are our reading
and nothing checks them. And the check of the mutants is outside `make
full`, since it takes about 45 minutes with the fixed set as it is now, so a
change to the decoders or to the fixed set can leave the list stale
until someone runs it. Since 2026-12-09 a workflow,
`.github/workflows/mutants.yml`, runs it once a week, and its first run
passed. That shortens how long a list can be stale. It does not put the
check in the build.

## Exit criteria

| | What will exist | How it is checked | Not met if |
|---|---|---|---|
| 1 | The relation for Deflate and for the zlib wrapper, in Layer 1 | The layer check. It is definitions only. Its size in lines is recorded. | It depends on anything but the standard library and the Adler-32 definitions |
| 2 | The decoder, with the four outcomes | Test vectors computed at build time | Any outcome is left unspecified for some input |
| 3 | The theorem tying decoder and relation, in both directions | The assumption audit: it depends on no axiom | Either direction is missing. One direction alone is recorded as half met, not as met. |
| 4 | The acceptance set of zlib 1.4, and a theorem stating exactly how it differs from the RFC's | The assumption audit, and the table of differences with a ledger entry for each undocumented one | A known difference is described in prose only |
| 5 | The relation for `uncompress` and `uncompress2`, in Layer 2, with theorems that it can be met and that it fixes the result | The layer check and the assumption audit | |
| 6 | The traceability file for RFC 1951 section 3, RFC 1950 section 2, and the manual's text for the two functions | `check_trace.py`, with no entry pending except for a stated later milestone | A sentence of those passages has no entry |
| 7 | The fixed set, and the harness that runs it on three builds of zlib and on `puff` | `make full`. Zero disagreements that are not in the table of differences. Zero reports from the checkers. | A disagreement is waived without a ledger entry |
| 8 | A campaign of at least ten million inputs through the extracted decoder | A recorded run: the count, the sources, the time, and every disagreement | The run is shorter, or a disagreement is unexplained |
| 9 | The coverage report and the list of surviving mutants of the model | A check that fails if an error site or any other line is neither reached nor listed with a reason, or a survivor is unlisted | |
| 10 | Every disagreement found, classified | The ledger | |
| 11 | A review guide for the new specification text | It exists before the milestone closes | |

Where each of the eleven stood on 2026-12-07 is in
[the README](../../README.md#where-each-exit-criterion-stands). Eight
were met as worded when this was written, and 7, 8 and 9 were for the
owner to say. On 2026-12-19 the owner said that each of those is met,
and closed the milestone.

Criterion 10 needs a word. A disagreement between zlib and the model is
one of four things, and each has a place:

| It is | Then |
|---|---|
| A mistake in the model | Fix it, and add the input to the fixed set |
| An ambiguity in the RFC | Record the reading chosen, in the traceability file |
| A place where zlib departs from the RFC | A row in the table of differences, and a ledger entry if the manual does not document it |
| A defect in zlib | A ledger entry with the input as witness. If it may bear on security, the rule under [Findings that may bear on security](#findings-that-may-bear-on-security) applies first. |

Criterion 11 is the last. The guide was written on 2026-12-06:
[docs/reviews/deflate-specification-guide.md](../reviews/deflate-specification-guide.md).
It covers the 903 lines of trusted reading in `Deflate.v`,
`ZlibStream.v`, `Uncompress.v` and `DeflateZlib.v`, the statements of
the theorems that the tests lean on, and the records that a tool keeps
in step but does not judge. The criterion asks that it exist. It does
not ask that anyone has reviewed anything, and no one has.

## What is not promised

- **That zlib decodes correctly.** That is what the C proofs are for.
  Agreement on ten million inputs is evidence.
- **Anything about a stream fed in pieces,** beyond the test that cutting
  does not change the result.
- **Anything about time or memory.**
- **That the specification is right.** It will have been compared with
  zlib and with `puff`, and traced to the RFC. It will not have been
  reviewed by a Deflate expert unless one is found.

## Risks

- **The tying theorem may be large.** The one published formalization of
  Deflate in Rocq, listed under Related work in the README, was a doctoral
  thesis. Ours has a narrower goal, but this is the piece most likely to
  overrun. If it does, the honest outcome is criterion 3 half met, with
  the missing direction named.
- **Evaluating the decoder inside Rocq may be too slow** even for a few
  thousand inputs. Then the fixed set shrinks, or its inputs do, and this
  file is changed to say so.
- **The RFC may be ambiguous in more places than we expect.** Each one
  costs a decision. That is a result, not a failure.
- **Extraction is a new trusted step.** It is used for evidence only. It
  must not creep into anything called proven.

## What this does not settle

Three open decisions in the README are untouched by this milestone, and
none blocks it: how to stop writing each proof several times, when to
take up the two unproven transformation theorems, and what client each
file gets. All three must be settled before the first C proof of an
inflate function. This milestone would be a good time to do the second
of them alongside.

## Findings that may bear on security

This is the first milestone that sets out to find defects in a released
zlib. The objectives say that a finding with security impact is reported
privately to the zlib maintainer before it is made public. This
repository is pushed to a remote, and a build log follows every push.

**The rule, decided on 2026-12-02: a change that reveals such a finding is
not pushed to the remote, unless the remote has been made private first.**

What follows from it in practice:

- **"A change" is anything that would tell a reader of the remote what the
  defect is.** That includes the input that shows it, a test or witness
  built on it, a ledger entry, a note in a README, and a commit message.
- **A doubtful case is held back.** Anything that makes zlib crash, read
  or write outside an object, or run without end, and anything a checker
  reports, is treated as possibly bearing on security until the project's
  owner has decided that it does not.
- **A held-back commit on `main` holds back every later push of `main`.**
  So work on such a finding is kept on a local branch that is not pushed,
  or outside the tracked tree, and the rest of the work goes on being
  pushed.
- **Nothing is published by the build either.** Continuous integration
  runs only on what is pushed, so what is held back produces no log.

The last three points are how the rule is to be applied. They are not
part of what was decided, and can be changed without reopening it.

## Decisions made

All eight were decided on 2026-12-02.

| | Question | Decision |
|---|---|---|
| 1 | Where a finding goes before it is public | A change that reveals a possible vulnerability is not pushed, unless the remote is made private first. See above. |
| 2 | Whether the gzip wrapper is in | No |
| 3 | Whether the relation and the tying theorem are in, or the decoder alone is the specification | In. A decoder is close to zlib's code and far from the RFC's prose. Without the relation, the specification would be one reading, by one author, of the kind of text where Milestone 1 found it useful to have two. |
| 4 | Whether to specify `uncompress` | Yes. It is small, and it gives the model a real function to face. |
| 5 | Whether to use extraction for the campaign | Yes, tied to the tier evaluated inside Rocq, and for evidence only |
| 6 | How large the campaign is | At least ten million inputs. The coverage criterion matters more. |
| 7 | Whether to add a coverage-guided fuzzer to the container | Not yet. The container has gcc and no fuzzer, and adding one changes the pinned image, which is part of the first target. Start with the generator and the coverage measurement, and add a fuzzer only if coverage stalls. |
| 8 | Whether `puff` is used as a third opinion | Yes, as a witness and not as a subject. It is in `contrib`, which the project puts out of scope as a subject. |

## Order of work

1. Add RFC 1951 and write the traceability entries. This forces a close
   reading before any definition is written.
2. The relation.
3. The decoder, and test vectors.
4. The harness and the fixed set, against zlib and `puff`. Disagreements
   start arriving here, and they shape the acceptance set.
5. The acceptance set of zlib, and the table of differences.
6. The tying theorem.
7. `uncompress`.
8. Coverage, mutants of the model, and the campaign.
9. The review guide, and closing.

Steps 4 and 5 come before the theorem on purpose. Evidence that the
definitions are wrong is cheapest to act on before anything is proven
about them.
