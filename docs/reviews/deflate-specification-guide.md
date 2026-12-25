# Guide to reviewing the specification of Deflate, the zlib stream and uncompress

Written 2026-12-06, for the same reader as the
[guide to the Adler-32 specification](adler32-specification-guide.md): a
degree in mathematics and graduate work in theoretical computer science.
It assumes you have read that guide, and it does not repeat what that
guide says about reading Rocq. It adds what the new text needs.

## What the review is for

A proof checker confirms that a theorem follows from its definitions. It
cannot confirm that the definitions say what we meant. If
`spec/format/Deflate.v` defined some other format, every proof would
still pass, and would be about that other format.

Milestone 2 added about 900 lines that have to be read and believed by a
person. Nobody has read them but their author. This review is that
reading.

Four things about it should be said plainly.

- **Nothing here is about zlib's C.** Milestone 1 ended in proofs about
  the C of `adler32`. Milestone 2 has none. It defines what a stream is
  and what `uncompress` may give back, and it tests zlib against that.
  The proofs of this milestone are about the definitions and about a
  decoder written in Rocq. So this review cannot find that zlib is right
  or wrong. It can find that the definitions are.
- **Some of the text has a document as its source, and some has not.**
  `Deflate.v` and `ZlibStream.v` formalize two RFCs, and
  `Uncompress.v` the manual. You can lay each beside its source.
  `DeflateZlib.v` says what zlib 1.4 accepts, and its source is zlib's
  code as we read it and zlib's answers as we tested them. It is to be
  reviewed in another way, and the section on it below says how.
- **You are not an outside reader.** You directed the work. That is far
  better than no reader, and it is not an independent review.
- **This guide was written by the author of the specification.** Where it
  points at risks, it points at the ones the author can see. The mistakes
  most worth finding are the ones not listed here. For that reason the
  guide asks you to form your own reading first, and puts its own
  questions last.

## What to read

Three parts, in order of importance. Part A is the review. Parts B and C
are worth doing if you have the time.

| Part | What | Size |
|---|---|---|
| A | The specification text | 903 lines in four files, comments included |
| B | The statements of the theorems that the tests and the claims lean on | About 25 statements |
| C | The records that a tool keeps in step but does not judge, and the evidence about zlib | Six files, read selectively |

### What not to read

- **Proof scripts.** Everything between `Proof.` and `Qed.`
- **The decoders, as specification.** `DeflateDecode.v` and
  `ZlibDecode.v` are functions that compute. They are not trusted
  reading: of the answer "decoded" nothing is claimed with them that is
  not also stated with the relations, and theorems tie the two. Of the
  other answers less is tied: for bytes that begin no stream, which of
  "invalid" and "incomplete" is given is fixed by the decoder alone.
  They are very useful as an aid.
  See "Try it" below.
- **The files of facts and tests, as specification.** They are evidence,
  not definitions. Part B says which statements in them to read.
- **The tools,** and the OCaml program that Rocq extracts from the
  decoders. A bug in a check is a real risk, and a different review.

## Part A: the specification text

### The sources

Read these first, before any Rocq.

| Source | Where | What |
|---|---|---|
| RFC 1951, section 3 | `references/rfc1951.txt`, lines 231 to 772 | The Deflate format. Sections 3.1 to 3.2.7 are the definition, and 3.3 is about compliance. |
| RFC 1950, section 2 | `references/rfc1950.txt`, lines 157 to 368 | The zlib stream: the header, the checksum, and how they go around the compressed data |
| The zlib manual | `upstream/zlib/zlib.h`, from line 1324, and the return codes from line 181 | `uncompress` and `uncompress2` |
| zlib's code | `upstream/zlib/inflate.c` and `inftrees.c`, at the lines named below | For `DeflateZlib.v` only |

### The files

| Order | File | Lines | What it must say |
|---|---|---|---|
| 1 | `spec/format/Deflate.v` | 485 | Which bytes are a Deflate stream as RFC 1951 has it, and what data each stands for |
| 2 | `spec/format/ZlibStream.v` | 189 | The same for the zlib stream of RFC 1950 |
| 3 | `spec/api/Uncompress.v` | 152 | What the manual promises a call of `uncompress` or `uncompress2` gives back |
| 4 | `spec/format/DeflateZlib.v` | 77 | In which four places zlib 1.4 reads Deflate otherwise than the RFC |

`Bytes.v` and `Adler32.v` are used by these and were the subject of the
earlier review.

### How to read: first pass

As in the earlier guide, for each of files 1 to 3:

1. **Read the source passage and write down what you would define,**
   before you open the Rocq file. For RFC 1951 this is a morning's work
   and the most valuable part of the review. Write down in particular
   what you take a stream to be at each place where the RFC seems to you
   to leave a choice.
2. **Read the Rocq file and compare.** Every difference is worth a note.
3. **Compute something by hand, then by machine.** See "Try it".
4. **Ask of each definition what it allows that it should not, and what
   it forbids that it should not.**

Then compare your list of open places with
[the reading notes](../design/deflate-reading-notes.md), which has ours:
R1 to R12 for RFC 1951 and Z1 to Z4 for RFC 1950 and the manual. A place
on your list that is not on ours is a finding. Do this after your own
reading and not before.

Do not read the last section of this guide until you have done this for
all four files.

### Enough more Rocq to read these files

The earlier guide has the basics. These files use a few things more.

- **`nat` and `Z`.** `nat` is the natural numbers, and subtraction on it
  stops at zero: `3 - 5` is `0`. `Deflate.v` counts bits, symbols and
  code lengths in `nat`, and has bytes, lengths of copies and distances
  in `Z`. `Z.of_nat` and `Z.to_nat` go between the two, and `Z.to_nat` of
  a negative number is `0`. A number written `3%Z` is in `Z`.
- **`bool`** is a bit here. `true` is 1.
- **`Inductive name : ... -> Prop := | rule1 ... | rule2 ...`** defines a
  relation by rules. Each rule reads: if everything before the last
  arrow holds, then the relation holds of what is after it. The relation
  holds only where some finite stack of rules says so. There is no rule
  that it does not hold: what no rule gives is not a stream. This is how
  the file says "invalid" without ever writing the word.
- **`nth n l d`** is element `n` of the list `l`, counting from 0, or
  `d` if the list is too short. **`firstn n l`** is the first `n`
  elements and **`skipn n l`** the rest. **`repeat x n`** is `x`, `n`
  times. **`seq a n`** is `a, a+1, ...`, `n` numbers. **`flat_map f l`**
  applies `f` to each element and joins the lists. **`count_occ _ l x`**
  counts how often `x` is in `l`. **`In x l`** says `x` is in `l`.
- **`Record`** is a tuple with named fields. `reading` is one, with four
  fields.
- **`Nat.divide 8 n`** says `n` is a multiple of 8, and **`(31 | n)`**
  says `n` is a multiple of 31.

### The shape of the relations in `Deflate.v`

A stream is described as a sequence of bits. Nearly every definition
has the same shape, and it helps to see it once:

```
compressed r litlen dist bits out out' rest
```

Read it as: the bits `bits` begin with one such part. Before it the
output was `out`, and after it the output is `out'`. `rest` is the bits
that follow the part. A part made of two parts is written by handing the
`rest` of the first to the second as its `bits`. Nothing in the file
reads bits one at a time. A rule says that the bits are `c ++ more`,
where `c` is the code of a symbol, and that says the part begins with
that code.

The argument `r` is the `reading`. For the RFC it is `rfc_1951`. The
file says how to read a definition as the RFC by putting four things
where it uses a field of `r`, and it is worth doing that on paper once
for `dynamic_codes`.

### `DeflateZlib.v`: a different kind of review

This file has no document to lay beside it. It says that zlib 1.4 reads
Deflate as the RFC does in every place but four. For each of the four
there is a place in zlib's source:

| | Field | Where in zlib |
|---|---|---|
| R1a | `zlib_literal_code` | `inftrees.c`, lines 139 to 147: a set of lengths that leaves codes unused is taken only if its longest code is one bit. `inflate.c`, line 887: and the code for the end of the block must be there. |
| R1b | `zlib_distance_code` | `inftrees.c`, lines 126 to 134: a set with no codes at all is taken, and an error is left for the moment a code is needed |
| R2 | `most_distance_codes` | `inflate.c`, lines 799 to 802 |
| R4 | `zlib_length_table` | `inftrees.c`, lines 69 to 71: the base of code 284 is 227. Line 74: it has five extra bits. There is no upper limit |

Two questions, and they are not of the same size.

- **Are the four fields what those places do?** That is a reading of
  perhaps forty lines of C, and you can judge it.
- **Are there only four?** The file's claim is that zlib and the RFC
  agree everywhere else. Reading cannot settle that for 1,500 lines of
  `inflate.c`. What speaks for it is the testing of Part C. It is
  evidence and not proof, and the claim should be read so.

## Try it

After `tools/in-container.sh make`, put a file such as this in
`build/try/Try.v`. The `build` directory is not tracked.

```
From Stdlib Require Import ZArith List.
From fvzlib.format Require Import Bytes Deflate DeflateDecode DeflateZlib
  DeflateZlibFacts ZlibStream ZlibDecode ZlibDecodeFacts.
From fvzlib.api Require Import Uncompress UncompressFacts.
Import ListNotations.

Compute bits_of_bytes [3%Z; 0%Z].
Compute map (Deflate.code [3; 3; 3; 3; 3; 2; 4; 4]) (seq 0 8).
Compute copy [88%Z; 89%Z] 2 5.
Compute inflate [75; 76; 4; 0]%Z.
Compute inflate [1; 3; 0; 252; 255; 97; 98; 99]%Z.
Compute inflate [1; 3; 0; 252; 255; 97]%Z.
Compute inflate [1; 3; 0; 0; 0; 97; 98; 99]%Z.
Compute decode_zlib [120; 156; 75; 76; 4; 0; 1; 37; 0; 195]%Z.
Compute decode_zlib [120; 156; 75; 76; 4; 0; 1; 37; 0; 196]%Z.
Compute uncompress2_reference
  [120; 156; 75; 76; 4; 0; 1; 37; 0; 195; 9; 9]%Z 1.
```

and run

```bash
tools/in-container.sh rocq compile -Q spec/format fvzlib.format -Q spec/api fvzlib.api build/try/Try.v
```

What it prints, in order:

- the sixteen bits of the bytes 3 and 0, the first two of them `true`;
- the codes of the example in section 3.2.2 of the RFC: 010, 011, 100,
  101, 110, 00, 1110, 1111, each as a list of bits;
- `[88; 89; 88; 89; 88; 89; 88]`, which is the RFC's example of a copy
  that overlaps itself, X, Y and then X, Y, X, Y, X;
- `Decoded [97; 97] 4`: the four bytes are a stream that stands for
  "aa";
- `Decoded [97; 98; 99] 8`, for a stored block;
- `Incomplete`, for the same block cut short;
- `Invalid`, for the same block with a wrong `NLEN`;
- `Zlib_decoded [97; 97] 10`, for a whole zlib stream;
- `Zlib_invalid`, for the same with its last byte changed;
- a record with `code := -5`, which is `Z_BUF_ERROR`, and `buffer :=
  [97]`: a call with room for one byte of the two.

`code` alone would be taken for a field of that record, which is why the
second line says `Deflate.code`.

The decoder is the way to ask the relation a question. `inflate` and
`decode_zlib` answer for the RFCs' reading, and `zlib_inflate` and
`decode_zlib_1_4` for zlib's. They take the same arguments. That an
answer of the decoder is an answer of the relation is a theorem, and
Part B asks you to read its statement.

For a check that owes nothing to this project, compare with any zlib you
have:

```bash
python3 -c "import zlib; print(list(zlib.decompress(bytes([120,156,75,76,4,0,1,37,0,195]))))"
```

Work one small case entirely by hand, from the RFC and not from our
definitions. The four bytes `75 76 4 0` are enough: a block of the fixed
code with two literals and its end. Then compute it. And change a bit
of something you have decoded by hand, say what the RFC makes of it, and
ask the decoder.

## Part B: the statements the rest leans on

Read the statements, not the proofs. If a statement surprises you,
either you have learned something or a definition is wrong.

The first three are the ones that let you use the decoder at all, and
that the tests rest on. Read these most carefully. Each is a
biconditional with no hypothesis left over.

| Theorem | File | Says |
|---|---|---|
| `inflate_exactly_all` | `DeflateDecodeComplete.v` | The decoder answers `Decoded data` with every byte used exactly when the bytes are a Deflate stream that stands for `data` |
| `decode_zlib_exactly_all` | `ZlibDecodeFacts.v` | The same for the zlib stream |
| `zlib_inflate_exactly_all`, `decode_zlib_1_4_exactly_all` | the same two files | The same under zlib's reading |

The rest say things about the definitions that you would expect to be
true of the format. A format in which one of them failed would be a
strange one.

| Theorem | File | Says |
|---|---|---|
| `prefix_free` | `DeflateCodeFacts.v` | No code is the beginning of another, if the lengths ask for no more codes than there are |
| `full_code_is_a_tree` | `PrefixTreeFacts.v` | The codes of a full list of lengths are the codes of a binary tree, as section 3.2.1 of the RFC defines a prefix code |
| `tree_lengths_are_full` | `PrefixTreeFacts.v` | The converse: the lengths of the codes of any such tree are full. `full_exactly_a_tree` states the two together |
| `deflate_unique` | `DeflateStreamFacts.v` | A stream stands for one piece of data only |
| `stream_at_start_unique` | `DeflateStreamFacts.v` | Bytes begin with at most one stream |
| `invalid_begins_no_stream` | `DeflateStreamFacts.v` | What the decoder calls invalid cannot be continued into a stream |
| `beginning_incomplete` | `DeflateStreamFacts.v` | Every beginning of a stream, short of the whole, is answered incomplete |
| `literal_codes_differ`, `distance_codes_differ`, `most_distance_codes_differ`, `length_values_differ` | `DeflateZlibFacts.v` | Exactly how each field of zlib's reading differs from the RFC's |
| `zlib_takes_more`, `zlib_takes_less` | `DeflateStreamFacts.v` | Each reading has a stream that the other has not |
| `common_is_both` | `DeflateZlibFacts.v` | A reading that is inside both: what it takes, both take |
| `both_is_common` | `DeflateStreamFacts.v` | The converse: what both take, it takes, and the two readings give the same data. `common_exactly_both` states the two together. `zlib_stream_both_is_common` in `ZlibStreamFacts.v` is the same for the zlib stream |
| `zlib_stream_unique` | `ZlibDecodeFacts.v` | A zlib stream stands for one piece of data only |
| `flevel_not_needed` | `ZlibDecodeFacts.v` | Change the second byte of the header to another that makes a header with the same first byte and names no dictionary, and the bytes stand for the same data |
| `decode_zlib_dictionary` | `ZlibDecodeFacts.v` | For input that is bytes, the decoder asks for a dictionary exactly when the input begins with a header that names one and the four bytes of its identifier |
| `stream_or_none` | `UncompressFacts.v` | A source begins with a stream or with none, so the specification of `uncompress` says something of every source |
| `begins_with_unique` | `UncompressFacts.v` | And with at most one |
| `uncompress2_reference_meets_spec`, `uncompress2_reference_no_mem_error` | `UncompressFacts.v` | The specification can be met, and by something that never returns `Z_MEM_ERROR` |
| `mem_error_meets_spec` | `UncompressFacts.v` | Returning `Z_MEM_ERROR` always meets it |
| `uncompress2_spec_deterministic` | `UncompressFacts.v` | When the source begins with a stream and the result is not `Z_MEM_ERROR`, the specification fixes what is given back, as far as it speaks of it |
| `uncompress_codes` | `UncompressFacts.v` | For a source that is bytes, the specification allows four return codes and no other |
| `uncompress_takes_common` | `UncompressFacts.v` | A stream that both readings take, with room, is decoded by any function that meets the specification and does not return `Z_MEM_ERROR` |

Some of these are stated with small definitions of their own: `fits`,
`returned`, `meets`, `meets2`, `said`, `common`. Each is a few lines,
near the statement. `inflate_as_exactly` is the general theorem behind
the first table, and has three hypotheses about the reading, `follows`,
`covers` and `unambiguous`, and one that the input is bytes. You need
not read those if you read the corollaries above, which have none.

`full_code_is_a_tree` and its converse are stated with the three
definitions of `spec/format/PrefixTree.v`, which is 59 lines. That file writes down the
one sentence of section 3.2.1 that defines a prefix code by a binary
tree, RFC lines 321 to 326. Read it beside the sentence. It is not among
the 903 lines of Part A, because nothing in `Deflate.v` uses it: a
mistake in it changes what these theorems say, and cannot change
which bytes are a stream.

The test files hold examples that Rocq checks when it compiles them.
Most of `DeflateTests.v` is the RFC's own examples, computed from the
definitions without the decoder. The others run a decoder. Their
headers say what an example of each kind does and does not show. Check
one or two against a source of your own.

## Part C: records, and the evidence about zlib

### Records a tool keeps in step but does not judge

| File | Read | Ask |
|---|---|---|
| `docs/design/deflate-reading-notes.md` | All of it. It is the list of choices. | Is each choice the one you would make? Is each stated where the definition makes it? |
| `trace/deflate.toml` | The 11 entries with `status = "not-covered"` and the 2 with `status = "pending"` | Is each sentence of the RFC mapped to the right thing? Is each reason for not covering one a good one? |
| `trace/zlib.toml` | The 13 entries that are `not-covered` and the 11 that are `pending` | The same, for RFC 1950 and the manual |
| `docs/design/deflate-differences.md`, and the four entries `D0001` to `D0004` in `ledger/` | The table, and one entry | Does each row say what the field of the reading says? Does the entry say of the RFC and of zlib's source what you find there? |
| `audit/mutants-model.toml` | The reasons, not the 101 names | Is each surviving change to the decoders harmless for the reason given? |
| `tests/differential/inflate_unreached.txt` | The reasons | Is each line of zlib that the test does not reach unreachable for the reason given? |

### The evidence that zlib reads as `DeflateZlib.v` says

None of this is proof. It is what there is.

- **The fixed set.** Every full build gives a fixed set of inputs to
  three builds of zlib, to `puff`, and to the two decoders, and fails
  unless zlib and the decoder under zlib's reading agree on every one:
  on whether it decodes, to what data, and using how many bytes. Which
  error is reported may differ where the fixed cases say so.
  The decoder under the RFCs' reading must differ from zlib exactly
  where the table of differences says. Section 7 of
  [the specification of the milestone](../design/milestone-2.md) says
  what is in the set.
- **Every header.** All 65,536 pairs of first two bytes are given to
  zlib and to the decoder of the zlib stream.
- **How strong the test is.** Two measurements: which lines of
  `inflate.c`, `inffast.c` and `inftrees.c` the set runs, and which
  small changes to the decoders it notices. Section 8 of the
  specification has both, with their limits.
- **The campaign.** Many more inputs, made from the fixed set by small
  changes. [The record](../history/milestone-2.md) has what was run, and
  `tests/campaign` has the reports and the inputs on which zlib and the
  decoder of the RFCs' reading differed. Every full build runs those
  inputs again.

What to ask of it: what kind of difference between zlib and
`DeflateZlib.v` could all of this have missed? A difference that shows
only on inputs much longer than those tried, or on a window smaller
than 32K, or with a preset dictionary, is outside what was tried.

Between the decoders in Rocq and the program that is run on many inputs
there is a step that is not proven: Rocq writes the decoders out as
OCaml. The build ties the two on the fixed set, by having Rocq check
each answer the program printed. On the inputs of the campaign nothing
ties them.

## How to record what you find

As in the earlier guide, in
`docs/reviews/deflate-specification-review.md`: where, what the source
says, what the text says, why it matters, and the kind. The kinds are
the same five: wrong, weak, strong, silent choice, unclear.

For `DeflateZlib.v` the source is zlib's code, so "what the source says"
is a file and a line.

Record the places you checked and found right, too, in a line each.

If you find the guide itself wrong or misleading, that is a finding.

## How long

A guess, not a measurement: a day and a half for Part A, of which most
of a day is RFC 1951 and `Deflate.v`. Two or three hours for Part B, and
the same for Part C.

## Second pass: the author's questions

Read this only after your own first pass over all four files. These are
the places where the author made a choice, or where a mistake would be
easy to make and hard for a proof to catch.

### `spec/format/Deflate.v`

1. **Two orders of bits.** Numbers are packed least significant bit
   first and codes most significant bit first. `is_number` and
   `code_bits` are the two. Is each used where the RFC says, and only
   there? The extra bits after a length or distance symbol are the
   place to look hardest: reading note R5 says the RFC has two sentences
   that seem to disagree, and the file takes them for numbers.
2. **The algorithm of section 3.2.2, not written as an algorithm.**
   `next_code` is the RFC's loop turned into a recursion, and
   `code_value` replaces its third step by a count of the earlier
   symbols of the same length. Are they the same as the loops? The
   RFC's loop runs to `MAX_BITS`, and the definitions have no such
   bound. Does that matter?
3. **`full`.** A list of lengths is a code when it takes up the whole
   space of codes exactly. This is reading note R1 and the largest
   choice in the file. The RFC never says that a code must be full. Do
   you read it so?
4. **A code with no end.** Nothing asks that the literal and length code
   of a dynamic block give a code to symbol 256, the end of the block.
   A block without one cannot end, so no stream has one, and the
   relation is right about which bytes are streams. zlib refuses such a
   block when it reads the lengths. Is anything lost by not saying it?
5. **`single_code` and `no_code`.** The two exceptions for the distance
   code, each read as narrowly as the sentence allows. `no_code` is
   exactly one length, and it is zero. Is "one distance code of zero
   bits" one code, as we read it, or any number of them?
6. **The two tables.** They were typed from the RFC. Compare every row.
   The last column is needed for one row only: in every other row it is
   the first value plus what the extra bits can add. The one row is code
   284, where it is one less, and that is reading note R4.
7. **Symbols that have a code and no meaning.** The fixed code gives
   codes to 286 and 287 and to distance symbols 30 and 31. No row of a table
   has them, so a stream in which one occurs is not a stream. Is that
   what "will never actually occur" means?
8. **`copy`.** It copies one byte at a time, so that a copy can overlap
   what it writes. It uses subtraction on `nat` and a default of zero,
   which could hide a distance that is too large. `compressed` asks that
   the distance be no more than the output so far, and that output runs
   back through earlier blocks. Is there a way to reach `copy` with a
   distance of zero, or one too large?
9. **`stored`.** "Up to the next byte boundary" is said by counting the
   bits that remain, not the bits that came before. That is right only
   because the bits of a stream are the bits of whole bytes. The bits
   skipped may be anything. `LEN` and `NLEN` are each sixteen bits,
   least significant first. Is a block with a length of zero a block?
   It is here.
10. **`code_length_code` and `code_lengths`.** The lengths of the
    code-length code come in a fixed order, and those not given are
    zero. A repeat of the previous length may reach back from the
    distance code into the literal and length code, since the RFC calls
    the two "a single sequence". The previous length may itself be a
    zero that a repeat wrote. No repeat may run past the count that the
    block declared. Is each of these the RFC's?
11. **The counts in `dynamic_header`.** At most 286 literal and length
    codes, though the field could say 288. The number of distance codes
    is for the reading to say. The code-length code must be full.
12. **Block type 3 has no rule, and `BFINAL` comes first.** "The last
    of which is the first to have BFINAL set."
13. **Where a stream ends.** `deflate_as` takes the bytes for a stream
    when fewer than eight bits are left after the last block, and they
    may be anything. So a stream is exactly its bytes: one more byte and
    it is not a stream, though it begins with one. Is that the notion
    you want? `Uncompress.v` is where bytes after a stream are allowed.
14. **The reading as a record.** Five definitions, `compressed`,
    `dynamic_codes`, `block_body`, `blocks` and `deflate_as`,
    take `r`, so that zlib's acceptance can be said with the same
    rules. That costs something in reading. Does it hide anything? In
    particular, is there a rule where the RFC's meaning depends on more
    than the four fields, so that giving the fields other values makes
    something that is no reading of anything?
15. **What is absent.** Preset dictionaries. The window: nothing limits
    a distance but the table, whose largest is 32,768, and the output so
    far. Any limit on the
    size of the data. Is anything else absent that should not be?

### `spec/format/ZlibStream.v`

16. **The bits of the two header bytes.** `is_cmf` and `is_flg` cut a
    byte into fields. Check the order against the RFC's diagram. What
    limits a header is only that the method is 8, that `CINFO` is at
    most 7, and that the two bytes as one number are a multiple of 31.
17. **Most significant byte first.** `msb_first` is the opposite order
    to everything in RFC 1951. It is used for the check of the header
    and for the checksum.
18. **The window size is read and not used.** Reading note Z1. A stream
    whose header names a small window, and whose data copies from
    further back than that, is a stream here.
    `distance_beyond_the_header_window` in `ZlibTests.v` is one. Is that
    the RFC's meaning? It is the choice most likely to be made
    otherwise later.
19. **The three parts.** `zlib_stream_as` says the bytes are a header, a
    Deflate stream and four bytes, and no more. Nothing says where to
    cut. There is one way, since the header is two bytes and the
    checksum four. (Until 2026-12-25 this said `zlib_stream_unique`
    shows that. That theorem says the same bytes stand for one piece of
    data.)
20. **The dictionary.** A header with `FDICT` set is recognized, and
    what follows is not defined. So no such bytes are a `zlib_stream`.
    Is it clear enough, wherever a theorem says "not a stream", that
    this is among the reasons?
21. **`zlib_1_4_stream`.** It claims that zlib checks the header and the
    checksum as the RFC says, and differs only in the compressed data.
    That is a reading of zlib and has the standing of `DeflateZlib.v`.

### `spec/api/Uncompress.v`

22. **The stream is zlib's, not the RFCs'.** The manual says the format
    is that of the RFCs. The specification says a call decodes what
    zlib 1.4 takes for a stream. So a function that followed the RFCs
    exactly would not meet it. Is that the right thing to specify?
    `uncompress_takes_common` says what holds whichever is meant.
23. **`Z_MEM_ERROR` is always allowed.** So the specification is met by
    a function that always returns it. That is weak by design: this
    layer cannot say when memory runs out. Is it too weak?
24. **What is not promised.** When the result is `Z_OK`, nothing is
    said of the destination past the data. When it is not, nothing is
    said of `*destLen` or `*sourceLen`. Reading note Z2. Is the manual
    as silent as that?
25. **Not a stream: either error, whatever the room.** Reading note Z3.
    The manual has "corrupted or incomplete" for one code and "not
    enough room" for the other, and a source can be both.
26. **A stream with too little room.** The result is `Z_BUF_ERROR` and
    the destination is filled with the beginning of the data. The
    manual says so in its last sentence. Is "up to that point" the
    first `room` bytes?
27. **Bytes after the stream.** Reading note Z4. A source that is a
    stream followed by anything succeeds. For `uncompress` the manual
    does not clearly say so.
28. **"Must be large enough"** is read as a condition for success and
    not as a condition on the call.
29. **Room for nothing.** Take the relation at `room = 0`, for a stream
    of no data and for a stream of some. Is what it requires what you
    would expect of the C function?
30. **Numbers without types.** The lengths are natural numbers of any
    size. What a length that does not fit its C type means is left to
    the layer that speaks of C. Is anything the manual promises thereby
    left out?

### `spec/format/DeflateZlib.v`

31. **A code of one symbol.** zlib takes a literal and length code with
    a single code of one bit only when the symbol is 256. Is that what
    the two places in the source do together?
32. **No distance codes.** Any number of lengths, all zero. A block with
    such a code that then uses a length is not a stream, because no
    distance symbol has a code. Is that what zlib's "make a table to
    force an error" does?
33. **Code 284.** One value more, 258, which code 285 has too. So under
    zlib's reading two different runs of bits stand for the same length.
    Does anything in the file assume they do not?
34. **Only four.** See above. Reading notes R6, R7, R8 and R9 are places
    where the RFC is silent or loose and where we say zlib does as the
    relation does. Each rests on reading and on a few cases of the
    test.

### The statements of Part B

35. **"Exactly when."** `inflate_exactly_all` has no hypothesis, not
    even that the input is bytes. Convince yourself that it should not
    need one.
36. **`Incomplete` promises little.** It says that the input ended
    before anything wrong was found. It does not say that the input can
    be continued into a stream, and three examples in
    `DeflateDecodeTests.v` cannot be. Is any statement you care about
    read as if it did?
37. **Uniqueness under zlib's reading.** `zlib_deflate_unique` holds
    though code 284 and code 285 both give 258. Uniqueness is of the
    data for given bytes, not of the bytes for given data.
38. **The tree, and codes that leave a code unused.** `PrefixTree.v`
    reads "correspond one-for-one with the symbols of the alphabet" as:
    no two leaves have the same label, and the labels are exactly the
    symbols that have a code. So a symbol of length zero is outside the
    alphabet. And `full_code_is_a_tree` needs `full`: a single code of
    one bit, which the RFC allows for distances, has no such tree, as
    `one_code_of_one_bit_has_no_tree` in `PrefixTreeTests.v` shows.
    `tree_lengths_are_full` says the same of every list that is not
    full. A tree of one leaf gives its symbol a code of no bits, and no
    list of lengths can say that, so neither theorem speaks of an
    alphabet of one symbol. Is that how you read the RFC's sentence?
