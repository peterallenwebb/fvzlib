# A reading of the Deflate specification by models

Made on 2026-12-09. This is **not** the review that
[the guide](deflate-specification-guide.md) asks for, and it does not
take that review's file, `deflate-specification-review.md`. The guide
asks for a reader. These readers were language models of the same kind
as the one that wrote the text with the project's owner. They may share
its blind spots. README open item 6, "No review", stays open.

## What was done

- **Three readers, each started with no knowledge of the work.** Each
  was given the guide, its sources and its files, and nothing else. Each
  was told to read the source first, to form its own reading, and only
  then to read the reading notes and the guide's own questions. None was
  to read the history, the tests, the decoders, the files of facts or
  any proof. None could change a file.

  | Reader | Files | Source |
  |---|---|---|
  | 1 | `spec/format/Deflate.v` | RFC 1951, section 3 |
  | 2 | `spec/format/ZlibStream.v`, `spec/format/DeflateZlib.v` | RFC 1950, section 2, and `inflate.c` and `inftrees.c` of zlib 1.4 |
  | 3 | `spec/api/Uncompress.v` | The manual, `zlib.h`, and `uncompr.c` |

- **Every item a reader reported was then checked** against the source
  and the Rocq text by the model that wrote this record. An item is
  below only if both texts say what the reader said they say.
- **What a reader said it compared and found right was not checked
  again.** Those lines are the readers' word.

## The result in short

- **No reader found a definition that takes or refuses a stream
  otherwise than its source.** The one disagreement with a source is
  the one `Uncompress.v` declares in its own header: the stream is
  zlib's and not the manual's.
- **Reader 2 looked for a fifth place where zlib reads Deflate
  otherwise than the RFC, and found none.**
- **Eighteen smaller things were found:** comments that say more than is
  true, choices that no reading note records, places where a relation
  promises less than the manual, and two wrong line numbers in the
  guide.
- **The reading changed nothing in a trusted file.** It corrected the
  two line numbers in the guide. Later the same day the comments and the
  reading notes were put right, and no definition was changed. The end
  of this record says what was done and what is left for the owner.

The kinds are the guide's: wrong, weak, strong, silent choice, unclear.

## `spec/format/Deflate.v`

| | Where | What the source says | What the text says | Kind |
|---|---|---|---|---|
| D1 | Lines 336 to 338, `code_length_code` | RFC lines 735 to 742 give "(HCLEN + 4) x 3 bits: code lengths for the code length alphabet", and do not say what length the symbols have that are not sent | A length that is not given is 0 | Silent choice. It is the only sensible reading, and streams zlib makes need it. No reading note has it. |
| D2 | Lines 465 and 469, the bits of BTYPE; line 316, `fixed_dist` | RFC lines 495 and 516 write BTYPE as the numerals 00 to 11. Line 685 calls the fixed distance codes "(fixed-length) 5-bit codes" | BTYPE is a number, least significant bit first. The fixed distance codes are Huffman codes, most significant bit first | Silent choice. Both are right by section 3.1.1 and by line 657. Reading note R5 speaks of extra bits only. |
| D3 | Lines 120 to 122, the comment over `full` | RFC lines 358 to 362 define a Huffman code as an optimal prefix code | "An optimal code leaves no code unused." | Wrong, in a comment. It is false of a code for one symbol, which is where the choice matters. Reading note R1 says it rightly: "for two or more symbols". The definition does what R1 says. |
| D4 | Lines 21 to 24 and 222 | | "the ones from `compressed` on take a `reading`" | Wrong, in a comment. `stored`, `code_length_code` and `code_lengths` come after and take none. Question 14 of the guide says the same. So `full 7` for the code-length code and the limit of 286 are outside the reading, and a reader is not told. |
| D5 | Lines 18 to 19 | | The comments use the names R1 to R10 | Unclear. They cite all but R3 and R10. R3 is what `full 15` and `full 7` rest on. |
| D6 | Lines 347 to 355 and 392 to 399 | RFC lines 700 to 710, 735 to 748 | The blocks shown as the RFC's text leave lines out and do not say so | Unclear. Every line shown is the RFC's. One line left out, "(0 = 3, ... , 3 = 6)", is what `3 + extra` rests on. |

**One question a reader could not settle, settled here.** `stored`
finds the byte boundary by counting the bits that remain. That is right
only where the whole is a multiple of 8 bits. In the trusted files
`blocks` is used only through `deflate_as`, in `Deflate.v`,
`DeflateZlib.v` and `ZlibStream.v`, and there the bits are the bits of
bytes.

**Something the reading turned up for the notes.** The RFC's example at
lines 704 to 707, "16 (+2 bits 11), 16 (+2 bits 10) will expand to 12
code lengths of 8 (1 + 6 + 5)", holds only if "10" is the numeral two.
That settles reading note R5 for the repeat bits from the RFC alone. The
note does not cite it.

**What reader 1 says it compared and found right.**

- All 29 rows of the table of lengths and all 30 of the table of
  distances, against RFC lines 626 to 635 and 644 to 653.
- The order of the code-length alphabet, and the four ranges of the
  fixed code.
- The codes of both examples of section 3.2.2 and the ends of the fixed
  code, computed from its own writing-out of the definitions.
- All 50 quotations in the comments, by a script. All are the RFC's
  words but the title, one condensed from a table, and D6.
- The order of the fields of a block, a copy that overlaps, the stored
  block, the three repeat codes, and the counts of a dynamic block.
- Its own decoder, written from the text, against Python's zlib on
  150,000 changed streams. One was taken by zlib alone: code 284 with
  all five extra bits, which is reading note R4.

## `spec/format/ZlibStream.v`

| | Where | What the source says | What the text says | Kind |
|---|---|---|---|---|
| S1 | Lines 154 to 155, the comment of `zlib_stream` | RFC 1950 lines 231 to 236: a stream may have a DICTID after the header | "the bytes are a zlib stream as RFC 1950 and RFC 1951 have it" | Wrong, in a comment. A stream with a preset dictionary is a stream by the RFC and never a `zlib_stream`. The head of the file and the comment of `zlib_stream_as` say "with no preset dictionary". This one does not. |
| S2 | Lines 23 to 27 and `zlib_header`, reading note Z1 | RFC 1950 lines 262 to 263 give CINFO as the size of the window. Section 2.3 says a compressor "must produce streams with correct CMF" | The window size is read and not used | Unclear. Z1 says rightly that the RFC nowhere says the window limits a distance. It does not weigh the sentences of section 2.3. For the owner. |

**What reader 2 says it compared and found right.** All 18 quotations.
The bits of both header bytes, on seven pairs by hand. All 65,536 pairs
of header bytes against Python's zlib: 32 decode, 34 ask for a
dictionary, and the rest are errors, which are the numbers the
differential test gives. The order of the checksum's bytes. The checks
of the header and of the checksum in `inflate.c`.

## `spec/format/DeflateZlib.v`

| | Where | What the source says | What the text says | Kind |
|---|---|---|---|---|
| F1 | Lines 31 to 41, `zlib_literal_code` | `inflate.c`, line 887: a set of lengths in which symbol 256 has none is refused, whatever else it is | "zlib takes a full code, as the RFC does." The definition is `full 15 lens \/ end_only lens` | Strong, as a statement about a field. A full code with no code for 256 meets the definition, and zlib refuses it. **No stream differs:** a block cannot end without that code, so no stream has such a block. The table of differences has this under "Not differences". But the field alone is not what zlib tests, and a later proof about the C, stated with the field, would fail on it. |
| F2 | The same, for the code-length code | `inftrees.c`, lines 126 to 134: a code-length code of all zeros is taken, and the block is refused later | Refused at once, by `full 7` | The same kind. Also under "Not differences". The summary of R1 in the reading notes says "never for the code-length code", which is loose. |

**The guide's table for this file had two wrong line numbers.** It said
`inflate.c`, line 889, for the test that is at line 887. And it gave
`inftrees.c`, lines 69 to 71, for both the base of code 284 and its five
extra bits. Those lines are the bases. The extra bits are at line 74.
Both are corrected in the guide.

**What reader 2 says it compared and found right.**

- That none of `PKZIP_BUG_WORKAROUND`, `INFLATE_STRICT` and the like is
  defined in the build.
- Each of the four fields against the lines of zlib that decide it.
- zlib's four tables of bases and extra bits, row by row, and its table
  of the fixed codes, all 544 entries.
- Twelve other places looked at for a fifth difference, with none
  found: block type 3, the stored block, the limit of 286, the order of
  the code-length alphabet, the repeat codes, invalid symbols, a
  distance too far back, and the bits after the last block among them.
- Its own decoder for the two readings against Python's zlib on 340,000
  made-up inputs, with no disagreement.

## `spec/api/Uncompress.v`

| | Where | What the source says | What the text says | Kind |
|---|---|---|---|---|
| U1 | Lines 65 to 67, `begins_with` | `zlib.h`, lines 63 to 65: the format is that of RFC 1950 around RFC 1951 | The stream is zlib's reading | Wrong against the manual, both ways, **and declared** at the head of the file and in question 22 of the guide. A source with 31 distance codes is a stream by the manual and must not give `Z_OK` by the relation. The three places where zlib takes more must give `Z_OK` by the relation and are no stream by the RFC. |
| U2 | Lines 13 to 14 | | "Where the manual makes no promise, the relation allows anything." | Wrong, in a comment. It is not so for U1's three places, for bytes after the stream, or for a header that names a dictionary. |
| U3 | Lines 24 to 26 | `zlib.h`, lines 1329 and 1345: "On exit, *destLen is the actual size of the uncompressed data", "On return, *sourceLen is the number of source bytes consumed". Neither has a condition | "The manual does not say what `*destLen` and `*sourceLen` are when the function does not return `Z_OK`." | Wrong, in a comment. Reading note Z2 has it rightly: the manual does not say *whether* those hold on an error. |
| U4 | Lines 135 to 136 | `zlib.h`, lines 1334 to 1337: "In the case where there is not enough room, uncompress() will fill the output buffer with the uncompressed data up to that point." | For a source that begins with no stream, nothing is said of the destination | Weak. The sentence is not kept to valid streams. No note covers it. Saying it needs "the data a beginning of a stream stands for", which Layer 1 does not have. |
| U5 | Lines 135 to 136, reading note Z3 | `zlib.h`, line 1334: `Z_DATA_ERROR` "if the input data was corrupted or incomplete" | Either error, whatever the room | Weak, and recorded as such in Z3. New here: for a source of fewer than two bytes, or one whose first two bytes are no header, a data error could be promised with today's definitions, and it is what `uncompr.c` does as read. |
| U6 | Lines 69 to 73 | The entry for `uncompress` says nothing of a preset dictionary | A header that names one must give one of the two errors | Silent choice. Such a stream is neither "corrupted" nor "incomplete". zlib gives a data error, and never the other. |
| U7 | Lines 151 to 152, reading note Z4 | `zlib.h`, line 1345: "the number of source bytes consumed" | Exactly the length of the stream | Silent choice, in part. The words do not say that no byte after the stream is consumed. zlib's code agrees with the text. |

**Where zlib's code and the manual part, as read.** None goes against
the relation.

- On `Z_BUF_ERROR`, `*destLen` is set to the room, and not to "the
  actual size of the uncompressed data". Reading note Z2 has this as
  seen in the tests.
- `uncompr.c`, lines 36 to 38, returns `Z_STREAM_ERROR` for a null
  pointer. The manual's entry names four codes and not that one. The
  relation leaves null pointers to Layer 3.
- Two returns set neither length: line 38, and line 52 when
  `inflateInit` fails. So reading note Z2, "`uncompr.c` sets both in
  every case", is not exact.
- With too little room the code can return `Z_MEM_ERROR` where one
  expects `Z_BUF_ERROR`, when it allocates the window. The relation
  allows it.

**One more, about a call the manual does not allow.** This was held
back from the first record of the reading, and added later the same
day, when the owner had seen it and judged that it is not a finding
that bears on security.

- **What.** `uncompress2`, at `uncompr.c` line 86, reads `*destLen` and
  `*sourceLen` before it calls `uncompress2_z`, whose checks for null
  pointers are at lines 36 and 37. `uncompress` calls `uncompress2`. So
  `uncompress` with a null `destLen`, and `uncompress2` with either
  length pointer null, read through a null pointer. `uncompress_z` and
  `uncompress2_z`, given the same, return `Z_STREAM_ERROR`.
- **It is not against the manual.** The manual nowhere allows a null
  length pointer. That is how this differs from
  [F0001](../../ledger/F0001-adler32-null-buffer-length-one.md), where
  the manual allows the null buffer. It is a call the caller must not
  make, answered in two ways by two families of functions. There is no
  ledger entry for it.
- **As run, once, by hand, on zlib 1.4 as pinned.** Six calls, each
  with one length pointer null, in the three builds of the differential
  test. The three calls of the `_z` functions return `Z_STREAM_ERROR`
  in every build. The three calls of `uncompress` and `uncompress2` are
  killed by a segmentation fault in the pristine and the patched
  builds. In the checked build the checker stops each with "load of
  null pointer", at `uncompr.c` line 86. The program that made the
  calls is not kept.
- **What it can lead to.** Compressed data cannot make the pointer
  null. The calling program has to pass it. Where address zero cannot
  be read, as on the project's target, the read faults at once, before
  anything is decoded or written: the worst case is that the program
  stops. Where address zero can be read, what is there is taken for
  the room and the length, and lines 88 and 89 then write through the
  null pointer. That is worse, and it still needs the caller's
  mistake.
- **For the relation.** Nothing. `Uncompress.v` leaves null pointers to
  Layer 3. A contract for `uncompress` there will have to say that the
  length pointers are not null, and the contract for `uncompress_z`
  need not.

**One question a reader could not settle, settled here.** If a source
began with two streams, only `Z_MEM_ERROR` would meet the relation.
`begins_with_unique` of `UncompressFacts.v` says a source begins with at
most one, of one length and for one piece of data.

**What reader 3 says it compared and found right.** The three quotations
from the manual, by a script, and the four return codes. Each sentence
of the two entries against the clause that says it. Ten calls worked by
hand through the relation and through `uncompr.c`: room exact, more, one
byte too little, none; data empty and not; bytes after the stream; a
stream cut short, a stream spoiled, an empty source, and a header that
names a dictionary.

## What was not checked

- **The readers did not run zlib 1.4 or Rocq.** They read. Where they
  ran anything it was Python's zlib, which is 1.3.1 and not the pinned
  release, and decoders they wrote themselves from the text. A slip in
  such a decoder that happened to match zlib would not show.
- **The repository's copies of the RFCs were not compared with the
  IETF's.**
- **That `inflate_table` never refuses a full code for lack of room in
  its table,** `ENOUGH_LENS` and `ENOUGH_DISTS`, was not worked out. If
  it could, zlib would refuse a code that the definition takes.
- **"Only four differences" is not proven.** It is one more reading of
  the inflate path, and the runs above.
- **Parts B and C of the guide** were not read: the statements of the
  theorems, the trace, the ledger.
- **`Bytes.v` and `Adler32.v`** were read only as needed.
- **Windows other than 32K, preset dictionaries, gzip, inputs over 4
  GB,** and builds other than the default.

## What was changed afterwards, and what is left

Later on 2026-12-09, with the owner's word, the comments and the notes
were put right. No definition was changed: each of the four trusted
files, with its comments taken out, is character for character what it
was, and has as many lines as before.

- **Comments.**
  - D3: the comment over `full` says "for two or more symbols".
  - D4: the head of `Deflate.v` names the five definitions that take a
    reading, and the comment over `reading` no longer says that all
    below it do.
  - D5: the head says the notes are R1 to R12 and that the comments
    name the ones they rest on. The comment over `full` names R3.
  - D6: the two blocks say that they are the RFC's lines cut short.
  - S1: the comment of `zlib_stream` says "with no preset dictionary".
  - F1: the comment over `zlib_literal_code` says that zlib also
    refuses a code that gives 256 no length, and why the definition
    does not say so.
  - U2 and U3: the head of `Uncompress.v` says that the relation is
    meant to allow anything where the manual is silent, and that the
    manual does not say whether its two sentences hold on an error.
    The comment of `begins_no_stream` says the manual's entry is silent
    on a preset dictionary.
- **Reading notes.** Two new ones, R11 for D1 and R12 for D2. The RFC's
  example under R5. A correction under Z2. S2 under Z1, U4, U5 and U6
  under Z3, and U7 under Z4, each as a question for the owner and not as
  a decision.
- **The guide.** Question 14 names the five definitions.

**Left, and not done. Both are decisions.**

- **Whether `zlib_literal_code` should ask for a code for 256,** so that
  the field is what zlib tests. It would change the decoders' checks,
  the extracted program, and with it what the kept record of the
  campaigns is tied to. It starts to matter when a proof about the C of
  `inflate` is stated with the field.
- **Whether the relation for `uncompress` should promise a data error
  for a source that has no header,** as U5 has it.
