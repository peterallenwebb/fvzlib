# The specification of Milestone 2, in plain words

Written 2026-12-25 by the assistant, for the owner's review of the
specification of Milestone 2. The owner decided that day that the review
comes next, before the plan for the streaming model is fixed.

## What this is, and what it is not

**It is an account of the four files a person has to believe,** 903
lines of Rocq: which bytes are a Deflate stream, which are a zlib
stream, what `uncompress` may give back, and where zlib 1.4 reads
Deflate otherwise than the RFC. For each definition it says what the
definition says, what it leaves out, and where it is most likely to be
wrong. It is the form the owner used on 2026-12-24 for the statements
of `proofs/lib`.

**It does not replace the guide of 2026-12-06,**
[deflate-specification-guide.md](deflate-specification-guide.md). That
guide asks the reader to read the RFC first, write down what they would
define, and only then open the Rocq. It gives a day and a half to that.
This account is the shorter way, and it costs something.

- **It was written by the author of the specification.** A mistake the
  author made in reading the RFC is likely to be made again here, in
  plain words, and to look right.
- **Reading it is not an independent reading.** It tells the owner
  what the files say. It cannot tell the owner what the author did not
  see.
- **So a second reader is asked for.** The list
  [milestone-2-specification-review-list.md](milestone-2-specification-review-list.md)
  is written for a model with no context. It asks that reader to lay
  the Rocq text beside the RFCs, the manual and zlib's source, and to
  check this account against the text.

**Why the review matters now.** A proof checker confirms that a theorem
follows from its definitions. It cannot confirm that the definitions
say what was meant. Until now nothing in C was proven against these
files. The streaming model, and after it every proof about `inflate`,
will be. A mistake found after that costs every proof that stands on
it.

**Who has read the files so far.** Their author, and language models.
On 2026-12-09 three models, each started with no knowledge of the work,
read the four files against their sources, and later readings looked at
the statements and the records. What they found, and what was changed
for it, is [recorded](deflate-specification-model-reading.md). They
were models of the same kind as the author and may share its blind
spots. No person has made the review the guide describes.

## How to use it

1. **Read the next section,** which is the whole specification in
   about a page.
2. **Read the four accounts,** each with its file open beside it if
   wanted. The line numbers are the file's.
3. **Try a few things,** as "Try it" in the guide of 2026-12-06 shows.
   Ten lines of Rocq, and a line of Python against any zlib.
4. **Go to [Where to look hardest](#where-to-look-hardest),** which
   ranks the places a mistake would matter most.
5. **Decide the questions at the end.**

A guess, not a measurement: two to three hours, against a day and a
half for the guide's way.

## The whole of it, in a page

**A Deflate stream** is a sequence of bytes, read as bits, least
significant bit of each byte first. The bits are a series of blocks.
Each block begins with one bit that says whether it is the last, and
two bits that say its kind.

- **A stored block** skips to the next byte boundary, gives a length
  twice, once plain and once with every bit flipped, and then that many
  bytes, which are the data.
- **A compressed block** is a run of symbols, each written with a
  prefix code. A symbol below 256 is a byte of data. Symbol 256 ends
  the block. A symbol from 257 to 285, with some extra bits, is a
  length from 3 to 258. It is followed by a distance symbol, with some
  extra bits, which is a distance from 1 to 32,768. The pair says: copy
  that many bytes from that far back in the output.
- **The codes** of a compressed block are either a fixed pair, which
  the RFC gives, or a pair the block itself describes at its head. A
  code is described by one number for each symbol, the length of its
  code in bits, and the RFC gives the rule that turns the lengths into
  the codes. In a block that describes its own codes, the lengths are
  themselves written with a third, small code.

The stream ends in the byte where its last block ends. **What the
stream stands for** is the output: the bytes that the blocks, in order,
add.

**A zlib stream** is two header bytes, a Deflate stream, and four
bytes that are the Adler-32 checksum of the data. The header says the
method is Deflate, names a window size, and carries a check: the two
bytes, as one number, are a multiple of 31.

**`uncompress`** is specified by four promises. It may always answer
that memory ran out. If the source begins with a stream and there is
room for its data, it answers success and the destination begins with
the data. If there is not room, it answers "buffer error" and fills
the room with the beginning of the data. If the source begins with no
stream, it answers one of two errors.

**zlib 1.4 does not read Deflate exactly as the RFC's text does.**
There are four places. So the definitions take a parameter, called a
reading, that fixes those four places, and there are two readings: the
RFC's and zlib's. `uncompress` is specified with zlib's.

## 1. `spec/format/Deflate.v`: which bytes are a Deflate stream

485 lines. Source: RFC 1951, sections 3.1 to 3.2.7, in
`references/rfc1951.txt`.

The file has no decoder in it. Every definition of a part of a stream
is a relation: "these bits begin with one such part; before it the
output was this, after it the output is that; and these bits follow
it". Nothing reads a bit at a time. A rule says the bits are a code
followed by more bits, and that is how it says the part begins with
that code. What no rule gives is not a stream. The word "invalid" never
appears.

### Bits, numbers and codes (lines 35 to 63)

- **`bits_of_bytes`** turns bytes into bits, each byte's least
  significant bit first.
- **`is_number width n bits`** says the bits are the number `n` in
  `width` bits, least significant bit first. Every field that is not a
  prefix code is read this way.
- **`code_bits len value`** is the code with that value and length,
  most significant bit first. Prefix codes are read this way.

**Where it could be wrong.** These are the two bit orders of the RFC,
and using one where the other belongs changes every stream. The extra
bits after a length or distance symbol are the place to look. The RFC
has one sentence that says such elements are packed least significant
bit first, and another that says the extra bits are "a machine integer
stored with the most-significant bit first". The file takes them as
numbers, least significant first, and reads the second sentence as
being about how digits are written on the page. That is reading note
R5. zlib and every other decoder agree with the file. A reader of the
RFC alone could disagree.

### The code that a list of lengths stands for (lines 65 to 116)

The RFC's three steps, written as three definitions.

- **`bl_count`** counts the symbols of each length. Length zero means
  the symbol has no code and is not counted.
- **`next_code`** gives the smallest code of each length.
- **`code_value`** gives a symbol the smallest code of its length, plus
  the number of earlier symbols with the same length.
- **`code lens n`** is the code of symbol `n`, or nothing if its
  length is zero.

**Where it could be wrong.** The RFC writes loops and the file writes
a recursion and a count. They are meant to be the same. The RFC's own
example in section 3.2.2 is computed in `DeflateTests.v` and comes out
as the RFC prints it, which is the best check there is of this part.

### Which lists of lengths are a code (lines 118 to 147)

This is the largest choice in the file. It is reading note R1.

- **`full max lens`** says no length is over `max`, and the lengths
  take up the whole space of codes: no code is left unused, and no more
  codes are asked for than exist.
- **The RFC's reading asks that a code be full,** for the literal and
  length code, for the distance code, and for the small code that the
  lengths are written in.
- **Two exceptions, for the distance code only,** which the RFC names:
  `single_code`, one symbol with a length of one and every other length
  zero; and `no_code`, exactly one length, and it is zero.

**What it leaves out.** The RFC never says "a code must be full". It
calls the codes Huffman codes, and a Huffman code for two or more
symbols leaves nothing unused. The file reads that as a rule.

**Where it could be wrong.** Here above all. zlib does not read it so:
two of zlib's four differences are in this place. "One distance code of
zero bits" is read as narrowly as the sentence allows, and zlib takes
any number of zero lengths.

### The two tables (lines 149 to 200)

Each row is a symbol, its number of extra bits, and the first and last
value it stands for. `table_value` says: a symbol and its extra bits
stand for the row's first value plus the number in the extra bits, if
that is no more than the row's last value.

- **The assistant compared both tables with the RFC's text by a script
  on 2026-12-25.** All 29 rows for lengths and all 30 for distances
  are the RFC's. So is the order of the code-length code.
- **One row needs its last column:** length code 284 has five extra
  bits and stands for 227 to 257, which is 31 values. The 32nd pattern
  of bits is given no meaning. That is reading note R4, and the third
  of zlib's differences: zlib takes it as 258.

### `copy` (lines 202 to 216)

Copies one byte at a time, each from `distance` bytes before the end of
the output as it then stands. So a copy can overlap what it writes,
which the RFC asks for.

**Where it could be wrong.** It is written with subtraction on natural
numbers, which stops at zero, and with a default of zero for a
position outside the list. Either could hide a distance that is too
large. `compressed` is what prevents that: it asks that the distance
be no more than the output so far. The tables give no distance of
zero.

### The reading (lines 218 to 244)

A record of four things: which lists of lengths are a literal and
length code, which are a distance code, how many distance codes a
block may declare, and the table of lengths. `rfc_1951` is: full; full
or one of the two exceptions; 32; and the table above.

### `compressed` (lines 246 to 276)

The data of one compressed block, by three rules.

- **End of block:** the bits begin with the code of symbol 256. The
  output is unchanged.
- **A literal:** the bits begin with the code of a symbol below 256.
  That byte is added to the output, and the rest is more of the block.
- **A length and a distance:** a length symbol, its extra bits, a
  distance symbol, its extra bits. The distance is no more than the
  output so far. The copy is added, and the rest is more of the block.

**What it leaves out.**

- **The window.** Nothing limits a distance but the table, whose
  largest is 32,768, and the output so far, which runs back through
  earlier blocks. A decoder with a smaller window is not described.
- **Symbols 286 and 287, and distances 30 and 31.** The fixed code
  gives them codes. No row of a table has them, so a stream in which
  one occurs is not a stream. The RFC says they "will never actually
  occur". That is reading note R7.
- **A code with no end.** Nothing asks that a block's code give symbol
  256 a code. A block without one cannot end, so no stream has one.

### `stored` (lines 278 to 300)

Fewer than eight bits of padding, the length in sixteen bits, the
length with every bit flipped in sixteen bits, and that many bytes.

- **"Up to the next byte boundary"** is said by asking that the bits
  after the block are a multiple of eight. That is right because the
  bits of a stream are the bits of whole bytes.
- **The padding may be anything.**
- **A block of no bytes is a block.**
- **A block whose second length is not the first flipped is not a
  block.** That is reading note R8.

### The fixed codes (lines 302 to 316)

The RFC's lengths: 8 bits for symbols 0 to 143, 9 for 144 to 255, 7
for 256 to 279, 8 for 280 to 287, and 5 bits for each of 32 distance
symbols.

### A block that describes its own codes (lines 318 to 428)

- **`code_length_code`** puts the lengths of the small code in order.
  They come in the RFC's odd order, and those not given are zero.
- **`code_lengths`** reads a list of exactly `total` lengths. A symbol
  up to 15 is a length. Symbol 16 repeats the length before it three
  to six times. Symbols 17 and 18 write runs of zeros, 3 to 10 and 11
  to 138.
- **`dynamic_codes`** reads the head of the block: three counts, the
  small code, and then one list of lengths that is cut in two, the
  first part for literals and lengths and the rest for distances.

**What the rules ask.**

- At most 286 literal and length codes, though the field could say
  288. At most as many distance codes as the reading allows.
- The small code is full.
- Symbol 16 needs a length before it. The length it repeats may be
  one that a run of zeros wrote. A repeat may run from the first list
  into the second, since the RFC calls them one sequence.
- No repeat may run past the count the block declared.
- The two lists are codes, as the reading says what a code is.

**Where it could be wrong.** This is the part of the RFC with the
most rules in the fewest words, and the part where zlib's second
difference is: zlib refuses a block that declares more than 30
distance codes, and the RFC's field can say 32. Reading notes R2, R6
and R11.

### Blocks, and the stream (lines 430 to 485)

- **`block_body`** has a rule for each of the three kinds. Kind 3 has
  no rule, so a stream that uses it is not a stream.
- **`blocks`** is a series of blocks, the last of which is the first
  whose first bit is set.
- **`deflate_as r bytes data`**: every element is a byte, the bits
  begin with such a series that starts from no output and ends with
  `data`, and fewer than eight bits are left over. Those bits may be
  anything.
- **`deflate`** is `deflate_as` with the RFC's reading.

**What it leaves out.**

- **A stream is exactly its bytes.** One byte more and it is not a
  stream, though it begins with one. Bytes after a stream are allowed
  in `Uncompress.v`, not here.
- **Preset dictionaries.**
- **Any limit on the size of the data.**
- **An empty stream is not a stream.** There must be a last block.

## 2. `spec/format/ZlibStream.v`: which bytes are a zlib stream

189 lines. Source: RFC 1950, section 2, in `references/rfc1950.txt`.

- **`msb_first`** reads several bytes as one number, most significant
  byte first. That is the opposite order to everything in Deflate. It
  is used for the header's check and for the checksum.
- **`is_cmf`** cuts the first byte into the method, its low four bits,
  and the window information, its high four.
- **`is_flg`** cuts the second byte into five check bits, one bit that
  says a preset dictionary is used, and two bits of level.
- **`zlib_header cmf flg fdict`**: both are bytes, the method is 8,
  the window information is at most 7, and the two bytes as one number
  are a multiple of 31. The level is read and nothing is asked of it.
- **`zlib_stream_as r bytes data`**: the bytes are a header whose
  dictionary bit is not set, then a Deflate stream for `data` under
  the reading `r`, then four bytes that, most significant first, are
  the Adler-32 checksum of `data`. Nothing follows.
- **`zlib_stream`** is that with the RFC's reading, and
  **`zlib_1_4_stream`** with zlib's.
- **`names_dictionary`** recognizes a header whose dictionary bit is
  set, with the four bytes of the identifier after it. It says nothing
  of what follows.

**What it leaves out.**

- **The window size is read and not used.** A stream whose header
  names a window of 256 bytes and whose data copies from 30,000 bytes
  back is a stream here. The RFC does not say the header limits the
  distances, and zlib as built does not check it. This is reading note
  Z1. Read on 2026-12-25 in the pinned source: the check is at
  `inflate.c` line 1020 and is compiled only when `INFLATE_STRICT` is
  defined.
- **A stream with a preset dictionary is not a stream.** Wherever a
  theorem says "not a stream", this is among the reasons.
- **Nothing says where to cut** the bytes into header, data and
  checksum. A theorem, `zlib_stream_unique`, shows there is one way.

**Where it could be wrong.**

- **The window.** It is the choice most likely to be made otherwise
  later, when a window smaller than 32K is specified.
- **`zlib_1_4_stream` claims that zlib checks the header and the
  checksum as the RFC says, and no more.** That is a reading of zlib's
  code. Read again on 2026-12-25: `inflate.c` near line 548 refuses a
  window information above 7, and with the window of `inflateInit` no
  other value. The claim has the standing of `DeflateZlib.v`, which is
  evidence and not proof.

## 3. `spec/api/Uncompress.v`: what `uncompress` may give back

152 lines. Source: the manual, `upstream/zlib/zlib.h`, the entries for
`uncompress`, `uncompress2` and the two `_z` forms.

A call is described by what goes in, the source bytes and the room in
the destination, and what comes out: the result, the destination, and
the length written back. `uncompress2` also writes back how much of
the source it used.

- **`begins_with source used data`**: the first `used` bytes of the
  source are a zlib stream as zlib 1.4 reads one, for `data`.
- **`begins_no_stream source`**: no beginning of the source is one.
- **`uncompress_spec`**, for a source that is bytes:
  1. The result may be "memory error", and then nothing else is said.
  2. Otherwise, if the source begins with a stream and its data fits,
     the result is success, the length written back is the length of
     the data, and the destination begins with the data.
  3. If the source begins with a stream and its data does not fit, the
     result is "buffer error", and the first `room` bytes of the
     destination are the first `room` bytes of the data.
  4. If the source begins with no stream, the result is "data error"
     or "buffer error".
- **`uncompress2_spec`** adds: when the result is success, the length
  of the source written back is the length of the stream.

**What it leaves out.**

- **When memory runs out.** A function that always answers "memory
  error" meets the specification. This layer does not know about
  memory. It is weak by design.
- **The destination past the data,** when the result is success.
- **Both lengths written back, when the result is not success.**
  Reading note Z2.
- **Which error, for a source that is no stream.** Either, whatever
  the room. Reading note Z3.
- **The arguments as C values:** a null pointer, a length that does
  not fit its type, buffers that overlap.

**Where it could be wrong.**

- **The stream is zlib's and not the RFC's.** The manual says the
  format is that of the RFCs. The specification says a call decodes
  what zlib 1.4 takes for a stream. A function that followed the RFCs
  to the letter would not meet it. A theorem, `uncompress_takes_common`,
  says what holds whichever is meant: a stream both readings take is
  decoded.
- **Bytes after the stream.** A source that is a stream followed by
  anything succeeds. For `uncompress` the manual does not clearly say
  so. Reading note Z4.
- **Room for nothing.** With no room, a stream for no data succeeds,
  and a stream for some data is a "buffer error".

**Read against the pinned source on 2026-12-25.** The assistant read
`upstream/zlib/uncompr.c` beside the four promises, for a stream that
fits, one that does not, no room at all, bytes after the stream, and a
source cut short. Each comes out as the specification allows. That is
a reading and not a proof. Two things were seen that the specification
does not cover, and both are C matters that it names as left out:

- With a null pointer the function returns `Z_STREAM_ERROR`, which is
  not one of the four results.
- When the data does not fit, the function writes the room back as the
  length. The specification promises nothing of that length.

## 4. `spec/format/DeflateZlib.v`: where zlib reads Deflate otherwise

77 lines. Its source is not a document. It is zlib's code as read, and
zlib's answers as tested.

| | The RFC's reading | zlib 1.4 | zlib takes |
|---|---|---|---|
| R1a | The literal and length code is full | Also a single code of one bit, when it is the code for the end of the block | More |
| R1b | A distance code is full, or one code of one bit, or exactly one length of zero | Any number of lengths that are all zero | More |
| R2 | A block may declare up to 32 distance codes | At most 30 | Less |
| R4 | Length code 284 stands for 227 to 257 | To 258 | More |

`zlib_1_4` is the reading with those four. `zlib_deflate` is
`deflate_as` with it.

**Read against the pinned source on 2026-12-25,** at the lines the
guide of 2026-12-06 names.

- **R1a and R1b:** `inftrees.c` lines 124 to 147. A set with no codes
  at all is taken, with a table that forces an error when a code is
  needed. A set that leaves codes unused is refused unless its longest
  code is one bit, and always refused for the small code. `inflate.c`
  line 887 refuses a literal and length code that gives the end of the
  block no code, so a single code of one bit has to be that one.
- **R2:** `inflate.c` line 800, "too many length or distance symbols"
  above 286 and above 30.
- **R4:** `inftrees.c` lines 69 to 74. The base of code 284 is 227 and
  it has five extra bits, with no upper limit.

Each is as the file says.

**What it leaves out, and this is the weak point of the whole
specification.** The file's claim is that zlib and the RFC agree
everywhere but in these four places. Reading cannot settle that for
1,500 lines of `inflate.c`. What speaks for it is testing, which is
evidence and not proof:

- a fixed set of inputs on which zlib and the decoder under zlib's
  reading must agree, in every full build;
- all 65,536 pairs of first two bytes;
- a campaign of ten million inputs made from the fixed set by small
  changes.

A difference that shows only on inputs much longer than those tried,
or with a window smaller than 32K, or with a preset dictionary, is
outside what was tried.

## What stands behind the four files

None of this is to be believed on reading. It is proven or checked,
and is listed so that the owner knows what the definitions have been
held to.

- **A decoder, written in Rocq, proven to agree with the relation.** It
  answers "decoded, with every byte used" for some bytes and some data
  exactly when the relation says those bytes are a stream for that
  data. The same for the zlib stream, and under both readings. So the
  relation can be asked a question by running the decoder.
- **Facts one would expect of the format,** proven: no code is the
  beginning of another; a stream stands for one piece of data; bytes
  begin with at most one stream; what the decoder calls invalid cannot
  be continued into a stream.
- **Exactly how the two readings differ,** proven, with bytes that one
  takes and the other does not for each of the four.
- **The specification of `uncompress` can be met,** and says something
  of every source.
- **The RFC's own examples,** computed from the definitions.

The guide of 2026-12-06 lists the statements, in its Part B.

## Where to look hardest

In the assistant's opinion, in this order. The opinion is the
author's, so the mistakes most worth finding are the ones not on this
list.

1. **"Only four."** That zlib and the RFC's reading differ nowhere
   else. It rests on testing. Every later proof that `inflate` decodes
   what `zlib_deflate` says will test it far harder than reading can,
   and a fifth difference would show there as a proof that cannot be
   finished.
2. **`full`.** The rule that a code leaves nothing unused. It is the
   author's reading of "Huffman code", it decides which streams the
   RFC's reading takes, and zlib disagrees with it in two places.
3. **The stream that `uncompress` decodes is zlib's.** It is a choice
   of what the project claims: that zlib does what zlib does, with the
   differences from the RFC named, and not that zlib follows the RFC.
4. **The window is not in the specification.** The streaming model
   will have to say what a window is. That is where this choice is
   most likely to be made otherwise.
5. **`uncompress` may always answer "memory error".** A claim made
   with this specification says nothing about when it does. Whether
   that is too weak is the owner's to say.
6. **The two bit orders.** A mistake here would be caught by the
   RFC's examples and by every test against zlib, so it is unlikely.
   It is listed because it would be total.

## What the assistant checked in writing this

- **Read:** all four files, and `Bytes.v`, on 2026-12-25.
- **By script:** the table of lengths, the table of distances and the
  order of the code-length code, against `references/rfc1951.txt`.
  They are the same.
- **By reading the pinned source:** the four differences, the window
  check, and `uncompr.c` against the four promises.
- **Not done:** no theorem was read again, the RFC was not read again
  from its start, and nothing was run but the script. The author's
  questions of 2026-12-06, 38 of them, are in the guide and are not
  repeated here.

## For the owner to decide

1. **Whether this account is the owner's reading,** as the accounts of
   2026-12-24 were for `proofs/lib`, or whether the owner will also
   read the Rocq text, in whole or at the places ranked above.
2. **Whether the collaborator's reading is to come first.** The
   assistant recommends that it does: the owner then reads this
   account with its findings beside it.
3. **Whether the four differences are to be reported to zlib's
   maintainers.** That was left until after this review.
4. **The window.** Whether the choice of 2026-12-04, that the header's
   window size limits nothing, stands for the streaming model.
5. **Whether "may always answer memory error" stands,** or the
   streaming model is to say when memory may run out.
