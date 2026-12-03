# Milestone 2: the record, day by day

Milestone 2 is the inflate reference model. Its specification is
[docs/design/milestone-2.md](../design/milestone-2.md). It was specified
and begun on 2026-12-02.

Each entry is written on the day it describes. Read it as a record of what
was known on that day. For the present state see the
[README](../../README.md#milestone-2-the-inflate-reference-model).

The exit criteria the entries refer to by number are in the specification.

## 2026-12-02

- **The milestone was specified and adopted.** Eight decisions were made
  with it. One is a rule: a change that reveals a possible vulnerability
  in zlib is not pushed to the remote, unless the remote has been made
  private first.
- **RFC 1951 is in `references/`.** It ships in the `doc` directory of the
  pinned zlib tree, so nothing was fetched. The RFC 1950 that was already
  in `references/` is the same file, byte for byte, as the one in that
  directory.
- **Criterion 6, begun: RFC 1951 is read and traced.** `trace/deflate.toml`
  has 101 entries in 13 passages: sections 1.4, 1.5 and 2, and every
  subsection of section 3. The text of each entry was cut from the
  document by a script, not typed, and `tools/check_trace.py` confirms
  that the entries of each passage join up to the passage.
  - **Three entries are covered already,** by the definitions of a byte
    and of a sequence of bytes that Milestone 1 wrote.
  - **Eighty-six are pending.** Each note says what is to cover it: a
    definition, a theorem, or a test vector. One is for a later milestone,
    since it is about preset dictionaries.
  - **Twelve are marked not covered,** each with its reason. They are
    notation, background, pointers, and statements about compressors.
  - **The sections left out are listed in the file's header,** with the
    reason for each.
- **What the RFC leaves open is written down,** in
  [docs/design/deflate-reading-notes.md](../design/deflate-reading-notes.md).
  Ten places, each with what zlib 1.4 does there as read from its source.
  None is tested yet.
  - **One place where zlib and the RFC seem to be apart.** The RFC lets a
    dynamic block declare up to 32 distance codes. zlib rejects more than
    30.
  - **Two places where the RFC is open and zlib has chosen.** Which codes
    may leave a code unused, and whether length code 284 with all its
    extra bits set is valid.
  - **One apparent contradiction in the RFC,** about the order of extra
    bits, with the reading taken and how a test will settle it.
- **The specification was corrected by the reading.** It had listed three
  checks of zlib whose agreement with the RFC was not obvious. Two of
  them turn out to agree in whole or in part, and one case was missing.
- **Limits.** Nothing is defined yet, so nothing here is checked against
  zlib. What is said of zlib comes from reading two source files. The
  entries were split and classified by one reader. Section 2 of RFC 1950
  and the manual's text for `uncompress` are not traced yet.

Later the same day:

- **Three open questions were decided,** by the project's owner: R1, R2
  and R4 of the reading notes. In each the relation follows the RFC's
  text as literally as it can be read, and the acceptance set of zlib is
  to record where zlib differs.
- **Criterion 6, the tracing is complete.** `trace/zlib.toml` has 48
  entries for section 2 of RFC 1950 and for the manual's text on
  `uncompress` and `uncompress2`. All but nine are pending. The nine are
  marked not covered, with reasons. Two more questions came out of it and
  are in the reading notes: whether the window size in the header limits
  the distances, and what `uncompress2` reports when it fails.
- **Criterion 1, in part: the Deflate format is a relation.**
  `spec/format/Deflate.v`, 441 lines with its comments and 30
  definitions, depending on the standard library and on the definition of
  a byte. It holds definitions only. It follows the RFC
  section by section and quotes the sentence each definition formalizes.
  - **`deflate bytes data`** says that the bytes are a Deflate stream and
    stand for the data. It is built from relations for a series of
    blocks, the three kinds of block, the header of a dynamic block, the
    list of code lengths, and the compressed data.
  - **A stream is a sequence of bits,** as in the RFC. Each relation
    takes the bits that are left and gives back the bits after its part.
  - **The code a list of lengths stands for is the RFC's algorithm,**
    step for step.
  - **The tables are the RFC's rows.**
  - **Not in it:** the zlib wrapper, which is the other half of criterion
    1, and preset dictionaries.
- **Tests, in `spec/format/DeflateTests.v`.** 29 are checked when the file
  is compiled.
  - **Every worked example of the RFC that the definitions can compute:**
    the two examples of codes from lengths with each intermediate table,
    the codes of the fixed table, 520 as two bytes, and the overlapping
    copy.
  - **Checks on the tables:** the codes are in order, the values have no
    gap, and every row uses all its extra bits apart from the row for
    code 284, which is reading note R4.
  - **Four derivations,** given rule by rule: the RFC's example of repeat
    codes, and three streams made by a zlib. The streams are an empty
    stored block, one byte in a fixed block, and ten equal bytes in a
    fixed block with a length and distance pair.
- **Of the 101 entries for RFC 1951, 78 are now covered:** 68 by a
  definition and 10 by a test. Eleven are pending. Ten of those wait for
  the decoder or for a theorem about the relation. One is for a later
  milestone.
- **Limits.**
  - **A relation does not compute.** That it holds of a stream has to be
    shown by a derivation. Three streams are a very small sample, and all
    three are fixed or stored blocks. No dynamic block has been derived.
    Checking the relation against many streams waits for the decoder and
    the theorem that ties the two.
  - **Nothing shows yet that the relation decodes a stream in only one
    way.** That is part of the same theorem.
  - **The three streams came from the Python on the development machine,**
    whose zlib is not the pinned one. They are valid Deflate whichever
    zlib made them, and the pinned one will be run on them when the
    harness exists.
  - **No one but its author has read the relation.**

Later again the same day, the decoder:

- **Criterion 2, in part: there is an executable decoder for Deflate.**
  `spec/format/DeflateDecode.v`, 315 lines and 27 definitions, in Layer 1.
  `inflate bytes` answers decoded, invalid or incomplete. A decoded
  answer carries the data and the number of bytes the stream took.
  - **It follows the relation rule for rule.** It was written to be
    proven against the relation, not to be fast. It reads a symbol by
    looking through a table of every symbol's code, with no tree.
  - **It is not trusted reading.** What is claimed of a stream is stated
    with the relation.
- **Criterion 3, one direction: what the decoder decodes is a stream.**
  `inflate_decoded` in `spec/format/DeflateDecodeFacts.v`: if the decoder
  answers decoded with some data and a count, then the first so many
  bytes of the input are a Deflate stream in the sense of the relation,
  and it stands for that data.
  - **It depends on no axiom.** `audit/Deflate.v` has the build check
    that, for the theorem and for three of the tests that use it.
  - **It covers bytes after the stream.** That took a second family of
    lemmas, one for each relation, saying that a part of a stream is the
    same part whatever follows it, as long as byte boundaries stay where
    they were. The zlib wrapper will need them, since its checksum
    follows the Deflate stream.
  - **The proof is 41 lemmas in 672 lines,** and went through with no
    change to the decoder. Writing the decoder to mirror the relation is
    what made that so.
- **Seventeen streams made by the pinned zlib,** in
  `spec/format/DeflateVectors.v`, each with the data it was made from.
  The file is generated by `tests/differential/deflate_vectors.c`, which
  also has zlib decode each stream back.
  - **They cover** stored, fixed and dynamic blocks, a stream of several
    blocks with an empty stored block in the middle, length 258, copies
    that overlap their own output, distances with extra bits, and the
    strategies that use the fixed codes only, no matches, and matches at
    distance one only. The largest is 2000 bytes of data in a dynamic
    block of 1471 bytes.
  - **`make differential` now makes the file again** with zlib as
    released, as patched, and as patched with the address and
    undefined-behavior checkers, and requires each to give the kept file
    byte for byte. So "made by zlib 1.4" is checked in every full build,
    and the checkers saw zlib's compressor and decompressor run on these
    inputs and reported nothing.
- **The relation holds of all seventeen,** each with the data it was made
  from. `spec/format/DeflateDecodeTests.v` has the decoder compute each
  answer and the theorem turn it into a statement of the relation. These
  are the first dynamic blocks the relation has been checked on.
  - **Reading note R5 is settled.** The order of extra bits is as the
    notes read it. Had it been the other way, the streams that use extra
    bits would have given other data.
  - **The three streams derived by hand earlier are among the
    seventeen.** So they are streams the pinned zlib makes, which the
    earlier entry could not say.
- **The file has 41 examples in all.** Beside the seventeen and the
  comparison with the hand derivations: four streams made by hand that
  the decoder decodes, among them length code 284 with extra bits 30.
  Two inputs with bytes after the stream, and what the theorem makes of
  one of them. Nine inputs the decoder answers invalid: block type 3, a wrong NLEN, two distances that reach
  back too far, length code 284 with all extra bits set, literal and
  length value 286, distance code 30, and two inputs that are not bytes.
  Five checks of inputs that end too soon, three of which take every
  beginning of a stream, short of the whole, and require the answer
  incomplete. Two examples of the limit on incomplete given below.
- **How fast Rocq runs it.** Each of the seventeen streams is decoded in
  under half a second with `vm_compute`. A stream that uses the fixed
  codes costs about 0.2 seconds whatever its size, which is the cost of
  working out the fixed table again. The 2000-byte dynamic stream takes
  about 0.1 seconds. The risk the specification named, that the decoder
  is too slow inside Rocq for a fixed set of a few thousand inputs, has
  not shown up at these sizes.
- **Of the 101 entries for RFC 1951, 80 are now covered:** 70 by a
  definition and 10 by a test. Nine are pending.
- **Limits.**
  - **One direction only.** Nothing proven says that the decoder decodes
    every stream of the relation. So a stream the decoder rejects would
    contradict nothing, and criterion 3 is half met. The other direction
    needs the fact that a full set of lengths gives a prefix code.
  - **Nothing proven says a stream stands for only one sequence of
    data.**
  - **The answers invalid and incomplete are the decoder's only.** No
    theorem says that bytes answered invalid are not a stream. The nine
    examples of rejection are examples of what the decoder does.
  - **Incomplete does not yet mean what the specification says.** The
    specification has it mean that the bytes begin at least one valid
    stream. The decoder answers incomplete when the input ends before it
    has found anything wrong, which is weaker: a dynamic block cut off
    after a count that is already out of range is answered incomplete.
    Two of the examples show it. Which meaning is wanted is not decided.
  - **The decoder counts its steps, and the count is not proven
    enough.** It is set from the number of bits, and if it ran out the
    decoder would answer invalid. That it cannot run out belongs to the
    other direction.
  - **There is no decoder for the zlib wrapper,** so no fourth outcome.
  - **zlib's own decoder has been run on streams zlib made, and on
    nothing else.** None of the inputs made by hand has been given to
    zlib or to `puff`. What the reading notes say zlib does with them is
    still from reading its source.
  - **No dynamic block was made by hand.** So the decoder has not been
    run on the cases of reading notes R1, R2 and R6, which are all in
    the head of a dynamic block.
  - **Speed was measured up to 2000 bytes of data.** The decoder appends
    to the end of a list for every byte of output, so its time grows
    with the square of the output, and larger inputs were not tried.


## 2026-12-03

- **The meaning of incomplete was changed in the specification.** It had
  said that bytes answered incomplete are the start of at least one valid
  stream. It now says that the input ended before the stream did, and
  that nothing wrong was found in the bytes that were there. Invalid
  keeps its meaning: no stream begins with these bytes.
  - **Why.** The decoder did not meet the old wording, as the entry
    before this one recorded. The wording was the specification's own.
    Neither RFC says anything about input that ends early, and the manual
    uses the word only of `uncompress`, where it is put together with
    corrupted.
  - **What incomplete is now meant to promise** is the other way round:
    every beginning of a stream, short of the whole, is answered
    incomplete. This is checked on three streams and not proven.
  - **What follows from it.** For bytes that begin no stream and end
    early, the documents do not fix whether the answer is invalid or
    incomplete. The decoder fixes it, by where it looks.
- **Three inputs that begin no stream and are answered incomplete** are
  in `spec/format/DeflateDecodeTests.v`, which now has 44 examples. One
  was there before. For each, the same file has the longer input that is
  answered invalid.

  | Bytes | Why no stream begins so | Answered invalid when given |
  |---|---|---|
  | `253` | A dynamic block that declares 288 literal and length codes | `253 255 255` |
  | `1 0 0 0` | A stored block whose NLEN is already wrong in its first byte | `1 0 0 0 0` |
  | `27 0` | A fixed block that begins with a length, when there is no output to copy from | `27 0 0` |

- **zlib 1.4 does the same on these inputs.** Its `inflate` was given
  each of the three, and nine more that are these cut shorter or made
  longer, both with `Z_NO_FLUSH` and with `Z_FINISH`. On the three it
  asked for more input: `Z_OK` with nothing left to read, or
  `Z_BUF_ERROR` with `Z_FINISH`. On the longer ones it gave `Z_DATA_ERROR`
  with a message that fits: too many length or distance symbols, invalid
  stored block lengths, invalid distance too far back. On all twelve it
  agreed with the decoder. The build with the checkers reported nothing.
- **Limits.**
  - **The run against zlib was made by hand and is not kept.** The
    program was a throwaway, and no check in the build repeats it. These
    inputs belong in the fixed set of criterion 7 when the harness
    exists.
  - **That the three inputs begin no stream is argued, not proven.**
    The argument for each is short and is in the test file. A proof
    needs the second direction of the theorem.
  - **Nothing new is proven.** Neither meaning, of invalid or of
    incomplete, has a theorem yet.
  - **Other such inputs exist and were not run.** From reading the
    decoder: a code cut off where only literal and length values 286 and
    287 can still follow, and a dynamic block whose literal and length
    code has no end-of-block symbol. The second can be answered
    incomplete however long it is, since such a block cannot end.
    Whether zlib asks for more on these was not looked at.
  - **Where the decoder and zlib stop on input that ends early may
    differ.** They agreed on twelve inputs. Nothing says they always
    will, and how the differential test is to treat such inputs is not
    decided.
