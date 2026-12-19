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
- **Criterion 7, begun: a harness, and a first fixed set.** Later the
  same day. `make differential` now gives 1267 Deflate inputs to zlib's
  `inflate`, to `puff`, and to the reference decoder, and compares what
  the three answer. It is part of every full build.
  - **zlib** is run in its three builds, as raw Deflate, and twice on
    each input: with everything in one call, and with one byte of input
    and one byte of room for output at a time. The three builds must
    print the same, and the two ways must give the same answer. They do.
    The build with the checkers reports nothing.
  - **`puff`** is compiled from `contrib/puff` of the same tree.
  - **The model** is run by Rocq, twice. Rocq prints its answers, which
    the script reads for the report. Then Rocq's kernel checks a
    generated file that states what each case requires of the decoder.
    The failure conditions rest on the second only.
  - The files are `tests/differential/deflate_cases.c`, `DeflateHarness.v`
    and `deflate_cases.txt`, and `tools/deflate_differential.py`.
- **The set.**
  - **38 inputs made by hand,** in `tests/differential/deflate_cases.txt`.
    Twenty are given as bytes, and all but one of those are inputs of
    earlier examples. Eighteen are dynamic blocks, the first made by hand, written bit by bit with a comment on
    each field. Each case says what is expected of all three decoders,
    and for an input zlib should reject, the message it should give.
  - **The 17 streams zlib made,** each one whole, and each with three
    bytes after it.
  - **1195 beginnings of those streams.** A stream of at most 300 bytes
    is cut at every byte. The three longer ones are cut every 16 bytes
    and at each of their last eight.
- **Where agreement was expected, the three agree.** Each stream is
  decoded to its data by all three. With bytes after it, all three use
  the same count of bytes. All three answer incomplete on every one of
  the 1195 beginnings, which is what incomplete is now meant to promise
  of the model, and here holds of zlib and `puff` too.
- **Four differences between the model and zlib, seen by running.** Until
  now they were read from zlib's source. Each is named in the case file,
  and a case that names one fails if the three do not answer exactly as
  it says.

  | | The input | Model | zlib | `puff` |
  |---|---|---|---|---|
  | R1a | A literal and length code that is one code of one bit | invalid | decoded | decoded |
  | R1b | Two distance code lengths, both zero | invalid | decoded | decoded |
  | R2 | A dynamic block that declares 31 or 32 distance codes | decoded | invalid | invalid |
  | R4 | Length code 284 with all five extra bits set | invalid | decoded | decoded |

  - **`puff` sides with zlib on all four.** It has the same author, and
    makes the same choices where the RFC is open or is not followed. So
    on these it is not a second opinion against zlib.
  - **None of the four is a defect in the sense of the ledger yet.**
    Whether the manual documents each is for the table of differences,
    criterion 4.
- **What the reading notes say zlib does was seen by running it,** for
  R1, R2, R4, R6, R7 and R8, and for R9 the count of bytes used. On the
  cases tried, nothing turned out otherwise than read. R3 has no case.
- **Every message zlib can give for bad raw Deflate is drawn.** Its
  `inflate.c` and `inffast.c` have 18 messages. The cases draw 11. The
  seven not drawn are about the zlib and gzip wrappers, which this
  decoder does not have. Each of the eleven error returns of `puff` is
  drawn too.
- **Four cases where one decoder answers invalid and another
  incomplete.** By the rule decided for input that ends early, these are
  reported in every run and do not fail it.
  - **Three where `puff` answers incomplete.** A distance code that no
    distance has, near the end of the input: `distance_code_30`,
    `dynamic_one_distance_code_unused`, `dynamic_no_distance_code_used`.
    The model and zlib answer invalid. `puff` reads on for a longer code
    before it gives up, and the input ends first.
  - **One where the model answers incomplete.** `dynamic_no_end_of_block`
    is a block whose code has nothing for the end of the block. zlib and
    `puff` look for that and answer invalid. The model does not look, and
    reads until the input ends. No stream begins with these bytes, so the
    model's answer is allowed by the meaning of incomplete, and is the
    weakness that meaning admits.
- **The decoder gives the tables of the fixed codes a name.** Rocq then
  works them out once and not for every block. A fixed block cost about
  0.2 seconds each time. Every beginning of two streams, 183 inputs, now
  takes 1.1 seconds together. No proof changed.
- **The Deflate part takes 46 seconds,** of which the model is 42. The
  whole of `make differential` takes 86 seconds, and took 40.
- **The test can fail.** In each run a requirement the decoder does not
  meet is put to Rocq's kernel in four forms and must be refused, and an
  answer from zlib that a case does not expect is put to the comparison
  in eight ways and must be caught.
- **Limits.**
  - **Criterion 7 is not met.** The set is a first one. The
    specification asks for a few thousand inputs from four sources. Of
    those, this has hand-written cases and streams made by zlib, cut
    short. It has no streams with bits flipped or pieces spliced, no
    generator written from the relation, and zlib's streams are from
    seventeen settings and not every level and strategy.
  - **The three long streams are not cut at every byte.**
  - **The comments in the case file are not checked.** That a field is
    what its comment says rests on the three decoders answering as the
    case expects, and on zlib's message where there is one.
  - **Which of invalid and incomplete each decoder answers is compared
    by this script, from what Rocq printed.** The kernel checks only
    what a case requires.
  - **The model's answers invalid and incomplete still have no
    theorem.** Agreement with zlib on these inputs is evidence about the
    decoder. It says nothing yet about the relation.
  - **The table of differences is not written.** The four named
    differences are where it begins. There is no theorem about them, and
    no ledger entry.
  - **The trace was not changed.** No entry names a case of the new
    file.
  - **How much of zlib's inflate code the set runs was not measured.**
    That is criterion 9.
  - **zlib is run with a window of 32K and no wrapper,** and no input
    gives more than 2000 bytes of output.
- **A look for differences nobody predicted: streams that are nearly
  valid.** Later again the same day. `tools/explore_deflate.py` makes inputs by small changes to
  the 55 seeds of the fixed set, which are the 38 inputs made by hand and
  the 17 streams zlib made. It is not part of the build.
  - **The changes:** one bit flipped, two bits flipped, a byte given
    another value, a byte taken out, a byte put in, a bit flipped and the
    end cut off, and the beginning of one seed joined to the end of
    another. A seed of at most 300 bytes has every one of its bits
    flipped. A longer one has every bit of its first 96 bytes flipped.
    The rest is drawn from a seeded generator.
  - **Each input goes to four decoders:** zlib's `inflate` in the three
    builds, at once and a byte at a time; `puff`; the reference decoder;
    and the reference decoder with a switch on for each known difference
    from zlib, which is a guess at what zlib accepts.
  - **The guess is `tests/differential/DeflateZlibLike.v`.** It is test
    code. It has five switches: one for each of R1a, R1b, R2 and R4, and
    one for a check zlib makes early, that a block has a code for its
    end. The build compiles it and checks its examples.
- **Two runs, 108,218 different inputs.** Seed 1 gave 35,800 inputs and
  seed 2, at four times the draws, 92,021. The first was run three times
  and reported the same each time.

  | | Seed 1 | Seed 2 |
  |---|---|---|
  | Inputs | 35,800 | 92,021 |
  | zlib decodes | 13,086 | 28,050 |
  | zlib answers invalid | 16,945 | 47,854 |
  | zlib answers incomplete | 5,769 | 16,117 |
  | Stop the harness: a crash, or a report from a checker | 0 | 0 |
  | The three builds answer differently | 0 | 0 |
  | `inflate` answers differently at once and a byte at a time | 0 | 0 |
  | zlib and `puff` do not both decode, or decode differently | 0 | 0 |
  | zlib and the reference decoder do not both decode, or decode differently | 142 | 456 |
  | zlib and the guess do not both decode, or decode differently | 0 | 0 |

- **Nothing was found that may bear on security.** No input made any
  build of zlib crash, and the address and undefined-behavior checkers
  reported nothing.
- **Every disagreement with the reference decoder is one of the four
  known differences.** For each such input the script turns on one
  switch at a time and sees which makes the decoder agree with zlib.

  | Accounted for by | Seed 1 | Seed 2 |
  |---|---|---|
  | R4 alone | 55 | 152 |
  | R2 alone | 38 | 135 |
  | R1b alone | 32 | 118 |
  | R1a alone | 16 | 48 |
  | Several together | 1 | 3 |
  | None | 0 | 0 |

- **With all four switches on, the decoder agrees with zlib on every
  input:** on whether it is decoded, to what data, and from how many
  bytes. So on these inputs the four differences are the whole list.
- **zlib and `puff` agree on every decoding.** They differ only in
  answering invalid or incomplete, on 246 and 688 inputs.
- **Invalid against incomplete.** These are reported and are not
  disagreements, by the rule for input that ends early.
  - **zlib answers invalid and the reference decoder incomplete on 273
    and 736 inputs.** With the fifth switch on there are none. So each
    is a block with no code for its end, as in the case
    `dynamic_no_end_of_block`.
  - **zlib answers incomplete and the guess invalid on 80 and 215
    inputs.** All are one thing, which was not known before: **a dynamic
    block whose code length code is empty.** The model rejects it when
    it has read the code. zlib does not, and goes on to read every code
    length as zero, from one bit each. It then has no code for the end
    of the block, and says so.
  - **zlib decodes no continuation of them.** The script continues each
    such input in three ways, with 600 bytes of zeros, of ones, and of
    random bits. zlib answers all 885 with "invalid code -- missing
    end-of-block". So this is not a difference in what is decoded. It is
    a place where zlib looks later than the model.
- **The harness answers `huge`** where it used to stop, for an input
  with more output than it has room for. The fixed set has none and the
  build fails on one. Neither run met one.
- **Time.** 194 seconds for seed 1 and 449 for seed 2, on 16 cores. Rocq
  takes nearly all of it: by a rough count, about 40 milliseconds for
  one decoder on one input.
- **Limits.**
  - **This is evidence, and of a narrow kind.** Every input is a small
    change to one of 55 seeds, or two of them joined. A difference that
    needs a block built on purpose, as each of the four known ones was,
    is found only if a seed is near it. The seeds include a case for
    each known difference, which is why those are found so often.
  - **The guess is not the acceptance set of zlib.** It is test code
    with no theorem. That it agrees with zlib on these inputs says
    nothing about other inputs.
  - **Nothing from the runs is in the build.** The fixed set has no
    changed streams yet, so criterion 7 still lacks them.
  - **The inputs are not kept.** They are under `build/`, which is not
    tracked. A run can be made again from its seed, with the same
    Python.
  - **Why zlib reads on after an empty code length code is from reading
    `inftrees.c`,** which accepts a code with no symbols and leaves the
    error to decoding. What was observed is the answers and the message.
  - **How much of zlib's inflate code these inputs run was not
    measured.** No input is longer than 2328 bytes.
  - **zlib's streams are still from seventeen settings.**
- **Criterion 4, begun: what zlib accepts is a second definition.** Later
  again the same day. The project's owner chose to give the relation a
  parameter over writing a second relation beside it.
  - **The relation takes a reading.** A `reading` is a record of four
    choices: which lists of lengths are a literal and length code, which
    are a distance code, the most distance codes a dynamic block may
    declare, and the table of lengths. `compressed`, `dynamic_codes`,
    `block_body` and `blocks` take one, and `deflate_as` is a stream
    under a reading. `spec/format/Deflate.v` is 485 lines, and was 441.
  - **`deflate` means what it meant.** It is `deflate_as rfc_1951`, where
    `rfc_1951` has the RFC's four choices as the file had them. No name
    the trace uses changed, and the trace still passes. The three streams
    derived by hand rule by rule still are.
  - **zlib's reading is `zlib_1_4`, in `spec/format/DeflateZlib.v`,** 77
    lines of definitions. `zlib_deflate` is a stream under it. Its source
    is not a document: it is zlib's code as read, and zlib's answers as
    tested.
- **The decoder takes the same four choices,** as `checks`, in a form it
  can compute with. `inflate` is the decoder with the RFC's, as before,
  and `zlib_inflate` the decoder with zlib's.
- **The theorem about the decoder is proven once, for every reading.**
  `inflate_as_decoded`: if the checks accept nothing the reading does
  not, then what the decoder decodes is a stream under that reading.
  `inflate_decoded` follows for the RFC, and `zlib_inflate_decoded` for
  zlib. It is still one direction only.
- **How the two readings differ is stated field by field,** in
  `spec/format/DeflateZlibFacts.v`. Four lemmas, each exact:
  `literal_codes_differ`, `distance_codes_differ`,
  `most_distance_codes_differ` and `length_values_differ`.
- **One theorem about streams.** `common_is_both`: a stream under the
  RFC's reading with at most 30 distance codes is a stream under both
  readings, with the same data. That reading is also zlib's without its
  three leniencies. It follows from `deflate_as_more`: a reading that
  allows more has more streams.
- **`spec/format/DeflateZlibTests.v` has 33 examples.** The 17 streams
  zlib made are streams under zlib's reading. For each of the four
  differences there are bytes that one reading takes and the other's
  decoder rejects. Three dynamic blocks made by hand are streams under
  both.
- **The assumption audit has 24 results for Deflate, all closed.** It had
  seven.
- **In the build, zlib's reading is compared with zlib.** On each of the
  1267 inputs of the fixed set the decoder under zlib's reading and zlib
  must agree on whether it is decoded, to what data, and from how many
  bytes. No case is an exception, and Rocq's kernel checks it. They
  agree. A self-test puts an answer other than zlib's to the check, and
  it must be refused.
- **The explorer now uses the definition.** The decoder with switches
  that was test code, `DeflateZlibLike.v`, is removed. To account for a
  disagreement the explorer takes the RFC's checks with one field at a
  time from zlib's. Seed 1 was run again: the same 35,800 inputs, the
  same 142 disagreements with the RFC's decoder accounted for the same
  way, and none with the decoder under zlib's reading.
- **The table of differences is
  [docs/design/deflate-differences.md](../design/deflate-differences.md).**
  It has the four rows, what the manual says of each, where each is
  stated and what shows it.
  - **None of the four is in the manual.** For R2 the manual names a
    build option, `PKZIP_BUG_WORKAROUND`, as a "slightly more permissive
    inflate", and does not say what the default refuses.
- **Time.** The model's part of `make differential` takes 63 seconds and
  took 42, for the second decoder. The whole takes 109 seconds.
- **Limits.**
  - **Criterion 4 is not met.** It asks for a ledger entry for each
    difference the manual does not document, which is all four, and none
    is written.
  - **Nothing proven says that any difference is real.** For each there
    are bytes that one reading takes and that the decoder under the
    other rejects. That they are not a stream under the other reading
    needs the second direction of the theorem about the decoder.
  - **`common_is_both` has no converse yet,** for the same reason.
  - **That `zlib_deflate` is what zlib accepts is evidence only:** the
    fixed set in every build, and the exploration outside it. A proof
    would be about zlib's C.
  - **The trusted file is harder to read than it was.** A reviewer who
    compares `Deflate.v` with the RFC now reads four of its rules
    through a field of `rfc_1951`. The file says how.
  - **The run with seed 2 was not repeated** with the definition.
  - **zlib's reading has no rule about a block with no code for its
    end,** and needs none: such a block is in no stream. So the decoder
    under it still answers incomplete where zlib answers invalid.
- **Criterion 3, the second direction, begun: the codes are prefix
  codes.** Later again the same day. `spec/format/DeflateCodeFacts.v`,
  516 lines and 37 lemmas.
  - **`prefix_free`.** If a list of code lengths asks for no more codes
    than there are, then no symbol's code is the beginning of another
    symbol's code. In particular no two symbols share a code.
  - **`next_symbol_unique`.** So bits that begin with the code of one
    symbol begin with the code of no other, and what follows the code is
    the same. This is what RFC 1951 means by a prefix code: "a parser can
    always parse an encoded string unambiguously symbol-by-symbol".
  - **The condition is `fits`:** no length is over the longest allowed,
    and the lengths take up no more than the whole space of codes. A
    `full` list meets it.
  - **Every code that either reading allows meets it:** `rfc_codes_fit`
    and `zlib_codes_fit`. That covers a single code of one bit, zlib's
    code for the end of the block only, and lengths that are all zero.
  - **`code_value_bound`.** Under the same condition, the value the
    RFC's algorithm gives a symbol fits in the symbol's length. Nothing
    said so before.
- **Why the definitions did not already say this.** `Deflate.v` gives
  each symbol the code that the algorithm of section 3.2.2 computes. That
  those codes can be told apart is a property of the algorithm, and the
  RFC states it without proof.
- **How it is proven.** Take the longest length allowed. A code stands
  for a range of codes of that length: those that begin with it. The
  algorithm hands out the ranges one after another, shortest codes first,
  so no two overlap. If one code began another, the range of the second
  would lie inside the range of the first.
- **`spec/format/DeflateCodeTests.v` has 11 examples.**
  - **The fixed codes, tried pair by pair without the theorem:** no code
    of the 288 literal and length symbols begins another, in 82,944
    pairs.
  - **The condition is needed.** With lengths (1, 1, 1) the algorithm
    gives the first and third symbols the same code. Reading note R1
    said it would. Until now nothing had computed it.
- **Four entries of the trace are now covered by a theorem.** The
  sentence that defines prefix coding, and the three about the two rules
  for the codes of this format. Of the 101 entries for RFC 1951, 84 are
  covered and five are pending.
- **The assumption audit has 32 results for Deflate, all closed.**
- **Limits.**
  - **Nothing here is about the decoder.** Criterion 3 is still half
    met. `next_symbol_unique` says one symbol is read in only one way.
    That the decoder reads it that way, and that a whole stream is read
    in only one way, is still to prove.
  - **What is left of the second direction:** that the decoder's reading
    of a symbol finds the symbol; that numbers, table rows and stored
    blocks are read in only one way; that each check says yes whenever
    its property holds, where today each is proven the other way; and
    that the decoder's count of steps is enough.
  - **The two rules for codes are proven as an order of ranges of
    numbers.** The RFC says "lexicographically". No order on lists of
    bits is defined, and the trace entries say so.
  - **The RFC's definition of a prefix code by a tree is not
    formalized.** Its entry in the trace is still pending.
- **The second direction, continued: the decoder reads each part the
  relation names.** Later again the same day.
  `spec/format/DeflateDecodeComplete.v`, 334 lines and 24 lemmas. For
  each kind of part there is a theorem of one shape: if the relation says
  that some bits begin with the part, the decoder's reader returns it,
  with the bits that follow.
  - **A number:** `read_number_complete`, and `read_numbers_complete` for
    several.
  - **A symbol:** `read_symbol_complete`. The decoder takes the first
    symbol whose code the bits begin with, and `next_symbol_unique` says
    there is no other. This is the first use of the theorem about prefix
    codes in anything about the decoder.
  - **A length or a distance with its extra bits:**
    `read_table_complete`. It needs that no two rows of a table have the
    same code, which is computed for the RFC's table of lengths, zlib's,
    and the table of distances.
  - **A stored block:** `decode_stored_complete`. The relation lets the
    bits skipped before LEN be any number under 8, and asks that what
    follows the block be whole bytes. The decoder works the number out
    from how many bits there are. The two agree.
- **So each of these parts is read in only one way,** and for each the
  decoder and the relation now say the same, in both directions.
- **`covers`: the checks accept everything a reading does.** It is the
  other half of `follows`, which says they accept nothing the reading
  does not. With both, the checks decide the reading. It is proven of the
  checks of both readings: `rfc_checks_cover` and `zlib_checks_cover`.
  `follows` and its proofs are as they were.
- **Nothing failed to prove.** Had a reader been able to return other
  than what the relation names, its theorem would not have gone through.
  All of them did, with no change to the decoder.
- **The assumption audit has 42 results for Deflate, all closed.**
- **Limits.**
  - **Criterion 3 is still half met.** These are parts. The theorem that
    the decoder decodes every stream is not stated yet.
  - **What is left of it:** the same for the list of code lengths, the
    head of a dynamic block, the compressed data of a block, and a
    series of blocks; that the decoder's counts of steps are enough; and
    putting them together.
  - **No theorem here has an example of its own.** The readers are run
    on streams by the tests that were there.
- **Criterion 3 is met: the decoder decodes exactly the streams of the
  relation.** Later again the same day. The second direction is proven,
  in `spec/format/DeflateDecodeComplete.v`, now 753 lines and 49 lemmas.
  - **`inflate_as_complete`.** If the bytes are a stream under a reading,
    the decoder with checks that accept everything the reading does
    answers decoded, with the data the stream stands for and the count
    of its bytes, whatever bytes follow.
  - **`inflate_as_exactly`.** With the first direction: the decoder
    answers decoded, with some data and some count, exactly when that
    many bytes at the beginning of the input are a stream that stands
    for that data. It is asked of the input that it be bytes.
  - **For both readings.** `inflate_exactly` for RFC 1951 and
    `zlib_inflate_exactly` for zlib's reading. One proof serves both, as
    giving the relation a parameter was meant to allow.
- **The rest of the parts.** The list of code lengths, the head of a
  dynamic block, the compressed data of a block, a block, and a series of
  blocks: each has its theorem of the same shape as the readers.
- **The counts of steps are enough.** The decoder gives itself one step
  more than there are bits, and answers invalid if the count runs out.
  Each step but the last reads a code, which is at least one bit, and
  each block has three bits before its body. So the count cannot run out
  on a stream. Until now this was hoped and not proven. It was the last
  place where the decoder could have been wrong about a valid stream, and
  it is not: the decoder did not change.
- **What the theorem asks of a reading: `unambiguous`.** Its codes fit,
  so they are prefix codes. And its table of lengths gives each code one
  row, and has no code that is also a literal or the end of a block.
  Both readings meet it: `rfc_unambiguous` and `zlib_unambiguous`.
- **It can be used.** Tried outside the build, and not kept: from
  `inflate_exactly_all` and the decoder's answer, the five bytes with
  length code 284 and all extra bits set are not an RFC stream for the
  data zlib gives, and the block with 31 distance codes is not a stream
  under zlib's reading. Stating such things is the next step.
- **Three entries of the trace changed.** The sentence that a compliant
  decompressor must accept the full range of values is covered by the
  theorem, with where zlib accepts less. The one that a compliant
  decompressor must accept any conforming data set is covered for its
  half about a decompressor, and stays pending for its half about a
  compressor. The decoding algorithm's entry names both directions. Of
  the 101 entries for RFC 1951, 85 are covered and four are pending.
- **The assumption audit has 57 results for Deflate, all closed.**
- **Limits.**
  - **This is about our decoder and our relation.** It says that two
    things we wrote agree. It says nothing of zlib, and it does not make
    the relation right: that still rests on the trace to the RFC and on
    review.
  - **The consequences are not stated yet:** that a stream stands for
    one sequence of data only; what the answers invalid and incomplete
    say about the bytes; that each of the four differences is real; and
    the converse of `common_is_both`.
  - **Some comments still say less than is now proven.** The test files
    say that an answer of invalid is about the decoder only. That is to
    be put right with the consequences.
  - **The theorem asks that the bytes after the stream be bytes.** The
    decoder answers invalid for an input with an integer that is not a
    byte anywhere in it.
  - **Nothing is said of how long the decoder takes.**

## 2026-12-04

- **What follows from the decoder's theorem is stated.**
  `spec/format/DeflateStreamFacts.v`, 232 lines and 15 results. Each is
  proven for any reading that is read in only one way, and stated for
  RFC 1951 and for zlib's reading.
  - **A stream stands for one sequence of data only:** `deflate_unique`,
    `zlib_deflate_unique`. Nothing said so before.
  - **Bytes begin with at most one stream:**
    `stream_at_start_unique`. Where the stream ends and what it stands
    for are fixed by the bytes.
  - **If the decoder does not answer decoded, no beginning of the input
    is a stream,** the whole of it included: `invalid_no_stream` and
    `incomplete_no_stream`. This is the first meaning proven for those
    two answers.
  - **Neither reading has all the streams of the other:**
    `zlib_takes_more` and `zlib_takes_less`.
- **Each of the four differences is proven real.** In
  `spec/format/DeflateZlibTests.v`, now 38 examples: for each row of the
  table of differences there are bytes that are a stream under one
  reading and are not a stream under the other, whatever data is put
  beside them. Until now the second half rested on a decoder's answer.
  The table says so, and one item is gone from its list of what is
  missing.
- **Answers of the decoder turned into statements of the relation.**
  `spec/format/DeflateDecodeTests.v`, now 53 examples, ends with a
  section that does it for seven inputs: block type 3, a wrong NLEN, a
  distance too far back, length code 284 with all extra bits set, value
  286, distance code 30, and a stored block cut short.
- **The condition that the input be bytes is needed, and a test shows
  it.** The decoder answers invalid for an input with an integer that is
  not a byte anywhere in it. The input 75, 4, 0, 256 is answered invalid,
  and its first three bytes are a stream. So "invalid" says that no
  beginning is a stream only of an input that is bytes.
- **Comments that said less than was proven are put right:** the heads
  of the two test files, and of the decoder and its three files of
  proofs.
- **The assumption audit has 76 results for Deflate, all closed.**
- **Limits.**
  - **Invalid and incomplete are not told apart by any theorem.** Both
    are proven to mean that no beginning of the input is a stream. The
    specification of the milestone says more of each: that no stream
    begins with bytes answered invalid, and that every beginning of a
    stream, short of the whole, is answered incomplete. Neither is
    proven. Both are about input cut short, which the theorem does not
    reach.
  - **The answer incomplete is given to bytes that no stream begins
    with.** The tests have three such inputs. That no stream begins with
    them is argued there, and not proven. So nothing like the first of
    those two statements can hold of incomplete.
  - **`common_is_both` still has no converse.** It needs two runs of the
    decoder on the same bytes to be compared, and does not follow from
    the theorem at once.
  - **Still nothing here is about zlib.** That each difference is real
    is a fact about the two definitions. That zlib behaves as its
    definition says is what the differential test gives evidence for.
- **Invalid and incomplete mean what the specification says.** Later the
  same day. The two statements that the entry above lists as not proven
  are proven, for the RFC's reading and for zlib's, in
  `spec/format/DeflateStreamFacts.v`, now 327 lines and 21 results.
  - **`invalid_begins_no_stream`.** If the decoder answers invalid, no
    stream begins with the bytes: however they are continued, the result
    is not a stream. It asks nothing of the input, not even that it be
    bytes.
  - **`beginning_incomplete`.** Every beginning of a stream, short of
    the whole, is answered incomplete. It is not decoded, because bytes
    begin with at most one stream. It is not invalid, because a stream
    begins with it.
- **They rest on a fact about the decoder alone: decoded and invalid are
  final.** `spec/format/DeflateDecodeContinued.v`, new, 508 lines and 25
  lemmas. If the decoder gives one of those answers for some bytes, it
  gives the same answer for those bytes with any bytes after them:
  `invalid_kept`, `decoded_kept`, and for both `answer_kept`. Only
  incomplete can change when more bytes come.
  - **Why the earlier theorem did not give it.** That decoded is final
    followed already. That invalid is final did not: the relation says
    nothing of bytes that are not a stream. So this is proven of the
    decoder itself, one lemma for each reader of a part, as the second
    direction was.
  - **A symbol.** The reader takes the first symbol of the table whose
    code the bits begin with. With more bits, a longer code earlier in
    the table could have matched. It cannot, because the codes are
    prefix codes. This is the second use of that theorem.
  - **A stored block.** The reader skips to a byte boundary, which it
    finds from the number of bits left. So its lemma holds only when
    the bits added are a whole number of bytes. They always are, since
    the decoder is given bytes. The lemma says so; the theorem needs no
    such condition.
  - **The counts of steps.** A reader that counts its steps answers bad
    if the count runs out. The lemmas are for any two counts greater
    than the number of bits, so a bad answer is never from the count.
- **Nothing failed to prove.** The fact could have been false. A reader
  that answered bad where it had only run out of input would have
  broken it, and would have been a defect in the decoder. None does. The
  decoder did not change.
- **The three inputs of 2026-12-03 are now proven to begin no stream.**
  They are answered incomplete, and the record said that no stream
  begins with them, by argument. `spec/format/DeflateDecodeTests.v`, now
  60 examples, proves it. The decoder is run on each input with every
  byte after it, and where the answer is still incomplete, with every
  two bytes. All of those are answered invalid, and the theorem does the
  rest. So the converse of `invalid_begins_no_stream` is proven false:
  bytes that begin no stream need not be answered invalid.
- **The same file says of one stream what was only run before:**
  `text_cut_anywhere`. Cut at any byte, the stream of `text_stream` is
  answered incomplete. The decoder is run once, on the whole stream. The
  earlier examples run it on every beginning, and stay.
- **The specification has a dated note** under the table of answers, and
  the head of the decoder says what is proven of each answer.
- **The assumption audit has 96 results for Deflate, all closed.** It had
  76.
- **Time.** The new examples add about 12 seconds to the build of the
  test file. The decoder is run 65,793 times for the dynamic block that
  declares 288 codes, 16,641 times for the fixed block that begins with
  a length, and 257 times for the stored block.
- **Limits.**
  - **This is about our decoder, given its whole input at once.** It
    says nothing of zlib. zlib's `inflate` is fed in pieces and reports
    a data error or asks for more input. That it reports a data error
    only where no stream begins so, and never for the beginning of a
    stream, is not claimed. The differential test compares the two
    answers and only reports where they differ.
  - **Invalid is not proven to come as early as it could.** The decoder
    answers invalid when it has read what is wrong. The three inputs
    show that it can answer incomplete for bytes that already begin no
    stream.
  - **`decoded_kept` asks that the bytes added be bytes.** With an
    integer that is not a byte after a stream, the answer changes from
    decoded to invalid. `invalid_kept` asks nothing.
  - **The lemmas for the readers ask that the codes fit,** which is what
    makes them prefix codes. The decoder checks this of every code it
    builds, under either reading. A decoder with checks that let through
    a code that does not fit is outside the theorem.
- **The zlib stream is defined: the other half of criterion 1.** Later
  again the same day. `spec/format/ZlibStream.v`, new and trusted, 189
  lines and 8 definitions, written to be read beside section 2 of
  RFC 1950.
  - **`zlib_stream_as`.** A zlib stream is a header of two bytes with
    FDICT clear, a Deflate stream, and four bytes that stand for the
    Adler-32 of the data, most significant first. The Deflate stream is
    `deflate_as` and the checksum is `adler32` of Milestone 1. Nothing of
    either was changed.
  - **`zlib_header`.** CM is 8, CINFO is at most 7, and the two bytes as
    one number are a multiple of 31. The fields are given by the bits
    they take up, with the same definition of the bits of a byte as
    Deflate uses. FLEVEL is read and nothing is asked of it.
  - **`names_dictionary`.** The bytes begin with a header that has FDICT
    set, and the next four are the identifier. What such a stream stands
    for is not defined.
  - **Two kinds, as for Deflate.** The relation takes a reading of
    Deflate and passes it on. `zlib_stream` is with the RFC's reading and
    `zlib_1_4_stream` with zlib's.
  - **The trusted reading is now three files:** `Deflate.v`, 485 lines,
    `DeflateZlib.v`, 77, and `ZlibStream.v`, 189.
- **Reading note Z1 is decided, for now: the window in the header limits
  nothing.** Peter decided it on this day. RFC 1950 does not say that the
  window size limits the distances, and zlib 1.4 checks it only under
  `INFLATE_STRICT`, which the default configuration does not define. So
  the relation has no such rule, under either reading. A test has a
  stream whose header names a window of 256 bytes and whose data has a
  distance of 300.
- **The decoder has its four answers.** `spec/format/ZlibDecode.v`, 86
  lines. It checks the header, gives what follows to the Deflate decoder,
  and compares the four bytes after the Deflate stream with the checksum.
  For a header with FDICT set it answers that a dictionary is needed,
  with the identifier, and goes no further.
- **The theorems, in both directions and for both kinds.**
  `spec/format/ZlibDecodeFacts.v`, 674 lines and 36 results.
  - **`decode_zlib_as_exactly`.** The decoder answers decoded, with some
    data and some count, exactly when that many bytes at the beginning
    of the input are a zlib stream that stands for that data.
  - **`decode_zlib_as_dictionary`.** It answers that a dictionary is
    needed, with an identifier, exactly when the input begins with a
    header that names one with that identifier.
  - **`zlib_stream_as_unique`.** A zlib stream stands for one sequence
    of data only.
  - **The other answers mean what they mean for Deflate.**
    `decode_zlib_as_kept`: an answer other than incomplete is final.
    `invalid_begins_no_zlib_stream`: if the answer is invalid, no zlib
    stream begins with the bytes. `zlib_stream_beginning_incomplete`:
    every beginning of a zlib stream, short of the whole, is answered
    incomplete.
  - **What RFC 1950 asks of a decompressor.** `bad_header_invalid`,
    `cm_not_8_invalid` and `wrong_check_invalid`: the decoder answers
    invalid for two bytes that are not a header, and for a checksum that
    is not that of the data.
  - **`flevel_not_needed`.** What a stream stands for does not depend on
    FLEVEL.
  - **Nearly all of it was already done.** The proofs take the three
    theorems about the Deflate decoder and add the header and the
    checksum. The one new piece of work is `header_ok_iff`: the fields
    the relation gives by bits are the ones the decoder finds by
    division.
- **`spec/format/ZlibTests.v` has 51 examples.** The example of 520 from
  the RFC. Headers and bytes that are not headers. Streams: by hand for
  no data, one byte and a short text, and four Deflate streams with the
  wrapper put on. Each kind of rejection, input that ends too soon, and
  a header that names a dictionary. One stream each way for the two
  kinds.
- **The trace for section 2 of RFC 1950 is filled in.** 22 entries of
  `trace/zlib.toml` moved from pending. So did the one sentence of
  `trace/adler32.toml` that waited for the zlib stream, which leaves
  that file with none pending. Over the three files: 101 by a
  definition, 16 by a theorem, 12 by a test, 30 not covered, 21 pending.
  It was 83, 12, 11, 30 and 44. Of the 21, 9 are sentences of RFC 1950
  about preset dictionaries and about compressors, 8 are the manual's
  text for `uncompress`, and 4 are in the Deflate file.
- **A new audit file, `audit/Zlib.v`: 40 results, all closed.** The
  layer check now covers 24 files.
- **Criteria 1 and 2 are met, as their rows read.** The relation for
  Deflate and for the zlib wrapper is in Layer 1, is definitions only,
  and its size is recorded above. The decoder has the four outcomes and
  answers for every input. Criterion 3 now holds of the zlib stream too.
- **Limits.**
  - **Nothing here was compared with zlib.** `zlib_1_4_stream` says that
    zlib checks the header and the checksum as the RFC asks and differs
    only inside the compressed data. That is from reading `inflate.c`.
    The differential test gives zlib raw Deflate only. A test of zlib
    streams, through `inflate` with its header and through `uncompress`,
    is the next step.
  - **No zlib stream among the examples was made by zlib.** Each is a
    Deflate stream with the header and checksum put on here. The stream
    with the distance of 300 was also given, outside the build, to the
    zlib 1.3.1 of the host, which decoded it. That is not the pinned
    release and is not evidence kept.
  - **The new trusted text has not been reviewed.** It is 189 lines.
    Criterion 11 asks for a guide to it.
  - **Z1 is decided for now.** If a later milestone gives the window of
    the header a meaning, `zlib_stream` changes with it.
  - **A stream with a preset dictionary is not a stream of the
    relation.** So "no zlib stream begins with these bytes" means none
    without a dictionary.
  - **Invalid does not come as early as it could, here either.** The
    decoder looks at the header when it has both bytes. One byte that
    could begin no header is answered incomplete.
  - **Not proven: that every sequence of data has a zlib stream.**
  - **The 9 pending sentences of RFC 1950 are not for this milestone,**
    but for the streaming model and for compression. One of them is
    covered in part: a decompressor "must give an error indication" for
    an unknown dictionary, where the model says that one is needed.
- **The zlib stream is compared with zlib.** Later again the same day.
  `make differential` has a second part, after the one about Deflate. It
  gives zlib streams to zlib and to the two decoders of the stage above,
  and compares the answers. It found no disagreement.
  - **zlib** is run in its three builds, four ways on each input:
    `inflate` after `inflateInit` with everything in one call, the same
    with one byte of input and one byte of room at a time, `uncompress2`,
    and `uncompress`. The three builds must print the same and the build
    with the checkers must report nothing. They do.
  - **The decoders** are `decode_zlib`, for the RFCs' reading, and
    `decode_zlib_1_4`, for zlib's. Rocq's kernel runs both on every
    input, as it does for Deflate.
  - The files are `tests/differential/zlib_cases.c`, `ZlibHarness.v` and
    `zlib_cases.txt`, and `tools/zlib_differential.py`.
- **The set: 889 inputs, and every header.**
  - **Every pair of header bytes,** 65,536 of them, each before the same
    six bytes: a Deflate stream for no data and the checksum of no data.
    So each pair gets one of three answers, and none is left at
    incomplete.
  - **37 inputs made by hand,** in `tests/differential/zlib_cases.txt`:
    streams, each of zlib's messages about the header, a checksum wrong
    in each of its four bytes, in the other byte order, and cut short, a
    header that names a dictionary, a gzip member, and raw Deflate.
  - **50 streams that zlib made.** `compress2` makes them in each run,
    from the ten different sequences of data of `DeflateVectors.v`, at
    levels 0, 1, 5, 6 and 9, which give each value of FLEVEL. The three
    builds make the same streams. Each is given whole and with three
    bytes after it, and there are 714 beginnings of them.
  - **The 38 cases of Deflate made by hand,** each with the header 120,
    156 before it, and the checksum of its data after it if it is
    decoded. What each expects of Deflate is expected of the zlib stream.
- **What was found.**
  - **Headers.** zlib and both decoders answer the same for all 65,536
    pairs. 32 are a header and the stream is decoded. 34 are a header
    that names a dictionary. 65,470 are invalid: zlib says "incorrect
    header check" for 63,421, "unknown compression method" for 1,983 and
    "invalid window size" for 66. Those three counts are what arithmetic
    gives for the checks in the order `inflate.c` makes them.
  - **zlib's reading.** `decode_zlib_1_4` and zlib agree on all 889: on
    whether the bytes are decoded, to what data, from how many bytes,
    and on what dictionary is needed. No case is an exception.
  - **Reading note Z1, as run.** zlib decodes the stream whose header
    names a window of 256 bytes and whose data has a distance of 300.
  - **The four known differences are there again,** in five inputs, each
    inside a zlib stream, and no other. The wrapper adds none.
  - **`uncompress2` and `uncompress`** return `Z_OK` exactly where
    `inflate` decodes, with the same data from the same number of bytes,
    and `Z_DATA_ERROR` everywhere else, a header that names a dictionary
    and input that ends too soon included. `uncompress` is given room for
    exactly the data, and that is enough.
  - **One input is invalid for zlib and incomplete for the model,**
    `deflate_dynamic_no_end_of_block`, as it is without the header.
  - **Nothing for the ledger.** No disagreement, and no report from a
    checker.
- **The test can fail.** In each run a requirement the decoder does not
  meet is put to the kernel in five forms and must be refused. Another
  answer for a header is put to it in six ways. An answer from zlib that
  a case does not expect is put to the comparison in eleven ways, and
  answers of `inflate` and `uncompress` that are not one in seven.
- **What it costs.** This part takes 94 seconds, about 73 of them in Rocq, and
  `make differential` goes from between 132 and 146 seconds to 227. A
  first run cut every long stream at every 16 bytes: 1813 inputs and 204
  seconds for this part. The long streams are now cut at every 128
  bytes. The part about Deflate already cuts Deflate streams at every
  byte.
- **What this changes in the record above.** "Nothing here was compared
  with zlib" no longer holds: the reading of `inflate.c` behind
  `zlib_1_4_stream` now has a test beside it. And both decoders are run
  on zlib streams that zlib made, in every full build. The examples of
  `ZlibTests.v` are as they were.
- **Limits.**
  - **It is a test of a fixed set.** It is evidence that
    `zlib_1_4_stream` is what zlib takes. It is not a proof.
  - **The window is 32K throughout.** `inflateInit` and `uncompress` ask
    for that. With `inflateInit2` and a smaller window, or a window of 0,
    zlib treats the header otherwise. None of that is run.
  - **A dictionary is never given.** The test goes as far as the answer
    that one is needed, with its identifier.
  - **`uncompress` is never given too little room,** and what it leaves
    in `*destLen` and `*sourceLen` when it fails is not looked at. Both
    belong to criterion 5.
  - **`puff` is not in this part.** It reads raw Deflate only.
  - **Criterion 7 is still not met.** There are no streams with bits
    flipped or pieces spliced and no generator written from the relation.
    `compress2` takes a level and no strategy, so zlib's streams here are
    of five levels and the default strategy.
  - **Beginnings of the longer streams are sparse.** A stream of more
    than 64 bytes is cut at its first three bytes, at every 128, and at
    each of its last eight.
  - **The script computes checksums to make inputs.** It is not trusted
    for that. If it were wrong, zlib would refuse the input and the case
    would fail.
- **`uncompress` and `uncompress2` are specified: criterion 5.** Later
  again the same day. `spec/api/Uncompress.v` is new trusted reading in
  Layer 2, 152 lines and 8 definitions, from the manual's text for the
  two functions.
  - **The relation.** `uncompress_spec` relates the source and the room
    to what a call gives back: the value returned, the destination, and
    `*destLen`. `uncompress2_spec` is the same with `*sourceLen`.
    - If the source begins with a stream and there is room for its data:
      `Z_OK`, the data, and its length. For `uncompress2`, also the
      length of the stream.
    - If the source begins with a stream and there is not room:
      `Z_BUF_ERROR`, and the destination holds the data as far as there
      is room.
    - If the source begins with no stream: `Z_DATA_ERROR` or
      `Z_BUF_ERROR`.
    - `Z_MEM_ERROR` is allowed for any call.
  - **The stream is zlib's,** `zlib_1_4_stream`, as the owner decided.
    The relation is to be the contract for zlib's function.
  - **zlib was run first, with too little room,** on 4878 calls outside
    the build, before the relation was written. Nothing crashed and no
    checker reported anything. A stream that does not fit always gave
    `Z_BUF_ERROR` with the buffer filled. A source that is not a stream
    gave either error, by a rule that reading note Z3 now describes.
- **`spec/api/UncompressFacts.v`: 23 results.**
  - **It can be met.** `uncompress2_reference_meets_spec`: a function
    that runs the decoder meets it for every call, and never returns
    `Z_MEM_ERROR`.
  - **It fixes the result.** `uncompress2_spec_deterministic`: for a
    source that begins with a stream, two calls that do not run out of
    memory give back the same, in everything the relation speaks of.
  - **What each code means.** `uncompress2_ok`: `Z_OK` is returned only
    for a source that begins with a stream, with its data and length.
    `uncompress_data_error`: a data error only for a source that begins
    with no stream. `uncompress_buf_error` and `uncompress_codes` for the
    rest.
  - **It can be computed.** `uncompress2_check_iff`: a function that says
    whether what a call gave back meets the relation, proven to say so
    exactly.
  - **Streams of the RFCs.** `uncompress_takes_common`: a stream that
    both readings of Deflate take is decoded.
- **`spec/api/UncompressTests.v` has 28 examples,** among them a stream
  only zlib's reading takes, which is decoded, and one only the RFCs'
  reading takes, for which no call returns `Z_OK`.
- **zlib's functions are checked against the relation in every full
  build.** A third part of `make differential` calls `uncompress2` and
  `uncompress` 1905 ways on 413 sources. For a source that zlib decodes
  to n bytes the rooms are 0, 1, n/2, n-1, n, n+1 and 65,536. Rocq's
  kernel runs the computed check on what zlib gave back.
  - **Every call meets the relation.** 342 calls with room return `Z_OK`
    and 367 without return `Z_BUF_ERROR`. On sources that begin with no
    stream, 726 return `Z_DATA_ERROR` and 470 `Z_BUF_ERROR`.
  - **`uncompress` does what `uncompress2` does,** to the last byte of
    the destination. The destination is a block of exactly the room, and
    the address checker reports no write past it.
  - **zlib never returned `Z_MEM_ERROR`.** The test requires that, since
    the relation allows it anywhere.
  - **The test can fail.** Something other than what zlib gave back is
    put to the kernel in ten ways and must be refused.
  - It takes 20 seconds.
- **The trace for the manual's text is filled in.** The 8 pending entries
  for `uncompress` and `uncompress2` in `trace/zlib.toml` are covered.
  Over the three files 13 are pending, from 21: 9 sentences of RFC 1950
  about dictionaries and compressors, and 4 in the Deflate file.
- **A new audit file, `audit/Uncompress.v`: 27 results, all closed.** The
  layer check covers 27 files.
- **Reading notes.** Z2 is decided. Z3 and Z4 are new.
- **Limits.**
  - **Nothing is proven about zlib.** That `uncompr.c` meets the relation
    is tested on 1905 calls. The proof is for a later milestone.
  - **For bad input the relation promises less than the manual.** The
    manual says a data error for corrupted or incomplete input. The
    relation allows a buffer error too, whatever the room. zlib does
    return a buffer error for bad input with little room, and Layer 1
    has nothing to measure "enough room" by for input that is not a
    stream. Reading note Z3.
  - **Two choices were made in the writing and are for the owner to
    confirm.** That the relation for bad input is as just described,
    and, reading note Z4, that a source with bytes after its stream is
    promised success by `uncompress` as well as by `uncompress2`.
  - **Nothing is promised of `*destLen` and `*sourceLen` on failure,** by
    the owner's decision on Z2. zlib sets `*destLen` to the room on every
    buffer error seen.
  - **Nothing is said of the destination beyond the data,** or of the
    arguments as C values. Those are Layer 3 matters.
  - **The new trusted text has not been reviewed.**
- **The decoders are extracted to OCaml, and tied to the fixed set.**
  Later again the same day. This is the tool for criterion 8, not the
  campaign.
  - **What is extracted.** `tests/extracted/Extract.v` has Rocq write
    out the four decoders, `inflate`, `zlib_inflate`, `decode_zlib` and
    `decode_zlib_1_4`, as 2055 lines of OCaml. `driver.ml`, 141 lines
    written by hand, reads inputs and prints answers in the form the C
    programs use.
  - **Nothing is mapped to a type of OCaml.** Numbers, lists and booleans
    come out as the data types Rocq defines. So what is trusted is
    extraction, the OCaml compiler, and the driver.
  - **OCaml 4.14.3 and `ocamlfind` were already in the container** and
    are pinned in `env/packages.lock`. Nothing was installed.
- **The tie, in every full build.** `make differential` runs the program
  on every input of the fixed set: the 1267 of Deflate, the 889 of the
  zlib stream, and the 65,536 header pairs.
  - **The script requires of the program's answers** what it used to
    require of Rocq's: that they are what each case expects, and that
    under zlib's reading they are what zlib answers.
  - **Then Rocq's kernel checks that the Rocq decoder gives the exact
    answer the program printed,** for each input and each of the four
    decoders: the same of decoded, invalid, incomplete and needs a
    dictionary, the same data, the same count of bytes used, the same
    identifier. For the headers it checks both Rocq decoders against
    zlib's answers as before, and the script checks the program against
    the same.
  - **So the test inside Rocq does not rest on extraction.** If the
    program gave an answer the Rocq decoder does not give, the kernel
    would refuse it.
  - **The kernel's check is stronger than it was.** It used to accept
    either of invalid and incomplete where a case allowed either. Now it
    checks which one, on every input.
  - **The pass in which Rocq printed its answers is gone.** The answers
    for the report come from the program, now that the kernel checks
    them. The Deflate part takes 66 seconds, from 84, and the zlib part
    77, from 94. `make differential` takes 212 seconds, from 246.
  - **The test can fail.** An answer the decoder does not give is put to
    the kernel in three forms for Deflate and four for the zlib stream.
    An answer of the program that a case or zlib does not allow is put to
    the script in 9 and 15 ways.
- **How fast it is.** Slower than was hoped.
  - **146 inputs a second on the Deflate part of the fixed set,** 1267
    inputs and 211,448 bytes in 8.7 seconds, each input through both
    decoders. Inside Rocq the same takes 51 seconds, so the program is
    about six times faster, not a thousand.
  - **Between 0.3 and 50 milliseconds for an input,** through both
    decoders. A stream of three
    bytes takes 0.4. A dynamic block costs about 7 before its first
    symbol, and a stored block about 6. 1000 bytes copied at distance 1
    take 6.
  - **Ten million inputs like those of the fixed set would take about 19
    hours** on one processor. The laptop has 16.
  - **Mapping numbers to machine integers gains a factor of two.** That
    was tried outside the build, with Rocq's own extraction libraries,
    and not kept: it adds to what is trusted and does not change the
    order of magnitude. The time goes into the decoder's handling of
    lists, which is written to be proven and not to be fast.
- **Limits.**
  - **Outside the fixed set nothing ties the program to the decoders but
    extraction.** That is what "trusted for evidence only" means here.
  - **No campaign was run,** and no input was added to the fixed set.
    Criteria 7, 8 and 9 are as they were.
  - **How to run ten million inputs is open.** On the 16 processors it
    is a matter of hours. Shorter inputs would be faster and would test
    less. A decoder written to be fast and proven equal to this one
    would be new work, and would add nothing to what is trusted.
  - **`uncompress2_reference` is not extracted.** The calls of
    `uncompress` are still checked inside Rocq only.

## 2026-12-05

- **A runner for the campaign, and a pilot of one million inputs.**
  Toward criterion 8. The pilot found nothing: no input stopped a program
  of zlib's side, and zlib and the decoder of zlib's reading differed on
  none. It is not the recorded run of ten million.
- **`tools/campaign.py`.** It is outside the build, like
  `tools/explore_deflate.py`, and takes that script's way of making
  inputs. What is new is that the decoders are run as the extracted
  program, on every processor, and that zlib streams are in it.
  - **Seeds.** 54 for raw Deflate, 4053 bytes: the inputs of the fixed
    set made by hand, and the streams zlib made. 124 for the zlib
    stream, 18,784 bytes: the cases made by hand, the 50 streams
    `compress2` made, and the cases of Deflate with a header.
  - **An input is a seed with one, two or three changes,** each one of
    seven kinds: a bit flipped, two bits, a byte set, a byte dropped, a
    byte added, a bit flipped and the end cut off, or the end of another
    seed joined on. A seed is drawn with a weight that is the square
    root of its length.
  - **Half the inputs are raw Deflate and half are zlib streams.** Raw
    Deflate goes to `inflate` both ways and to `puff`. A zlib stream goes
    to `inflate` both ways and to `uncompress2` and `uncompress`. All of
    it in the three builds.
  - **The work is in shards of 2000 inputs,** each in a process of its
    own, and each drawn from a generator seeded by the run's seed and
    the shard's number. So a run can be made again, and so can one
    shard.
- **What the program is, and what ties it down.**
  - **Four more values are extracted,** for the campaign only: the
    checks of the RFC's reading with one field taken from zlib's, one
    for each of R1a, R1b, R2 and R4. The driver has two more modes that
    run the decoders with them. The program is 2084 lines.
  - **`make differential` now records the SHA-256 of the program** it
    built and checked, in `build/differential.txt`. The campaign refuses
    to run a program with another.
  - **The four with one field are tied to nothing.** They are used only
    to name the known difference behind a disagreement.
- **Before the pilot.**
  - **A trial of 20,000 inputs** took 34 seconds.
  - **The first trial stopped on a mistake in the script.** An input that
    a change had emptied was written in a form the C program refuses,
    and that was taken for an input that stops it. It was a fault in the
    script and not in zlib, and is put right.
  - **The script can fail.** With `--swap` it takes the decoder of the
    RFCs' reading for the decoder of zlib's. On the 20,000 it then
    reported all 34 known differences as differences that are not known,
    and 12 inputs that zlib decodes when continued.
- **The pilot: 1,000,000 inputs, seed 1.**
  - **836,247 have different bytes.** One in six is a repeat of another.
  - **None stops a program of zlib's side.** No crash, and no report
    from the address or undefined-behavior checker.
  - **The three builds answer the same on all,** `inflate` answers the
    same both ways, and `uncompress` agrees with `inflate`.
  - **zlib and the decoder of zlib's reading differ on none.** Not on
    whether an input is decoded, nor on the data, the count of bytes
    used, or the dictionary. That is the result the pilot was for.
  - **zlib and the decoder of the RFCs' reading differ on 1268,** and
    each is accounted for: 152 by R1a alone, 306 by R1b, 324 by R2, 483
    by R4, and 3 by more than one together. None by no known difference.
    So the pilot found no fifth difference.
  - **zlib and `puff` decode alike on all 500,000 of raw Deflate.**
  - **2299 inputs that the decoder calls invalid while zlib asks for
    more** were each continued three ways. zlib decoded none of the 6897.
    That is `invalid_begins_no_stream` seen in zlib.
  - **Invalid for one and incomplete for the other,** which is not a
    failure: between zlib and the decoder of its reading, 2299 where
    the decoder is the one that says invalid, and 503 the other way.
  - **What zlib answered.** Of raw Deflate: 136,677 decoded, 217,490
    invalid, 145,833 incomplete. Of zlib streams: 2566 decoded, 339,882
    invalid, 154,828 incomplete, 2724 that need a dictionary. 15 of the
    18 messages of `inflate` were drawn. The other three are about
    gzip.
- **The time.** 3282 seconds, which is 305 inputs a second. The decoders
  took 51,779 processor seconds and zlib's side 464. The laptop has 8
  cores, each counted twice, so the 16 processes did not go 16 times as
  fast as one. Ten million inputs would take about nine hours.
- **Limits.**
  - **This is a pilot.** Criterion 8 asks for ten million, recorded. That
    run has not been made.
  - **Few of the zlib streams are decoded: 2566 of 500,000.** A change
    nearly always breaks the checksum or the header. So that half tests
    what zlib refuses far more than what it decodes. Raw Deflate is where
    decoding is tested: 136,677 decoded.
  - **The inputs are changes to 178 seeds.** They stay near those seeds.
    There is no generator written from the relation yet, which criterion
    7 asks for.
  - **Outside the fixed set nothing ties the program to the Rocq
    decoders but extraction.** A disagreement that extraction hid would
    not be seen. An agreement that it made up would need the program and
    zlib to be wrong in the same way.
  - **`uncompress` is given room to spare,** as in the first part of the
    fixed set. The calls with little room are not in the campaign.
  - **Nothing from the run is in the build.** Its output is under
    `build/`, which is not tracked, and no input was added to the fixed
    set.
- **Coverage of zlib's inflate code is measured.** Later the same day.
  Toward criterion 9. `tools/coverage_inflate.py`, outside the build,
  builds the patched zlib once more with the compiler recording which
  lines run, and gives it the fixed set and then a sample of the
  campaign.
  - **The fixed set here** is everything `make differential` gives to
    `inflate` and `uncompress`: 1267 Deflate inputs, 889 zlib streams,
    the 65,536 header pairs, 2189 calls of `uncompress` with a given
    room, and the 50 streams `compress2` makes.
  - **The sample** is 80,000 inputs, the first 20 shards of each kind of
    the campaign with seed 1.
- **How much is reached.** Lines of code, by the compiler's count, at no
  optimization.

  | | Lines | The fixed set | With the sample |
  |---|---|---|---|
  | `inflate.c` | 762 | 439, 57.6% | 439 |
  | `inffast.c` | 146 | 90, 61.6% | 105, 71.9% |
  | `inftrees.c` | 118 | 116, 98.3% | 116 |
  | All three | 1026 | 645, 62.9% | 660, 64.3% |

- **The 366 lines that neither reaches,** sorted by reading the source.
  The sorting is a person's and is not checked.

  | Lines | Why not |
  |---|---|
  | 158 | Twelve other functions of the interface, never called: `inflateSync`, `inflateCopy`, `inflateSetDictionary` and the rest |
  | 131 | gzip, inside `inflate`. `inflateInit` does not ask for it. |
  | 9 | Returns for bad arguments, a wrong version, or a stream that is not one |
  | 6 | Resetting a stream already in use with another window |
  | 6 | A failed allocation, and the state after `inflateSync` |
  | 2 | After a dictionary is given |
  | 2 | The flush value `Z_TREES` |
  | 1 | A window of 0, which takes the size from the header |
  | 2 | Two checks in `inftrees.c` that a table has room. zlib's own analysis is that they cannot fail. |
  | **49** | **Lines these calls could run, and do not** |

- **The 49 are three gaps.**
  - **37 lines: the fast path copying from the window.** `inflate_fast`
    copies from the window only when it is entered with output from an
    earlier call behind it. The test calls `inflate` in two ways: once
    with everything, where there is no earlier call, and a byte at a
    time, where the fast path is never entered. So no input can reach
    these lines, however it is made. They need a third way of calling,
    with input and room in pieces of some size. The specification asked
    for cuts at random places, and this is what their absence costs.
  - **8 lines: output past the window.** Where the window of 32K wraps
    round, in `updatewindow` and where `inflate` copies from it. No seed
    decodes to more than 2000 bytes, so nothing gets there.
  - **4 lines: two refills of the bit buffer in the fast path,** for the
    extra bits of a length after a code of the greatest length, and for
    a distance with the most extra bits. They need streams made for the
    purpose.
- **Where the code reports bad data: 25 places.**
  - **16 are reached by the fixed set.**
  - **3 are reached by the sample and not by the fixed set:** the three
    in `inflate_fast`, for a distance too far back, an invalid distance
    code and an invalid literal or length code. So the fixed set never
    meets bad data in the fast path, and criterion 9, which asks that
    every such place be reached, is not met by it. The campaign has
    inputs that would do.
  - **4 are not reached, and are all about gzip.**
  - **2 are not compiled:** the two that compare a distance with the
    window the header names, under `INFLATE_STRICT`. That is reading
    note Z1 again, seen in the compiler's output: as built, zlib has no
    such check.
- **What the campaign adds: 15 lines,** all in `inflate_fast`, and among
  them the three places above. It reaches none of the 49.
- **What this says of the ten million.** Inputs of the kind the pilot
  used would add next to nothing that the pilot did not reach. A run of
  that size should wait for the three gaps: a third way of calling,
  seeds with more than 32K of data, and streams with the longest codes.
- **Limits.**
  - **A line reached is a line run once.** Nothing is measured of which
    ways through a line were taken, or with what values.
  - **The sorting of the 317 is by reading.** Nothing checks that a line
    called unreachable is so.
  - **The check criterion 9 asks for is not written.** Nothing fails if
    a line stops being reached.
  - **Long outputs are costly for the decoders.** The extracted program
    takes longer than in proportion as the data grows, and 32K of data
    is sixteen times the largest seed. How slow that is has not been
    measured.
  - **The other half of criterion 9, mutants of the model, is not
    begun.**
- **The three gaps are closed.** Later again the same day. The fixed set
  now runs every line of zlib's inflate code that its calls were sorted
  as able to run. Three things were added.
  - **A third way of calling `inflate`.** The input is given in pieces,
    and the room for output in pieces, of sizes that the test names.
    Each input of both parts of the fixed set is cut in two ways drawn at
    random, the same on every run. zlib must answer as it does given
    everything at once. The specification asked for this under
    criterion 7. Each piece of input and each piece of room is a block of
    memory of exactly its size, so the address checker sees a read past
    a piece of input and a write past a piece of room.
  - **Four streams built by a program,** `tools/deflate_built.py`. Each
    is a list of stored blocks, literals and copies, and the data it
    stands for is worked out from the list by no decoder. Three have a
    stored block that fills zlib's window to a chosen byte and then a
    few copies, and name the pieces to cut them into, so that zlib meets
    each copy with a chosen amount in its window. The fourth has codes
    of 15 bits for a length and for a distance. One of the three is also
    given as a zlib stream, and so to `uncompress`. It stands for 32,802
    bytes, which is more than the window holds.
  - **Three cases written by hand,** the old cases for a distance too
    far back, literal and length value 286, and distance code 30, each
    with eight bytes after it. With six bytes or more of input left,
    zlib decodes in `inflate_fast`, which has its own checks.
- **What the fixed set is now.** 1274 Deflate inputs, cut in 2551 ways,
  and 893 zlib streams, cut in 1787 ways. 1924 calls of `uncompress`
  with a given room, on 417 sources. zlib answers the same in every way
  of cutting, in each of the three builds, and the checkers report
  nothing. The decoders agree with zlib on all of it as before.
- **How much is reached now.**

  | | Lines | The fixed set before | Now |
  |---|---|---|---|
  | `inflate.c` | 762 | 439 | 447, 58.7% |
  | `inffast.c` | 146 | 90 | 146, 100% |
  | `inftrees.c` | 118 | 116 | 116, 98.3% |
  | All three | 1026 | 645 | 709, 69.1% |

  - **The 317 lines not reached** are the same 317 that were sorted
    above as code these calls cannot run. No line is on the list that
    was not on it before, and the 49 are all gone from it.
  - **Where the code reports bad data:** of the 25 places, the fixed set
    reaches 19. Four are about gzip and two are not compiled, as before.
  - **The sample of the campaign adds no line now.**
- **Which input reaches what.** Measured on the Deflate part alone, by
  leaving inputs out. The 64 lines are the 49 and the 15 that only the
  campaign reached.
  - **The cuts at random, on the inputs there were before,** reach 20 of
    the 64: the copy from a window that is not yet full.
  - **Each of the three cases by hand** is the only input to reach its
    place in `inflate_fast`: 4, 3 and 3 lines.
  - **The stream that fills the window in one call** is the only one to
    reach 9 lines, the one that goes past the end of the window 13, and
    the one with the longest codes 7.
  - **The fourth built stream, `built_window_begun`, reaches no line
    that the cuts at random do not.** It is kept, because it reaches
    them on purpose and not by the luck of a draw.
  - **With the cuts at random left out, no line is lost.** The pieces
    that the built streams name are enough. The cuts at random are there
    as a check on zlib, not for the count.
- **The decoders on long outputs, measured.** This was open above.
  - **Data made by copies is slow.** The extracted program, both
    decoders together, takes 13 seconds for 33,000 zeros and 80 for
    66,000, and for text of those sizes 24 and 144. So the time grows
    much faster than the data.
  - **Data in stored blocks is not.** 33,000 bytes take 0.4 seconds in
    the extracted program, and 1.6 seconds for one decoder in Rocq's
    kernel. That is why the long streams here are a stored block and a
    few copies. The kernel checks them like every other input, and
    `make differential` takes 194 seconds here, where it took 176.
  - **The extracted program runs out of stack on a stored block of
    65,535 bytes,** with the stack of 8 MB that the container gives. It
    decodes one of 62,000. This is a limit of the test's own program
    and says nothing of zlib. No input of the fixed set or of the pilot
    is near it.
- **Limits.**
  - **No long output made by compression is in the fixed set.** The
    streams of 32K are noise in a stored block, with four copies or
    fewer after it. Data of that size made by copies, as zlib's
    compressor would make it, costs the decoders ten seconds and more.
  - **Two ways of cutting for each input is a small sample** of the ways
    there are. The pairs of header bytes are not cut at all.
  - **The built streams are few and made on purpose.** They are not the
    generator written from the relation that criterion 7 asks for, and
    the fixed set still has no streams with bits flipped or pieces
    spliced. The three new cases by hand stand in for the campaign's
    inputs that reached the same three places.
  - **Which stream reaches which line was measured on the Deflate part
    only,** with the compiler's count at no optimization.
  - **The seeds of the campaign have changed.** They are taken from the
    cases by hand, so there are three more of each kind, and seed 1 no
    longer gives the pilot's inputs. Commit `25a9223` does.
  - **As before:** a line reached is a line run once, the sorting of the
    317 is by reading, the check that criterion 9 asks for is not
    written, and mutants of the model are not begun.
- **The build now checks the coverage.** Later again the same day. This
  is the check that criterion 9 asks for, for its first half.
  - **The list.** `tests/differential/inflate_unreached.txt` has every
    line of the three files that the fixed set does not run, 317 of
    them, as lines or as whole functions, each under one of eleven
    reasons said in words. Until now the sorting was a table of counts
    in this record.
  - **The check,** `tools/coverage_differential.py`, a new part of `make
    differential`. The two parts before it keep every line they give to
    the two C programs. This part builds zlib a fourth time, with the
    compiler recording which lines run, gives the programs the same
    lines again, and compares what did not run with the list. It fails
    if a line did not run and is not listed, if a listed line did run,
    or if a place that sets a message for bad data is neither.
  - **What it reports:** 709 of 1026 lines reached, the 317 others all
    listed, and no listed line reached. Of the 25 places that set a
    message, 19 are reached, four are listed, and two are listed as left
    out by the compiler, which the check confirms.
  - **By reason:** other functions of the interface 158, gzip 130, a
    structure that only `inflateGetHeader` gives 1, calls the test never
    makes 9, a window of 0 taken from the header 5, a reset of a stream
    in use 2, after a dictionary is given 2, the flush value `Z_TREES`
    2, a failed allocation 4, the state after `inflateSync` 2, and two
    checks that a table has room 2.
  - **The sorting changed a little** when each line had to be named.
    Four lines of `inflateReset` that were counted under a reset of a
    stream in use are run only for a window of 0, and one line counted
    under gzip needs `inflateGetHeader`.
  - **It can fail.** Ten changes to what ran or to the list are each
    found, in every run. And outside the build, with inputs taken away:
    without the case for literal and length value 286 it finds 3 lines,
    without the stream that goes past the end of the window 13, and
    without the calls in pieces 40.
  - **It costs about a second,** in a `make differential` of 195.
  - **`tools/coverage_inflate.py` stays outside the build,** for what a
    sample of the campaign adds. It now gives zlib the lines the test
    kept, where before it made the inputs again by its own means.
- **Limits.**
  - **The reasons are a person's reading.** The check shows that a
    listed line is not reached. It cannot show that it could not be. A
    line wrongly called unreachable would pass for good.
  - **Four places that set a message are not reached.** They are about
    gzip, which these calls never ask for. The specification's words are
    that every such place "has to be reached". The check asks less: that
    it is reached or listed with a reason. Whether that meets the
    criterion is for the owner to say.
  - **The build measured is a fourth one,** with no optimization, so
    that the compiler's lines are the source's. The three builds that
    the test compares are not measured.
  - **A line reached is a line run once,** as before.
  - **Line numbers tie the list to this zlib and these patches.** A new
    patch that moves lines fails the check until the list is moved too.
  - **The other half of criterion 9, mutants of the model, is not
    begun,** so the criterion is not met.
- **The owner changed the wording of criterion 9.** Later again the same
  day. This answers the question left open just above.
  - **Before:** every place where the three files report an error "has
    to be reached", and only other lines could be listed with a reason
    instead.
  - **Now:** every such place is either reached or listed with the
    reason these calls cannot reach it, as every other line is. The
    table of exit criteria says the same.
  - **Why.** Six of the 25 places cannot be reached by the calls this
    milestone covers. Four are for gzip, which the specification leaves
    out, and which `inflate` looks for only if the window bits ask for
    it. Two are compiled only with `INFLATE_STRICT`, so no call reaches
    them in zlib as built. The other way to meet the old words for the
    four was a call for gzip and a few gzip inputs made by hand. That
    would run the lines with no model of gzip to compare zlib's answers
    with.
  - **Nothing else changed.** The check already asked for exactly this,
    so no tool, list or count is different.
  - **What the change costs.** The old words needed no reading of the
    source to be judged: a place was reached or it was not. The new
    words rest on the reasons in
    `tests/differential/inflate_unreached.txt`, and for the four, on one
    condition in `inflate.c`: the test for a gzip header, which needs 16
    or 32 added to the window bits. That reading is ours, and no check
    shows it.
  - **Criterion 9 is still not met,** for want of the mutants.
- **Mutants of the model, a first run.** Later again the same day. This
  is the other half of criterion 9.
  - **The tool** is `tools/check_model_mutants.py`, which is `make
    model-mutants`. It makes small changes to the Rocq definitions that
    the four extracted decoders are computed with, one at a time: a
    number raised or lowered by one, a comparison or an operator
    replaced by a near one, the condition of an `if` negated, invalid
    answered for incomplete or the other way. It changes only what
    follows the `:=` of a `Definition` or `Fixpoint`, in the files that
    the extraction needs. Some of those definitions are trusted reading
    that the relation uses too, the two tables among them.
  - **What killed means.** The tool extracts each mutant to OCaml and
    runs the program on the fixed set. It then makes the comparisons
    that the differential test makes on the real program's answers: the
    decoder of the RFCs' reading answers as each case expects, the
    decoder of zlib's reading agrees with zlib, and both answer as zlib
    for all 65,536 pairs of header bytes. It runs no zlib. It reads the
    answers that `make differential` left.
  - **The numbers.** 1024 mutants in 13 files. Rocq refuses 22. For 124
    it writes the same OCaml, so the change is not in the decoders.
    That leaves 878. The fixed set kills 602, which is 68.6%: 597 by an
    answer, 3 by an error of the program, 2 by running out of time.
    276 survive.
  - **By file,** killed and surviving: `Deflate.v` 332 and 207,
    `DeflateDecode.v` 177 and 53, `ZlibDecode.v` 61 and 4,
    `DeflateZlibFacts.v` 14 and 6, `Adler32.v` 9 and 4, `DeflateZlib.v`
    5 and 2, `ZlibStream.v` 4 and 0.
  - **The list,** `audit/mutants-model.toml`, has all 276, each as the
    same decoders written another way or as a hole in the test. The
    tool fails if a survivor is not listed, or if a listed mutant no
    longer survives.
  - **96 are the same decoders.** 58 raise the last value of a row of a
    table by one, which no value read can reach. The rest: answers for
    fuel running out, which it does not; an equality made into at-most
    after the smaller values were dealt with; branches never taken;
    defaults for places past the end of a list that is never read past
    its end; and a few more. The list gives the argument for each.
  - **180 are holes.** What the fixed set lacks, by the count of mutants
    that show it:
    - **142, rows of the two tables.** No input uses a length from code
      266 or from codes 270 to 280. No input uses a distance from codes
      22 to 27 or from code 29, which are 2049 to 16384 and 24577 to
      32768. Of several other rows the largest value is not used.
    - **22, invalid or incomplete.** For raw Deflate the test lets the
      reference decoder answer either to a case that expects invalid,
      and compares the decoder of zlib's reading with zlib only on
      whether the input is decoded and to what. A mutant that answers
      incomplete for a bad block type, or for a distance too far back,
      passes.
    - **5, numbers that are not bytes.** The test writes inputs in
      hexadecimal and cannot give one. Inputs will not close this.
    - **1, the literal 255.** No input has that byte as a literal in
      compressed data. The mutant refuses it.
    - **4, a repeat that ends exactly at the last code length,** for
      codes 16 and 17. There is one for code 18.
    - **3, a dynamic block that declares 287 literal and length codes**
      and is a stream apart from that.
    - **1, a code of seven bits in the code length code.**
    - **1, a distance code with one length of 1 and some of 2.**
    - **1, a literal and length code that zlib's reading must refuse:**
      the mutant takes any single code, and any in which the end of the
      block has one bit.
  - **How a mutant is built.** The files are compiled with `rocq compile
    -vos`, which skips proofs, since a mutant need not keep them. Rocq
    does not extract from files compiled so. The tool gives them the
    names of fully compiled files, and then it does. On every run the
    tool checks that, for the unchanged files, this gives byte for byte
    the OCaml that the fully compiled files give.
  - **It took 37 minutes, and 41 in a second run,** eight mutants at a
    time on sixteen processors. The second run was against the list,
    gave every mutant the same outcome as the first, and passed. The
    pilot, on the 243 mutants of `DeflateDecode.v`, took eight minutes.
    So the check is outside `make full`, as the mutants of `adler32.c`
    are.
  - **Two changes to the test's own code,** neither to what it does.
    `tools/extracted.py` has extraction and compilation as two steps,
    and `tools/zlib_differential.py` gives its fixed set from a
    function, so that the new tool uses the same cases.
- **Limits.**
  - **The holes are listed, not mended.** The fixed set is as it was.
    A wrong decoder that refuses the literal 255 passes the test today.
  - **Same or hole is our reading.** Nothing checks the 96 arguments. A
    mutant wrongly called the same would hide a hole for good. Three of
    them, about fuel, rest on a count that is not proven: that the
    shortest block takes ten bits.
  - **A kill trusts extraction.** For the real decoders Rocq's kernel
    ties the extracted program to the Rocq functions on every input.
    For a mutant only the program is run.
  - **The trick with the file names is not in Rocq's manual.** It is
    checked on the unchanged files each run, and on no mutant.
  - **Small changes of six kinds are not all wrong decoders.** A
    missing check, or two changes that hide each other, is not tried.
  - **A mutant that Rocq refuses in a file that depends on the changed
    one** would be dropped though the decoders were fine. It did not
    happen: all 22 are refused in the changed file itself.
  - **Two mutants are killed by time alone.** Each is stopped after 121
    seconds on inputs that take the real decoders about six. What they
    would answer in the end was not seen.
  - **What the campaign's inputs would kill was not tried.**
  - **Criterion 9 is not recorded as met.** The check exists for both
    halves. The words of the criterion would be met by a list of holes
    of any length, and 180 is too many to call the test checked.

## 2026-12-06

- **The holes that the mutants showed are mended.** The first run of
  `make model-mutants`, the evening before, left 180 mutants that change
  the decoders and that the fixed set did not catch. It now catches 175
  of them.
  - **Four streams more are built by `tools/deflate_built.py`:**
    - `built_every_literal`: the 256 literals, in a block of the fixed
      codes. No input had the byte 255 as a literal.
    - `built_every_length`: each of the 29 rows of the table of lengths,
      by its smallest value and by its largest. No input had used twelve
      of the rows: code 266, and codes 270 to 280.
    - `built_every_distance`: each of the 30 rows of the table of
      distances, the same way, after 32,764 bytes with no pattern. No
      input had used seven of the rows. The program checks that each
      copy would give other bytes from one byte nearer or further.
    - `built_seven_bit_lengths`: a dynamic block whose code length code
      has codes of every length from one bit to seven. For this the
      program can now be given the code length code of a block.
  - **Nine cases more are written by hand,** at the end of
    `tests/differential/deflate_cases.txt`: a repeat by code 16, and a
    run of zeros by code 17, that end exactly at the last code length;
    for each of the codes 16, 17 and 18, a repeat that goes one length
    past the end, with the input ending there; a block that declares
    287 literal and length codes; a distance code of one bit beside one
    of two; and two literal and length codes that zlib's leniency for a
    single code must not reach.
  - **The test fixes what our decoders answer where nothing is
    decoded.** Until now a case that expected invalid let the reference
    decoder answer invalid or incomplete, and the decoder under zlib's
    reading was compared with zlib only on what is decoded. So 22
    mutants that answered incomplete for bad data passed. Now such a
    case requires invalid of both decoders. One case,
    `dynamic_no_end_of_block`, says `model incomplete`, because there
    ours read on to the end of the input where zlib sees at once that
    the block cannot end, and then that is what is required. A case
    that expects no stream still leaves it open, and so does puff's
    answer.
  - **zlib, puff and both decoders agree on every new input.** No
    disagreement was found, and the checked build reports nothing.
  - **The fixed set now:** 1287 inputs of raw Deflate, of which 50 by
    hand and 8 built, cut in 2577 ways; 902 zlib streams, cut in 1805
    ways; 1966 calls of `uncompress` on 426 sources. `make differential`
    takes 201 seconds, where it took 194. zlib's coverage is as it was,
    709 of 1026 lines.
  - **The mutants now.** Of the 878 that change the decoders the fixed
    set kills 777, which is 88.5%, where it killed 602. 101 survive.
    The run took 30 minutes.
  - **96 of the 101 are the ones listed as the same decoders.** Every
    one of them still survives, which is what the listing claims. It
    does not show the claim: a mutant that is another decoder would
    survive too if no input told it apart.
  - **5 are holes that inputs cannot mend.** They differ only for input
    with a number that is not a byte: three changes to `is_byteb`, and
    the answer for such input in `inflate_as` and in `decode_zlib_as`.
    The test writes its inputs in hexadecimal. We compiled
    `spec/format` with each of the five in place, by hand, once. Each
    time a file fails: the proof of `is_byteb_ok` for the three, the
    theorem `invalid_kept` for the fourth, and the test vector
    `reject_not_a_byte` for the fifth. So the build catches them, and
    the differential test does not.
- **Limits.**
  - **Same or hole is still our reading,** for the 96. Three of the
    arguments rest on a count that is not proven.
  - **The check is still outside `make full`.** If the decoders or the
    fixed set change and nobody runs it, the list goes stale unseen.
  - **The new inputs were chosen to kill these mutants.** A set made to
    catch six kinds of small change is not thereby shown to catch other
    wrong decoders.
  - **The largest value of code 284 is 257 in the stream of lengths,**
    as the RFC has it. That it is 258 for zlib is the known difference
    R4, which has its own case.
  - **That the proofs catch the five was tried once and is in no
    check.**
  - **Seed 1 of the campaign gives other inputs again,** since its
    seeds come from the fixed set. Commit `25a9223` gives the pilot's.
  - **Criterion 7 is as it was:** no streams with bits flipped or
    pieces spliced, and no generator written from the relation.
  - **Whether criterion 9 is met is for the owner to say.** By its
    words it is. The specification says what the words do not show.
- **Nearly valid streams, and every level and strategy, in the fixed
  set.** Later the same day. Toward criterion 7, whose table of sources
  has four rows. This fills the second and completes the first.
  - **`tools/nearly_valid.py`** now has the code that makes the
    campaign's inputs: a stream with one, two or three changes, each a
    bit or two flipped, a byte set, dropped or put in, the end cut off,
    or the end of another stream joined on. The campaign draws exactly
    the inputs it drew before, which was checked.
  - **300 changed streams of raw Deflate,** from the seventeen that
    zlib made, and **150 changed zlib streams,** from the 85 below. They
    are drawn once, from a generator with a fixed seed, so every build
    has the same ones.
  - **What such an input expects is what zlib answers.** Nobody can say
    beforehand. If zlib decodes it, the case requires the same data
    from the same number of bytes of puff and of both of our decoders.
    If zlib does not, none may decode it, and which of invalid and
    incomplete each answers is left open. Rocq's kernel ties the
    extracted program to the Rocq decoders on these as on the rest.
  - **Of the 300 of raw Deflate, zlib decodes 114.** Three of them to
    the data of the stream they were made from, and 111 to other data.
    puff and both decoders decode all 114 to the same. zlib answers
    invalid for 102 and incomplete for 84, and no decoder decodes
    those. On none of the 186 does one of the three say invalid where
    another says incomplete.
  - **Of the 150 zlib streams, zlib decodes none.** The checksum sees
    to that: 72 are answered `incorrect data check`, 44 are invalid
    before the checksum is reached, and 34 are incomplete. So these
    show only that our decoders refuse what zlib refuses.
  - **Every level and strategy.** `zlib_cases.c` can now make a stream
    with a strategy, by `deflateInit2` and `deflate`. zlib makes 500
    streams, from the ten sequences of data at each level from 0 to 9
    with each of the five strategies. 85 are different streams. The
    set had 50, from five levels and the default strategy, and two of
    those were the same bytes. Each of the 85 is in the set once, whole
    and with three bytes after it.
  - **No disagreement, and no report from the checkers,** on any new
    input, in any of the three builds.
  - **The fixed set now:** 1587 inputs of raw Deflate, cut in 3177
    ways; 1109 zlib streams, cut in 2219 ways; 3070 calls of
    `uncompress` on 648 sources.
  - **The mutants are as they were.** `make model-mutants` was run on
    the new set: 777 of 878 killed and 101 surviving, each mutant with
    the outcome it had. So the list is current, and the 450 changed
    streams kill no mutant that the set did not kill already. The run
    took 46 minutes, where it took 30, since a survivor is run on the
    whole set.
- **Limits.**
  - **`make differential` takes 293 seconds, where it took 201.** A
    first try took 437. To bring it down, the beginnings of the 36 new
    streams were left out, and the changed zlib streams were made 150
    and not 300.
  - **A changed stream cannot show that zlib is wrong.** Its
    expectation is zlib's answer. It shows where zlib and the other
    decoders differ, and a report from a checker.
  - **A changed stream that met a known difference would fail the
    test,** since zlib and the decoder of the RFCs' reading would
    answer differently and the case names no difference. None of the
    450 does. In the pilot of the campaign about one input in 660 did.
    If the draw ever changes and one does, the case has to be written
    by hand with its difference.
  - **The streams of raw Deflate are still the seventeen,** at three
    levels and four strategies. Every level and strategy is for the
    zlib stream only.
  - **Criterion 7 is not met.** There is no generator written from the
    relation. The eight built streams are made one by one.
- **A generator written from the relation.** Later again the same day.
  The third row of criterion 7's table of sources, and the last that was
  missing.
  - **`tools/deflate_generated.py`** makes a stream by following the
    rules of `Deflate.v` with random choices: how many blocks and of
    which kind, what a stored block holds and what bits pad it, which
    symbols a dynamic block gives codes to and of what lengths, how the
    code lengths are written, with the repeat codes or without, how
    many of each the block declares, and which literals and copies it
    holds. It works out the data from the same choices, by no decoder.
    Each stream has a number, and the same number gives the same stream.
  - **It makes four kinds,** by a fixed plan, 264 in the fixed set:
    - **96 valid,** streams under both readings. Every decoder must
      decode each to the generator's data, from the generator's count
      of bytes. Some have bytes after them.
    - **16 cut short.** Every decoder must answer incomplete.
    - **120 that break one rule each,** eight for each of fifteen
      rules: a wrong `NLEN`, block type 3, 287 or 288 literal and
      length codes, each of the three codes with codes left over and
      with too many, a repeat with nothing before it, a repeat past the
      last length, the values 286 and 287, distance codes 30 and 31, a
      distance past the beginning of the output, and a block whose code
      cannot end it. No decoder may decode one. For fourteen of the
      rules zlib must answer with the message that names the rule, and
      our decoders must answer invalid.
    - **32 that show a known difference,** eight for each of R1a, R1b,
      R2 and R4, in blocks made at random around the place. The
      decoders must differ exactly as the table of differences says.
  - **Every one is answered as the generator expects,** by zlib in all
    three builds, by `puff`, and by both of our decoders, and the
    checked build reports nothing. It was so on the first run of the
    test. So the generator found no fifth difference, and no fault in
    the decoders.
  - **The corners the 96 valid streams come to,** by count of streams:
    a code of 15 bits 15, a code of 7 bits in the code length code 28,
    a distance code with one symbol 26, no distance code 12, 286
    literal and length codes 32, 30 distance codes 25, all 19 lengths
    of the code length code 40, the longest repeat by code 16, 17 and
    18 in 39, 41 and 7, a repeat from one code into the other 6, a copy
    from the first byte there is 32, a copy that overlaps itself 48, a
    stored block of no bytes 12, more than one block 59.
  - **The block that cannot end** is the one rule with no message
    required. zlib says at once that the end-of-block code is missing.
    Our decoders read on, and answer incomplete for seven of the eight
    and invalid for one, as the bytes after it fall. And `puff` answers
    incomplete, where zlib answers invalid, for four of the eight
    streams with distance code 30 or 31. Neither is a failure.
  - **The campaign's seeds now include the 96 valid streams.**
  - **The fixed set now:** 1851 inputs of raw Deflate. The zlib stream
    is as it was, 1109.
  - **The mutants of the model were run again on this set.** What is
    killed is the same: of the 878 that change the decoders, 777 are
    killed and 101 survive, the same mutants as before, and every
    survivor is listed. Three are killed in another way. Two that ran
    out of time now give a wrong answer first, and `Deflate.bl_count 1:
    0 to 1` now stops the program with a stack overflow, where it gave
    a wrong answer.
- **Limits.**
  - **"Written from the relation" is our reading.** The generator is
    Python that follows the Rocq rules as we read them. Nothing derives
    it from them, and nothing proves that it makes only streams, or
    that it can make every stream. What ties it down is the test: the
    reference decoder is proven to decode exactly the streams of the
    relation, and it answers each generated stream as the generator
    says. A stream the generator cannot make is a stream it does not
    test.
  - **It makes nothing large.** No generated stream stands for more
    than about a thousand bytes, so no copy of its reaches the edge of
    zlib's window. The streams built on purpose do that.
  - **It makes raw Deflate only.** The zlib stream has no generator.
  - **Eight streams for a rule is few.** Each rule is broken in one way
    that we chose.
  - **The generated streams kill no mutant that survived before.**
  - **`make differential` takes 351 seconds, where it took 293,** and
    201 at the start of the day.
  - **The mutant run takes 80 minutes, where it took 46.** The
    reference decoder is slow to take in a code with many long codes.
    We built blocks to measure it: a block whose code has 256 codes of
    15 bits takes it 1.05 seconds, one with 128 takes 0.53, one with 64
    takes 0.27, and one with 256 codes of 8 bits takes 0.02. That is
    about four milliseconds for each code of 15 bits, and it is the
    same with one literal in the block or with 200. zlib's own output
    has few such codes and the generator makes many. Five of the 264
    generated streams take about a second each. The 264 take the
    decoders 10.4 seconds, and the other 1490 short inputs of raw
    Deflate take 8.8. Every mutant that is tried pays that, which by
    our arithmetic is about 19 of the 34 minutes. We did not trace the
    rest, and we did not look in the definitions for the cause. It is
    the decoder's speed and not its answers.
  - **The campaign may be slower for the same reason.** A campaign of
    4000 inputs took 29 seconds before the new seeds and 29 after, and
    the shard that finished first took 19 seconds, where it took 16.
    That is too small a run to say what ten million will take.
  - **Whether criterion 7 is met is for the owner to say.** By its
    words it is. The specification says what the words do not show.
- **A guide to reviewing the new specification text.** Later again the
  same day, while the campaign of ten million inputs was running.
  Criterion 11.
  - **`docs/reviews/deflate-specification-guide.md`,** on the pattern of
    the guide to the Adler-32 specification, which it does not repeat.
  - **What it asks a reviewer to read:** 903 lines in four files, which
    are `Deflate.v`, `ZlibStream.v`, `Uncompress.v` and
    `DeflateZlib.v`; the statements of 26 theorems; and six records,
    for their reasons. It says what not to read: the proofs, the
    decoders, and the tools.
  - **It treats `DeflateZlib.v` apart.** That file's source is zlib's
    code and not a document. The guide names the lines of `inflate.c`
    and `inftrees.c` that each of the four fields rests on, and says
    that "only four" cannot be settled by reading.
  - **It ends with 37 questions of the author's,** to be read after the
    reviewer's own first pass.
  - **What was checked in it.** The file of examples was run as it
    stands in the guide, and prints what the guide says. The line
    numbers in the RFCs, the manual and zlib's source were looked up.
    The names of the theorems were taken from their files. The claim
    that the last column of the two tables is needed for code 284 only
    was computed.
- **Limits.**
  - **No one has read it but its author,** and no one has made the
    review.
  - **Its author wrote the specification.** Its questions are the ones
    the author can see.
  - **The times it gives are guesses.**
  - **The criterion asks only that the guide exist.**

## 2026-12-07

- **The campaign of ten million inputs was run.** Criterion 8. It found
  nothing. No input stopped a program of zlib's side. zlib and the
  decoder of zlib's reading differed on none. Every difference from the
  RFCs' reading is accounted for by the four that are known. One input in
  five has the same bytes as another, so the inputs that differ are
  fewer than ten million.
- **The run.**
  - **10,000,000 inputs, seed 1,** in 5000 shards of 2000, on 16
    processes. `tools/campaign.py` at commit `83d50f8`, with no change
    in the tree. The extracted program is the one that `make
    differential` built and checked, by its SHA-256.
  - **It began on 2026-12-06 at 16:08 and ended on 2026-12-07 at
    05:07,** local time. It was run once, from beginning to end.
  - **7,971,108 have different bytes.** No two inputs of one shard are
    the same, but an input of one shard can be the input of another.
- **The sources.** They are those of the campaign as it stood on
  2026-12-06.
  - **162 seeds of raw Deflate, 11,918 bytes:** 49 inputs of the fixed
    set made by hand, the 17 streams zlib made, and the 96 valid streams
    made by following the rules of the relation.
  - **171 seeds of the zlib stream, 39,833 bytes:** 36 cases made by
    hand, the 85 streams `compress2` made, and the 50 cases of Deflate
    with a header.
  - **An input is a seed with one, two or three changes,** each a bit or
    two flipped, a byte set, dropped or put in, the end cut off, or the
    end of another seed joined on. Half the inputs are raw Deflate and
    half are zlib streams: 742 million bytes and 2911 million.
- **What it found.**
  - **None stops a program of zlib's side.** No crash, and no report
    from the address or undefined-behavior checker. The directory for
    such inputs is empty.
  - **The three builds answer the same on all,** `inflate` answers the
    same with everything at once and a byte at a time, and `uncompress`
    agrees with `inflate`.
  - **zlib and the decoder of zlib's reading differ on none.** Not on
    whether an input is decoded, nor on the data, the count of bytes
    used, or the dictionary.
  - **zlib and the decoder of the RFCs' reading differ on 3974,** and
    each is accounted for: 491 by R1a alone, 1069 by R1b, 1058 by R2,
    1341 by R4, and 15 by more than one together. None by no known
    difference. So ten million inputs found no fifth.
  - **zlib and `puff` decode alike on all 5,000,000 of raw Deflate.**
  - **11,009 inputs that the decoder calls invalid while zlib asks for
    more** were each continued three ways. zlib decoded none of the
    33,027.
  - **Invalid for one and incomplete for the other,** which is not a
    failure: between zlib and the decoder of its reading, 11,009 where
    the decoder is the one that says invalid, and 5114 the other way.
  - **No input was left out.** None had too much data for the decoders,
    and the decoders finished in time on every one.
  - **What zlib answered.** Of raw Deflate: 679,936 decoded, 3,102,613
    invalid, 1,217,451 incomplete. Of zlib streams: 17,104 decoded,
    3,620,109 invalid, 1,347,694 incomplete, 15,093 that need a
    dictionary. 15 of the 18 messages of `inflate` were drawn, as in the
    pilot. The other three are about gzip.
- **Before the run, a pilot of 200,000 inputs,** on 2026-12-06, with the
  same seed, so they are the first 200,000 of the run. It took 462
  seconds and found nothing: no input stopped a program, and the 78
  differences from the RFCs' reading were each accounted for.
- **The time.** 46,765 seconds, which is 13 hours, and 214 inputs a
  second. The decoders took 743,215 processor seconds, 74 milliseconds
  an input, and zlib's side 4069.
  - **It was expected to take half that.** The pilot of 200,000 went at
    433 inputs a second, and from it the run was said to need six and a
    half hours. The pilot of one million on 2026-12-05 went at 305, and
    this document then said nine hours. Both were wrong.
  - **The pace was even from the start.** Each half million took between
    2224 and 2510 seconds. So the run did not slow down as it went.
  - **The inputs are not the cause.** After the run, on 2026-12-07, its
    first 400,000 inputs were run again. They took 1499 seconds, 267 a
    second. The first hundred shards, which are the pilot's inputs, were
    done after 778 seconds, where the pilot took 462. The decoders took
    35 milliseconds an input in the pilot, 59 in this run of 400,000,
    and 74 in the long run.
  - **So it is the machine, and what in the machine was not found.** The
    command and the program were the same. The laptop was on its
    charger, set for performance, with nothing else large running.
    During the 400,000 the cores ran at 3.9 GHz on average and the
    hottest sensor stood at 88 degrees. The clock was not recorded
    during the pilot, so there is nothing to compare that with. That a
    laptop gives less after some minutes of full work is a guess.
- **Limits.**
  - **7,971,108 inputs with different bytes is fewer than ten million.**
    Criterion 8 fails if the run is shorter than ten million, and does
    not say whether a repeat counts. The share of repeats grows with the
    run: one in 24 of the 200,000, one in six of the million on
    2026-12-05, one in five here.
  - **Few of the zlib streams are decoded: 17,104 of 5,000,000,** as in
    the pilot of 2026-12-05. That half tests what zlib refuses far more
    than what it decodes. Raw Deflate is where decoding is tested.
  - **The inputs are changes to 333 seeds,** and stay near them. The
    longest seed is 2011 bytes. Nothing in the run is large.
  - **The inputs behind the 3974 differences are not in the tracked
    tree.** They are in the run's output under `build/`, with the
    report. This record has their counts. To check it, the run must be
    made again, which takes 13 hours.
  - **The run was made once.** That seed 1 gives the same counts again
    was not tried on the whole of it. The script cannot take up a run
    that stopped.
  - **The tree changed while it ran.** The guide of 2026-12-06 was
    written in it, and its examples were compiled on the same machine.
    The run reads none of the files that changed.
  - **Outside the fixed set nothing ties the program to the Rocq
    decoders but extraction,** as before.
  - **`uncompress` is given room to spare.** The calls with little room
    are not in the campaign.
  - **Nothing from the run is in the build,** and no input was added to
    the fixed set.
  - **Whether criterion 8 is met is for the owner to say.**
- **Where each exit criterion stands, written out.** Later the same day.
  It is in the README, under Milestone 2, on the pattern of the table
  that Milestone 1 got when it closed. This milestone is not closed, and
  the account does not close it.
  - **Five are met as worded:** 1, 2, 3, 5 and 11.
  - **Three are for the owner to say:** 7, 8 and 9, as recorded before.
  - **Three are not met as worded:** 4, 6 and 10.
  - **Criteria 4 and 10 lack the four ledger entries,** one for each
    difference the manual does not document. That was recorded on
    2026-12-03 and is still so. The ledger has no entry from this
    milestone.
  - **Criterion 6 lacks two entries.** `trace/deflate.toml` has two
    sentences of section 3.2.1 of RFC 1951 marked pending for this
    milestone: the definition of a prefix code by a binary tree, and the
    example beside it. The head of the file says such an entry is to be
    covered before the milestone closes. The check passes with them, and
    until today they were in no record but the file. The other eleven
    pending entries each name a later milestone.
  - **One note is out of date.** In `trace/zlib.toml`, for the sentence
    about a header that names an unknown dictionary, the note says that
    what zlib reports is to be compared in Milestone 2. The fixed set
    has compared it since 2026-12-04. The note was not changed today.
  - **What was checked for the account.** The imports and the sizes of
    the trusted files, the statements of the theorems it names, that
    each is in the assumption audit, the count and the note of every
    pending entry, the files of the ledger, and the lines of the last
    full check.
- **Limits.**
  - **It is the author's account of the author's work.**
  - **"Met as worded" is said of the words.** Each criterion that is met
    has limits, and the table gives the ones we know.
  - **It decides nothing.** The four ledger entries, the two
    traceability entries, the three criteria left to the owner and the
    two choices of reading notes Z3 and Z4 are as open as they were.
- **The two traceability entries of criterion 6 are covered.** Later
  again the same day. They were the two sentences of section 3.2.1 of
  RFC 1951 that the account above found pending for this milestone.
  - **`spec/format/PrefixTree.v`, 59 lines,** writes down the sentence
    that defines a prefix code by a binary tree: a tree, the code of a
    symbol in it, and leaves that correspond one-for-one with the
    symbols of an alphabet. The relation of `Deflate.v` does not use it.
  - **`full_code_is_a_tree`,** in `PrefixTreeFacts.v`, ties the two. If
    a list of code lengths is full, there is such a tree, with one leaf
    for each symbol that has a code, and in it the code of every symbol
    is the code that `Deflate.code` gives. The proof makes the tree. It
    needs one new fact about the codes, `covered`: when the lengths are
    full, every value of the longest length begins with the code of
    some symbol.
  - **The RFC's example is a test vector,** in `PrefixTreeTests.v`. The
    tree for A, B, C and D is written out, and its codes are computed:
    00, 1, 011 and 010, as in the RFC's table. The same file has the
    code that section 3.2.2 gives these lengths instead, the tree the
    proof makes for it, and the trees for the fixed distance code and
    for the example of section 3.2.2, each computed and compared with
    `Deflate.code`.
  - **A single code of one bit has no tree,** though the RFC allows it
    for distances and it is a prefix code in the sense of
    `prefix_free`. That is `one_code_of_one_bit_has_no_tree`. So the
    theorem needs `full`, and cannot do with `fits`.
  - **The traceability file.** The first sentence is now a definition
    and the second a test. Thirteen entries were pending and eleven
    are, each for a later milestone that its note states.
  - **The note in `trace/zlib.toml` that was out of date** now says
    what the fixed set compares for a header that names a dictionary.
  - **The review guide** has the theorem in its table, a paragraph on
    `PrefixTree.v`, and a 38th question. The assumption audit has the
    theorem and four more results.
  - **The account in the README** now has criterion 6 as met as worded.
    Six are, two are not, and three are for the owner to say.
- **Limits.**
  - **The theorem goes one way.** That the codes of every tree have
    lengths that are full is not proven.
  - **"No tree" is shown for one list of lengths,** the smallest. That
    no list which leaves a code unused has a tree is not proven.
  - **The 59 lines are new text that only the author has read.** A
    mistake in them would change what the theorem says. It could not
    change which bytes are a stream.
  - **The count of 903 lines in the guide is as it was.** Before the
    work we said it would change. It does not, since nothing in the
    relation uses the new file, and the guide says so.
  - **The tree for the fixed literal and length code is not computed.**
    Checking it took over two minutes, so the example was taken out.
    The theorem covers that code, and the computed examples are small.
  - **One pending entry says "a later milestone" and names none:** the
    sentence of RFC 1951 about a preset dictionary. The others name the
    streaming model or compression.
  - **The mutants of the model were not run again.** No file that the
    decoders are computed from was changed.
- **The four ledger entries of criteria 4 and 10 are written.** Later
  again the same day. One for each row of the table of differences:
  D0001 for R1a, D0002 for R1b, D0003 for R2 and D0004 for R4.
  - **They are a class of their own, D for difference,** beside F for
    findings and T for obligations about transformations. A finding
    says zlib is at fault. Of these four we do not know that, and for
    three of them the RFC is silent and the difference is from our
    reading of it.
  - **What an entry has.** The text of the RFC. The lines of
    `inflate.c` or `inftrees.c`, quoted. What the manual says, which is
    nothing, or for D0003 the name of a build option. The input of the
    fixed set that shows the difference, in hexadecimal, with what
    zlib, `puff` and both of our decoders answer. The definition, the
    lemma that says exactly how the readings differ, and the examples
    proven of the witness. An assessment, and what is not known.
  - **The claim for `adler32.c` lists each as not relied on,** since the
    check of the claim asks that every entry of the ledger be listed.
    The check was not changed.
  - **The table of differences links the entries,** and has the
    campaign of ten million among its evidence.
  - **The account in the README** now has criteria 4 and 10 as met as
    worded. Eight are, none is unmet, and three are for the owner to
    say.
  - **A count in the review guide was wrong since the commit before.**
    It said four entries of `trace/deflate.toml` are pending, and two
    are. It is put right.
- **Limits.**
  - **The entries say nothing new.** Each restates what the table, the
    reading notes and the tests already had, in one place. Nothing was
    run for them but the checks.
  - **What the source does was read, not proven.** The line numbers
    were looked up in the pinned tree. That the lines do what an entry
    says rests on the tests and on our reading.
  - **The assessments are ours and unreviewed:** that none is a safety
    matter as far as was seen, and what each means for another decoder
    or compressor. We know of no compressor that makes such streams,
    and did not look for one.
  - **Nothing has been reported to zlib's maintainers,** and whether to
    report is not decided.
  - **The class D is the author's choice of framing.** It was proposed
    before the work and the owner said to start.
  - **"Met as worded" for criteria 4 and 10 is by the author's
    reading.** The milestone is not closed.
- **A retrospective is written,** in
  [docs/retrospectives/milestone-2.md](../retrospectives/milestone-2.md),
  on the pattern of the one for Milestone 1. Later again the same day.
  It is written before the closing, to be beside that decision, where
  the first was written on the day of closing.
  - **What it has.** What the milestone was, day by day and in lines.
    How far its question is answered, in our reading. What went well.
    Twelve things that went wrong, each with what caught it. What the
    milestone did not exercise. Seven recommendations, and twelve
    lessons.
  - **What was checked for it.** The dates and what was done on each
    are from this record. The counts of lines and of commits were
    computed. That all four differences were read from zlib's source on
    the first day was looked up in the commit of that day. The largest
    output in the fixed set was computed.
- **Limits.**
  - **It is the author looking back at the author's work.** What went
    wrong is what the author saw go wrong.
  - **It adds no result and decides nothing.**
  - **Its recommendations are opinions.** None has been taken up.
- **The traceability check tells the milestones apart.** Later again the
  same day. It is the second recommendation of the retrospective.
  - **`trace/waits.toml`** lists what a pending entry may wait for, each
    with a state: Milestone 1, closed; Milestone 2, open; the streaming
    model and compression, later.
  - **Every pending entry has a field `waits_for`** that names one of
    them. Seven wait for the streaming model and four for compression.
    None waits for Milestone 2.
  - **`tools/check_trace.py` fails** if a pending entry names nothing,
    names work that is not listed, or names work that is closed, and if
    an entry that is not pending has the field. It prints how many
    entries wait for each piece of work.
  - **The rule has a test of itself.** Each run gives it five entries
    and three lists that break it, and requires that each be refused.
    It was also run once by hand with the streaming model marked
    closed, and failed for the seven entries.
  - **The note that said only "a later milestone"** now names the
    streaming model.
- **Limits.**
  - **It does not fail for the milestone being worked on.** That was
    what we said beforehand, and it would be wrong: entries wait for a
    milestone from its first day. The two entries of criterion 6 would
    have been in the printed count every day, and would have failed the
    check only at closing.
  - **Closing a milestone must now include marking it closed in the
    list.** Nothing makes anyone do that.
  - **What an entry waits for is by the author's reading of its note.**
    The streaming model and compression are not specified yet, so
    nothing says they will cover these sentences.
  - **The check still does not judge a reason,** for an entry that is
    pending or not covered.
- **Why the reference decoder is slow on long codes: found, and not
  mended.** Later again the same day. It is the fourth recommendation of
  the retrospective. This was a look only. No definition, proof or tool
  was changed, and what was tried is under `build/` and not kept.
  - **Where the time goes.** The decoder makes a table of every symbol's
    code once for each block, `code_table`. Timed in the extracted
    program, for one decoder:

    | Lengths | `code_table` | of which the values | of which their bits |
    |---|---|---|---|
    | 256 codes of 15 bits, and seven shorter | 0.51 s | 0.10 s | 0.36 s |
    | 256 codes of 8 bits | 0.009 s | 0.003 s | 0.005 s |
    | The fixed literal and length code | 0.005 s | 0.003 s | 0.002 s |

    So a code of 15 bits costs two milliseconds in each decoder, which is
    the four that was measured on 2026-12-06 for both.
  - **The cause is that the code is worked out in numbers held as a
    count.** `Deflate.code` uses natural numbers, which Rocq and the
    extracted program hold as that many successors. The value of a code
    of 15 bits is up to 32,767. `number_bits` asks for each of the 15
    bits, and each time halves the value down to that bit. And
    `next_code`, the smallest code of a length, is worked out again for
    every symbol.
  - **It is in the trusted text, as a way of computing only.** As a
    definition `Deflate.code` is the RFC's three steps, and nothing is
    wrong with it. The decoder calls it for every symbol.
  - **What a fix would be.** `code_table` is in `DeflateDecode.v`, which
    is not trusted text. It can work the codes out another way, with a
    lemma that it gives the table it gives now. Two proofs unfold it,
    `code_table_ok` and `code_in_table`, and would use the lemma.
    `Deflate.v` would not change, and no theorem's statement would.
  - **Tried outside the build.** A table made with binary numbers takes
    0.09 to 0.12 seconds for the 263 lengths, where it took 0.51. With
    the smallest code of each length also worked out once, it takes
    0.0011, about 470 times less. For the fixed code, 0.0007 where it
    took 0.0053. Rocq computed that both give the same table as
    `code_table` for those two lists of lengths. Nothing is proven of
    them.
  - **What it would save,** by timing `code_table` inside the program,
    one process:

    | Inputs | The decoders | In `code_table` |
    |---|---|---|
    | The 264 generated streams of the fixed set | 10.1 s | 8.8 s |
    | 1583 other inputs of the fixed set, each under 3000 bytes | 11.1 s | 0.5 s |
    | 4000 inputs of the campaign, raw Deflate | 38.5 s | 20.6 s |
    | 4000 inputs of the campaign, zlib streams | 52.8 s | 1.5 s |

    So about a quarter of the campaign's time, and most of what the
    generated streams added to the mutant run.
  - **Sixteen at once is no faster than eight.** Seen on the way. The
    program was given the same 4000 inputs in 1, 8 and 16 copies at
    once:

    | At once | Elapsed | Processor time of each | Inputs a second |
    |---|---|---|---|
    | 1 | 39 s | 39 s | 103 |
    | 8 | 64 s | 49 to 63 s | 500 |
    | 16 | 137 s | 121 to 132 s | 467 |

    The laptop has 8 cores, each counted twice. The campaign ran 16
    processes, and by this would have gone as fast with 8. The mutant
    check runs 8.
- **Limits.**
  - **Nothing is mended.** The mutant run and a campaign take as long
    as they did.
  - **The faster table is not proven equal to the present one.** It
    agrees on two lists. How long the lemma would be was not found out.
  - **The shares are from one process and a sample:** the first two
    shards of each kind of the campaign with seed 1.
  - **Where the rest of the time goes was not looked at.** For the zlib
    streams `code_table` is 3% of it.
  - **The test of 1, 8 and 16 copies was run once,** for about two
    minutes each, on one file of inputs. Why 16 do no better than 8 was
    not taken apart: shared cores, the cache, memory, or the clock.
  - **It does not explain why the long run went at half the pace of its
    pilot.** Both ran 16 processes.

## 2026-12-08

- **The decoder's table of codes is made faster, with a proof that it is
  the same table.** Begun late on 2026-12-07, after the look of that day
  found the cause. `Deflate.v` is not changed, and no theorem's
  statement is.
  - **`code_table`, in `DeflateDecode.v`,** no longer calls
    `Deflate.code` for each symbol. It works the values out in binary
    numbers, and the smallest code of each length once for the table.
  - **`code_table_is`, in `DeflateDecodeFacts.v`,** proves that the
    table is what `Deflate.code` gives each symbol, for every list of
    lengths. It and the three lemmas under it are about fifty lines. It
    depends on no axiom. The two proofs that had unfolded the table,
    `code_table_ok` and `code_in_table`, use it.
  - **`make differential` passes with it.** Rocq's kernel checks the
    changed decoders on every input of the fixed set as before, and
    every answer is as it was required to be.
  - **What it gains,** for the extracted program in one process:

    | Inputs | Before | After |
    |---|---|---|
    | The 264 generated streams of the fixed set | 10.1 s | 1.4 s |
    | 1583 other inputs of the fixed set | 11.1 s | 10.9 s |
    | 4000 inputs of the campaign, raw Deflate | 38.5 s | 18.1 s |
    | 4000 inputs of the campaign, zlib streams | 52.8 s | 51.9 s |

    `make differential` takes 290 seconds, where it took 356.
  - **The extracted program is another program.** 2220 lines, where it
    was 2084, and another SHA-256. Binary numbers are extracted as the
    data type Rocq defines, like everything else in it.
  - **The mutants were run twice.** 1036 mutants, where there were
    1024. Rocq refuses 23 and writes the same program for 133. Of the
    880 left the fixed set kills 779: 774 by an answer, 3 by an error
    of the program and 2 by time. 101 survive, 96 listed as the same
    decoders and the 5 holes that inputs cannot mend. The first run
    took 46 minutes and failed, as it should: three survivors were new
    and three listed ones were gone. The second, against the list as
    changed, took 42 minutes and passed. The run took 80 minutes
    before.
  - **Three survivors took the place of three.** A change to
    `next_code`, `code_value` or `code` of `Deflate.v` now leaves the
    decoders as they are, so it is no mutant of them. The three in the
    new definitions are the same kinds: a first value that is one too
    large and falls outside the bits written, and two values for places
    past the end of a list that is never read past its end.
  - **The campaign's runner starts one process for each core,** and not
    for each of the two that the system counts in a core, after what
    was measured on 2026-12-07.
- **Limits.**
  - **The fixed set no longer tests three definitions of `Deflate.v`
    through the mutants:** `next_code`, `code_value` and `code`. Before,
    six changes to them were killed by the fixed set. Now such a change
    breaks the proof of `code_table_is`, which the build would refuse.
    That was not tried.
  - **The campaign of ten million is a record of the program as it
    was.** The Rocq decoders are the same functions, by the lemma. The
    program is not the same program, and the campaign was not run
    again.
  - **The three new survivors are the same decoders by our reading,**
    as the 93 others are. Two of the three arguments are what the proof
    of `code_table_is` shows, and nothing states them as theorems.
  - **Where the rest of the decoders' time goes is still not known.**
    The zlib streams of the campaign take as long as they did.
  - **Half the processors is right for this laptop.** On a machine that
    counts each core once it would use half of them.
- **The changes that the fixed set no longer tests were tried against
  the proofs.** Later the same day. A trial done once, by a script that
  is not kept. No definition, proof or tool is changed.
  - **What was tried.** The ten changes that the mutant tool makes to
    `next_code`, `code_value` and `code` of `Deflate.v`, and one made by
    hand. The entry above names three definitions that left the
    decoders. There are four: `code_bits` left them too. The tool makes
    no change to it, since it has no number and no operator, so `rev`
    was left out of it by hand.
  - **How.** For each change: a copy of the specification with the
    change made, every file compiled without its proofs, then the
    proofs of each file checked by itself against those. So every file
    is tried, also one that needs a file whose proofs fail. Only the
    first failure in a file is shown. On the unchanged files all 30
    have their proofs accepted, in 23 seconds.
  - **Rocq refuses one of the eleven as a definition,** as it does for
    the mutant tool. **Each of the other ten makes a proof fail,** in
    at least two files and at most six:

    | Change | In `DeflateDecodeFacts.v` | In `DeflateCodeFacts.v` | Examples |
    |---|---|---|---|
    | `next_code 2: 0 to 1` | `next_code_N_is` | `next_code_below` | 2 |
    | `next_code 3: 2 to 3` | `next_code_N_is` | `next_code_below` | 3 |
    | `next_code 3: 2 to 1` | `next_code_N_is` | `next_code_below` | 3 |
    | `next_code 4: * to +` | `next_code_N_is` | `next_code_below` | 3 |
    | `next_code 5: + to -` | `next_code_N_is` | `next_code_below` | 3 |
    | `code_value 1: 0 to 1` | `code_table_is` | `range_start` | 0 |
    | `code_value 2: + to -` | `code_table_is` | `range_start` | 3 |
    | `code 1: 0 to 1` | `code_table_is` | `code_some` | 1 |
    | `code 2: 0 to 1` | `code_table_is` | `code_some` | 3 |
    | `code_bits`, `rev` left out | `code_bits_N_is` | `code_bits_length` | 3 |

    The last column counts the files of examples in which one fails,
    of `DeflateTests.v`, `DeflateCodeTests.v` and `PrefixTreeTests.v`.
    The last three changes also fail a lemma of `PrefixTreeFacts.v`.
  - **The examples catch nine of the ten by themselves.**
    `DeflateTests.v` has the kernel work out examples for section 3.2.2
    in every build, most of them the RFC's own, and one of them fails
    for each change but `code_value 1: 0 to 1`. That was so before the
    table was changed too.
- **Limits.**
  - **A proof that fails is a proof as it is written.** It does not
    show that the theorem is false with the change. Three of the ten
    were listed as the same decoders until the table was changed. For
    those three `code_table_is` still holds as a statement, by our
    reading, and what fails is its proof or a lemma under it. One of
    them, `code 1: 0 to 1`, does change `code`, for a symbol past the
    end of the list. The decoders never ask for one. An example and
    `code_some` do.
  - **What the lemma must catch, and what it need not.** `code_table`
    is not changed by any of these, and `code_table_is` says it equals
    `code` for every symbol of the list. So no change that alters the
    code of such a symbol can keep a proof of it. A change that alters
    `code` only past the end of the list could, and then it is for the
    examples and the other lemmas to notice.
  - **Ten changes, of the kinds the tool makes, and one by hand.** Not
    every change that could be made.
  - **Done once.** The mutant tool still builds only the decoders, and
    nothing in a build repeats this. A build does check every proof, so
    any of these changes would stop it.
  - **The guess beforehand was wrong.** The three listed survivors were
    expected to break nothing, being the same decoders. Each breaks a
    proof in two files or more.
- **The campaign of ten million was run again, on the program as it now
  is.** Later again the same day. Criterion 8. It gave the same count on
  every line as the run of 2026-12-07, and so found nothing: no input
  stops a program of zlib's side, zlib and the decoder of zlib's reading
  differ on none, and the 3974 differences from the RFCs' reading are
  the same 3974. No definition, proof or tool is changed.
- **Why.** The run of 2026-12-07 was made with the program extracted
  before the decoder's table of codes was changed. `code_table_is` says
  the Rocq decoders are the same functions, but the campaign trusts
  extraction, and the extracted program is another one.
- **The run.**
  - **10,000,000 inputs, seed 1,** in 5000 shards of 2000, 8 processes
    at a time. `tools/campaign.py` at commit `a8b9db6`, with no change
    in the tree before the run or after it. The extracted program is
    the one that `make differential` built and checked: 2220 lines,
    SHA-256
    `de4954bae9a7392c3f3aca805718a51e53c61a21814cddd5ff11c3adb761d361`.
  - **It began at 11:10 and ended at 15:47,** local time. It was run
    once, from beginning to end.
  - **The inputs are those of the first run.** 162 seeds of 11,918
    bytes and 171 of 39,833, as before, and the same seed for the
    generators. 7,971,108 inputs have different bytes, as before.
- **Set beside the first run.**
  - **The reports differ in four lines:** the count of processes, the
    program's SHA-256, and the two lines with times. The other 53 lines
    are the same, and they hold every count: what zlib answered, each
    of zlib's messages, each kind of disagreement, the differences by
    the known difference that accounts for them, and the 11,009 inputs
    continued three ways.
  - **The inputs behind the differences are the same.** Each run writes
    the 3974 inputs on which zlib and the decoder of the RFCs' reading
    differ, with what was answered: 3210 of raw Deflate and 764 zlib
    streams. As sets the two runs wrote the same.
  - **So what the record of 2026-12-07 says the run found, this run
    found too,** number for number. It is not repeated here.
- **Before the run, a pilot of 200,000 inputs,** the same as the first
  run's pilot. The same count on every line, the same 78 inputs behind
  the differences, in 340 seconds where the first took 462.
- **The time.** 16,617 seconds, which is 4 hours and 37 minutes, and
  602 inputs a second. The first run took 46,765. The decoders took
  131,291 processor seconds, 13 milliseconds an input where they took
  74, and zlib's side 1334 where it took 4069.
  - **This run kept the pace of its pilot.** The pilot went at 588
    inputs a second and the run at 602. Each half million took between
    824 and 836 seconds.
  - **Why the first run did not is still not found.** It went at half
    the pace of its pilot. Three things differ between the two runs:
    the program, 8 processes where there were 16, and the hours of the
    day. Which of them it was is not known. The faster table and the 8
    processes were measured on samples to gain a factor of about 1.4
    together, which is what the two pilots show. The two long runs
    differ by 2.8.
- **Limits.**
  - **It adds no input.** These are the ten million of the first run,
    of which 7,971,108 differ. The two runs are not twenty million
    inputs. What is new is the program they went through.
  - **What was compared between the runs is counts, and the 3974 inputs
    behind the differences.** What each of the other inputs was
    answered is not kept by either run. Within each run, every input's
    answer was compared with zlib's.
  - **The first limit of the earlier record is now tried, in part.**
    It said that seed 1 was not shown to give the same counts again on
    the whole run. It does, with another program and another number of
    processes.
  - **A run writes where the run before it wrote.** The script names
    its output by the seed and the count, so this run would have
    replaced the first run's report. The first run's output was copied
    to `build/campaign-first/` before. The script is not changed, and
    would do the same again.
  - **Neither run's output is in the tracked tree.** Both are under
    `build/`. This record has the counts.
  - **The run was made once.** What else the laptop was doing in those
    hours was not recorded. The script cannot take up a run that
    stopped.
  - **The other limits of the record of 2026-12-07 stand:** few of the
    zlib streams are decoded, the inputs stay near 333 seeds, nothing
    ties the program to the Rocq decoders outside the fixed set but
    extraction, `uncompress` is given room to spare, and nothing from
    the run is in the build.
  - **Whether criterion 8 is met is for the owner to say,** as before.
    The question of the repeated inputs is the same.
- **What the record cites of the campaigns is now kept in the tracked
  tree, and the runner no longer writes over a run.** Later again the
  same day. No definition and no proof is changed. No campaign was run
  for it but two short ones to try the runner.
- **Why.** A campaign writes under `build/`, which is not tracked, and
  `make clean` removes all of `build/`. So the two runs that criterion
  8 rests on were one command from being lost, with only the counts in
  this document left. And the second run would have replaced the
  first, as the entry above says.
- **`tests/campaign` has four files.**
  - **`report-2026-12-07.txt` and `report-2026-12-08.txt`:** the report
    of each run of ten million, as the run wrote it.
  - **`differences-deflate.txt` and `differences-zlib.txt`:** the 3210
    and 764 inputs on which zlib and the decoder of the RFCs' reading
    differed. Each has the known difference that accounts for it, the
    seed and the changes it was made from, what zlib and the decoder
    answered, and its bytes. The longest is 1867 bytes. Together the
    two files are 962,274 bytes.
  - **One pair of files serves both runs.** Each run's own files were
    put in one order, and gave the same bytes.
- **`tools/check_campaign.py`, in every full build,** after the
  differential test. It fails unless
  - the reports say the same in every line but the count of processes,
    the program's SHA-256 and the times;
  - each report counts as none: inputs that stop a program of zlib's
    side, inputs on which zlib and the decoder of zlib's reading
    differ, differences that no known difference accounts for, and
    seven more things that would be failures;
  - the files of differences are in order, name no input twice, and
    hold bytes that can be read;
  - they hold, for each known difference, as many inputs as each
    report counts.

  It is given a record that is wrong in each of 11 ways in every run,
  and must refuse each. It also says whether a kept report is of the
  program the build has just extracted. Today it says the report of
  2026-12-08 is. When the decoders change it will say that none is,
  and that is not a failure: the build cannot make a campaign.
- **`tools/campaign.py` is changed in three ways.**
  - **A run's directory is named by the program too:** the seed, the
    count, and the first twelve characters of the extracted program's
    SHA-256.
  - **It stops if that directory has a report,** unless it is given
    `--replace`.
  - **It writes the inputs of its events in a fixed order,** by the
    event, then the shard and the number of the input. So two runs of
    the same inputs write the same files, if they find the same.
- **The changed runner was tried.** On the 200,000 inputs of the
  pilots: it wrote to the new directory, its report is the earlier
  pilot's but for the times, and its two files of inputs are byte for
  byte the earlier pilot's put in order. Run again, it stopped. On
  4000 inputs it stopped the second time and ran the third, with
  `--replace`.
- **Limits.**
  - **The check reads text.** It runs no zlib and no decoder. It shows
    that the kept files agree with one another. It does not show that
    an input in them still differs as the file says, nor that it is the
    input the generator makes under that name.
  - **The kept files of differences were not written by the changed
    runner.** They are the two runs' files put in order by a small
    script that is not kept. That the changed runner writes the same
    was tried on 200,000 inputs, not on ten million.
  - **Only the inputs behind the differences are kept.** What each of
    the other ten million was answered is in no file. The 11,009 inputs
    that were continued are not kept either.
  - **The check holds the reports to the form they have now.** A change
    to what the runner reports would need a change to it.
  - **The older outputs under `build/` are as they were,** in
    directories named the old way. Nothing was moved or removed.
  - **Taking up a run that stopped, and counting different inputs
    across runs, are not done.**
  - **These inputs are now public.** Each is an instance of one of the
    four differences that the ledger already describes, D0001 to D0004.
    None stopped zlib or drew a report from a checker. That they bear
    on nothing else is our reading.

## 2026-12-09

- **Every full build now gives the inputs kept from the campaigns to
  zlib and to the decoders again.** No definition and no proof is
  changed. No campaign was run for it but one of 4000 inputs, to try the
  runner.
- **Why.** Since yesterday the build checked that the files in
  `tests/campaign` agree with one another, and ran nothing. So a change
  to the decoders, to zlib's patches, or to the way a difference is
  accounted for could make the record untrue of the present programs,
  and nothing would fail.
- **`tools/check_campaign_inputs.py`, which is `make campaign-inputs`,**
  in every full build after the check of the kept record. Each of the
  3210 kept inputs of raw Deflate and the 764 kept zlib streams goes to
  zlib in the three builds, called in every way a campaign calls it,
  and to the extracted program. It fails unless, for every input,
  - zlib and the decoder of the RFCs' reading answer what the file
    says, word for word;
  - the same known difference accounts for it as the file names;
  - nothing else is seen of it: it stops no program of zlib's side, the
    builds and the ways of calling zlib agree, zlib and the decoder of
    zlib's reading do not differ, and the decoders finish.
- **It runs the code a campaign runs.** `run_shard` of
  `tools/campaign.py` is now two functions, one that makes the inputs of
  a shard and one that runs inputs it is given, and the check calls the
  second. So the check and a campaign cannot come to judge an input
  differently. The runner was tried after the change: 4000 inputs gave
  the report and the two files of events that they gave before it, byte
  for byte.
- **What it said today.** Every one of the 3974 is answered as the
  record says: for raw Deflate 331 by R1a, 924 by R1b, 798 by R2, 1142
  by R4 and 15 by several together, and for the zlib stream 160, 145,
  260 and 199. It took 6 seconds with eight processes, 35 processor
  seconds of them in the decoders.
- **It was tried against what is wrong.**
  - **In every run** it is given a made-up run that does not bear the
    record out, in each of 7 ways, and must refuse each: another known
    difference, another answer, an input of which nothing is seen, a
    second thing seen of an input, something seen of an input that is
    not kept, an input that stops a program, and an input not given to
    the decoders.
  - **Once, by hand, three wrong records.** One byte of one input
    changed: refused, since nothing is seen of that input now. Two
    inputs each filed under the other's known difference, R2 and R4:
    refused. One answer changed from invalid to incomplete: refused.
  - **Once, by hand, the wrong decoder.** With `--swap` the decoder of
    the RFCs' reading is taken for the decoder of zlib's reading, and
    the check fails on the first input.
- **A measurement on the side: do the kept inputs add to the fixed set
  against the mutants of the model? They do not.** Made once, by a
  script that is not kept, in 24 minutes. Each mutant's program was put
  in place of the real one and the new check run.
  - **Of the 101 mutants that survive the fixed set, the kept inputs
    kill none.** Not one of the 3974 inputs is answered differently by
    any of them, by either decoder. That holds for the 96 listed as the
    same decoders, which is what that reading expects and does not
    prove it, and for the 5 listed as holes, which stay holes.
  - **Of 20 mutants that the fixed set kills, drawn at random, the
    check fails for 17 and passes for 3.** So the check does notice
    changed decoders, and on this sample it notices fewer than the
    fixed set does. The three it lets pass are `Deflate.distance_table
    109: 27 to 28`, `Deflate.distance_table 115: 16385 to 16386` and
    `DeflateDecode.read_dynamic_codes 29: Bad to Short`.
  - **The unchanged program, built the way a mutant is, passes.**
- **The guesses beforehand.** The check was put at about a minute of
  processor time, from the campaign's 13 ms an input. It is 35 seconds.
  And it was held out that the kept inputs might kill some of the
  surviving mutants. They kill none.
- **Limits.**
  - **Only the inputs on which the two differ are kept and run.** That
    they still differ, for the same reason, says nothing of the inputs
    on which a campaign found them to agree. Those are in no file.
  - **The check is weaker than the fixed set against changed
    decoders,** on the one sample of 20, and adds nothing to it on the
    101 survivors. What it guards is the kept record, and not the
    decoders.
  - **The extracted program is trusted as before.** Outside the fixed
    set nothing ties it to the Rocq decoders but extraction, and the
    four decoders with one field from zlib's reading, which name the
    known difference, are tied to nothing.
  - **It holds the record to its present words.** A change to how an
    answer is worded, or a new known difference, would fail it until a
    campaign is run again or the kept files are made again.
  - **It does not check that a kept input is the input the generator
    makes under that name.** That limit of yesterday's entry stands.
  - **The measurement with the mutants was made once.** The sample of
    20 is small, and which mutants the fixed set kills was taken from
    the report of the last run of `make model-mutants`, of 2026-12-08;
    each of the 121 did here what that report says.
  - **How long the check takes on the CI's machine is not known** until
    it has run there.
- **Later the same day: the CI ran the new check.** On the CI's machine
  it took 21 seconds with two processes, 41 processor seconds of them in
  the decoders, and said what it says here. The program extracted there
  is the one extracted here, `de4954bae9a7`. That answers the last
  limit above.
- **Later again the same day: a workflow to run the two mutant checks
  once a week.** No definition, no proof and no test input is changed.
  **The workflow has not run on GitHub.** It cannot before it is pushed.
  What follows is what was tried on this laptop.
- **Why.** `make model-mutants` takes about 45 minutes and `make
  mutants` between 24 and 50, so neither is in `make full`. Run by
  hand, they are run when someone remembers. A change to the decoders,
  to the fixed set, to `adler32.c` or to its proofs can then leave a
  list of survivors stale, and nothing fails. Both retrospectives
  recommended a schedule.
- **`.github/workflows/mutants.yml`.** It runs on Sundays at 05:23 UTC
  and when started by hand. A first job sees that the toolchain image
  is in the cache, under the key `full.yml` uses, and builds it if not.
  Eight jobs follow, four for each check. Each takes the image from the
  cache, builds what its check needs, `make env-check check
  differential` for the model and `make env-check check proofs` for
  `adler32.c`, and runs one part of the check with as many mutants at a
  time as the machine has processors. Each keeps its report. The
  workflow does not gate a push.
- **A check can now be run in parts.** Both scripts take `--part K/N`,
  and `make` passes `PART=K/N`. Part K of N is every Nth mutant of the
  whole list, starting at the Kth, so N parts try every mutant once. A
  part fails
  - if a mutant it tries survives and is not listed;
  - if a mutant it tries is listed and does not survive;
  - if a listed name is no mutant at all. Every part fails for that.

  So the eight jobs pass only if the two whole checks would. The
  workflow takes N from the number of jobs of its own list of parts, so
  the two cannot come to differ.
- **One change to the check of `adler32.c` came with it.** A listed name
  that is no mutant was reported as one that does not survive. It is
  now told apart, as the check of the model does.
- **The commands of the workflow, run here in a fresh clone.** The
  clone was of `9a74ebf` with the three changed files, and all of it ran
  in the container, eight mutants at a time.
  - `make env-check check differential`: 354 seconds.
  - The four parts of the model: 673, 639, 677 and 682 seconds, 45
    minutes together. Each passes. Together they try 1036 mutants.
    Rocq refuses 23 and writes the same program for 133. Of the 880
    left, 779 are killed and 101 survive, 96 listed as the same
    decoders and 5 as holes. Those are the numbers of the whole run of
    2026-12-08, and each of the 1036 came out as that run's report
    says. For that comparison parts 1 and 2 were run a second time:
    the trial against wrong lists, below, had written over their
    reports.
  - `make proofs`: 390 seconds.
  - The four parts of `adler32.c`: 427, 413, 501 and 390 seconds, 29
    minutes together. Each passes. Together they make 624 mutants.
    clightgen rejects 33 and 66 change nothing. Of the 525 left, 521
    break a proof and 4 survive, all listed. Those are the numbers of
    the whole runs of Milestone 1. No report of a whole run is kept to
    compare mutant by mutant. The 93 of the last report that is, of
    2026-11-27, came out the same.
- **The parts were tried against wrong lists,** once, by hand, in the
  clone.
  - **The model.** One survivor of part 2 was taken off the list, one
    mutant of part 2 that is killed was put on it, and a name that is
    no mutant was put on it. Part 2 fails and names all three. Part 1
    fails and names only the one that is no mutant. That was tried with
    `--only`, on the mutants of two definitions, and not on whole
    parts.
  - **`adler32.c`.** One survivor of part 1 was taken off the list, a
    killed mutant of part 3 and one of part 4 were put on it, and a
    name that is no mutant was put on it. Part 4 fails, and names its
    own killed mutant and the name that is no mutant. Part 1 fails,
    and names its survivor that is not listed and the name that is no
    mutant. Neither names the killed mutant of part 3, which it does
    not check. Those were whole parts. Parts 2 and 3 were not run
    against the wrong list.
  - **The lists of mutants.** With `--list` the four parts of each check
    are the whole list, each mutant once. `--part 5/4` is refused.
- **What was done otherwise than was said beforehand.** It was said
  that each check would be one job, to be split if it did not fit. The
  parts were built in from the start. The reason was a guess and not a
  measurement: a machine there has four processors where this one has
  eight cores, and GitHub stops a job after six hours. From today's
  times a whole check there would more likely take two or three hours
  than six, so the parts may not have been needed to fit. What they do
  give is a shorter run by the clock.
- **Limits.**
  - **The workflow has not run.** The file parses, the two options of
    the cache action that it uses exist at the pinned commit, and its
    commands pass here. Not tried: the cache between jobs, the list of
    parts, the schedule, and how long a part takes on four processors.
    Each job is given 350 minutes.
  - **Here `make proofs` ran in a tree where `make differential` had
    run.** The workflow runs `make env-check check proofs` in a fresh
    tree for `adler32.c`. That order was not tried by itself. `make
    full` runs both in every build.
  - **It is not a gate.** A stale list shows as a failed run, a week
    later at most, and stops no push. Nothing here checks that anyone
    looks.
  - **GitHub stops the schedule of a public repository that has had no
    activity for 60 days.** It would then run only when started by
    hand.
  - **A slower machine can change what a time limit does.** A proof
    file is given 900 seconds, and a mutant's program 20 times what the
    unchanged program took, at least 30 seconds. A listed survivor that
    runs out of time there would fail the run for no fault. A survivor
    that is not listed and runs out of time would not be seen. Here no
    proof ran out of time, and two mutants of the model did, both
    killed that way in the whole run too.
  - **The parts' reports are not joined.** Each part keeps its own, and
    nothing adds them up.
  - **What a survivor is listed as is still our reading.** A schedule
    checks that the lists are current. It does not check the reasons.
- **Later again the same day: the converse of `full_code_is_a_tree` is
  proven.** No definition of the format is changed, and no decoder. The
  definitions of `PrefixTree.v` are as they were; its opening comment
  now names two theorems.
- **What was open.** `full_code_is_a_tree` says that a full list of code
  lengths has a tree as section 3.2.1 of the RFC describes, with the
  codes of section 3.2.2. Nothing proven said the other direction. And
  `full` is in the trusted reading: the decoders refuse a literal code
  whose lengths are not full. So nothing proven ruled out that `full`
  refuses lengths that the RFC's sentence about a tree allows.
- **`tree_lengths_are_full`,** in `PrefixTreeFacts.v`. Take any tree of
  `PrefixTree.v` whose leaves are the symbols to which a list gives a
  length other than 0, where the list gives each symbol the number of
  bits of its code in the tree, and no length is above the longest
  allowed. Then the list is full.
  - **It asks for lengths only.** The codes of the tree need not be the
    codes of section 3.2.2. The RFC's own example tree is such a case,
    and is now an example of the theorem.
- **`full_exactly_a_tree`** states the two together: with no length
  above the longest allowed, a list is full exactly if there is a tree
  of the RFC with a leaf for each symbol that has a code, in which each
  symbol has the code `Deflate.code` gives it.
- **The proof counts space.** A leaf `d` edges below the root takes
  `2 ^ (max - d)` of the values of `max` bits, and the two trees below a
  node share the node's space. So the leaves take all of it. The sum
  over the leaves is then the sum over the list, `space_used`, since no
  two leaves have the same label. It needs no new fact about the codes.
  With its comments it is 180 lines.
- **Examples, in `PrefixTreeTests.v`.**
  - The lengths 2, 1, 3 and 3 of the RFC's tree for A, B, C and D are
    full, by the theorem and from that tree.
  - A tree that is one leaf: no list of lengths meets the theorem's
    conditions for it. Its symbol has a code of no bits, and a length
    of 0 means no code.
  - The single code of one bit is not full for any longest length, and
    so has no tree, this time by `full_exactly_a_tree`.
    `one_code_of_one_bit_has_no_tree` showed that before from the tree
    itself.
- **The record.** The assumption audit has five more results for
  Deflate, 107 in all, each to be closed. The trace entry for the RFC's
  sentence names the two new theorems and no longer says that the
  converse is not proven. The reviewers' guide lists the theorem and
  adds to question 38.
- **The guesses beforehand.** It was put at a few hours, most of it the
  tying of the two sums. The theorem and its lemmas compiled as first
  written. Two of the examples did not, and were mended: one proof
  computed `2 ^ 15` as a count and ran out of stack. And it was
  expected that the conditions would shut out the tree of one leaf.
  They do, and that is now an example.
- **Limits.**
  - **It is about two things we wrote.** `full`, and the tree of
    `PrefixTree.v`. That the tree is what the RFC's sentence means is a
    reading, in 59 lines that no one but their author has read.
  - **It does not say that every code the RFC allows has a tree.**
    Reading note R1 stands: the RFC allows a distance code that is one
    code of one bit, which is not full, and so has no tree. The theorem
    now says that of every list that is not full.
  - **Neither direction speaks of an alphabet of one symbol.**
  - **The longest length is given.** A tree with a leaf deeper than
    that is outside the theorem.
  - **It says nothing of zlib,** and changes no test.
  - **`common_is_both` still has no converse.**
- **Later again the same day: the converse of `common_is_both` is
  proven.** That was the last theorem recorded as having no converse.
  No definition of the format is changed, and no decoder.
- **What was open.** `common_is_both` says that a stream under the
  reading `common` is a stream under the RFC's reading and under zlib's.
  `common` was described as what both take. Nothing proven said that it
  is all of what both take.
- **`both_is_common`,** in `DeflateStreamFacts.v`. Bytes that are a
  stream under the RFC's reading and a stream under zlib's are a stream
  under `common`. And the data is the same under both. The theorem
  takes the two readings' data as two things and proves them equal.
  - **`common_exactly_both`** states the two directions together.
  - **`zlib_stream_both_is_common` and
    `zlib_stream_common_exactly_both`,** in `ZlibDecodeFacts.v`, say
    the same of the zlib stream. The header's two bytes and the
    checksum's four leave one place for the compressed data, so both
    readings are of the same Deflate stream.
- **How it is proven.** The two derivations are compared block by
  block. For that both are taken as derivations under one reading,
  `either`, which is zlib's with the RFC's 32 distance codes and so
  allows whatever one of the two allows. It is read in only one way.
  So the theorem that a decoder decodes exactly what its reading
  allows gives each block one output and one end, and the two
  derivations go through the same blocks. A dynamic block then meets
  what the RFC asks of its codes, from the first derivation, and
  declares at most 30 distance codes, from the second. That is what
  `common` asks. About 200 lines in the one file and 45 in the other.
  - **`either` is nobody's reading of the format.** It is a definition
    in a file of proofs, used only to compare. No decoder is extracted
    for it and no test runs it.
- **Examples, in `ZlibTests.v`.** There is no decoder for `common` in
  Rocq. With the theorem none is needed: bytes that the two decoders
  both decode are a stream under `common`. So for the first time
  particular bytes are shown to be one: the zlib stream of the short
  text, and the Deflate block with one distance code of one bit, which
  is the case the RFC names. And the block that declares 31 distance
  codes is shown not to be one, which the old direction gives.
- **The record.** The assumption audit has two more results for Deflate,
  109 in all, and five more for the zlib stream, 45 in all, each to be
  closed. README open item 4 is closed.
- **What was said beforehand and was wrong.** It was said that the
  reviewers' guide, where it describes `uncompress_takes_common` as
  being about "a stream that both readings take", said a little more
  than was proven. It did not. The specification of `uncompress` is
  stated with zlib's reading, and `uncompress2_stream_fits` already
  says that every stream zlib's reading takes, with room, is decoded.
  A stream that both take is one of those. What the new theorem
  changes there is smaller: the guide's words are now also exactly
  what that theorem's own condition means.
- **The other guesses.** It was put at half a day and took well under
  an hour of proving. The lemmas were stated as planned. Three proof
  steps failed as first written, each because a tactic unfolded the
  bits of a number where they had to be compared whole.
- **Limits.**
  - **It is about three definitions of ours.** That zlib's reading is
    what zlib takes is evidence from testing, as before, and is not
    proven.
  - **It says nothing new of zlib, and nothing of `uncompress`.** No
    test is changed.
  - **`either` adds a definition that a reader of the proofs meets.**
    It is not in the trusted reading, and nothing is stated with it
    but lemmas of the proof.
  - **The four differences are as they were.** The theorem says that
    outside them the two readings are one. It does not make any of the
    four smaller.
- **Later again the same day: the numbers in the README and the
  reviewers' guides are held to a fresh count.** No definition, no
  proof and no test input is changed. Two theorems moved to a file of
  their own, for a reason this entry gives below.
- **Why.** Nothing read those documents. A count that changed left its
  sentence as it was, and the build passed. Counts in the record were
  changed by hand several times on this one day, and the retrospective
  records one that went stale within a day.
- **`tools/check_numbers.py`, which is `make numbers`,** in every full
  build after the differential test. `audit/numbers.toml` lists 36
  numbers. Each has a way to count it afresh, and the places where it
  is stated: a file, and the words around the number. The check fails
  unless every statement is found exactly once and states the number as
  counted. There are 64 statements in 4 documents: the README, the two
  reviewers' guides and the specification of this milestone.
  - **Counted from tracked files:** the lines of the four files of
    trusted reading and their sum, 903; the sentences traced and those
    pending or not covered; the mutants listed as surviving, with how
    many are listed as the same decoders and how many as holes; the
    inputs kept from the campaigns; the ledger's entries for
    differences; zlib's source files; and how many criteria the
    README's own table says are met.
  - **From the report the differential test has just written:** the
    inputs of the fixed set and of its kinds, the pairs of header bytes,
    the calls of `uncompress`, and the three numbers of coverage.
  - **From the kept report of the campaign:** the ten million, and the
    7,971,108 with different bytes.
  - **From a command:** how many mutants of the model there are, by
    listing them, which takes a third of a second.
- **What it said of the documents as they were.** Every one of the 64
  statements was right. It found no wrong number in a document.
- **What making it found, in a source.** The list of the model's
  mutants had 1040 entries and not the 1036 the README states. The
  change of earlier today that proved the converse of `common_is_both`
  had made `ZlibDecodeFacts.v` import `DeflateStreamFacts.v`. The
  extracted program needs the first, and the mutant check takes every
  definition of every file that program needs. So the two definitions
  of the reading `either` had become four mutants of "the decoders",
  which they are no part of. That was pushed, as `afca519`. No mutant
  run was made in between, and the weekly one had not run.
  - **Mended:** `zlib_stream_both_is_common` and
    `zlib_stream_common_exactly_both` are now in
    `spec/format/ZlibStreamFacts.v`, a file the extracted program does
    not need, and `ZlibDecodeFacts.v` is as it was before today. The
    list has 1036 mutants again. The entry above says the two theorems
    are in `ZlibDecodeFacts.v`. They were, for some hours.
  - **Not tried:** what a mutant run would have made of the four. They
    change no decoder, so they would have been expected to be dropped
    as writing the same program.
- **Two statements were found stale by reading, and not by the
  check.** The README's row for criterion 4 and the table of
  differences still said that `common_is_both` was proven in one
  direction only. The same change of today had left them. They are
  put right. The check could not have found them: they are words.
- **It was tried against what is wrong.**
  - **In every run** it is given a made-up table that made-up files
    do not bear out, in each of 15 ways, and must refuse each.
  - **Once, by hand, 13 copies of the tree, each wrong in one way:** a
    number changed in the README, as digits, as a word and with
    "million"; a line added to `Deflate.v`; a survivor taken off the
    list; a sentence reworded; the report missing; a trace entry made
    pending; a criterion's row changed; a source file, a ledger entry
    and a kept input more or fewer. Each is refused, and each for the
    reason made. The unchanged copy passes.
- **The guesses beforehand.** Thirty to fifty numbers were expected,
  and there are 36. It was expected that some would have no source.
  Those are listed at the end of `audit/numbers.toml`.
- **Limits.**
  - **A number that is not listed is not checked,** and nothing finds
    a number that a document states and the table leaves out.
  - **Left out:** the 880, 779 and 602 of the mutant runs of the model
    and the 525 and 521 of `adler32.c`, since no report of those runs
    is kept; everything rounded or said with "about"; and most of what
    the README says of Milestone 1 and of the decisions.
  - **The words around a number are not checked.** Today's two stale
    statements show what that leaves.
  - **A sentence that is reworded fails the build** until the table is
    changed. That is the price of finding the sentence at all.
  - **The campaign's numbers are held to the kept report,** and not to
    a run.
  - **The count of criteria met is the README's table counted against
    the README's summary.** It says the two agree. It does not say
    that a criterion is met.
  - **The history and the retrospectives are not read.**
- **Later again the same day: three models read the trusted text
  against its sources.** No file of the specification is changed. This
  is not the review the guide asks for, and README open item 6 stays
  open.
- **Why.** A reader other than the author is the retrospective's first
  recommendation. Every proof and test so far holds the definitions to
  one another or to zlib. Only a reading holds them to the RFCs' words.
  No one has made the review. A reading by models is less than that,
  and it could be had today.
- **How.** Three readers, each started with no knowledge of the work:
  one for `Deflate.v` against RFC 1951, one for `ZlibStream.v` against
  RFC 1950 and `DeflateZlib.v` against zlib's source, one for
  `Uncompress.v` against the manual. Each was told to read its source
  first and form its own reading, and only then to read the reading
  notes and the guide's questions. None read the history, the tests,
  the decoders or a proof, and none could change a file. Each thing a
  reader reported was then checked against both texts before it was
  recorded.
- **What they found.**
  [`docs/reviews/deflate-specification-model-reading.md`](../reviews/deflate-specification-model-reading.md)
  has all of it.
  - **No definition that takes or refuses a stream otherwise than its
    source.** The one disagreement with a source is the one
    `Uncompress.v` declares: its stream is zlib's and not the manual's.
  - **No fifth place** where zlib reads Deflate otherwise than the RFC,
    looked for in twelve places besides the four.
  - **Eighteen smaller things.** Seven comments in trusted files that
    say more than is true. One of them is the comment that justifies
    `full`: "An optimal code leaves no code unused" is false of a code
    for one symbol, where reading note R1 has it rightly. Choices that
    no note records: a code-length symbol that is not sent has length
    zero, and BTYPE is a number where the fixed distance codes are
    Huffman codes. Places where the relation for `uncompress` promises
    less than the manual. And two wrong line numbers in the guide.
  - **One thing about a field and not a stream.** `zlib_literal_code`
    takes a full code with no code for the end of the block, and zlib
    refuses one. No stream differs, since such a block cannot end, and
    the table of differences has it under "Not differences". But the
    field alone is not what zlib tests. A later proof about the C,
    stated with the field, would meet it.
- **What was changed.** The two line numbers in the guide. Nothing
  else. What might be changed in comments, in the notes and in two
  definitions is listed at the end of the record, for the owner.
- **Limits.**
  - **The readers are of the kind that wrote the text.** A mistake
    that kind of model makes in reading an RFC, they may make too.
  - **What a reader said it compared and found right was not checked
    again.** That is most of what they did: the tables row by row, the
    quotations, their own decoders against Python's zlib.
  - **They read, and did not run zlib 1.4 or Rocq.** Python's zlib is
    1.3.1.
  - **Finding nothing wrong in the definitions is weak evidence.** It
    is three readings, made in about ten minutes each.
  - **Parts B and C of the guide were not read.**
- **Later again the same day: one thing a reader said of zlib's own
  code, held back and then recorded.** The reader of `Uncompress.v`
  noted that `uncompress2` reads through its two length pointers at
  `uncompr.c` line 86, before the checks for null pointers that
  `uncompress2_z` makes. So `uncompress` and `uncompress2` with a null
  length pointer read through null, where the `_z` functions return
  `Z_STREAM_ERROR`.
  - **It was kept out of the tree at first,** under the rule that a
    change that reveals a possible vulnerability is not pushed. The
    record of the reading, as first committed and pushed, said nothing
    of it.
  - **The owner saw it and judged it recordable.** The manual does not
    allow a null length pointer, compressed data cannot make one, and
    on the target the read faults before anything is decoded or
    written. So the worst case there is that a program which makes the
    mistake stops.
  - **It was then run, once, by hand,** on zlib 1.4 as pinned, in the
    three builds: the `_z` functions return `Z_STREAM_ERROR`, and
    `uncompress` and `uncompress2` are killed by a segmentation fault,
    or stopped by the checker at line 86.
  - **It is in the record of the reading, and not in the ledger.** It
    is not against the manual, so it is not a finding as F0001 is.
    Nothing has been said of it to zlib's maintainers.
  - **Limits.** Earlier releases of zlib were not looked at. Where
    address zero can be read the outcome is worse than a stop, as the
    record says, and that was reasoned and not run.
- **Later again the same day: the comments and the notes that the
  reading found wanting are put right.** No definition is changed.
  - **Eight comments in the four trusted files.** What each now says is
    in
    [the record of the reading](../reviews/deflate-specification-model-reading.md),
    at its end. The one of most weight is over `full`: "One for two or
    more symbols leaves no code unused", where it said that of every
    optimal code.
  - **No definition moved.** Each of the four files with its comments
    taken out is character for character what it was. Each has as many
    lines as before, 903 in all. The decoders extracted in the full
    build are the program they were, `de4954bae9a7`.
  - **The reading notes have two more, R11 and R12:** a code-length
    symbol whose length is not sent has length zero, and BTYPE is a
    number where the fixed distance codes are Huffman codes. The
    relation already did both. Neither was put to the owner as a
    decision.
  - **R5 has the RFC's own example** for the repeat bits, which shows
    how the RFC writes such bits as numerals.
  - **Z2 is corrected:** `uncompr.c` does not set the two lengths "in
    every case", and the manual's sentences about them have no
    condition.
  - **Five questions are written into Z1, Z3 and Z4 for the owner.**
    None is decided, and the relation for `uncompress` is as it was.
  - **Not done:** the two changes to definitions that the record
    lists. Both are decisions.
  - **Limits.** That the comments are now right is the judgement of
    the one who wrote them wrong. And line counts were kept by fitting
    the new words into the old lines, which makes some of them terse.
- **Later again the same day: three more readers, for the rest of the
  guide.** The first reading was of the trusted text. This one is of
  what leans on it: the statements of the theorems, the reasons given
  for the surviving mutants, and the trace, the ledger and the table of
  differences. Same kind of reader, same rules, same limits.
  [The record](../reviews/deflate-specification-model-reading.md) has a
  second part for it. No definition, no proof and no test is changed.
- **What they found.**
  - **No statement says less than it is used for,** and every theorem
    that is leaned on is in an assumption audit.
  - **No mutant's excuse was broken.** The reader wrote the decoders
    out in Python, held that to the real program on 614,000 inputs,
    and then ran each mutant against the original on some 330,000
    inputs chosen for the edges. The 96 listed as the same decoders
    differed on none. The 5 holes differed only where the input is not
    bytes.
  - **The ledger and the table of differences are right** wherever
    they were checked.
  - **The prose said more than the statements, in about a dozen
    places.** The README's Status said the decoder answers decoded
    "when, and only when" the bytes are a stream, and left out "with
    every byte used". As written that was false: a stream with bytes
    after it is answered decoded. The guide said a stream both
    readings take "is decoded by any function that meets the
    specification", which is false of one that returns `Z_MEM_ERROR`.
  - **The trace has a false excuse.** It leaves out section 1 of RFC
    1950 as holding a sentence "that section 2.3 states in full".
    Section 2.3 does not state it. It is the sentence that asks a
    decompressor to take every conforming stream.
  - **And one the record contradicts.** The sentence that defines an
    optimal prefix code is excused as being about compressors, and
    `Deflate.v` rests `full` on it.
- **The extracted program stops on a large input.** Seen in passing by
  the reader of the mutants, and run again for the record. With the
  usual limit of 8 MB on its stack the program is killed by a stack
  overflow on a stored block of 65,535 bytes. It decodes one of 40,000.
  With no limit it decodes the larger one rightly. It is our program
  that stops, not zlib and not the decoders in Rocq. Nothing fails
  today: no input of the fixed set or of a campaign is that large. But
  no input that large could be added without raising the limit.
- **What was changed.**
  - **Prose:** four sentences of the README, eight of the guide, three
    comments in files of facts and of the decoder, and the head of
    `trace/deflate.toml`.
  - **Four reasons in `audit/mutants-model.toml`,** which did not say
    enough: for a copy, that a distance is at least 1; for the fuel,
    the count of blocks begun; and two smaller.
- **What was not changed:** the entries of the trace, the audits, the
  stack of the program, and a relation that holds of anything when the
  source is not bytes. The record lists them.
- **Limits.** As for the first reading. And three more.
  - **The mutants were run in a writing-out by a reader, and not as
    Rocq makes them.** It is a search and not a proof. For six of
    them it is argument only.
  - **The reasons for the 317 lines of zlib that the fixed set does
    not reach were given to no reader.**
  - **The corrected prose is again the judgement of the one who wrote
    it wrong.**
- **Later again the same day: the trace is mended where the second
  reading found it wrong.** No definition, proof or test is changed.
  - **RFC 1950, sections 1.4 and 1.5, now have entries.** The head of
    `trace/zlib.toml` had left all of section 1 out, as holding "a
    compliance sentence that section 2.3 states in full". Section 2.3
    does not state it. The sentence says that a compliant decompressor
    "must be able to accept and decompress any data set that conforms".
    Its entry is pending for the half about a compressor. For the half
    about a decompressor it names `decode_zlib_as_complete`, which is
    about our decoder, and says that zlib 1.4 does not meet the
    sentence for a stream with 31 or 32 distance codes.
  - **Three passages of the manual now have entries:** the sentence
    that says what format the in-memory functions read, the comment on
    the list of return codes, and the head of the utility functions.
    The entry for the first says that the specification of
    `uncompress` does not use that format, on purpose.
  - **Four entries changed their status.** The sentence that defines
    an optimal prefix code was not covered, as being about a
    compressor, and is now covered by `full`, which rests on it. Two
    sentences about decoding were marked definition and named only the
    decoder, which is not trusted reading. They are theorem. The table
    of FLEVEL was not covered and is pending, for compression, as the
    sentences beside it are.
  - **The counts.** The trace has 192 sentences where it had 180: 101
    for RFC 1951, 60 for RFC 1950 and the manual where there were 48,
    and 31 for Adler-32. Thirteen are pending where eleven were.
  - **The check of the numbers did what it is for.** With the trace
    changed and the documents not, it failed on four statements: the
    48, the eleven in two places, and the guide's 12 entries not
    covered. Each was then changed. Two counts of the guide that it
    did not hold are now in its table, which has 38 numbers in 66
    places.
  - **Criterion 6 is as it was.** It asks for section 2 of RFC 1950 and
    the manual's text for the two functions, and those had entries. The
    twelve are beyond what it asks.
  - **Not mended:** the two entries about the window size, which are
    marked definition though the window is not used. That turns on
    reading note Z1, which is open with the owner.
  - **Limits.** The new entries are the judgement of one writer, as
    the old ones were, and no reader has seen them. The sentence about
    return codes is kept with the asterisk of its comment in it, since
    a passage has to be the source's own text.
- **Later again the same day: the workflow of the mutants has run on
  GitHub, and passed.** It was to run first on Sunday. The owner had it
  started by hand instead, at 03:32 UTC on 2026-12-10, which is the
  evening of 2026-12-09 here. It ran on `03a91d7`.
  - **Nine jobs, all passing, in 42 minutes by the clock.** The first
    found the toolchain image in the cache in 12 seconds. The eight
    parts each took between 27 and 41 minutes, of which 9 to 15 were
    building what the check needs.
  - **The model.** The four parts took 1642, 1539, 1837 and 1632
    seconds, four mutants at a time. Of 1036 mutants, 880 change the
    decoders, 779 are killed and 101 survive: 96 listed as the same
    decoders, 5 as holes, none unlisted.
  - **`adler32.c`.** The four parts took 1122, 1106, 1441 and 908
    seconds. Of 624 mutants, 525 are checked, 521 break a proof and 4
    survive, all listed. No proof ran out of time.
  - **Every count is the laptop's of this morning,** part by part, and
    so is how each mutant was killed: by an answer, by an error of the
    program, by running out of time, and by which proof file.
  - **What had not been tried, and now has:** the image passing from
    the cache to the jobs, the list of parts, the denominator taken
    from that list, and the time on four processors.
  - **The guess about time was wrong in the safe direction.** A part
    takes about two and a half times as long there as on the laptop.
    A whole check would have taken about two hours, and not the four
    or more first feared. So the parts were not needed to fit GitHub's
    limit of six hours. They make the run 42 minutes and not two
    hours.
  - **The reports are kept on GitHub until 2027-03-10,** eight files.
    They are not in the repository, so the numbers 880 and 779 are
    still held to nothing in the build.
  - **Limits.** One run. The schedule itself has not fired: Sunday
    will show whether it does. Since this run, `5879a39` changed the
    trace and no file a mutant check reads. And a failed run still
    stops nothing. Whether anyone is told of it is for GitHub's
    settings, which were not looked at.

## 2026-12-10

- **The last part of the guide is read by a model, and two things left
  by yesterday's second reading are mended.** No definition and no
  proof is changed. The extracted program is the one it was.
- **The reasons for the lines of zlib that the test does not reach.**
  One more reader, started with no knowledge of the work, was given
  `tests/differential/inflate_unreached.txt`, zlib's three files as
  built, and the two harnesses. Its task was to find a listed line that
  the test's calls could reach with some input.
  - **It found none.** For each of the 317 lines it worked out what
    state, argument or macro the line needs, and where the test's calls
    could set it.
  - **Four reasons did not say enough, and are completed,** each
    checked against the source first. Lines 131 to 135 of `inflate.c`
    were put down to window bits of 0, and need more than that: a call
    of `inflateReset()` on a stream that has read a header. Three
    lines for a bad call also return for things the reason did not
    name. The state `MEM` is set in a second place, in a function the
    test never calls. And of the two checks that a table has room, the
    file said "We have not checked that".
  - **That one is now checked, by the reader.** It wrote out the sizes
    `inflate_table()` works out and searched every full code. The most
    a table needs is exactly 852 and exactly 592, which are zlib's two
    limits. The search was run again here and gave the same. It is not
    kept, and it is not zlib's `enough.c`.
  - **An input at that limit, tried and not added.** The reader made a
    dynamic block of 168 bytes whose tables are as large as the limits
    allow, by its count. On zlib 1.4 as pinned, each of the three
    builds decodes it to no data from all 168 bytes, the checked build
    reports nothing, and our two decoders agree. It is in
    [the record of the readings](../reviews/deflate-specification-model-reading.md).
    It is not in the fixed set: an input added there can kill a mutant
    listed as surviving, so it has to go with a run of the mutants.
- **The assumption audit lists all seventeen streams made by zlib.**
  It listed two. It also lists the 31 results of `DeflateTests.v`, of
  which it listed none. The audit for Deflate has 155 results where it
  had 109, all closed.
- **The extracted program has the stack it needs.**
  - **What was wrong.** With the usual limit of 8 MB the program was
    killed by a stack overflow on a stored block of 65,535 bytes.
  - **Mended.** `tools/extracted.py` raises the limit for the
    program's process, as far as the system allows, and a campaign's
    own call does the same. In the container there is no upper limit.
  - **Checked in every full build.** The differential test has the
    program decode that block, under both readings: 65,540 bytes in
    under a second. With the limit left as it was, the same check
    fails with the stack overflow.
  - **What it showed about the fixed set.** That input cannot be put
    there. Rocq's own decoder, run as the kernel runs the fixed set,
    did not finish it in ten minutes. So the program on a large input
    is tied to nothing in Rocq. The block is stored, so what it stands
    for is known without a decoder.
- **Limits.**
  - **The reader read, and ran nothing on zlib.** A list of lines also
    cannot show a branch never taken inside a line that runs. The
    reader named some: the exits for `Z_BLOCK`, a failed allocation of
    the state, and a stream that is not `sane`.
  - **Same kind of reader as before.** README open item 6 stays open.
  - **One large input, of one kind.** A stored block is the easiest
    large input there is. A large block of codes was not tried, and
    how the program's stack grows with it was not measured.
  - **Why Rocq's decoder is so slow on a long stored block was not
    looked into.**
  - **Where a system does set an upper limit on the stack,** the
    program stays under it, and the new check would fail there.

## 2026-12-11

- **A spike: one proof script for several forms of a function.** It is
  about the first of the README's open decisions, which must be settled
  before the first C proof of an inflate function, and does not block
  this milestone. It is in `spikes/onescript`, with its own README.
  Nothing in `proofs/adler32` is changed but two sentences of its
  README.
  - **The proofs written by hand were compared first.** For `adler32_z`
    the ticked proof differs from the plain one in 162 of about 440
    lines, all of five kinds: a step at each of six ticks, the counter
    in each of 22 invariants, one more witness in three places, one
    more closing step in eleven, and seven facts about the cost. The
    guarded proof of the internal combine function is the plain one
    with one block of 24 lines added. No step of a plain proof is done
    otherwise in another form.
  - **What was built.** `Forms.v` has the steps and the parts of an
    invariant that depend on the form. A script is a lemma and its
    proof in one file. A file for each form sets what the form is and
    brings the script in with Rocq's `Load`.
  - **What was proven.** Eight lemmas from three scripts: `adler32_z`
    with a buffer, plain and ticked; the internal combine function,
    plain, ticked, guarded, and guarded with ticks; and
    `adler32_combine`, which makes a call, plain and ticked. Each
    rests on the six allowed axioms.
  - **The statements are those proven by hand.** `Same.v` compares
    seven of them with the lemmas of `proofs/adler32`, term for term,
    and does not compile otherwise.
  - **The eighth form had no proof.** The internal combine function
    with its guard and with ticks is made in the spike. The script
    proves it with no line added.
  - **One wrong cost** in a copy of the script left the plain form
    proven and failed the ticked form at the next tick.
  - **No slower.** 63 and 75 seconds for the two forms of `adler32_z`,
    where the files written by hand take 65 and 80. One run each. The
    spike adds about three minutes to a full build.
- **Limits.**
  - **Proofs that existed were joined.** The scripts were made from
    the ticked proofs, mostly by a small program. That a new proof can
    be written this way from the start was not tried.
  - **Three functions of one small file,** and not every proof of that
    file.
  - **It works where the forms differ by statements put in.** The
    transformation for `goto` copies code and moves it. Nothing was
    tried on it.
  - **A failing step is hard to find.** Rocq reports the line of the
    `Load`, not the line of the script. The loading file and the script
    were put together by hand to find one.
  - **The plain proof carries two variables that stand for nothing,**
    and three where there is a call. The script names the counter in
    every invariant, and the plain contract has none.
  - **The axiom check goes by a lemma's short name,** and here one name
    is proven in several files. It would not notice a form left out of
    the audit.
  - **The rest are in the spike's README:** fixed names, invariants
    that are harder to read, one guard and one call of one shape each.
- **Two numbers given beforehand were wrong, and one thing was done
  otherwise than said.**
  - The first count of what the proofs differ in gave 31 invariants
    and seven ticks. There are 22 and six.
  - The comparison was to be reported before anything was built on it.
    It was reported, and the building went on in the same sitting
    without waiting for an answer.
- **The decision is not made.** Whether the proofs of `adler32.c`
  should be replaced by scripts, how a failing step is to be found, and
  what to do for `goto` are open.
- **The spike, second part: a proof written this way from the start.**
  The first part joined proofs that existed. This part is in the same
  directory, and its README has both.
  - **A failing step is now found.** `form.py` puts a form's file and
    the script together into one file at every build, compiles it, and
    says which line of the script a reported line is. It takes the
    place of `Load`. The eight forms of the first part were moved to
    it, and their statements are still those proven by hand.
  - **`inflate.c` went through clightgen,** for the first time: 12,989
    lines of Rocq, which compile in about a second.
  - **`syncsearch` is proven, plain and with ticks, from one script.**
    It is 15 lines of `inflate.c`, a loop that looks for four bytes for
    `inflateSync`. There was no proof to copy from. The script is 139
    lines with six assertions. The cost is the length plus 2.
  - **The two contracts are two forms of one,** shown as for
    `adler32.c`. The guard transformation adds nothing to the function,
    which is computed, so there is no third form.
  - **Three things went differently in the two forms while it was
    written.** A step that does nothing cannot stand as its own
    sentence where the other form has no goal left. After the `return`
    the plain form has no goal and the form with ticks has one. One
    fact is needed with ticks only. Every other goal that was printed
    was the same in both but for the counter.
  - **Wrong versions fail.** A wrong cost left the plain form proven
    and failed the form with ticks. A wrong witness, and a change to
    the translated C, failed both.
- **Limits of the second part.**
  - **One function of 15 lines,** with one loop, no call, no guard, no
    `switch` and no `goto`. Written in one sitting by the author of
    `Forms.v`.
  - **The contract is ours and no one has read it.** The model was
    written from the C. That a count of 4 means the four bytes were
    found is not proven of it.
  - **A call with no input and a pointer to nothing is not covered,**
    and `inflateSync` can make one. The function reads nothing in such
    a call. The limit is the contract's.
  - **Only the two contracts are proven.** No census, no bound on
    steps, and the build check does not compare what the verifier is
    given for `inflate.c` with what upstream compiles.
  - **The file that Rocq checks is made at build time** and is not in
    the repository. Stepping through one in an editor was not tried.
  - **It is not the first C proof of an inflate function** that the
    README says the three open decisions must come before. Nothing in
    the record cites it.
- **Beforehand it was said that the guard pass would probably add
  nothing, and that clightgen on `inflate.c` might bring trouble.** The
  first was so. The second was not: it took a second.
- **The decision is still not made.** What to do for `goto`, and
  whether the proofs of `adler32.c` should be replaced, are open.

## 2026-12-15

- **The workflow of the mutants has run on its schedule, and passed.**
  This is a record of a run and of a reading of it. Nothing in the
  build is changed.
  - **The schedule fires.** The run was set for Sunday 2026-12-13 at
    05:23 UTC. GitHub started it at 05:30, on `4a5b2d3`. That was left
    open on 2026-12-09, when the first run was started by hand.
  - **Nine jobs, all passing, in 49 minutes by the clock.** The image
    came from the cache in 6 seconds. The eight parts each took
    between 32 and 48 minutes, on four processors.
  - **The model.** The four parts took 1420, 1590, 1409 and 2183
    seconds. Of 1036 mutants, 880 change the decoders, 779 are killed
    and 101 survive: 96 listed as the same decoders, 5 as holes, none
    unlisted.
  - **`adler32.c`.** The four parts took 1170, 1358, 1171 and 1063
    seconds. Of 624 mutants, 525 are checked, 521 break a proof and 4
    survive, all listed.
  - **The eight reports were read against those of the first run.**
    Six are the same line for line, the times aside. The four of
    `adler32.c` are among them. Two of the model differ, in how two
    mutants are killed.
  - **Two mutants that were killed by a stack overflow are now killed
    by running out of time.** They are `decode_stored 7` and
    `value_of 2` of `DeflateDecode.v`, each a 2 made a 3. So the kills
    by an error of the program are 1 and were 3, and the kills by time
    are 4 and were 2. The kills by an answer are 774, as before.
  - **The likely cause is the change of 2026-12-10,** which gives the
    extracted program the stack the system allows. A mutant that goes
    on too deep then runs until its time is up. This was not tried:
    it is read from the commits between the two runs, of which only
    `dd45a57` changed how the extracted program is run.
  - **A kill by time costs the whole time allowed.** That is set from
    how long the unchanged program takes on the same machine, and was
    273 and 355 seconds in the two parts. Part 4 of the model now has
    three such kills and is the longest part, at 48 minutes. A job's
    limit is 350 minutes.
  - **The reports are kept on GitHub until 2027-03-13,** eight files.
    They are not in the repository. The counts were compared with the
    README's by hand, and agree. They are still held to nothing in the
    build.
  - **Limits.** No commit since the first run changed the decoders,
    the fixed set, `adler32.c` or its proofs. So the same result was
    to be expected, and the run has not yet caught a stale list. It
    shows that the schedule fires and that the lists are still
    current. A failed run still stops nothing. Whether anyone is told
    of one is for GitHub's settings, which were still not looked at.
    The run was read two days after it ended, and only because it was
    asked after.
- **Later the same day: a spike runs the removal of forward jumps on
  the real functions.** It is in `spikes/forwardjumps`, with its own
  README. Nothing is proven about behaviour, and T0001 is as unproven
  as before. No definition and no proof of the record is changed.
  - **Why.** Open decisions 1 and 2 both turn on `goto`. The removal
    had been run on a toy function only.
  - **The removal refuses `inflate` as it is.** The code at the label
    begins with the macro `RESTORE()`, written `do { ... } while (0)`.
    clightgen gives that as a loop that ends in a `break`, and the
    side condition allows no `break`.
  - **A weaker condition admits it:** no `break` or `continue` leaves
    the copied code. The result has no jump and no label. It has 5014
    statements of Clight where `inflate` has 1574, since 37 jumps each
    become a copy of 94 statements.
  - **`inflateBack` needs no change.** 21 jumps, 16 statements at the
    label, 910 statements before and 1224 after.
  - **`inflate_fast` is not for this removal,** as expected. Its two
    jumps go backward.
  - **VST refuses the result anyway, for structure copies.** Its
    `start_function` begins with a check that refuses a statement
    that copies a structure. `inflate` has seven, `inflateBack` seven
    and `inflate_table` four. Each copies an entry of a decoding
    table, four bytes. This was not known.
  - **No other function of the library has one.** The check was run on
    all 160 functions that clightgen gives for the fifteen source
    files. `gzprintf` is refused for another reason: it takes a
    variable number of arguments.
  - **`inftrees.c` has no jump and is affected.** The README said the
    twelve files without `goto` have contracts proven directly on the
    real code. It now says where that does not hold.
  - **With the copies taken out, VST starts on `inflate`,** in 3
    seconds with the jumps removed and in 1 second with them left in.
    That is a probe of a function that is not `inflate`. The start
    does not look for a jump.
  - **What is checked.** 28 statements that Rocq computes and one
    lemma, of which 19 are printed for the axiom check: all closed.
    The whole spike builds in about half a minute, and `make full`
    builds it.
  - **Recorded.** The README has a row for the spike, a sentence under
    open decision 2, and a new open decision 5 for the structure
    copies. The ledger entry T0001 has a dated note that, as stated,
    it does not cover `inflate`.
- **Limits of the spike.**
  - **No proof was carried past the start.** That VST starts on a body
    of 5014 statements, 153 loops and a `switch` of 33 cases does not
    show that a proof can be carried through it.
  - **Nothing was tried for the structure copies:** no transformation
    and no patch.
  - **The weaker condition is ours.** That it keeps behaviour is an
    argument in the spike's README, and not a proof.
  - **One target and one configuration.** Code the preprocessor leaves
    out was not counted.
  - **The counting functions were written for the spike** and no one
    has read them. Their counts of jumps agree with the README's.
- **Beforehand it was said that the removal might not handle the real
  shape, and that Rocq might be slow on so large a function.** The
  first was so, though for the code at the label and not for the
  jumps out of the `switch`. The second was not. Nothing was said
  about structure copies: they were not looked for.
- **No decision is made.** What T0001 should state, and what to do
  about the structure copies, are the owner's.
- **Later again the same day: a spike splits the structure copies, and
  a contract is proven through one.** It is in `spikes/structcopies`,
  with its own README. Nothing is proven about what the split keeps,
  and no ledger entry is written for it. No definition and no proof of
  the record is changed.
  - **Why.** Open decision 5 was new, with no evidence for any way
    out of it.
  - **A newer VST would not help.** 2.17 is the latest release. The
    file of VST's development branch that makes the check still
    refuses a structure copy. That is from its public pages, read
    today, and no newer VST was installed.
  - **The transformation.** A copy `a = b` of a `code` becomes loads
    of the three fields of `b` into three new temporaries, and then
    stores of them into the fields of `a`. One statement becomes six.
  - **Its side conditions are checked by Rocq:** the fields are the
    members of the structure, the structure has no padding, and the
    temporaries are new.
  - **VST accepts the three functions once split.** Its start works on
    `inflate` with jumps removed and copies split, in 5 seconds, and
    on `inflateBack` in 1. That is a form of the real function, where
    this morning's was a probe.
  - **A contract is proven for `inflate_table`, split,** for a code
    whose lengths are all zero. The function then makes a table of
    two entries that make decoding report an error. The proof passes
    three loops and two of the four copies, and reaches the return:
    248 lines, 28 seconds. Two wrong contracts were tried by hand and
    fail.
  - **A catch was found.** A copy moves bytes whatever they are. A
    store of a field has no step in Clight if the value is undefined.
    So the split function gets stuck where it copies a field that was
    never written, and the function as it was does not. A ledger
    entry could hold in one direction only, the one T0001 is stated
    in. And a proof must show that what is copied was written.
  - **What is checked.** 12 statements that Rocq computes and one
    contract. Nine are printed for the axiom check: eight closed, and
    the contract on the six allowed axioms. `make full` builds it.
  - **Recorded.** Open decision 5 says what was found, and the README
    has a row for the spike.
- **Limits of this spike.**
  - **The contract covers one corner,** and is ours and unread. The
    two copies of `inflate_table` that store at a computed index are
    not passed, nor any of the 14 in `inflate` and `inflateBack`.
  - **No proof step was taken in `inflate` or `inflateBack`.**
  - **The patch was not tried,** and the alternatives were not
    weighed.
  - **Whether zlib only ever copies entries that were written** was
    not examined.
- **Beforehand it was said that the argument depends on the structure
  having no padding, that the new temporaries might clash with VST,
  and that a newer VST might support such copies.** The first was so
  and is checked. The other two were not so. A few proof steps were
  promised on `inflate_table`, and a contract for one corner was
  proven. Nothing was said of the catch.
- **No decision is made.**
- **Later still the same day: a spike makes the backward jumps of
  `inflate_fast` into loops, and a contract is proven round one.** It
  is in `spikes/backwardjumps`, with its own README. Nothing is proven
  about what the transformation keeps, and no ledger entry is written
  for it. No definition and no proof of the record is changed.
  - **Why.** It was the last of the three things the census of this
    morning found between VST and the inflate files, and the only one
    not tried. The README called its treatment not yet designed.
  - **The transformation.** The code at a label becomes the body of a
    loop that ends in a `break`. A jump to the label becomes
    `continue`. A `break` in that code would now leave only the new
    loop, so it first sets a flag, and the flag is tested after the
    loop.
  - **Its side conditions are checked by Rocq,** for each of the two
    labels: the label is found once, the code at it has no label and
    no `continue` that would leave it, no jump to the label is left,
    and the flag is a new name. The label `dodist` is inside the code
    at `dolen` and has to go first. The other order is refused.
  - **What it makes of `inflate_fast`.** 308 statements become 325.
    Two jumps and two labels become none. Seven loops become nine,
    and there are two flags.
  - **VST accepts the result, and a contract is proven for it.** The
    first bit of the input chooses a link in the length table, and
    the next bit chooses the end of the block. The proof goes round
    the loop made at `dolen` once, by the `continue` that was the
    jump, leaves it by a flagged `break`, and reaches the return: 160
    lines, 12 small lemmas, about a minute and a half. Four wrong
    versions were tried by hand, two contracts and two
    transformations, and the script stops on each.
  - **On the function as it is the same script stops:** at the label,
    and with VST's rule for a label applied by hand, at the jump.
  - **No catch like that of the split was found.** The statements the
    transformation adds set a temporary to a constant, test it,
    `break` and `continue`. None can get stuck. That is an argument.
    No theorem says it.
  - **What is checked.** 12 statements that Rocq computes and one
    contract. Ten are printed for the axiom check: nine closed, and
    the contract on the six allowed axioms. `make full` builds it,
    and takes about three minutes longer.
  - **Recorded.** The README has a new open decision, 6, for the
    backward jumps, and the row for the spike says what was found.
- **Limits of this spike.**
  - **The contract covers one corner,** and is ours and unread. Its
    table is not one that `inflate_table` is shown to make. Nothing
    shows that its precondition can be met, beyond the wrong
    postconditions that were refused.
  - **The loop made at `dodist` is not passed.** A wrong
    transformation there would not be noticed.
  - **Most of `inflate_fast` is not reached:** no literal, no length,
    no distance, no copy.
  - **Nothing is said of termination.** The made loop ends when an
    entry is not a link. That rests on the tables and was not
    examined.
  - **A patch was not tried,** and the alternatives were not weighed.
- **Beforehand it was said that a plain loop would not do because of
  the breaks, that a flag or the like would be needed, that Rocq would
  not be slow, and that there might be a catch like the last one.**
  The first three were so. No catch was found. A few proof steps were
  promised, and a contract for one corner was proven. It was not said
  that VST's tactic stops at the label, before the jump. Nothing was
  said of the pointers that the end of the function compares and
  subtracts: they took the 12 lemmas, and more of the work than the
  loops did.
- **No decision is made.**
- **In the evening of the same day: a spike takes the first proof steps
  inside `inflate`, and reaches a return in two corners.** It is in
  `spikes/inflatestep`, with its own README. The function is `inflate`
  with its jumps removed and its structure copies split, and nothing
  is proven of either transformation. No definition and no proof of
  the record is changed.
  - **Why.** The three spikes of the day made forms that VST starts
    on. Whether a proof can work inside the largest of them, 5049
    statements with a `switch` of 33 cases, was the largest unknown
    left.
  - **The `switch` is not the obstacle it was feared to be.** VST
    takes it in about 20 seconds and gives a goal for each case. The
    32 that are not the mode's are closed in a quarter of a second.
  - **The first corner: `inflate` called at its end state.** It
    answers `Z_STREAM_END` and sets the data type. The proof passes
    the call of `inflateStateCheck`, the checks of the buffers, the
    `switch`, and the copy of the cleanup code in the case of DONE,
    to its return. 93 lines, about a minute and a half.
  - **The second corner: `inflate` called after the last block of a
    raw stream.** It drops the bits beyond a whole byte, sets the
    mode to DONE and answers `Z_STREAM_END`. The proof goes round
    the loop of the function twice. The first time it leaves the
    `switch` by a `break`. The second time the case of CHECK runs on
    into the case of LENGTH, and that into the case of DONE. 130
    lines, about two minutes.
  - **Two devices were needed, and neither writes a state down.** A
    rule, proven, that a loop which runs once does what its body
    does: the macros are such loops. And a way to join the two
    branches of a test in the state the first one reaches.
  - **`inflateStateCheck` has a contract, proven on the function as
    it is.** It is the first function of `inflate.c` with one, after
    `syncsearch`. It is a spike's, with a contract no one has read,
    and is not the first C proof of an inflate function that the
    open decisions must come before.
  - **Three wrong contracts were tried by hand,** and the script
    stops on each at the last step.
  - **What is checked.** Four results are printed for the axiom
    check, each on the six allowed axioms. `make full` builds it. Its
    files take a little under four minutes. The full check took 25
    minutes with it, against 24 the time before.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **Nothing is decoded in either corner.** No byte is read or
    written, and 29 of the 33 cases are not entered.
  - **There is no window in either corner.** With one, the cleanup
    code calls `updatewindow`, which has no contract.
  - **The contracts are ours and unread,** and nothing shows that
    their preconditions can be met, beyond the wrong postconditions
    that were refused.
  - **Two of the 23 places where a case runs on are passed,** and one
    of the 38 copies of the cleanup code.
  - **The rule for a loop that runs once does not cover a body that
    returns,** as the macros with a copy of the cleanup code do.
  - **The loop of the function has no invariant.** It was unrolled
    once, with the state between written by hand.
- **Beforehand it was said that the `switch` was where a proof was
  most likely to stop, that the loops that run once would need a
  small rule, that the cleanup code would go through with long
  conditions, and that the call would need a contract.** The first
  was not so. The other three were. It was not known whether a proof
  would reach the return, and it does. Nothing was said of a second
  corner: the first did not pass a case that runs on, and the second
  was added for that.
- **No decision is made.**

## 2026-12-16

- **A spike reads input inside `inflate`: one byte, the header of a
  stored block.** It is in `spikes/needbits`, with its own README. The
  function is `inflate` with its jumps removed and its structure copies
  split, and nothing is proven of either transformation. No definition
  and no proof of the record is changed.
  - **Why.** The spike of the evening before read no byte, and its
    rule for a loop that runs once did not cover a body that returns.
    Every case that decodes begins with the macro `NEEDBITS`, which
    has such a body.
  - **The rule is made general, and proven.** The body of a loop that
    runs once may end, break, continue or return.
  - **With no input, `inflate` answers `Z_BUF_ERROR`.** The proof
    passes `NEEDBITS` into `PULLBYTE`, where the copy of the cleanup
    code returns. 87 lines, about a minute and a half.
  - **With one byte, `inflate` reads the header of a stored block.**
    The byte is 0. The function counts it as used, clears the
    last-block flag, sets the mode to STORED and answers `Z_OK`. The
    proof goes round the loop of the function twice, and returns from
    a second `NEEDBITS` that finds no more input. 150 lines, about
    three minutes.
  - **No loop needed an invariant.** The loop of the function and the
    `while` loop of `NEEDBITS` were unrolled by a rule VST has, and
    the states between were left for the proof to fill in.
  - **VST's tactic for a `switch` does not take one on a computed
    value.** `inflate` switches on two bits of its bit buffer. VST's
    rule covers it, applied by hand with the value given.
  - **Three wrong versions were tried by hand:** two contracts, on
    which the script stops at the last step, and a contract with
    another byte, on which it stops at the read.
  - **What is checked.** Three results are printed for the axiom
    check, each on the six allowed axioms. `make full` builds it. Its
    files take a little under five minutes.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **One byte, and it is fixed.** With a byte that is not fixed, the
    proof would need facts about bits where it now computes.
  - **Nothing is written to the output,** and no table is built. The
    case of STORED is left at its first `NEEDBITS`.
  - **There is no window in either corner,** as before.
  - **Unrolling is not an invariant.** A loop that copies or decodes
    will need one.
  - **The contracts are ours and unread.**
- **Beforehand it was said that the rule could be made general and
  the first corner would reach its return, that the second would stop
  somewhere after the read, that the `while` loop would need an
  invariant, and that VST would not be slow.** The first and the last
  were so. The second corner did not stop: it reaches a return. The
  `while` loop needed no invariant. Nothing was said of the `switch`
  on a computed value.
- **No decision is made.**
- **`make full` builds each spike once.** Until now three spikes built
  what they depend on before their own files, every time. In one full
  check `spikes/forwardjumps` was built four times and
  `spikes/structcopies` twice. No definition, no proof and no contract
  is changed.
  - **How.** The Makefile at the top names the spikes in order of
    dependence and gives each `DEPS_BUILT=1`. With that a spike builds
    only its own files. Called by itself, a spike builds what it
    depends on first, as before.
  - **`spikes/needbits` follows the same rule.** Its Makefile built
    `spikes/inflatestep` only if that had not been built, and so could
    use a build that was out of date. That is gone.
  - **Two smaller repeats went too.** `spikes/transfer` built
    `proofs/lib` again just after the proofs, and `spikes/forwardjumps`
    compiled one file of `spikes/transfer` again.
  - **The list is checked.** `make spikes` fails if its list does not
    name every directory of `spikes/`.
  - **What it saves.** The spikes took 1046 seconds, timed one by one
    as the full check ran them. Built once each, from nothing, they
    took 896: two and a half minutes less. The eight lines of the axiom
    check are the same.
  - **Three wrong versions were tried by hand.** A list that leaves
    spikes out is refused at once. With a file of `spikes/termination`
    broken, the run stops there. With a spike placed before the one it
    depends on, and that one not built, the run stops at once.
- **Limits of this change.**
  - **The saving is small.** Beforehand it was said to be three to six
    minutes. It is two and a half, of a full check of 29 and a half.
  - **A wrong order is caught only where the dependency is not built:**
    on a fresh checkout, as in CI. On a tree already built, a spike
    placed too early is compiled against the files of the run before.
  - **The spikes still run one after another.** They are 15 of the
    full check's minutes. Running the spikes that do not depend on each
    other side by side would save more. That is not done.
- **No decision is made.**

## 2026-12-17

- **A spike frees the byte: `inflate` reads any header of a stored
  block.** It is in `spikes/headerbits`, with its own README. The
  function is `inflate` with its jumps removed and its structure copies
  split, and nothing is proven of either transformation. No definition
  and no proof of the record is changed.
  - **Why.** The spike of the day before proved the same for the byte
    0, and its proof computes what the bit buffer holds. That works
    only for a byte that is a number.
  - **The contract.** One byte `b` is available, under 256, with its
    two type bits 0. There are 64 such bytes, which is proven.
    `inflate` reads it, sets the last-block flag to bit 0 of `b` and
    the mode to STORED, and answers `Z_OK`. The data type is 64 if the
    flag is set.
  - **Six facts about bits take the place of computing:** three about
    numbers, and three about what the machine computes for the macros
    `PULLBYTE`, `DROPBITS` and `BITS`.
  - **The inner `switch` is given its value with a proof** from the
    precondition. The tactic of the spike before computed it, and with
    a variable that does not come back.
  - **The test of the last-block flag has two branches that can be
    taken.** Both are, in one proof.
  - **Four wrong versions were tried by hand:** two contracts wrong in
    what they say afterwards, on which the script stops at the last
    step; one that says nothing of the type bits, on which it stops at
    the `switch`; and one whose byte may be as large as 511, on which
    it stops at the read.
  - **What is checked.** Eight results are printed for the axiom
    check: the contract on the six allowed axioms, the other seven on
    none. `make full` builds it. Its files take about two and a half
    minutes.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **Still one byte and one type of block:** 64 of the 256 bytes.
  - **Nothing is written to the output,** and there is no window.
  - **The contract is in its own words.** It is not stated by the
    definitions of the Milestone 2 specification.
  - **The facts about bits have been used on one path:** one byte
    pulled into an empty buffer.
  - **The proof names one temporary by the number clightgen gave it.**
  - **The contract is ours and unread.**
- **Beforehand it was said that five to ten facts about bits would do,
  that the `switch` was where it would most likely stop, that the flag
  would add a branch in one proof, and that the proof would run for
  perhaps five minutes.** The first three were so. The proof runs for
  two and a half, about as long as for the fixed byte. Nothing was
  said of the read, which needs the byte to be under 256.
- **No decision is made.**
- **A spike states that contract in the specification's words.** It is
  in `spikes/speclink`, with its own README. It is the first statement
  about `inflate` that uses a definition of the Milestone 2
  specification. No definition and no proof of the record is changed.
  - **Why.** The contract of the spike before says what a header of a
    stored block is by two operations on the byte as a number. The
    specification says it by the bits of the byte, and nothing related
    the two.
  - **The two wordings are joined.** A byte under 256 meets the
    condition of the spike before exactly when its bits, as
    `bits_of_byte` gives them, are a first bit, then `number_bits 2 0`,
    then a pad. The pad has five bits, and bit 0 of the byte is the
    first bit. This is proven by a check of all 256 bytes.
  - **The contract is restated.** Before, the byte's bits are
    `final :: number_bits 2 0 ++ pad`. After, the last-block flag is
    `final`, the mode is STORED, and no bits are held.
  - **It follows from the contract already proven,** by VST's rule for
    a contract that asks more and promises less. The function is not
    gone through again.
  - **Five wrong versions were tried by hand:** a contract that says
    nothing of the byte's bits, one with the bits of a block of type 1,
    one with the flag the other way round, one that leaves the mode at
    TYPE, and a check that gives the pad four bits. Each fails.
  - **What is checked.** Six results are printed for the axiom check:
    the derivation and the contract on the six allowed axioms, the
    other four on none. `make full` builds it. Its files take 24
    seconds.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **It joins two statements about one byte, not two programs.** It
    does not say that `inflate` decodes what the specification says a
    stream stands for. No rule of `blocks` or `stored` is used in a
    proof.
  - **Still one byte.**
  - **The check of all 256 bytes does not grow** to numbers of 16 or 32
    bits.
  - **The state of `inflate` is not yet related to a place in the
    stream.**
  - **The restated contract is ours and unread.**
- **Beforehand it was said that the fact would go through by checking
  every byte, that the derivation was where it would most likely stop,
  and that it would add under a minute to the full check.** The first
  and the last were so. The derivation did not stop.
- **No decision is made.**
- **A spike reads the lengths of a stored block, with an invariant for
  the loop.** It is in `spikes/lengths`, with its own README. The
  function is `inflate` with its jumps removed and its structure copies
  split, and nothing is proven of either transformation. No definition
  and no proof of the record is changed.
  - **Why.** The proofs before end where the lengths begin. They had
    pulled one byte into an empty buffer, and had unrolled every loop.
  - **The contract.** Five bytes are available: any header of a stored
    block, two bytes of a length that is not 0, and two of its
    complement. `inflate` reads them, stores the length, sets the mode
    to COPY and answers `Z_OK`. Nothing is copied, since no input is
    left.
  - **The loop of `NEEDBITS(32)` has an invariant,** the first inside
    `inflate`. It is not written down. The proof writes the four values
    the loop changes by a number that is 0, and a tactic takes the
    state as it stands and makes that number a variable. VST's tactic
    for a loop takes the result.
  - **A byte is pulled at a place that is a variable.** The facts
    about it are proven by cases on the four places.
  - **The check of the lengths is passed** by seven facts. One, about
    the exclusive or with 65535, is proven by a check of all 65536
    pairs of bytes.
  - **Five wrong versions were tried by hand:** two contracts wrong in
    what they say afterwards, on which the script stops at the last
    step; one without the complement, on which it stops at the check;
    one that allows a length of 0, on which it stops at the test for
    something to copy; and an invariant that counts four bits to a
    byte, on which it stops in the body of the loop.
  - **What is checked.** Eleven results are printed for the axiom
    check: the contract on the six allowed axioms, the other ten on
    none. `make full` builds it. Its files take about three and a half
    minutes.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **No data is copied.** The copy calls `zmemcpy`, which has no
    contract.
  - **A length of 0 and a wrong complement are left out,** and `flush`
    is not `Z_TREES`.
  - **The facts about the bytes in the loop are by cases,** which does
    not grow to a loop that goes round a number of times that is not
    fixed.
  - **The invariant is taken from the state because the loop changes
    only four variables.** A loop that writes memory will need more.
  - **The contract is in its own words,** not the specification's.
  - **The contract is ours and unread.**
- **Beforehand it was said that the invariant was where it would most
  likely stop, that the check would need two or three new facts, and
  that the proof would run for perhaps five minutes.** The invariant
  did not stop: VST's tactic took it at the first trial. The check
  needed seven facts. The proof runs for three and a half minutes, the
  longest so far.
- **The `full` run in CI took 57 minutes on the commit before this
  one,** against 47 the time before, for a spike of 24 seconds. That
  is taken to be the machine it ran on.
- **No decision is made.**
- **A spike copies a stored block to the output, on a contract for
  `memcpy` that is assumed.** It is in `spikes/storedcopy`, with its
  own README. The function is `inflate` with its jumps removed and its
  structure copies split, and nothing is proven of either
  transformation. No definition and no proof of the record is changed.
  - **Why.** The proofs before end where the copy begins. No function
    had been called but `inflateStateCheck`, and nothing had been
    written outside the stream and its state.
  - **The contract.** One call decodes a whole stream: a raw stream
    that is one stored block, the last, with a length `n` that is not
    0 and `n` bytes of data; room for at least `n` bytes of output;
    `flush` is `Z_FINISH`. `inflate` reads the `5 + n` bytes, writes
    the data to the output, sets the mode to DONE and answers
    `Z_STREAM_END`. It is the first contract that says what `inflate`
    writes, and the first for a whole stream.
  - **The copy is a call of `memcpy`.** Its contract has the shape of
    the one in VST's examples, and was written here. It is assumed: it
    is one of the contracts the proof may use, it is not an axiom, and
    the axiom check does not show it. What is proven is that if
    `memcpy` meets it, `inflate` meets its own.
  - **`updatewindow` is kept out by the choice of the call.** Once
    output is written `inflate` calls it as it leaves, unless the last
    block is finished and `flush` is `Z_FINISH`, or an error was met.
  - **VST took the call at the first trial,** once the input was split
    after its five bytes and the output after `n`. Five facts about
    arrays and pointers were needed.
  - **The loop of the function is gone round five times,** unrolled,
    with no state written down between.
  - **Six other versions were tried by hand.** Five are refused: no
    room asked for the data, on which the script stops at the test of
    the room; `flush` as `Z_NO_FLUSH`, on which it stops at the test
    before `updatewindow`; a stream that may have a check, on which it
    stops in the case of CHECK; the data reversed, on which it stops
    at the last step; and a contract for `memcpy` that says nothing of
    what is written, on which it stops where the output is put
    together. One is accepted: a contract that says nothing of what
    the output holds. It was meant as a wrong one, and it is only
    weaker.
  - **What is checked.** Six results are printed for the axiom check,
    each on the six allowed axioms. `make full` builds it. Its files
    take about six and a half minutes, the most of any spike.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **The contract for `memcpy` is assumed,** unproven and unread. It
    is the first result here that rests on a contract for a function
    that is not proven.
  - **Only a whole stream in one call:** a last block, a raw stream,
    `Z_FINISH`, all the input and room for all the output. A call
    that writes output and leaves before the last block is finished,
    or without `Z_FINISH`, goes on to `updatewindow`, unless it met an
    error. A stream with a check goes on to the function for the
    check.
  - **The loop of the function is unrolled.** A stream of many blocks
    needs an invariant for it, and none has been given.
  - **The contract is in its own words,** not the specification's, and
    a contract that says nothing of the output is proven too.
  - **The contract is ours and unread.**
- **Beforehand it was said that the call was where it would most
  likely stop, that a length that is a variable would cost little,
  that the way from the last block to the end was known ground, and
  that the proof would run for about four minutes.** The call did not
  stop. The length cost one stop, where a change of form needs
  arithmetic once `n` is in it. The way to the end went through at the
  first trial. The proof runs for six and a half minutes. Nothing was
  said of a wrong version that would be accepted.
- **The `full` run in CI took 42 minutes on the commit before this
  one,** with one more spike than the run of 57 minutes. That bears
  out taking the 57 to be the machine it ran on.
- **No decision is made.**
- **A spike restates the contract for a whole stream in the
  specification's words.** It is in `spikes/specstream`, with its own
  README. No definition and no proof of the record is changed.
  - **Why.** The contract of `spikes/storedcopy` says its stream by
    its bytes. The specification says a stream by `deflate_as`, and
    nothing related the two.
  - **The contract.** `deflate_as r stream data` holds, under any
    reading `r`; the bits of `stream` begin with a set BFINAL and type
    0; and `data` is not empty. Then `inflate`, called as in
    `spikes/storedcopy`, writes `data` to the output and answers
    `Z_STREAM_END`. It is the first statement here that joins what the
    specification says a stream stands for to what `inflate` writes.
  - **A fact in pure Rocq joins the two wordings.** A stream of the
    specification whose first block is stored and is the last is five
    bytes and then its data, and the five bytes meet the conditions of
    the earlier contract. The other direction is proven too, so
    nothing is lost by the new wording.
  - **The contract follows from the one already proven,** by VST's
    rule for a contract that asks more and promises less. The function
    is not gone through again.
  - **Six wrong versions were tried by hand, and all fail:** empty
    data allowed; the output as the data reversed; three contracts for
    other streams, on which the fact does not apply, which shows only
    that this derivation cannot be used for them; and the fact with
    the length said to be the complement.
  - **What is checked.** Eight results are printed for the axiom
    check: six on no axioms, and the derivation and the contract on
    the six allowed. `make full` builds it. Its files take about half
    a minute.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **One kind of stream:** one stored block, the last, not empty,
    whole in one call with `Z_FINISH`.
  - **It rests on what the earlier contract rests on:** the assumed
    contract for `memcpy`, and the two transformations of which
    nothing is proven.
  - **Only one direction about `inflate`:** what it does with a
    stream, not that what it accepts is one.
  - **The specification has been read only by its author,** and the
    contract now leans on it. The contract is ours and unread.
- **Beforehand it was said that the fact was where it would most
  likely stop, that it would take one or two hundred lines, that two
  bytes as a number of 16 bits would go through by a check of all
  65536 pairs, and that it would add under a minute to the full
  check.** The fact stopped four times on small steps and went
  through, in about 130 lines. No check of pairs was run: the record's
  facts about the value of bits serve. It adds about half a minute.
  The specification was also called reviewed, which was not right.
- **No decision is made.**
- **A spike gives the loop of `inflate` an invariant.** It is in
  `spikes/loopinvariant`, with its own README. The function is
  `inflate` with its jumps removed and its structure copies split, and
  nothing is proven of either transformation. No definition and no
  proof of the record is changed.
  - **Why.** Every proof before goes round the loop of the function a
    fixed number of times, unrolled. That does not grow to a stream of
    several blocks.
  - **What is proven.** The contract of `spikes/storedcopy`, again, by
    an invariant in the place of the unrolling. Nothing new is proven
    about `inflate`.
  - **The invariant is written down.** On this path the loop comes
    back to its head at five places, and the invariant says the state
    is that of one of them. Ten things differ from place to place,
    each given by cases on the place. The rest is the same at all
    five. The temporaries of the cases are left out, and twelve
    variables are kept.
  - **The body is proven once, by cases on the place.** The steps in
    each case are those of the unrolled proof, copied. Each case ends
    by showing the state is the invariant at the next place, and the
    last returns.
  - **It went through at the first trial.**
  - **Five wrong versions were tried by hand, and all fail:** a wrong
    mode at a place, a wrong count of bytes left, and a place left
    out, on each of which the proof stops at the end of the case
    before; the pointer to the next output byte left out, on which it
    stops at the call of `memcpy`; and an invariant that says nothing
    of the output, which the loop keeps and on which the proof stops
    at the last step.
  - **What is checked.** One result is printed for the axiom check, on
    the six allowed axioms. `make full` builds it. Its file takes
    about five minutes, against six and a half for the unrolled proof.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **The invariant is for this one path.** It names five places of
    one call on one kind of stream, and does not relate the state to a
    place in a stream.
  - **The places are a chain:** from each the loop goes to the next.
    The body still has five cases for five times round. No case goes
    back to an earlier place.
  - **An invariant for one block does not show that one for several
    is as easy.**
  - **The steps are copied from the unrolled proof, not shared.**
  - **Why it is quicker was not looked into.**
  - **It rests on the assumed contract for `memcpy`** and on the two
    transformations, as before.
- **Beforehand it was said that the invariant's form was where it
  would most likely stop, that the temporaries would be dropped and
  the place said by a number, and that the proof would be about as
  long and about as slow as the one it stands beside.** It did not
  stop. The temporaries were dropped and the place is a number. It is
  as long, 370 lines against 349, and quicker.
- **The `full` run in CI took 57 minutes on the commit that added the
  copy spike,** against 42 on the one before. The spike accounts for
  about seven of the fifteen.
- **No decision is made.**

## 2026-12-18

- **A spike decodes a stream of several stored blocks.** It is in
  `spikes/storedblocks`, with its own README. The function is `inflate`
  with its jumps removed and its structure copies split, and nothing is
  proven of either transformation. No definition and no proof of the
  record is changed.
  - **Why.** The invariant of `spikes/loopinvariant` is for one block,
    and its five places are a chain. It proves nothing the unrolled
    proof did not. With several blocks the loop goes round a number of
    times that depends on the stream.
  - **The contract.** One call decodes a raw stream of any number of
    stored blocks: each a header that says a stored block, a length
    that is not 0, its complement and its data, with the last-block
    flag on the last block and on no other. There is room for all the
    data, and `flush` is `Z_FINISH`. `inflate` writes the data of all
    the blocks, in order, and answers `Z_STREAM_END`.
  - **The invariant says the stream is split around one block,** with
    the blocks before it done, and at which of five places the loop is
    with that block. The counts and the pointers are said by how long
    the blocks before are.
  - **One case goes back.** After a block that is not the last, the
    next header is read in the same time round, and the loop is at the
    lengths again, with the block just done among the blocks before.
  - **A byte is read at a place that is not fixed, and each array is
    split in three for the copy.** Twenty-two facts about a list of
    blocks and the arrays are proven for that, and two streams are
    given as examples that meet the conditions.
  - **Each case was tried alone,** with the others set aside, which an
    invariant allows. A trial took about two minutes against six.
  - **Five wrong versions were tried by hand, and all fail:** the data
    in the wrong order, on which the proof stops at the last step; no
    room asked, on which it stops at the test of the room; headers of
    any type, on which it stops at the `switch` on the type; the
    last-block flag allowed before the last block, on which the fact
    about the flag cannot be proven; and an invariant where the block
    that is done does not join the blocks before, on which it stops at
    the end of that case.
  - **What is checked.** Eleven results are printed for the axiom
    check: seven on no axioms, four on the six allowed. `make full`
    builds it. Its files take about six minutes.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **Stored blocks only, and no empty block.** `inflate` takes an
    empty stored block, and the contract leaves it out.
  - **Only a whole stream in one call,** with `Z_FINISH`, all the input
    and room for all the output.
  - **The contract is in its own words,** a list of blocks. Nothing
    relates it to the specification's `deflate_as`.
  - **It rests on the assumed contract for `memcpy`** and on the two
    transformations, as before.
  - **The steps for one block are now in three proofs,** copied and
    not shared.
  - **The contract is ours and unread.**
- **Beforehand it was said that it would most likely stop at the places
  in the input and the output, that a hundred or two hundred lines of
  facts about lists would be needed, that the invariant's form would
  hold, and that the proof would run for five or six minutes.** It
  stopped nine times, each on a small thing: three at the read of a
  byte at a place that is not fixed, two in the facts about the output
  split in three, and four on a type written two ways and on names
  that are words of VST's. The facts are 295 lines with their notes.
  The invariant's form held. The proof runs for about six minutes.
- **The `full` run in CI took 59 minutes on the commit that added
  `spikes/specstream`, and 67 on the one that added
  `spikes/loopinvariant`.** With the run of 57 before them, the run of
  42 was the quick one, not the others the slow ones.
- **No decision is made.**
- **The full check builds spikes side by side.** No proof and no
  definition is changed. Each spike is still built once, by its own
  `Makefile`, with the same commands.
  - **Why.** The full check took 51 minutes here and about an hour in
    continuous integration, and the fifteen spikes were built one after
    another, about 40 minutes of it.
  - **A spike is built after the spikes it reads.** What it reads is
    taken from its own `Makefile`, every `-Q ../NAME` there, so there
    is no second list to keep in step. Rocq can load a file of another
    spike by no other way.
  - **Memory is the limit, not processors.** Measured here, the proofs
    of three spikes hold 6.5, 6.7 and 9.7 GB, and the others 4.5 GB at
    most. The machine in continuous integration has 16 GB and 4
    processors. It cannot hold two of the three at once.
  - **So the rule depends on the machine's memory.** With under 30 GB
    the three are built one at a time, and two spikes at once at most.
    With 30 GB or more they are built side by side like the rest, three
    spikes at once. What is checked is the same.
  - **`tools/build_spike.py` builds one spike and prints its time and
    the most memory it held.** It fails, on any machine, for a spike
    that held more than 5.5 GB and is not named among the large ones in
    the `Makefile`. So that list cannot go out of date unnoticed.
  - **Tried on made-up spikes:** the order, with memory short and with
    memory to spare; a spike that fails, with one that waits on it; a
    list that does not name every directory; a spike that reads a
    directory that is not a spike; a large one that the list does not
    name; and one that holds much memory and is not named.
  - **Measured on the real spikes, here.** One after another they take
    2419 seconds. In the mode for a machine with under 30 GB they take
    2118, which is 5 minutes less. With all side by side, three at
    once, they take 1713, which is under 12 minutes less.
  - **Recorded.** The README and `docs/moving-to-linux.md` said the full
    check takes about eight minutes. That was long out of date, and is
    corrected in both.
- **Limits of this change.**
  - **Nothing is proven by it.**
  - **It does not shorten the chain** of spikes that each read the one
    before, which is 22 minutes and grows with each proof on that line.
  - **In continuous integration the saving is about 5 minutes of an
    hour,** if the machine there is as much slower on each part as it
    is on the whole. Its runs have varied by more than that, from 57 to
    67 minutes, so one run will not show it.
  - **The mode for a machine with under 30 GB was run here, on a
    machine with 61 GB.** It has not yet been run where memory is
    short.
  - **The limit of 5.5 GB and the threshold of 30 GB are from one day's
    measurements on one machine.**
  - **`docs/moving-to-linux.md` is behind in other ways.** Its table of
    the steps of the full check names two spikes and lacks the steps
    added since. That is left as it is.
- **Beforehand it was said that the full check would take about 40
  minutes here in place of 51, and about 60 in continuous integration
  in place of 75, and that memory there might be short.** Memory is
  short: the two largest proofs do not fit together in 16 GB, which
  was not known until it was measured. Here the saving holds, since
  this machine has memory to spare. In continuous integration it is
  about 5 minutes, not 15. The figure of 75 was wrong too: the run on
  the commit before took 62.
- **The `full` run in CI took 62 minutes on the commit that added
  `spikes/storedblocks`.**
- **No decision is made.**
- **A spike restates the contract for several stored blocks in the
  specification's words.** It is in `spikes/specblocks`, with its own
  README. No definition and no proof of the record is changed.
  - **Why.** The contract of `spikes/storedblocks` says its stream by a
    list of blocks. The specification says a stream by rules over a
    series of blocks, and nothing related the two for more than one
    block.
  - **A fact along the list joins them, in one direction.** The bytes
    of a list of stored blocks are a Deflate stream of the
    specification, under any reading, and stand for the data of the
    blocks. It is stated for any output before the blocks, which is
    what the specification's rule carries.
  - **The contract.** `deflate stream data` or `zlib_deflate stream
    data` holds, and `stream` is the bytes of a list of stored blocks.
    Then `inflate`, called as in `spikes/storedblocks`, writes `data`
    and answers `Z_STREAM_END`. Nothing is asked about what the blocks
    hold.
  - **The record's uniqueness theorems are used,** for the first time
    in a contract about `inflate`: the stream stands for the data of
    the blocks by the fact, and for nothing else by `deflate_unique`
    or `zlib_deflate_unique`.
  - **The contract follows from the one already proven,** by VST's rule
    for a contract that asks more and promises less.
  - **Two streams are shown to be Deflate streams of RFC 1951,** the
    two examples of `spikes/storedblocks`.
  - **It went through at the first trial, in both files.**
  - **Four wrong versions were tried by hand, and all fail:** the
    output as the data reversed; the list not asked to be of stored
    blocks, on which only this derivation fails; the fact with the
    data in the wrong order; and the bits of a block with the
    complement before the length.
  - **What is checked.** Nine results are printed for the axiom check:
    seven on no axioms, and the derivation and the contract on the six
    allowed. `make full` builds it. Its files take about half a
    minute.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **The stream is still named by the contract's own list.** The
    specification has no word for "every block is stored".
  - **One direction only.** A stream of the specification whose blocks
    are all stored need not be one of the contract's: the contract
    leaves out a block with no data.
  - **Two readings, not any,** since uniqueness is proven for those
    two.
  - **It rests on what the earlier contract rests on:** the assumed
    contract for `memcpy`, and the two transformations of which nothing
    is proven.
  - **The specification has been read only by its author,** and the
    contract now leans on its theorems too.
- **Beforehand it was said that the induction's statement was where it
  would most likely stop, that the pieces for one block would serve,
  and that it would take under 200 lines and under a minute.** It did
  not stop. The pieces served. It is about 230 lines beside the
  contract's statement, and half a minute.
- **No decision is made.**

## 2026-12-19

- **The `full` run in CI on the build change took 70 minutes,** in the
  mode for a machine short of memory: two spikes at once, the three
  large proofs one at a time. Nothing was killed for memory, and the
  peaks there are those measured here to within a percent.
  - **That machine was slower throughout than the one before.** The
    parts the change does not touch took 23 to 26 percent longer.
  - **Within the run the spikes took 2933 seconds,** against 3341 for
    their times added up: 408 seconds less, about 7 minutes.
  - **So the saving there is about 7 minutes,** near the 5 that was
    said, and the machine's variation hides it in the total.
- **A spike goes through a call that `inflate` rejects.** It is in
  `spikes/badlengths`, with its own README. The function is `inflate`
  with its jumps removed and its structure copies split, and nothing is
  proven of either transformation. No definition and no proof of the
  record is changed.
  - **Why.** Every contract before is for a call that `inflate`
    accepts. No error path had been gone through, and no contract had
    named a global of the program.
  - **The contract.** At least five bytes are available: any header of
    a stored block, last or not, and four bytes whose two numbers do
    not add up to 65535. `inflate` reads the five, stores a pointer to
    the program's message in the stream, sets the mode to BAD and
    answers `Z_DATA_ERROR`. It holds for any `flush`. Nothing is
    written.
  - **The message is named in the contract** as the program's global.
    VST took that as it stands, and the store of the message needed one
    step.
  - **A fact in pure Rocq: such bytes are no Deflate stream of the
    specification,** under any reading, whatever follows them. If they
    were, the first block would be a stored block, its pad would have
    five bits, and the four bytes would be its length and the
    complement of its length.
  - **One contract says both:** it follows from the first, and adds the
    fact to what holds afterwards.
  - **Four wrong versions were tried by hand, and all fail:** the
    answer said to be `Z_OK`, and another message of the program, on
    each of which the proof stops at the last step; lengths allowed to
    agree, on which it stops at the check; and the fact without its
    condition, on which its proof stops at the last step.
  - **What is checked.** Six results are printed for the axiom check:
    three on no axioms, three on the six allowed. `make full` builds
    it. Its files take about four minutes and hold 4.6 GB at most, the
    most of the spikes not counted as large.
  - **Recorded.** The README has a row for the spike.
- **Limits of this spike.**
  - **One error and one kind of bytes:** wrong lengths in the first
    block of the stream.
  - **It does not say that `inflate` rejects all that the
    specification rejects.**
  - **The fact is added to the contract, not drawn from the function.**
    It holds of the bytes whatever `inflate` does.
  - **What the message says is not checked,** only which global the
    field points at.
  - **The loop of the function is unrolled,** three times.
  - **It rests on the two transformations,** and not on the assumed
    contract for `memcpy`: nothing is copied.
  - **The contract is ours and unread.**
- **Beforehand it was said that the message was where it would most
  likely stop, that the fact would take about a hundred lines, and
  that the proof would take about four minutes and might count among
  the large ones.** The message did not stop. The fact is 99 lines
  with its notes. The proof takes three and a half minutes and holds
  4.6 GB, under the limit of 5.5. It stopped four times in all, each
  on a small thing: VST's notation takes 22 variables in a contract
  and the global made 23; the check that passed is given as a test
  that is true, not as an equation; a step of tidying named a variable
  already replaced; and a name was used twice in the fact's proof.
- **No decision is made.**
- **Milestone 2 is closed.** By the owner, on 2026-12-19, after the
  decisions that were open before it were taken one by one. Each was
  put with what the record says, the choices, and a recommendation.
  The owner's answers are given here in the owner's words. No
  definition and no proof is changed.
  - **Criterion 7, the differential test in every full build.** "Yes,
    met, while recording it as a potential weakness to follow up on
    project completion." The weakness is what the words of the
    criterion do not show: seventeen streams of raw Deflate made by
    zlib, a generator that follows the rules as we read them, and no
    large input.
  - **Criterion 8, the campaign of ten million inputs.** "Repeats
    count." So it is met as worded. The recommendation had been the
    other way: to count only inputs with different bytes, of which
    there are 7,971,108, and to run on. The record goes on stating
    that figure.
  - **Criterion 9, the two checks on the test itself.** "Yes, met."
  - **Reading note Z3,** what `uncompress` promises for a source that
    is no stream. "Yes, confirm": the relation as it is written, with
    nothing added now. The stronger rule and the three smaller points
    stay open in the reading note.
  - **Reading note Z4,** bytes after the stream. "Yes, keep both": the
    promise of `Z_OK` for `uncompress`, and the count of bytes consumed
    for `uncompress2`, as written.
  - **Whether to report the four differences, D0001 to D0004.** "After
    the review." Nothing is sent, and the question is taken up once the
    specification has been reviewed.
  - **Whether to close.** Asked whether to close now, with the review
    carried forward and due before the next milestone's specification
    is fixed: "Yes, close now."
- **What was changed for it.**
  - **The README:** the three criteria read as met, with the day and
    the owner's words; the two reading notes as confirmed; the list of
    what was open before closing is now the milestone's open items;
    and the status says the milestone is closed.
  - **`trace/waits.toml`:** Milestone 2 is closed, so the trace check
    now fails if a sentence still waits for it. None does.
  - **`audit/numbers.toml`:** the count of criteria that were for the
    owner to say is replaced by the count of criteria met by the
    owner's word, which is three.
  - **The design, the reading notes, the four ledger entries and the
    retrospective** each say what was decided, with the day.
- **Carried forward as open.**
  - **The weakness of the fixed set,** to the completion of the
    project.
  - **Z3's open points.**
  - **Whether to report the four differences,** to after the review.
  - **The review.** The trusted reading has been read only by its
    author. The owner's review is due before the specification of the
    next milestone is fixed.
  - **The check of the mutants is outside `make full`,** and runs
    weekly.
  - **The first campaign's speed is not explained.**
- **The spikes are outside the milestone.** Closing it claims nothing
  about them.
- **Milestone 3 is proposed and adopted.** Its specification is
  [docs/design/milestone-3.md](../design/milestone-3.md). No definition
  and no proof is changed.
  - **The owner's rule.** Asking for the proposal on 2026-12-19, the
    owner said: "From this point on, if we should plan to reduce long
    term risks by seeking out the most unclear and risky steps, and
    doing them first." And that the proposal be "informed by a
    consideration of what we have done so far, what the obstacles have
    been, and what they reveal about the remaining risks and
    difficulties."
  - **What it rests on.** Three readings made for it: of the two
    retrospectives and the README's risks and open decisions; of the
    limits that each of the seventeen spikes records; and of the
    fourteen source files of zlib that are not yet done.
  - **What it says of the obstacles.** The verifier refuses constructs
    that zlib uses; what was done about them is not proven; results
    rest on things assumed; estimates were wrong in both directions;
    criteria were met as worded with the question open; the proofs are
    large for what they prove; and no one else has read the work.
  - **What it draws from them.** The least proven part of the method
    is its foundation. The work went where it was working. The claim
    needs things no step has tried.
  - **What was proposed.** Seven questions about the proof of
    `inflate`, in order: whether a proof of that size can be checked
    in pieces; what the rest of the library holds that the verifier
    refuses; whether a result can be carried back to the function zlib
    compiles; whether the decoding tables can be tied to the
    specification; the window and allocation; the fast loop; and
    termination of the code as shipped. An answer of no counts as a
    result.
- **The owner took nine decisions on it, one by one,** each put with
  the choices and a recommendation. The answers are in the owner's
  words.
  - **Whether the milestone is the seven questions, with the streaming
    model after.** "Middle course": questions 1, 2 and 3 first, then
    the streaming model, then questions 4, 5 and 6. The recommendation
    had been all seven first.
  - **Which questions are in it, and in what order.** "Yes, 1, 2, 3,
    7." Question 7, termination, is with the first three.
  - **The length of time for each.** "Yes, set them": 2, 2, 15 and 10
    days on which the question is worked on, with question 3 reported
    at the end of each of its three parts.
  - **What counts as yes for question 1.** "Yes, both": no check holds
    more than 5.5 GB, and the largest check does not grow when a case
    is added.
  - **Whether a patch to zlib's source is an acceptable answer.** "Yes,
    by kind of patch": where it is local and mechanical and leaves the
    control flow as it is. Otherwise the transformation is named as an
    assumption in the claim and the question goes back to the owner.
  - **Whether the answers enter the record.** "Yes, by kind": the
    foundation theorems and the survey do, each theorem's statement
    put to the owner to read. The rest stays in `spikes/` until read.
  - **The machine in continuous integration.** "Yes, leave and
    tighten": it stays as it is until question 1 is answered, and the
    build keeps proofs over 4 GB apart from the others where memory is
    short.
  - **Whether the rule goes into the README.** "Yes, add it": under
    "How we will work", as "The riskiest steps first". Its first
    sentence is the owner's. The two after it, on how it is applied,
    were proposed with it.
  - **Whether the file is fixed before the review of the
    specification.** "Yes, fix now." The review had been set, that
    morning, as due before the specification of the next milestone is
    fixed. It is now due before the specification of the streaming
    model is fixed. The reason given: none of the four questions is
    proven against the specification of Deflate. It was said with the
    recommendation that this loosens a date set the same day.
- **What the decisions change in the plan.** The order is now the
  foundations, then the streaming model, then the parts of the
  decoder. One consequence is recorded in the specification: the
  streaming model will be specified before any proof has needed the
  state between two calls of `inflate`.
- **The build rule is tightened, by the seventh decision.** A spike
  that holds more than 4 GB, where it was 5.5, has to be named among
  the large ones, and two more are: `lengths` and `badlengths`. Where
  memory is short the five are built one at a time. The reason is a
  run in continuous integration in which a proof of 4.6 GB finished
  one minute before the largest, of 9.7 GB, started; together they
  would have held over 14 GB of the machine's 16.
- **Limits.**
  - **The ranking of the risks is the drafter's judgement.** The record
    shows such judgements wrong more often than right.
  - **The lengths of time are guesses.**
  - **The reading of zlib's source was by a model and was not
    checked,** beyond the few facts the specification quotes.
  - **Its drafter wrote the spikes it leans on,** and recommended the
    change to the review's date while being the one who would get on
    with the work.
  - **The tightened rule has been run here, where memory is not
    short.** Its first run where memory is short will be in continuous
    integration.
- **Milestone 3 is not begun.**
