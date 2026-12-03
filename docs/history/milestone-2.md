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
