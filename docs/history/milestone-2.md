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
