# D0001: inflate accepts a literal and length code whose only symbol is the end of the block

| Field | Value |
|---|---|
| Kind | Difference between zlib and RFC 1951 that the manual does not document |
| Status | Recorded. zlib's behavior is written into the acceptance set for zlib 1.4, `zlib_1_4` in spec/format/DeflateZlib.v. Not reported upstream. |
| Found | 2026-12-02, reading `inftrees.c` beside the RFC. Seen by running zlib on 2026-12-03. |
| Release | zlib 1.4, commit `99623ef7097352da7993ba614161fd6a311e046e`, as built by default |
| File | `inftrees.c`, function `inflate_table`, lines 139 to 147, and `inflate.c`, lines 887 to 892 |
| Row of the table | R1a, in [docs/design/deflate-differences.md](../docs/design/deflate-differences.md) |
| Reading note | R1, in [docs/design/deflate-reading-notes.md](../docs/design/deflate-reading-notes.md) |
| Field of the reading | `is_literal_code` |

## What RFC 1951 says

Section 3.2.1 calls the codes of the format Huffman codes, and defines a
Huffman code as an optimal prefix code. An optimal code for two or more
symbols leaves no code unused. Section 3.2.7 names one exception, and it
is for distance codes:

> If only one distance code is used, it is encoded using one bit, not zero
> bits; in this case there is a single code length of one, with one unused
> code.

The RFC says nothing of a literal and length code with a single symbol.
It does not say that such a code is invalid. The project reads the text
as literally as it can be read: a literal and length code is full,
leaving no code unused. That reading was decided by the project's owner
on 2026-12-02.

## What zlib does

`inflate_table` rejects a set of code lengths that leaves a code unused,
except when the longest code is one bit:

```c
    if (left > 0 && (type == CODES || max != 1))
        return -1;                      /* incomplete set */
```

`type` is `CODES` for the code length code only. So for the literal and
length code, as for the distance code, a single code of one bit is
taken. `inflate.c` then asks that the end of the block have a code:

```c
            if (state->lens[256] == 0) {
                strm->msg = (z_const char *)
                    "invalid code -- missing end-of-block";
```

So the one literal and length code that is not full and that zlib takes
has a single symbol, 256, with a code of one bit. A block with that code
holds nothing but its own end.

## What the manual says

`zlib.h` says of the format only that a deflate stream "is itself
documented in RFC 1951". It says nothing of this. The FAQ and the other
files of zlib's `doc` directory were searched for the words that name it
and say nothing either.

## Witness

`dynamic_end_only` in tests/differential/deflate_cases.txt. Twelve bytes:

```
05 c0 81 08 00 00 00 00 20 7f eb 03
```

A dynamic block, the last of its stream, whose literal and length code
gives one bit to symbol 256 and no code to any other.

| Decoder | Answer |
|---|---|
| zlib's `inflate`, in each of the three builds | Decoded: no data, from all twelve bytes |
| `puff` | Decoded, the same |
| Our decoder of the RFC's reading | Invalid |
| Our decoder of zlib's reading | Decoded, the same |

Every full build runs the case and requires these answers.

## Where it is stated

- **The definition.** `zlib_literal_code` in spec/format/DeflateZlib.v:
  a list of lengths that is full, or `end_only`.
- **Exactly how the two readings differ,** `literal_codes_differ` in
  spec/format/DeflateZlibFacts.v: zlib's reading takes a list of lengths
  as a literal and length code exactly when the RFC's does, or when the
  list is `end_only`.
- **The witness, in the definitions.** `zlib_takes_end_only`: the twelve
  bytes are a stream under zlib's reading, for no data.
  `rfc_has_no_end_only`: they are not a stream under the RFC's reading,
  for any data. Both are in spec/format/DeflateZlibTests.v.

## Assessment

- **zlib accepts more than the RFC as we read it.** It does not refuse
  anything the RFC allows here.
- **What it decodes is defined.** The block adds no data. As
  `inftrees.c` reads, lines 297 to 305, the unused code is marked as
  invalid, so a block that uses it gets a data error.
- **Not a safety matter, as far as was seen.** The build of zlib with
  the address and undefined-behavior checkers reports nothing on the
  witness. In the campaign of 2026-12-07, 491 inputs differed between
  zlib and the RFC's reading by this difference alone, and the checkers
  reported nothing on any.
- **`puff` does the same.** It has the same author. So it is not a
  second opinion against zlib here.
- **For another decoder.** One that follows the RFC as we read it would
  refuse a stream that zlib takes. We know of no compressor that makes
  such a block, and did not look for one.

## What is not known

- **Whether this should be reported.** Nothing has been sent to zlib's
  maintainers. On 2026-12-19 the project's owner decided that whether to
  do so is taken up after the specification has been reviewed.
- **Whether it is a fault.** This entry records a difference. It does
  not say that zlib is wrong, or that the RFC is. The reading of the RFC
  is ours: see the reading note.
- **That the list of differences is complete.** Four are known. That
  there is no fifth is evidence from the fixed set and from a campaign
  of ten million inputs, and not a proof. A proof would be about zlib's
  C, which is a later milestone.
- **The assessment below the witness is ours** and has not been
  reviewed.
