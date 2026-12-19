# D0004: inflate accepts length code 284 with all five extra bits set, as length 258

| Field | Value |
|---|---|
| Kind | Difference between zlib and RFC 1951 that the manual does not document |
| Status | Recorded. zlib's behavior is written into the acceptance set for zlib 1.4, `zlib_1_4` in spec/format/DeflateZlib.v. Not reported upstream. |
| Found | 2026-12-02, reading `inftrees.c` beside the RFC. Seen by running zlib on 2026-12-03. |
| Release | zlib 1.4, commit `99623ef7097352da7993ba614161fd6a311e046e`, as built by default |
| File | `inftrees.c`, function `inflate_table`, the tables `lbase` and `lext`, lines 69 to 74 |
| Row of the table | R4, in [docs/design/deflate-differences.md](../docs/design/deflate-differences.md) |
| Reading note | R4, in [docs/design/deflate-reading-notes.md](../docs/design/deflate-reading-notes.md) |
| Field of the reading | `length_values` |

## What RFC 1951 says

The table of section 3.2.5 gives code 284 five extra bits and the lengths
227 to 257, and gives length 258 to code 285 with no extra bits:

```
                 Extra               Extra               Extra
            Code Bits Length(s) Code Bits Lengths   Code Bits Length(s)
            ---- ---- ------     ---- ---- -------   ---- ---- -------
             264   0    10       274   3   43-50     284   5  227-257
             265   1  11,12      275   3   51-58     285   0    258
```

Those are the head of the table and two of its rows.

Five bits have 32 values, and 227 to 257 is 31 lengths. The RFC does
not say whether code 284 with extra bits 11111 is valid. The project
follows the table: code 284 stands for 227 to 257 only. That reading was
decided by the project's owner on 2026-12-02. It is the only row of
either table that does not use every value of its extra bits, which a
test in spec/format/DeflateTests.v computes.

## What zlib does

The tables give code 284 the base 227 and five extra bits. The base
and the extra bits are added, and nothing checks the sum:

```c
    static const unsigned short lbase[31] = { /* Length codes 257..285 base */
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
        35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258, 0, 0};
```

So code 284 with all five extra bits set is taken, and stands for length
227 + 31 = 258. Under zlib's reading length 258 can be written in two
ways.

## What the manual says

`zlib.h` says of the format only that a deflate stream "is itself
documented in RFC 1951". It says nothing of this. The FAQ and the other
files of zlib's `doc` directory were searched for the words that name it
and say nothing either.

## Witness

`length_284_all_bits` in tests/differential/deflate_cases.txt. Five
bytes:

```
4b 1c f9 00 00
```

A block of the fixed codes: the literal 97, then length code 284 with
extra bits 11111 at distance 1.

| Decoder | Answer |
|---|---|
| zlib's `inflate`, in each of the three builds | Decoded: the byte 61, 259 times, from all five bytes |
| `puff` | Decoded, the same |
| Our decoder of the RFC's reading | Invalid |
| Our decoder of zlib's reading | Decoded, the same |

Every full build runs the case and requires these answers.

## Where it is stated

- **The definition.** `zlib_length_table` in spec/format/DeflateZlib.v:
  the RFC's table with the last length of row 284 changed to 258.
- **Exactly how the two readings differ,** `length_values_differ` in
  spec/format/DeflateZlibFacts.v: zlib's table gives a symbol and its
  extra bits a value exactly when the RFC's table does, or when the
  symbol is 284, the extra bits are 31 written in five bits, and the
  value is 258.
- **The witness, in the definitions.** `zlib_takes_284_for_258`: the
  five bytes are a stream under zlib's reading. `rfc_has_no_284_for_258`:
  they are not a stream under the RFC's reading. Both are in
  spec/format/DeflateZlibTests.v.

## Assessment

- **zlib accepts more than the RFC as we read it.** It does not refuse
  anything the RFC allows here.
- **What it decodes is defined.** The length is 258, which is the
  longest length the format has, so no bound on a length is passed.
- **A stream still stands for one piece of data.** Two codes for one
  length do not change that: `zlib_deflate_unique` in
  spec/format/DeflateStreamFacts.v.
- **Not a safety matter, as far as was seen.** The build of zlib with
  the address and undefined-behavior checkers reports nothing on the
  witness. In the campaign of 2026-12-07, 1341 inputs differed between
  zlib and the RFC's reading by this difference alone, and the checkers
  reported nothing on any.
- **`puff` does the same.** It has the same author. So it is not a
  second opinion against zlib here.
- **For another decoder.** One that follows the table would refuse a
  stream that zlib takes. We know of no compressor that writes length
  258 this way, and did not look for one.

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
