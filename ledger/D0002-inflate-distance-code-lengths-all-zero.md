# D0002: inflate accepts any number of distance code lengths that are all zero

| Field | Value |
|---|---|
| Kind | Difference between zlib and RFC 1951 that the manual does not document |
| Status | Recorded. zlib's behavior is written into the acceptance set for zlib 1.4, `zlib_1_4` in spec/format/DeflateZlib.v. Not reported upstream. |
| Found | 2026-12-02, reading `inftrees.c` beside the RFC. Seen by running zlib on 2026-12-03. |
| Release | zlib 1.4, commit `99623ef7097352da7993ba614161fd6a311e046e`, as built by default |
| File | `inftrees.c`, function `inflate_table`, lines 126 to 134 |
| Row of the table | R1b, in [docs/design/deflate-differences.md](../docs/design/deflate-differences.md) |
| Reading note | R1, in [docs/design/deflate-reading-notes.md](../docs/design/deflate-reading-notes.md) |
| Field of the reading | `is_distance_code` |

## What RFC 1951 says

Section 3.2.7:

> One distance code of zero bits means that there are no distance codes
> used at all (the data is all literals).

The sentence is about one distance code. The RFC does not say what a
block means that declares several distance codes and gives every one a
length of zero. The project reads the sentence as it is written: exactly
one length, and it is zero. That reading was decided by the project's
owner on 2026-12-02.

## What zlib does

`inflate_table` takes a set of lengths with no symbol at all, however
many lengths there are, and leaves the error for the moment a code from
it is needed:

```c
    if (max == 0) {                     /* no symbols to code at all */
        here.op = (unsigned char)64;    /* invalid code marker */
        here.bits = (unsigned char)1;
        here.val = (unsigned short)0;
        *(*table)++ = here;             /* make a table to force an error */
        *(*table)++ = here;
        *bits = 1;
        return 0;     /* no symbols, but wait for decoding to report error */
    }
```

So a dynamic block may declare from 1 to 30 distance codes, all of
length zero, as long as its data is all literals.

## What the manual says

`zlib.h` says of the format only that a deflate stream "is itself
documented in RFC 1951". It says nothing of this. The FAQ and the other
files of zlib's `doc` directory were searched for the words that name it
and say nothing either.

## Witness

`dynamic_two_distance_lengths_zero` in
tests/differential/deflate_cases.txt. Fourteen bytes:

```
05 c1 81 08 00 00 00 00 20 d6 fd 25 2e 04
```

A dynamic block that declares two distance codes, both of zero bits, and
holds the literal 97 three times.

| Decoder | Answer |
|---|---|
| zlib's `inflate`, in each of the three builds | Decoded: `61 61 61`, from all fourteen bytes |
| `puff` | Decoded, the same |
| Our decoder of the RFC's reading | Invalid |
| Our decoder of zlib's reading | Decoded, the same |

Every full build runs the case and requires these answers.

## Where it is stated

- **The definition.** `zlib_distance_code` in
  spec/format/DeflateZlib.v: a distance code of the RFC's reading, or
  `no_codes`, which is any list of lengths that are all zero.
- **Exactly how the two readings differ,** `distance_codes_differ` in
  spec/format/DeflateZlibFacts.v: zlib's reading takes a list of lengths
  as a distance code exactly when the RFC's does, or when every length
  in it is zero.
- **The witness, in the definitions.** `zlib_takes_two_zero_distances`:
  the fourteen bytes are a stream under zlib's reading.
  `rfc_has_no_two_zero_distances`: they are not a stream under the RFC's
  reading. Both are in spec/format/DeflateZlibTests.v.

## Assessment

- **zlib accepts more than the RFC as we read it.** It does not refuse
  anything the RFC allows here.
- **What it decodes is defined.** The data is the literals. A length
  code in such a block needs a distance code, there is none, and zlib
  reports a data error. The case `dynamic_no_distance_code_used` shows
  that for one distance code of zero bits.
- **Not a safety matter, as far as was seen.** The build of zlib with
  the address and undefined-behavior checkers reports nothing on the
  witness. In the campaign of 2026-12-07, 1069 inputs differed between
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
