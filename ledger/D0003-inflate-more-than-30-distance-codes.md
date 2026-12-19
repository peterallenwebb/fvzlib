# D0003: inflate rejects a dynamic block that declares more than 30 distance codes

| Field | Value |
|---|---|
| Kind | Difference between zlib and RFC 1951 that the manual does not document |
| Status | Recorded. zlib's behavior is written into the acceptance set for zlib 1.4, `zlib_1_4` in spec/format/DeflateZlib.v. Not reported upstream. |
| Found | 2026-12-02, reading `inflate.c` beside the RFC. Seen by running zlib on 2026-12-03. |
| Release | zlib 1.4, commit `99623ef7097352da7993ba614161fd6a311e046e`, as built by default |
| File | `inflate.c`, function `inflate`, lines 799 to 806 |
| Row of the table | R2, in [docs/design/deflate-differences.md](../docs/design/deflate-differences.md) |
| Reading note | R2, in [docs/design/deflate-reading-notes.md](../docs/design/deflate-reading-notes.md) |
| Field of the reading | `most_distance_codes` |

## What RFC 1951 says

Section 3.2.7 gives the field and its range:

> 5 Bits: HDIST, # of Distance codes - 1        (1 - 32)

Section 3.2.6 says of the fixed code that "distance codes 30-31 will
never actually occur in the compressed data". Section 3.3 says that a
compliant decompressor "must accept the full range of possible values
defined in the previous section".

So a dynamic block may declare 31 or 32 distance codes. This is the one
of the four differences where the RFC's text is not open: it states the
range.

## What zlib does

```c
#ifndef PKZIP_BUG_WORKAROUND
            if (state->nlen > 286 || state->ndist > 30) {
                strm->msg = (z_const char *)
                    "too many length or distance symbols";
                state->mode = BAD;
                break;
            }
#endif
```

The default configuration does not define `PKZIP_BUG_WORKAROUND`. So
zlib as built rejects a dynamic block that declares 31 or 32 distance
codes, whatever lengths it gives them. It rejects one in which codes 30
and 31 have no code at all.

For the count of literal and length codes the two agree: the RFC gives
the range as 257 to 286.

## What the manual says

`zlib.h` says of the format only that a deflate stream "is itself
documented in RFC 1951". It does not say that zlib takes fewer distance
codes than the RFC's field allows.

It does name the build option, under `zlibCompileFlags`:

> 20: PKZIP_BUG_WORKAROUND -- slightly more permissive inflate

So the manual says that a more permissive inflate can be built. It does
not say what the default refuses.

## Witness

`dynamic_31_distance_codes` and `dynamic_32_distance_codes` in
tests/differential/deflate_cases.txt. Fifteen bytes each:

```
0d de 81 00 00 00 00 80 20 d6 fc 25 3e 13 0b
0d df 81 00 00 00 00 80 20 d6 fc 25 3e 93 2c
```

In the first, only distance code 0 has a code. In the second, codes 0
and 31 have one bit each and 31 is not used. Each holds the literal 97
and then a length of 3 at distance 1.

| Decoder | Answer |
|---|---|
| zlib's `inflate`, in each of the three builds | Invalid: "too many length or distance symbols" |
| `puff` | Invalid |
| Our decoder of the RFC's reading | Decoded: `61 61 61 61` |
| Our decoder of zlib's reading | Invalid |

Every full build runs both cases and requires these answers.

## Where it is stated

- **The definition.** `most_distance_codes` is 30 in `zlib_1_4`, in
  spec/format/DeflateZlib.v, and 32 in `rfc_1951`, in
  spec/format/Deflate.v.
- **Exactly how the two readings differ,** `most_distance_codes_differ`
  in spec/format/DeflateZlibFacts.v: the two numbers.
- **The witnesses, in the definitions.** `rfc_takes_31_distance_codes`
  and `rfc_takes_32_distance_codes`: each is a stream under the RFC's
  reading. `zlib_has_no_31_distance_codes` and
  `zlib_has_no_32_distance_codes`: neither is a stream under zlib's
  reading. All four are in spec/format/DeflateZlibTests.v.

## Assessment

- **zlib accepts less than the RFC.** It refuses streams that the RFC's
  text allows. This is the only one of the four differences of that
  kind.
- **Not a safety matter.** zlib refuses a stream, with a data error.
  The build of zlib with the address and undefined-behavior checkers
  reports nothing on the witnesses. In the campaign of 2026-12-07, 1058
  inputs differed between zlib and the RFC's reading by this difference
  alone, and the checkers reported nothing on any.
- **`puff` does the same.** It has the same author. So it is not a
  second opinion against zlib here.
- **For a compressor.** One that declares 31 or 32 distance codes, which
  the RFC allows, makes streams that zlib as built by default does not
  read. We know of no compressor that does, and did not look for one.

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
