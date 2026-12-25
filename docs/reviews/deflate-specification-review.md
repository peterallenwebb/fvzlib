# Milestone 2 specification review

25 December 2026 · fvzlib `fde67a1397fa6050a3acbe255c3532c93e1e1134` · [Review list](milestone-2-specification-review-list.md) · [Account reviewed](milestone-2-specification-account.md)

## Recommendation to the owner

Keep the two raw Deflate readings. I reproduced all four differences and found no fifth difference in **which complete raw streams decode**. I found no clear RFC 1951 acceptance mismatch outside the documented choices. I found no ordinary call in the tested domain whose result `uncompress_spec` forbids. Those are bounded review results.

**Settle window semantics before fixing the streaming model.** The 13-byte example below succeeds or fails in the same zlib 1.4 build depending on where the caller pauses the output. Both existing Rocq readings accept it. The default 32 KiB interface handles it consistently.

**Read the account with the corrections in Part 2.** In particular, separate what a successful decode proves from what an error tells the caller. The current API relation permits a function to return a memory error on every input. Even after excluding memory errors, it permits a buffer error for an empty source with ample room and permits impossible lengths on errors. I would keep it as a minimum contract and require a separate, stronger claim for the streaming implementation.

For a discussion with upstream, R2 has the clearest textual basis. The 31- and 32-entry examples below use no reserved symbol. They give distance symbols 0 and 1 one bit each, then give every remaining distance symbol zero bits. I would present R1a, R1b and R4 as interoperability questions and include the selected interpretation of the RFC with each.

[Source findings](#part-1-specification-against-the-sources) · [Account corrections](#part-2-the-account-against-rocq) · [Test results](#independent-checks-and-witnesses) · [Review materials](#corrections-to-the-review-materials)

## Method and first reading

I read [RFC 1951 section 3](../../references/rfc1951.txt#L231), [RFC 1950 section 2](../../references/rfc1950.txt#L157), [the manual](../../upstream/zlib/zlib.h#L1319), [uncompr.c](../../upstream/zlib/uncompr.c#L29), [inflate.c](../../upstream/zlib/inflate.c#L499) and [inftrees.c](../../upstream/zlib/inftrees.c#L69) before opening the four specification files. I recorded these expectations before comparison.

| Source | What I would define |
|---|---|
| RFC 1951 | One or more blocks through the first final block. Low bits first for integers, high bits first for canonical codes. Include arbitrary unused bits of the final byte and no spare byte. Use full binary codes with the stated distance exceptions. Reject 284 with extra value 31. Expand one exact sequence of lengths. Carry history across blocks and allow overlapping copies. |
| RFC 1950 | A dictionary-free member with a validated two-byte header, a Deflate stream respecting the advertised history size and a big-endian checksum of the output. Distinguish an exact member from a member followed by more bytes. A dictionary variant would take a known dictionary separately. |
| Manual and wrapper | For a fitting member return its data and exact extent. For a short buffer fill the available prefix. Account for actual progress after successful initialization. Allow faults already detected to take precedence over lack of room. Distinguish allocator failure from a format result. |
| Default zlib 1.4 | Expect at most 30 declared distances, singleton end-of-block, all-zero distance lists and 284 plus 31. Expect enforcement of available history, with the separate advertised-distance check conditional on `INFLATE_STRICT`. |

I then compared the definitions, worked examples, and recorded differences before consulting the [reading notes](../design/deflate-reading-notes.md) and the guide’s second pass. I checked the account last. I read theorem statements and their auxiliary definitions with proof bodies excluded. I used neither the history nor the earlier model reviews as evidence.

## Part 1. Specification against the sources

### S1 · Unclear — the advertised window changes the streaming result

[RFC 1950 lines 261–266 and 343–354](../../references/rfc1950.txt#L261) defines CINFO in terms of the LZ77 window and requires a correct CMF. [ZlibStream.v lines 23–31, 100–106 and 145–157](../../spec/format/ZlibStream.v#L100) checks the range, then discards the size. [Deflate.v lines 268–276](../../spec/format/Deflate.v#L268) checks only available output and the distance table. This is the documented Z1 choice. I would read a distance greater than the advertised window as inconsistent with that header. The RFC gives no explicit rejection algorithm for this case.

I constructed two zlib streams. All byte strings in this review are hexadecimal.

| Encoded match | Complete source |
|---|---|
| Distance 257 | `08 99 73 1c 05 c0 00 00 00 2e d9 42 87` |
| Distance 256, control | `08 99 73 1c 05 40 ff 03 00 2e d9 42 87` |

Both advertise 256 bytes. One literal `A` followed by a length-258 copy at distance 1 produces 259 bytes. The last match adds three more. Both extracted readings and default zlib decoded both streams. Direct Rocq evaluation confirmed that both wrapper decoders consumed 13 bytes and produced 262 copies of `A` on the 257 case.

I linked a small C caller against the pristine zlib 1.4 library. Supply all input, use `Z_NO_FLUSH` and a 300-byte array. Give the first call either all 300 bytes or just 259. After `Z_OK`, leave the input and output pointers where zlib put them, set `avail_out` to the remaining 41 bytes and call again.

| `inflateInit2` window bits | First room | Distance 257 | Distance 256 |
|---|---:|---|---|
| 15 | 300 | End, 262 bytes | End, 262 bytes |
| 15 | 259 | OK, then end, 262 bytes | OK, then end, 262 bytes |
| 0 | 300 | End, 262 bytes | End, 262 bytes |
| 0 | 259 | OK, then data error, 259 bytes | OK, then end, 262 bytes |

With zero window bits the [manual](../../upstream/zlib/zlib.h#L868) requests the header size. Within one call the copy can use output already produced. Between calls [updatewindow](../../upstream/zlib/inflate.c#L266) retains only the configured history. On resumption [MATCH](../../upstream/zlib/inflate.c#L1029) reports `invalid distance too far back`. The explicit `dmax` check is conditional in [both](../../upstream/zlib/inflate.c#L1019) [paths](../../upstream/zlib/inffast.c#L156).

This is outside the current default-window claim. It is a counterexample to extending that claim to all output schedules with header-sized windows. Record the advertised limit, configured window, retained history and current call's output separately. Require schedule-independent success only under a sufficient-history condition. Keep this pair as regression cases.

### S2 · Silent choice — which distance symbols count as used

[RFC 1951 lines 713–720](../../references/rfc1951.txt#L713) speaks of one distance code being used. [Deflate.v lines 139–147 and 412–428](../../spec/format/Deflate.v#L139) tests the **assigned lengths**. It never counts distinct symbols emitted in the body. A positive length makes a symbol available even if the block never emits it.

The dynamic block `0d c1 01 09 00 00 00 80 20 ff af 2e b5 00` assigns distance symbols 0 and 1 one bit each and emits only symbol 0. One literal zero and a length-3 copy produce four zeros. Both extracted readings and zlib agree. A test requiring exactly one positive distance length whenever only one distance symbol occurs would wrongly exclude this example. I support the implemented interpretation. Add it to R1 alongside the distinction between one zero length and an all-zero list.

Likewise `full` tests available code space. It makes no optimality claim relative to the frequency of symbols actually emitted in a block. The binary-tree reading and the explicit exceptions are defensible.

### S3 · Weak — a buffer error can be permitted without any shortage

[The manual, lines 1332–1336](../../upstream/zlib/zlib.h#L1332) associates `Z_BUF_ERROR` with insufficient space and `Z_DATA_ERROR` with bad or incomplete input. [Uncompress.v lines 124–136](../../spec/api/Uncompress.v#L124) allows either for *every* source with no accepted prefix, at any capacity. The distinction matters even without defining the partial output of all malformed streams.

- Empty input, room 3, and `00 00`, room 100, both returned data error with zero output. The relation permits buffer error in each case.
- `78 20 00 00 00 01 aa` names a dictionary. zlib returns data error after consuming six bytes and writing none, even with zero room. The relation permits buffer error. Dictionary use is explicitly outside the format model and the utility entry does not specify this case.
- On `78 9c 4b 4c 04 00` with room 1, C returns buffer error and writes `61`. The relation also permits that result with `ff` or no output. The manual's fill promise has no express valid-stream proviso.

Z3 already records the broad choice. A small strengthening could require data error, barring memory failure, for an absent or invalid header and for an unsupported dictionary header. For arbitrary bad bodies, a progress relation could describe the output actually reached. Keep the ambiguity when more than one stopping condition can apply.

### S4 · Weak — length reporting loses information even on valid inputs

[The manual, lines 1324–1346](../../upstream/zlib/zlib.h#L1324) describes the lengths on exit and return without qualifying those sentences by success. [Uncompress.v lines 127–152](../../spec/api/Uncompress.v#L127) fixes neither length on any error. On a valid short-buffer call it fixes the output prefix. Both lengths could nevertheless be 999 for a ten-byte source and one byte of room.

After initialization, [uncompr.c lines 57–81](../../upstream/zlib/uncompr.c#L57) subtracts the total unused amounts. On a no-progress buffer error with no input left it returns data error. These two truncations show why reporting progress matters.

| Source | Room | C result | Written | Consumed |
|---|---:|---|---:|---:|
| `78 9c 4b 4c 04` | 1 | Data error | 1 | 5 |
| `78 9c 4b 4c 04 00` | 1 | Buffer error | 1 | 5 |
| `78 9c 4b 4c 04 00` | 2 | Data error | 2 | 6 |
| `78 9c 4b 4c 04 00 01 25 00 c3` | 1 | Buffer error | 1 | 5 |

For the last row `uncompress2_reference` reports zero consumed. On the second it gives data error and an empty buffer. Both answers satisfy the relation. The reference is a witness to satisfiability and cannot serve as a reference for error progress.

At minimum, bound both lengths by their inputs. For valid arguments and the current wrapper, require a buffer error to imply a filled destination and unconsumed input. Distinguish initialization failure before requiring an actual count on every return. The same reasoning applies to the two `_z` variants on representable inputs. The tests did not exercise lengths exceeding `uInt` or conversions between different C type widths.

### S5 · Weak — memory failure needs a separate guarantee

The manual ties `Z_MEM_ERROR` to insufficient memory. The first disjunct of `uncompress_spec` allows it unconditionally, as [mem_error_meets_spec](../../spec/api/UncompressFacts.v#L206) confirms. An implementation that never attempts decompression satisfies this contract. That is an explicit abstraction.

I used linker wrappers for `malloc` and `calloc` in the pristine static build to fail the first or second allocation during `uncompress2`. Input was the ten-byte stream for `aa` above followed by `09 09`. The initial destination was zeroed.

| Room | Allocation failed | Result | Returned destination length | Returned source length | Observed write |
|---:|---|---|---:|---:|---|
| 6 | First | Memory error | 6 | 12 | None |
| 1 | Second | Memory error | 1 | 5 | `61` |
| 1 | None | Buffer error | 1 | 5 | `61` |
| 6 | None | Success | 2 | 10 | `61 61` |

[Initialization](../../upstream/zlib/uncompr.c#L51) can leave both lengths unchanged. A later [window allocation](../../upstream/zlib/inflate.c#L1140) can fail after useful output. A blanket promise of zero progress on memory error would therefore be wrong. Require allocation failure as evidence for that result in the C or streaming contract, and state separately what follows when all requested allocations succeed.

### S6 · Strong — trailing bytes and exact input consumption

[RFC 1950 lines 242–243](../../references/rfc1950.txt#L242) puts trailing bytes outside the member. The utility entry does not explicitly require `uncompress` to accept them, or specify exactly how far an implementation can read ahead. [begins_with](../../spec/api/Uncompress.v#L65) and [uncompress2_spec](../../spec/api/Uncompress.v#L148) require the fitting first member to succeed, subject to the memory exception, and require `source_len` to equal its extent on success. The 12-byte example above demonstrates both. Keep this useful zlib-specific promise, already recorded under Z4.

### S7 · Silent choice — the destination is observed through a prefix

[Uncompress.v lines 94–101 and 124–136](../../spec/api/Uncompress.v#L94) describes `dest` as the destination on exit. There is no requirement that it have `room` elements or that every element be a byte. For example, on success with `aa` and room 6, both `[97,97]` and `[97,97,999]` satisfy the prefix condition. A *source* containing a non-byte makes the API implications vacuous. None of these abstract values need represent actual C buffers. State the representation assumptions at the boundary to the C proof and describe `dest` here as an observation of the promised prefix.

## Part 2. The account against Rocq

Line numbers below refer to the [plain-words account](milestone-2-specification-account.md). Each finding in this section has kind **account**.

| ID and location | What the account says | What the reader needs instead |
|---|---|---|
| A1 · [67–107](milestone-2-specification-account.md#L67), 309, 344–345 | The overview defines a zlib stream generally. Later it says an empty stream is no stream and a dictionary stream is no stream. | Limit the overview to the dictionary-free subset. Zero encoded bytes are impossible, while zero output is valid, for example `03 00`. An FDICT member can be valid under RFC 1950 even though neither project stream predicate accepts it. |
| A2 · [114–141](milestone-2-specification-account.md#L114), 315–317, 518–520 | All parts are relations, every other field is a number, the byte order is opposite to everything in Deflate, and every decoder and test would catch an order error. | Helpers such as `code` and `copy` are functions. The packing rule concerns numbered fields, with Huffman codes in their own order and ignored bits unrestricted. Big-endian here concerns multi-byte integers. The named implementations agree. I could not confirm the universal claim about decoders. Stored blocks and examples with no extra bits cannot detect a reversal of extra bits. |
| A3 · [160–181](milestone-2-specification-account.md#L160), [261–282](milestone-2-specification-account.md#L261) | The small code is full and there are three counts with upper limits. | Give the actual fields. Five, five and four bits encode counts minus 257, 1 and 4 respectively. Counts are 257–286, 1–32 (zlib 1–30), and 4–19. Each small-code length uses three bits. The maxima are 7 and 15 bits. Repeat symbols 16, 17 and 18 take 2, 3 and 7 extra bits. Without these constraints the description cannot distinguish some illegal headers. |
| A4 · [193–196](milestone-2-specification-account.md#L193), 284–288, [430–452](milestone-2-specification-account.md#L430) | The table says any number of zero distances and at most 30 codes per block. It calls 284 unbounded. The prose numbers the differences inconsistently. | Use R1a, R1b, R2 and R4 throughout. R1b adds all-zero lists to the other accepted alternatives. The enclosing **dynamic** header still limits them to 1–30. The fixed alphabet has 32 slots. Code 284 is bounded by `227 + 31 = 258`. C omits the separate cutoff at 257. |
| A5 · [322–333](milestone-2-specification-account.md#L322), 370–372 | The description of `zlib_header cmf flg fdict` omits the equality to its flag argument. `begins_with` describes the first `used` bytes. | Bit 5 must equal `fdict`. The dictionary identifier is a four-byte big-endian number. `used ≤ length source` is explicit because `firstn` truncates an oversized request. Otherwise an exact source could be credited with more bytes than it contains. |
| A6 · [346–347](milestone-2-specification-account.md#L346) | `zlib_stream_unique` proves a unique cut. | [The theorem](../../spec/format/ZlibDecodeFacts.v#L575) equates two **outputs** for the same complete bytes. The cut follows from a two-byte header and a four-byte trailer at the end. [begins_with_unique](../../spec/api/UncompressFacts.v#L60) gives uniqueness of both prefix extent and data for a byte source under the API reading. |
| A7 · [373–411](milestone-2-specification-account.md#L373) | The summary of `uncompress_takes_common` says a shared stream is decoded. It also says trailing bytes imply success. | [The theorem](../../spec/api/UncompressFacts.v#L514) requires genuine source bytes, a bounded common prefix, enough room, `meets2` and exclusion of memory error. Its conclusion fixes success, length, output prefix and consumed count. Suffixes preserve the same capacity and error rules. The manual references the RFCs at [zlib.h 63–65](../../upstream/zlib/zlib.h#L63) without spelling out the four choices. |
| A8 · [386–423](milestone-2-specification-account.md#L386) | The omissions list discusses the choice of error but omits the entire destination on a bad source. A short buffer is said to write back its capacity. | S3–S5 show why content and progress must be mentioned. The short-buffer length is observed on `Z_BUF_ERROR`. It is an API count, and a useful additional promise. The manual's length statements are unqualified. The restriction to success is the project's interpretation. |
| A9 · [420–421](milestone-2-specification-account.md#L420) | A null pointer returns `Z_STREAM_ERROR`. | [uncompress2_z](../../upstream/zlib/uncompr.c#L36) permits null buffers of zero length. With a null destination and room zero I got success for the empty output, buffer error for `aa`, and data error with both buffers null and both lengths zero. A null destination with room one returned stream error. [The ordinary wrapper](../../upstream/zlib/uncompr.c#L83) dereferences the length pointers before the inner check. It gives no such general guarantee for null length pointers. I did not pass invalid length pointers. |
| A10 · [443–448](milestone-2-specification-account.md#L443) | An empty table forces an error when a code is needed, and incomplete small codes are always refused. | [inftrees.c 126–147](../../upstream/zlib/inftrees.c#L126) handles zero symbols before the incomplete check. For distances the invalid marker works as described. For an empty code-length alphabet, [CODELENS](../../upstream/zlib/inflate.c#L833) reads its zero value as length zero. There can be no end code, so decoding cannot succeed. The timing and reason for rejection differ. |
| A11 · [456–490](milestone-2-specification-account.md#L456) | Agreement on every input and a specification saying something of every source. | Distinguish agreement on successful decoding, output and consumption from classification of rejected input. The example below separates them. The API promises are guarded by `all_bytes source`. The prefix-free result also requires `fits`. Arbitrary unvalidated lists of lengths have no such guarantee. |
| A12 · [495–520](milestone-2-specification-account.md#L495) | Any fifth difference would prevent a later proof from finishing. The window ranks fourth and error progress is absent. | A proof of just one implication can miss excess acceptance or excess rejection. A permissive error or memory clause can also hide a difference. Require both directions of successful decoding with explicit resource and window assumptions. Put S1 and S3–S5 alongside the four-difference check before committing to a streaming statement. |

The account calls R2 the second and R4 the third difference at lines 195–196 and 285–287. Its table lists them third and fourth, respectively. Referring to them by the reading-note identifiers avoids that ambiguity.

The detailed format and API descriptions otherwise convey the main implications correctly. In particular, the four fields compare **two mathematical definitions**. Treating one definition as an exhaustive account of C requires separate evidence.

## Independent checks and witnesses

I compared the pinned upstream source at `99623ef7097352da7993ba614161fd6a311e046e` with the pristine build copies of `inflate.c`, `inffast.c`, `inftrees.c`, `uncompr.c` and `zlib.h`. They matched byte for byte. The linked library reported version 1.4. Direct computations used the project's pinned Rocq image with the repository mounted read-only. Larger comparisons used the existing extracted decoder and pristine differential executables. These checks reproduce the results I could test, without relying on who originally ran them.

### Raw Deflate

These are independent test inputs. I checked the following seven directly in Rocq and against the pristine C build. “Reject” here means no successful decode. Output lengths are decimal.

| Test | Raw bytes | RFC reading | zlib reading | zlib 1.4 |
|---|---|---|---|---|
| R1a, end only | `05c0810800000000207feb03` | Reject | 0 | 0 |
| R1b, two zero distances | `05c1810800000000a0fda92f01` | Reject | 1 | 1 |
| R2 control, 30 | `05dd810800000000a0fda97f1101` | 1 | 1 | 1 |
| R2, 31 | `05de810800000000a0fda97f1201` | 1 | Reject | Reject |
| R2, 32 | `05df810800000000a0fda97f1301` | 1 | Reject | Reject |
| R4, 284 plus 31 | `731cf90000` | Reject | 259 | 259 |
| Missing end code | `05c0810800000000a0f7b716` | Incomplete | Incomplete | Invalid |

In the last row the block's literal alphabet contains just 0 and 1, both of length one. No extension can supply a code for 256 after the alphabet is fixed. [inflate.c 886–892](../../upstream/zlib/inflate.c#L886) rejects the header immediately. The model can exhaust input trying to read more literals. A streaming caller cannot interpret `Incomplete` as a promise that some continuation works. This difference concerns diagnostics, outside the four stream-membership differences.

**Hand check.** In `4b 4c 04 00` the first three bits in reading order are `1 10`, final and fixed. The next two groups of eight bits in that order are each `10010001`. The fixed code for 0 starts at 48, so `145 − 48 = 97`. Seven zero bits encode 256, leaving six padding bits. The result is `aa`. Changing the last byte to `80` preserves it. Changing the first to `4f` makes the block type reserved. Rocq and C agreed on all three. The two Adler sums for `aa` end at 195 and 293, giving `01 25 00 c3`.

### Header and API checks

- I tried every pair of header bytes with suffix `03 fc 00 00 00 01`. I independently computed CM, CINFO, divisibility by 31 and FDICT. Both extracted decoders and C agreed on 32 dictionary-free successes, 34 dictionary requests and 65,470 invalid headers. With FDICT the first four suffix bytes are the identifier. This exercises header recognition only.
- I built 80 candidate sources from fixed, stored and generated dynamic blocks, special headers, and ordinary compressed samples. I included every byte truncation, trailing junk, another member, single-bit changes near the front and changes in the trailer. Python zlib 1.3.1 helped generate inputs. The C comparison target was the project's pristine 1.4 build.
- Across **14,561 distinct sources**, the extracted zlib reading and C agreed on successful decoding, data and consumed extent. The model classified 368 as decoded, 9,488 as invalid, 4,661 as incomplete and 44 as needing a dictionary. I did not require identical failure diagnostics.
- I used the pristine `zlib_cases room` runner at capacities 0, 1, 2, 3, 4, 7, 16, 257, 258 and 2,048, plus the decoded length and its two neighbors where applicable, deduplicated. I checked the relation's result and required prefix, successful consumption and additional error bounds. In a separate linked C program I compared `uncompress` with `uncompress2` for all 13 prefixes of the 12-byte `aa` example at room 0 through 3. Their statuses, written lengths and written bytes agreed.

| Source class | Success | Buffer error | Data error | Total calls |
|---|---:|---:|---:|---:|
| Starts with an accepted member | 2,381 | 1,719 | 0 | 4,100 |
| No accepted prefix | 0 | 42,362 | 99,568 | 141,930 |
| Total | 2,381 | 44,081 | 99,568 | 146,030 |

Every buffer error in that run had a full destination and some input unconsumed. No ordinary call returned a memory error. S5 used separate controlled failures. The comparison used the decoder to classify prefixes and a direct check of the API conditions, without assuming that the reference function's particular error output was required.

### What I checked and found right

| Check | Result |
|---|---|
| [Byte and number order](../../spec/format/Deflate.v#L40) | `all_bytes` guards complete inputs, numeric bits go low first, Huffman codes high first. R5 and R12 match my reading. |
| [Canonical assignment](../../spec/format/Deflate.v#L77) | Zero counts are ignored. Doubling the prior start plus count, then ranking earlier equal lengths, reproduces RFC 1951 lines 422–488. I recomputed all eight codes in Rocq. |
| [Code space](../../spec/format/Deflate.v#L128) | The exponent count and independent length bounds implement fullness. The unbounded recursion of `next_code` adds no accepted overlong code. |
| [Both tables](../../spec/format/Deflate.v#L157) | A fresh script parsed each RFC row at lines 626–635 and 644–653, sorted by symbol and compared all four columns. All 29 length rows and 30 distance rows matched. Only 284 leaves a pattern unused. |
| [Length order](../../spec/format/Deflate.v#L323) | The script compared all 19 positions with RFC lines 736–737 and `inflate.c` 499–500. They match and form a permutation. Omitted lengths become zero. |
| [Stored blocks](../../spec/format/Deflate.v#L291) | The suffix alignment and pad bound enforce the next byte boundary. Empty data, nonzero padding and a stored block after an unaligned compressed block worked. A changed complement failed. |
| [Fixed codes](../../spec/format/Deflate.v#L307) | All four runs and the 32 five-bit distance slots match. Reserved symbols participate in construction and cannot emit data. |
| [Dynamic headers](../../spec/format/Deflate.v#L359) | The total and split point are exact. I tested an initial 16, repeated zero, a repeat crossing the alphabet boundary, overrun, and 286 versus 287 literal/length entries. |
| [History and overlap](../../spec/format/Deflate.v#L258) | The positive table minimum and history guard protect `copy`. I checked the RFC's XY example, cross-block references, and distance 32,768 with 32,768 versus 32,767 bytes available. |
| [Block termination](../../spec/format/Deflate.v#L461) | Type 3 has no rule. The first final block ends the chain. Fewer than eight arbitrary residual bits are allowed. |
| [R1a and R1b](../../spec/format/DeflateZlib.v#L37) | [inftrees.c 124–147](../../upstream/zlib/inftrees.c#L124) plus the end check in `inflate.c` 887 support both exceptions for successful streams. A reference needing an absent distance fails. |
| [R2](../../upstream/zlib/inflate.c#L791) | Without `PKZIP_BUG_WORKAROUND`, counts above 286 or 30 fail. The R2 cases in the table isolate the count itself. |
| [R4](../../upstream/zlib/inftrees.c#L69) | Base 227 and five extra bits give 258 in [the ordinary path](../../upstream/zlib/inflate.c#L973) and [the fast path](../../upstream/zlib/inffast.c#L119). Code 285 gives the same length. |
| [Window and wrapper](../../upstream/zlib/inflate.c#L536) | I checked both CINFO validation at 548 and the conditional check at 1020, plus the fast path, dictionary request, byte alignment and trailer comparison at 1081–1101. |
| [Checksum and dictionary](../../spec/format/ZlibStream.v#L145) | The four-byte checksum is over output, in network order. `names_dictionary` reads the ID and imposes no condition on the remaining list. |
| [API](../../spec/api/Uncompress.v#L56) | Return-code numbers, exact fit, zero room, prefix fill, suffix handling, dictionary conversion and the exhausted-input case match the observed in-scope calls. |

### The guide's supporting statements and records

I checked the statements listed in [Part B](deflate-specification-guide.md#L258), including the definitions of `fits`, `tree_for`, `common`, `meets2` and `said`.

- The four `*_exactly_all` statements are unconditional equivalences for successful whole-input decoding. The general prefix theorem has extra hypotheses.
- The prefix and tree results require the stated length conditions. A single bit assigned to one symbol is an explicit distance exception. A one-leaf tree gives a zero-bit path, while the length vector uses zero for absence.
- Uniqueness, proper prefixes, impossibility of extending an invalid source and the intersection through `common` have the stated directions. `beginning_incomplete` gives only one implication.
- The four field lemmas, the two directions of non-inclusion and the concrete [difference witnesses](../../spec/format/DeflateZlibTests.v#L130) support the comparison of the two definitions.
- Changing FLEVEL requires another valid dictionary-free header. The dictionary equivalence requires byte input.
- The reference satisfies the contract without memory error, and any memory-error result satisfies it too. Determinacy is equality of `said` for a valid prefix and non-memory outcomes. It deliberately discards both error lengths.

I checked the 11 excluded and 2 pending entries in [the Deflate trace](../../trace/deflate.toml) and 13 excluded and 11 pending entries in [the zlib trace](../../trace/zlib.toml). Their deferrals for compression and dictionaries are consistent with the stated scope. The [differences table](../design/deflate-differences.md) and [D0003](../../ledger/D0003-inflate-more-than-30-distance-codes.md) agree with the definitions and default count test. I reviewed the 14 groups of [mutation explanations](../../audit/mutants-model.toml) and the [coverage reasons](../../tests/differential/inflate_unreached.txt). The five non-byte mutations remain outside a hexadecimal byte test. I reran upstream `examples/enough.c` with `286 9 15` and `30 6 15` and got the stated maxima, 852 and 592.

The [campaign report](../../tests/campaign/report-2026-12-08.txt#L5) records ten million inputs, 7,971,108 distinct, with diagnostic disagreements recorded separately. I did not rerun the whole campaign, the mutation campaign, coverage or the proof build. I did not independently establish the historical claims about who ran which checks.

## Corrections to the review materials

| Kind | Where and why |
|---|---|
| Wrong | [Guide line 110](deflate-specification-guide.md#L110) says R1–R10. The notes also have R11 and R12, both relevant to bits on the wire. |
| Wrong | [Guide question 19](deflate-specification-guide.md#L485) repeats the cut-uniqueness claim corrected in A6. |
| Unclear | [Guide lines 339–343](deflate-specification-guide.md#L339) and account lines 462–463 should specify the scope of agreement. [The fixed cases](../../tests/differential/deflate_cases.txt#L33) allow specified diagnostic differences, as the missing-end example illustrates. |
| Wrong | [Coverage explanation at line 72](../../tests/differential/inflate_unreached.txt#L72) describes `inflate.c` 504 as rejecting no room. The guard tests a null output pointer. A non-null output pointer with zero capacity is allowed. |
| Unclear | [Review list lines 39–45 and 88–90](milestone-2-specification-review-list.md#L39) and the guide put the reading notes at slightly different points and give different instructions on recording results. Use the independent source comparison first, then notes and questions, then the account. Preserve the inputs and write a new report, as requested here. |
