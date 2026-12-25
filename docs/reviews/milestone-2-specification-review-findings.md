# Milestone 2 specification review findings

25 December 2026 · [Review list](milestone-2-specification-review-list.md) · [Owner’s account](milestone-2-specification-account.md)

**I recommend keeping the four raw Deflate differences and revising the account before relying on it for the streaming design.** Decide how much history a call may use, which storage the caller must supply separately, and what progress a failed call promises. I would send maintainers the 30, 31 and 32 distance-slot cases as a question about R2. R1 and R4 depend more on how one interprets the RFC.

I found **no fifth difference in raw Deflate acceptance or output** and **no forbidden outcome for the ordinary, separate-storage calls tested**. I did find a successful `uncompress2` call whose two observable lengths violate the relation if the caller shares one length variable. I also found a 14-byte input for which changing only the point where input is supplied changes success into a data error with a small window.

## Scope and independence

I reviewed `fde67a1397fa6050a3acbe255c3532c93e1e1134` with zlib 1.4 at `99623ef7097352da7993ba614161fd6a311e046e`. This is a follow-up on the same revision as the [earlier review](deflate-specification-review.md). I had already seen the account in that review. I used the notes made from the sources before the first comparison with Rocq, rechecked the four files and ran fresh tests before returning to the account. This is one reader’s work across two passes. It cannot count as a second blind reading.

My starting interpretation was an exact raw stream through the first final block, an exact wrapper with the advertised window and a separate dictionary case, and a utility that consumes the first member and reports progress after initialization. For zlib I expected the default build’s table rules and available history to control success. I compared these expectations with the definitions, then checked the choices against the [reading notes](../design/deflate-reading-notes.md). I used theorem statements and computations, without inspecting proof bodies.

## 1. The specification against its sources

### F1 · Unclear — the advertised window and the available history

[RFC 1950 section 2.2](../../references/rfc1950.txt#L261) identifies CINFO with the LZ77 window size. [Section 2.3](../../references/rfc1950.txt#L343) requires correct CMF. I would expect a stream advertising 256 bytes to be decodable with that history. The RFC gives no separate distance test. [`zlib_header`](../../spec/format/ZlibStream.v#L100) bounds CINFO, but [`zlib_stream_as`](../../spec/format/ZlibStream.v#L145) passes no window to Deflate. [`compressed`](../../spec/format/Deflate.v#L268) permits up to the available output and the table maximum of 32,768. Z1 records this choice.

| Complete zlib member in hex | Last distance | Last three bytes |
|---|---:|---|
| `089973741ae100e87f002d924308` | 256 | `BBB` |
| `089973741ae1001800002d8f4307` | 257 | `ABB` |

Both start with `A` followed by 256 copies of `B`. The second needs the one byte already lost from a 256-byte history. In Rocq, `vm_compute` on `decode_zlib` and `decode_zlib_1_4` gave 260 output bytes and 14 consumed for both, with the endings shown. Default `uncompress2` also succeeded with room 260.

I initialized a fresh `inflateInit2` stream for each trial and used `Z_NO_FLUSH`. In one sweep I supplied the first 0 through 14 input bytes with room 300. In another I supplied all the input with room 0 through 260. I then supplied the remainder and enough room to finish, preserving any unused input. Below are **all** failing first-call limits.

| Distance | `windowBits` | Input split after bytes | Output split after bytes |
|---:|---|---|---|
| 256 | 0, 8 or 15 | None | None |
| 257 | 0 or 8 | 7, 8 | 257, 258, 259 |
| 257 | 15 | None | None |

Each failure was `Z_DATA_ERROR` on resumption. Even a pause *inside* the match can matter. [Header processing](../../upstream/zlib/inflate.c#L547) selects the advertised size for zero. The direct `dmax` tests in [inflate.c](../../upstream/zlib/inflate.c#L1019) and [inffast.c](../../upstream/zlib/inffast.c#L156) depend on `INFLATE_STRICT`. Both paths still distinguish bytes in the current call from retained history.

**Recommendation.** Keep the default 32 KiB claim separate. For a portable RFC guarantee require every match to fit the advertised history. For C track the configured size, history actually retained and output this call. A theorem that changing the splits preserves success needs sufficient history and successful allocations. This is a wrapper and streaming issue outside [the stated raw scope](../../spec/format/DeflateZlib.v#L23).

### F2 · Unclear — two length results require separate storage

[The manual](../../upstream/zlib/zlib.h#L1339) adds an input count to the ordinary output count. [`uncompress2_spec`](../../spec/api/Uncompress.v#L148) requires the exact consumed extent on success. Its [scope paragraph](../../spec/api/Uncompress.v#L35) leaves C arguments and overlap to Layer 3.

Use `78 9c 4b 4c 04 00 01 25 00 c3`, a ten-byte stream for `aa`. Supply a separate ten-byte destination and initialize each length to 10. I ran both `uncompress2` and `uncompress2_z` with the appropriate length types.

| Length arguments | Result | Output | Read through `destLen` | Read through `sourceLen` |
|---|---|---|---:|---:|
| `&written` and `&used` | `Z_OK` | `aa` | 2 | 10 |
| `&n` and `&n` | `Z_OK` | `aa` | 2 | 2 |

The ordinary wrapper [writes the destination length last](../../upstream/zlib/uncompr.c#L83). The size-based form [subtracts unused amounts in place](../../upstream/zlib/uncompr.c#L72). The shared cell cannot retain both answers. This refutes an unconditional translation from C observations into the relation. **Require distinct writable length cells, separated from the buffers**, in the C theorem. The abstract relation can stay as written. I found no explicit separation clause in this manual entry.

### F3 · Weak — failure loses the lengths and sometimes all output guarantees

[The manual](../../upstream/zlib/zlib.h#L1324) describes exit lengths without restricting those sentences to success. It ties buffer error to insufficient room and promises to fill the buffer in that case. [The relations](../../spec/api/Uncompress.v#L124) leave both lengths unrestricted on every error. When there is no complete accepted prefix, they also allow either data or buffer error at **any** capacity, with **any** destination. Z2 and Z3 acknowledge the weaker reading.

I tested the F2 member, its truncations, a checksum change and a dictionary request with distinct length cells.

| Input | Room | C result | Bytes written | Consumed |
|---|---:|---|---|---:|
| Empty source | 10 | Data error | None | 0 |
| First 5 bytes | 1 | Data error | `a` | 5 |
| First 6 bytes | 1 | Buffer error | `a` | 5 |
| Whole member | 1 | Buffer error | `a` | 5 |
| Last byte changed to `c2` | 1 | Buffer error | `a` | 5 |
| Last byte changed to `c2` | 2 | Data error | `aa` | 10 |
| `78 3f 00 00 00 01 aa` | 10 | Data error | None | 6 |

The [wrapper](../../upstream/zlib/uncompr.c#L69) converts an exhausted-input buffer error to data error and converts a dictionary request to data error. A bad checksum can remain undiscovered until space is available. Room alone cannot settle error precedence.

For the six-byte prefix the relation even allows buffer error with no bytes written. For the complete member with room one it requires `a` but allows both counts to be 999. I evaluated [`uncompress2_reference`](../../spec/api/UncompressFacts.v#L137) in Rocq. It gives data error with an empty buffer on the six-byte case and buffer error with zero consumed on the complete one. Both satisfy the contract.

Require bounded counts and, after successful initialization, the actual amounts consumed and produced. For this wrapper require `Z_BUF_ERROR` to imply a full destination and some unused input. Give bad headers and unsupported dictionaries their own outcomes. For truncated input with a valid completion, a useful further obligation is that bytes already emitted agree with the beginning of every such completion. Treat that as a proposed property to prove.

### F4 · Weak — memory error can excuse every call

[`mem_error_meets_spec`](../../spec/api/UncompressFacts.v#L206) confirms that always returning memory error suffices. The manual ties that result to lack of memory. In the pristine static build I intercepted `malloc` and `calloc`, failing the indicated allocation for the F2 member with room one and a zeroed destination.

| Allocation failed | Return | Destination length | Source length | First byte |
|---|---|---:|---:|---|
| First | Memory error | 1 | 10 | `00` |
| Second | Memory error | 1 | 5 | `61` |
| Neither | Buffer error | 1 | 5 | `61` |

[Initialization failure](../../upstream/zlib/uncompr.c#L51) preserves the supplied lengths. [Window allocation](../../upstream/zlib/inflate.c#L1140) can fail after output. Tie memory error to a failed allocation in the implementation claim and derive a separate guarantee when allocation succeeds. Preserve the distinction between unchanged lengths and measured progress.

### Other choices in the definitions

| Kind and location | Comparison and consequence |
|---|---|
| Silent choice · [distance alphabet](../../spec/format/Deflate.v#L139) | [RFC 1951](../../references/rfc1951.txt#L713) speaks of one distance code being used. The file counts available codes. Raw `0dc101090000008020ffaf2eb500` assigns two one-bit distances, emits only symbol 0 and produces four zero bytes in both readings and C. Keep this interpretation and spell out “used” in R1. Fullness also imposes no optimality test against observed frequencies. |
| Strong · [prefix handling](../../spec/api/Uncompress.v#L65) | [RFC 1950](../../references/rfc1950.txt#L242) places trailing bytes outside the member. The utility entry is less explicit about accepting them. With sufficient room and no memory failure the relation requires success and the exact first extent for `uncompress2`. Appending an empty member to F2 gave `aa` and 10 consumed. Keep Z4 as a zlib-specific promise. |
| Silent choice · [destination](../../spec/api/Uncompress.v#L94) | The comment describes the buffer on exit. The formula observes a prefix. With room 10, `[97,97,999]` is permitted on F2 success. Describe the observation and impose actual buffer size, byte validity and representability in the C contract. |
| Unclear · [dictionary scope](../../spec/format/ZlibStream.v#L167) | [RFC 1950](../../references/rfc1950.txt#L360) allows dictionary use under stated conditions. The project recognizes the identifier only. `names_dictionary` even allows a non-byte tail. Keep the stated subset and carry the byte hypothesis when using the recognition theorem. |

## 2. Corrections to the account

Every row has kind **account**. The links point to the [account](milestone-2-specification-account.md). The proposed changes distinguish the definitions, what has been proved about them and what was observed in C.

| Lines | Correction and significance |
|---|---|
| [67–107](milestone-2-specification-account.md#L67), 309, 344–345 | Qualify the overview as dictionary-free. An empty encoded input cannot be a stream. Empty **output** is valid, for example raw `03 00`. Include the no-memory-error and capacity conditions wherever success is summarized. |
| [114–141](milestone-2-specification-account.md#L114), 315–317, 518–520 | The grammar uses relations alongside functions such as `code` and `copy`. Distinguish byte order, numeric field packing, Huffman bit order and ignored padding. I confirmed the extra-bit order in zlib. “Every other decoder” is unverified. A test with no extra bits or a symmetric pattern cannot detect their reversal. |
| [160–181](milestone-2-specification-account.md#L160), 261–282 | Give the bounds in [`dynamic_header`](../../spec/format/Deflate.v#L412). Fields of 5, 5 and 4 bits give counts after adding 257, 1 and 4. The ranges are 257–286, 1–32 (1–30 for zlib), and 4–19. Small-code lengths use 3 bits. Code lengths are limited to 7 bits for the small code and 15 for the other two. Symbols 16, 17 and 18 take 2, 3 and 7 extra bits. These conditions exclude otherwise plausible headers. |
| [193–196](milestone-2-specification-account.md#L193), 284–288, 430–452 | Use R1a, R1b, R2 and R4 throughout. The ordinals for R2 and R4 disagree with the table. R1b adds all-zero vectors within the **dynamic** count bound. Fixed distances still have 32 slots. The five bits on 284 cap it at 258. C skips the separate 257 cutoff. |
| [235–238](milestone-2-specification-account.md#L235) | Reserve **distance symbols** 30 and 31. Actual distances 30 and 31 are valid. [Symbol 9](../../spec/format/Deflate.v#L174) has base 25. After literals 0 through 31 I encoded two length-three copies using extras 5 and 6. By hand they start at indices `32 − 30 = 2` and `35 − 31 = 4`. C and both Rocq readings produced the suffix `02 03 04 04 05 06`. |
| [322–333](milestone-2-specification-account.md#L322), 370–372 | Add that FLG bit 5 must equal the `fdict` argument. DICTID is big-endian. Include `used ≤ length source` in `begins_with`. Without it `firstn` would allow an oversized count on an exact member. |
| [337–358](milestone-2-specification-account.md#L337) | Qualify the window claim by initialization and retained history as in F1. [`zlib_stream_unique`](../../spec/format/ZlibDecodeFacts.v#L575) equates **outputs**. The complete member’s boundaries follow from the fixed two-byte header and final four bytes. [`begins_with_unique`](../../spec/api/UncompressFacts.v#L60) gives extent and data uniqueness for a byte source under the API reading. |
| [373–411](milestone-2-specification-account.md#L373) | Add that no destination content is guaranteed when no stream starts the source. [`uncompress_takes_common`](../../spec/api/UncompressFacts.v#L514) needs a byte source, a bounded common prefix, enough room, `meets2` and exclusion of memory error. Trailing bytes do not remove the capacity or memory conditions. With zero room, success requires empty output. |
| [413–423](milestone-2-specification-account.md#L413) | The blanket null-pointer claim is false. [`uncompress2_z`](../../upstream/zlib/uncompr.c#L36) permits null buffers of size zero. With null destination and zero room I observed success for empty output and buffer error for `aa`. Both buffers null with zero lengths gave data error. The ordinary wrapper reads length pointers before the inner checks. Also state the separate-cell assumption in F2. |
| [443–448](milestone-2-specification-account.md#L443) | [The empty-table branch](../../upstream/zlib/inftrees.c#L126) precedes the incomplete-code rejection. The distance marker is invalid when used. For an empty code-length alphabet, [`CODELENS`](../../upstream/zlib/inflate.c#L833) instead uses the marker’s zero value. With enough bits C rejected my all-zero lengths for missing symbol 256. This affects when and why it fails. |
| [456–491](milestone-2-specification-account.md#L456) | Limit agreement to success, output and extent. For raw `05c0810800000000a0f7b716` both decoders said incomplete and C said invalid. The already specified literal alphabet in that dynamic block lacks 256, so no continuation works. `prefix_free` requires `fits`. The utility guarantees require a byte source. The four field results compare two mathematical readings. They cannot establish exhaustiveness for C. |
| [495–520](milestone-2-specification-account.md#L495) | Move F1 ahead of the streaming decision and add F2–F4. A one-way proof can miss an acceptance discrepancy. Unconditional memory error can hide failure on a valid stream. Request both directions for success under explicit window, storage and resource assumptions. |

## 3. Checks that passed and limits of the evidence

I ran the existing pristine C and extracted decoder executables, linked temporary C drivers with the pristine static library, and repeated selected cases directly in Rocq. The C library reported 1.4. The C drivers and Rocq ran offline with the checkout mounted read-only.

| Check | Result |
|---|---|
| [Canonical codes](../../spec/format/Deflate.v#L77) | Ignoring zero lengths, doubling the previous start plus count, and ranking earlier equal lengths reproduce the RFC algorithm. Length bounds protect the space calculation. |
| [Stored and fixed blocks](../../spec/format/Deflate.v#L291) | Alignment follows from whole-byte input, fewer than eight skipped bits and a byte-aligned suffix. Nonzero padding passed. A bad complement, type 3 and emitted reserved symbols failed. |
| [Dynamic blocks](../../spec/format/Deflate.v#L359) | Repeats require the specified prior value where applicable and may cross the split. The total is exact. Omitted small-code lengths become zero. A completed compressed block necessarily has an end code. |
| [History](../../spec/format/Deflate.v#L212) | Positive distances and the history guard protect the copy. Overlap after `XY` produced `XYXYXYX`. A reference across blocks worked. A reference before the start failed. |
| [Termination](../../spec/format/Deflate.v#L461) | The first final block ends the stream. All 64 high-bit patterns in the final byte of `4b 4c 04 00`, wrapped with the correct checksum and a trailing byte, yielded `aa` and 10 consumed. |
| [Tables](../../spec/format/Deflate.v#L157) | A fresh script parsed [RFC lines 626–653](../../references/rfc1951.txt#L626), sorted by symbol and checked every column of 29 length and 30 distance rows. All matched. The C bases and widths also matched. |
| [Permutation](../../spec/format/Deflate.v#L323) | The same check matched all 19 positions against [RFC lines 736–737](../../references/rfc1951.txt#L736) and [inflate.c 499–500](../../upstream/zlib/inflate.c#L499). |
| R1a and R1b | [inftrees.c 124–147](../../upstream/zlib/inftrees.c#L124) and [inflate.c 887](../../upstream/zlib/inflate.c#L887) support the one-bit end-only and empty-distance cases. Raw `05c0810800000000207feb03` and `05c1810800000000a0fda92f01` decoded only in the zlib reading and C. |
| R2 | [inflate.c 791–806](../../upstream/zlib/inflate.c#L791) caps the counts at 286 and 30 by default. Raw `05de810800000000a0fda97f1201` declares 31, with the extra slot unused. Only the RFC reading succeeded. The 30-slot control passed everywhere. The 32-slot case followed 31. |
| R4 | [inftrees.c 69–74](../../upstream/zlib/inftrees.c#L69), [ordinary](../../upstream/zlib/inflate.c#L973) and [fast](../../upstream/zlib/inffast.c#L119) addition agree. I made 257 fixed blocks, each with one `A`, a different length symbol and extra-bit combination, and distance one. Only `284 + extra 31` (`731cf90000`) separated the readings. C and the zlib reading produced 259 bytes. |
| Wrapper | I rechecked [CINFO](../../upstream/zlib/inflate.c#L548), [strict distance checking](../../upstream/zlib/inflate.c#L1020), [DICTID](../../upstream/zlib/inflate.c#L702) and [Adler-32](../../upstream/zlib/inflate.c#L1081). With suffix `03fc00000001`, all 65,536 headers matched the independent field check, C and both extracted readings. There were 32 successes, 34 dictionary requests and 65,470 rejections. |
| [Utility](../../upstream/zlib/uncompr.c#L29) | I checked the return numbers, initialization, refill loop, remaining-length arithmetic, error conversions and forwarding wrappers. Exact fit, zero room, suffixes, dictionaries and truncation behaved as allowed with separate storage. |

### How much the API test covers

I used 20 inputs including both F1 members, the distance-symbol control, empty output, F2, corrupt checksum, junk and concatenated suffixes, two dictionary headers with different FCHECK values, malformed headers and bodies, and the dynamic and length cases above. Every byte prefix including the whole input gave 311 prefix occurrences, 219 distinct byte strings. I tried every capacity from 0 through 261.

| Extracted zlib reading | Success | Buffer error | Data error |
|---|---:|---:|---:|
| Starts with a complete member | 4,657 | 845 | 0 |
| No complete member at the start | 0 | 4,957 | 71,023 |

For all **81,482** combinations the four C entry points agreed on status, written length and produced bytes. Both `uncompress2` forms reported the same input counts. I checked the allowed results, required output prefixes and successful consumption against the extracted zlib reading. All 5,802 buffer errors filled the destination and left input unused. These bounded tests do not establish the result for lengths beyond `uInt` or across ABIs.

<details>
<summary>Reproduce the 81,482 comparisons from these 20 inputs</summary>

Use the hex below as bytes. For each row of length `n`, take the first `k` bytes for every `k` from 0 to `n`. For each capacity use a fresh destination and separate length variables initialized to the capacity and `k`. Keep repeated prefixes. Count each combination once across the four entry points.

| Case | Source bytes |
|---|---|
| R4 | `789c731cf9000067f841c4` |
| 256-byte match distance | `089973741ae100e87f002d924308` |
| 257-byte match distance | `089973741ae1001800002d8f4307` |
| Distances 30 and 31 | `789c6360646266616563e7e0e4e2e6e1e5e31710141216111513979094929691959307ca02a501215d0209` |
| Empty output | `789c030000000001` |
| Two literals | `789c4b4c0400012500c3` |
| Wrong checksum | `789c4b4c0400012500c2` |
| Trailing bytes | `789c4b4c0400012500c30909` |
| Concatenated members | `789c4b4c0400012500c3789c030000000001` |
| Dictionary, FCHECK 0 | `782000000001aa` |
| Dictionary, FCHECK 31 | `783f00000001aa` |
| Bad header | `0000` |
| Reserved block type | `789c4f4c040000000001` |
| Insufficient history | `789c7304420000000001` |
| R1a | `789c05c0810800000000207feb0300000001` |
| R1b | `789c05c1810800000000a0fda92f0100010001` |
| R2, 30 slots | `789c05dd810800000000a0fda97f110100010001` |
| R2, 31 slots | `789c05de810800000000a0fda97f120100010001` |
| R2, 32 slots | `789c05df810800000000a0fda97f130100010001` |
| Missing end code | `789c05c0810800000000a0f7b71600000001` |

</details>

### Supporting statements, records and review materials

- [Part B](deflate-specification-guide.md#L258) checks out with the qualifications above. The four whole-input equivalences have no residual assumptions. The tree converse needs the length bound and exact alphabet. A one-leaf tree uses a zero-bit path, while length zero means absence here. `common` captures the intersection. `Incomplete` need not mean extendible. Determinacy compares [`said`](../../spec/api/UncompressFacts.v#L352), which drops error counts.
- The [Deflate trace](../../trace/deflate.toml), [zlib trace](../../trace/zlib.toml), [difference table](../design/deflate-differences.md) and [D0003](../../ledger/D0003-inflate-more-than-30-distance-codes.md) support the stated exclusions and count choice. The earlier pass checked the deferred entries, [mutation reasons](../../audit/mutants-model.toml) and coverage explanations. The [campaign report](../../tests/campaign/report-2026-12-08.txt#L5) records ten million trials, 7,971,108 distinct inputs. I did not rerun the campaigns, coverage or full proof build, or verify historical claims about who ran the checks.
- **Wrong.** [Guide line 110](deflate-specification-guide.md#L110) stops at R10. Include R11 and R12. Questions 7 and 19 repeat the symbol and uniqueness errors above. Question 15 omits the available-output bound. [Coverage line 72](../../tests/differential/inflate_unreached.txt#L72) calls [inflate.c 504](../../upstream/zlib/inflate.c#L502) a no-room guard. It tests a null output pointer. Zero room with a valid pointer is allowed.
- **Unclear.** [Guide lines 339–343](deflate-specification-guide.md#L339) should qualify agreement as the [fixed tests](../../tests/differential/deflate_cases.txt#L33) do. The [list](milestone-2-specification-review-list.md#L39) places reading notes both inside and after task 1. Specify the source comparison first, then notes and questions, then the account. The closing instruction to leave files unchanged conflicts with the guide’s named report. I preserved the existing files and saved these findings separately as requested.
