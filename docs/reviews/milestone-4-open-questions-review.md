# The collaborator's review of the four open questions of Milestone 4

Given to the assistant by the owner on 2026-12-26: "Here's the response.
Let me know what you think." It answers a short guide that the assistant
wrote that day at the owner's word, which put four points to the
collaborator: the rule for a check that is cut short, the reading of
obligations 20 and 21, the reading of the two-call contract, and
whether the design is fixed. It is of the tree at commit `a54a8af`.

It is kept word for word but for its links. Links into the repository
are made relative. **Their line numbers are of commit `a54a8af`,** and
the files have changed since. The review came with two Rocq files, a C
program and two scripts. They are not in the repository, and the links
to them are made plain words, as is one link to a file in the
assistant's scratch. What was taken from them is in
[the response](milestone-4-open-questions-review-response.md). Two of
their results are now in
[spikes/streamobligations](../../spikes/streamobligations/README.md):
`plain_header_result` of `HeaderAlone.v`, and `asks_on_bad_accepted` of
`StillAdmitted.v`.

**It is a review, not an instruction.** What the assistant checked of
it, what was done with each point, and what the owner decided are in
the response.

---

# Milestone 4 decisions at `a54a8af`

I would adopt the incomplete-checksum rule, retain 20 and 21, add one small header guarantee, and leave exit criterion 2 closed. Fix the design after the scope and exit-criterion edits below. Step 4 can continue while the owner reads the revised text.

**The new issue is visible through the public API.** With input `78 9c` and zero output room, pinned `uncompress2` returns `Z_DATA_ERROR` and reports two input bytes consumed. The draft permits `Z_BUF_ERROR` with none consumed, even if the proposed checksum rule is added. This is a gap in the draft. Both pinned zlib and the current executable model handle the header correctly.

## 1. Incomplete checksum

**Adopt obligation 22, including the status, and add its wrapper consequence to [with_memory](../../spikes/streamobligations/Uncompress2.v#L80).** Use the same non-final history and “if asked, granted” conditions as [16 and 21](../../spikes/streamobligations/InflateStream.v#L313). Restrict it to wrapped streams in the agreed configuration.

Let `A = all_used h ++ given c`. When `data_in A data after`, `length after < 4` and `length data <= length (all_written h) + room c`, require cumulative input used to equal `A`, cumulative output to equal `data`, and the return to be `Z_OK` or `Z_BUF_ERROR`. Obligation 9 selects the latter on `Z_FINISH` or no progress, and the former otherwise. Count earlier **consumption** plus the current offer. Counting earlier offers can double-count bytes the caller gives again. Use all of `A` here. Quantifying over arbitrary short prefixes of the current offer would conflict with a complete check available in the same call.

- Include zero checksum bytes and a partial value already known to disagree. [CHECK waits for 32 bits](../../upstream/zlib/inflate.c#L1081). On `78 9c 4b 04 00 80`, the correct check of `a` starts with `00`. zlib still waits. A rule about lengths alone misses premature refusal here.
- cut_check_excluded proves the proposed rule rejects [the existing run](../../spikes/streamobligations/StillAdmitted.v#L79) on its **first** call. That call takes six of the nine offered bytes `78 9c 4b 4c 04 00 01 25 00` despite having room for both letters.
- For an exact source decomposition into a plain header, complete Deflate bytes and **only** zero to three following bytes, with enough room and requests granted, require `result = Z_DATA_ERROR`, `source_len = length source`, `dest_len = length data`, and `firstn dest_len dest = data`. The wrapper converts a no-progress return with no input left into a data error. Trailer.v proves this for a completed linked run **assuming** 22. Put the conclusion into the standalone relation with the format premises. Keep the linked proof separate and extend `calls_strong`. Do not import the stream history into the standalone definition.

### Scope makes a difference

| Variation | Observation and implication |
|---|---|
| Deny the window on the nine-byte example above | With `Z_NO_FLUSH` or `Z_SYNC_FLUSH`, zlib took nine, wrote two, returned `Z_MEM_ERROR` and left both totals at zero. A retry returned the same error and moved neither pointer. With `Z_FINISH` it made no window request and returned `Z_BUF_ERROR`. Keep the allocation guard and the earlier-final guard. A false grant flag alone is irrelevant if nothing was requested. |
| `Z_BLOCK` or `Z_TREES` | Each took just the two header bytes and wrote nothing on the same input. [TYPE](../../upstream/zlib/inflate.c#L717) allows that stop. Exclude both. |
| Smaller or header-selected window | On `08 99 73 74 1a e1 00 18 00 00`, give 257 bytes of room, then 16, reoffering the remainder. After nine bytes consumed and 257 written, window bits 0 and 8 produced a distance error. With 15, zlib took the tenth byte, reached 260 output bytes and waited. A whole-buffer format predicate alone does not justify 22 for smaller windows. |
| Dictionary | [data_in](../../spikes/streamobligations/InflateStream.v#L82) explicitly requires a plain header. Before installation 18 and 20 govern a dictionary request. After installation Step 7 needs a history including the supplied dictionary and a check over the decoded output. |

**Evidence correction.** Scratch law 49 rules out an ordinary buffer error with progress, but its Boolean check permits `Z_OK` with no progress. I tested the exact return expression on the same 19,336 calls and all passed. Use that expression in the permanent trial. Law 48's 24,208 calls include 4,872 complete wrong checks. [Part three of ztrial.py](../../spikes/shortread/ztrial.py#L281) is useful independent evidence for `Z_NO_FLUSH`. It skips originals above 6,000 bytes, gives a per-call room schedule, and does not replay the three-flush C trial or exercise allocation failure. Correct the [trial's introductory comment](../../spikes/streamobligations/trials.c#L23) too. [spoiled](../../spikes/streamobligations/trials.c#L269) locates the trailer by subtracting four from the wrapped reference's consumed count. The comment still describes an independent raw decoding.

## 2. Obligations 20 and 21

**Both clauses are ready for owner reading within their stated scope. Add a separate guarantee for consumption of a complete plain header.**

[20](../../spikes/streamobligations/InflateStream.v#L297) correctly covers an impossible first byte, zero room and an empty follow-up call. For example `ff` waits and the next `ff` is decisive. After `78 bb` alone an empty offer gets `Z_BUF_ERROR`. Giving `01 02 03 04 05` then consumes four bytes, requests dictionary `0x01020304` and leaves `05`. Six is the right threshold. [dictionary_in_pieces](../../spikes/streamobligations/Headers.v) establishes the split case.

[21](../../spikes/streamobligations/InflateStream.v#L338) correctly uses a prefix of the current offer, allowing trailing bytes. zlib [drops padding at the end of Deflate](../../upstream/zlib/inflate.c#L721) before reading the four check bytes. I tested all 64 settings of the six ignored bits in a fixed block for `a`, including wrong checks followed by `ab cd`, split checks, and calls with no remaining output room. The fourth check byte was decisive. Preserve [the matching wrapper clause](../../spikes/streamobligations/Uncompress2.v#L96) and its exact consumed length.

### A trace that survives 20, 21 and proposed 22

Offer `78 9c`, no room, `Z_NO_FLUSH`, memory granted. The header is valid and has no dictionary. 20 ceases to apply at two bytes. There is no body to trigger 16, 21 or 22. A full zero-length output buffer satisfies 17. An immediate `Z_BUF_ERROR` with zero input consumed and zero output written satisfies 9. The wrapper sees input left and preserves that error.

plain_header_accepted proves the trace satisfies `lives`, the expansion bound, 22 and both `uncompress2` relations. Pinned `inflate` consumed both bytes, returned `Z_OK`, then returned `Z_BUF_ERROR` on empty input. Its wrapper reported `Z_DATA_ERROR`, input length 2, output length 0.

**Suggested clause for active wrapped calls.** If `length (all_used h ++ given c) >= 2`, then `length (all_used (h ++ [e])) >= 2`. Place this beside 18–20, independent of room, flush and allocation. It requires only the pair and leaves subsequent consumption to the other rules. Simply changing “fewer than two” to “at most two” in 20 would conflict with 19 on invalid pairs.

The extra clause excludes this trace. plain_header_result proves the correct result and both lengths for **every** bare plain header and any capacity with requests granted. The rule held on 40,464 calls crossing the two-byte boundary. The existing [C header sweep](../../spikes/streamobligations/trials.c#L335) classifies all pairs but only increments a counter for the 32 plain ones. Exercise those with zero room and retain the rejected trace.

**A deliberate limit worth recording.** On `78 9c 4b 4c 04 00 01 25 00 c4` with room for two and the next allocation set to fail, zlib reports a wrong checksum without asking for a window. asks_on_bad_accepted shows that a decoder can instead ask, be refused, and return `Z_MEM_ERROR` under all these rules. This lies outside 21's grant premise. I would keep exact request timing with the executable function as the owner decided. A stronger promise of data-error precedence would require a separate no-request guarantee for this case.

## 3. The two-call contract

**Keep exit criterion 2 closed for the five-byte input slice.** I found no missing state needed for the next call within the contract. [between](../../spikes/twocalls/Held.v#L58) carries the mode, last flag, held bytes and bit count, with the stored length determined at byte five. The [table](../../spikes/twocalls/README.md#L96) matches those formulas. Before byte five the stored length can be unspecified. At byte five a matching complement and a nonzero length put the decoder in `COPY`. This is a byte-aligned block starting with no held bits and `wsize = 0`. A later block with history or a header sharing a byte needs another invariant.

[The two applications of the contract](../../spikes/twocalls/Feed.v#L127) pass `done ++ first` and the updated input count directly to call two. The caller supplies the next buffers, reassigns the pointer and count fields, and supplies the facts about the next piece. That is the qualification to “the first postcondition gives the second precondition.” No old input storage is needed. [feed_each](../../spikes/twocalls/FeedEach.v#L95) carries the same predicate through its loop while reusing one byte of storage.

Three editorial qualifications would make this safe to quote.

- For fixed stream, state, allocator pointers, shares, `wrap` and internal total, the **tracked fields** depend on the prefix. [held.c](../../spikes/twocalls/held.c#L68) samples selected fields. A zero window size does not establish a null pointer. The proof requires no rights to earlier buffers merely because they were used before.
- [The piece contract](../../spikes/twocalls/PieceSpec.v#L27) preserves output pointer and counts and gives the room back as `data_at_`. This lets the caller recover the room. It supplies no byte-for-byte preservation guarantee about its contents. The counters are machine representations. State a no-overflow assumption for an unbounded arithmetic reading.
- “Any number of calls” in [the design](../../docs/design/milestone-4.md#L565) means at most five one-byte calls here. The contract covers representable signed flush arguments except 4 and 6. The clients use `Z_NO_FLUSH`. These are function proofs against transformed Clight, with no whole-program termination or general streaming theorem. The README's detailed limits mostly say this already. The [Makefile overview](../../spikes/twocalls/Makefile#L13) still counts four wrong callers. [The current list](../../spikes/twocalls/README.md#L240) has five.

## 4. Fixing the design

**Fix the design after a short revision. Keep Steps 4, 5 and 6 in their present order.** Agree on the plain-language scope of 22 and the header decision first. The Rocq text can remain draft until the owner has reviewed it. Four differences in refusal timing warrant keeping a runnable comparison beside each change of reader. They do not invalidate the abstract format proofs. Keep each timing example, including the valid controls, and distinguish sound refusal from agreement on the call and byte that report it.

I would make these edits before treating the plan as settled.

1. **State the loop assumptions.** [Obligation 14](../../docs/design/milestone-4.md#L404) omits the grant condition in [follows](../../spikes/streamobligations/InflateLoop.v#L35). With a valid ten-byte stream, a nine-byte first offer and a denied window, the loop can stop at `Z_MEM_ERROR`. Limit successful completion to allocated runs. Limit checksum equality to wrapped streams. Write the conditional any-input bound as `1033 × input length + 1`. The expansion bound uses cumulative histories at every prefix, since a single call can write pending output without taking input.
2. **Make the exit criteria checkable.** For [criterion 1](../../docs/design/milestone-4.md#L823), require that each known violation of an intended guarantee has a rejecting test, and list permitted differences separately. For criteria 3–4, version the cases, schedules, fields, window sizes, allocator scripts and planted differences. Define what the one-minute benchmark runs. Specify how header-selected windows apply to wrapped input. Include zero room, post-final calls and caller replacement of unread bytes.
3. **Require termination evidence.** A bound in terms of output already produced cannot by itself establish eventual stopping on arbitrary input. [Step 6](../../docs/design/milestone-4.md#L793) requires the 1,032 result while criterion 6 offers a fallback. Permit a different well-founded termination argument or an independently proved finite bound if 1,032 remains open. Require the loop to distinguish a true stop from an exhausted schedule or internal failure. For criterion 8, specify whether lengths must fit `unsigned`, as [the current linked relation](../../spikes/streamobligations/Uncompress2Calls.v#L14) assumes.
4. **Resolve the window and dictionary scope.** Step 6 calls for a conditional smaller-window theorem. [Criterion 7 and the exclusions](../../docs/design/milestone-4.md#L843) restrict the claim to 32 KiB. Keep smaller windows in the model and tests and make their theorem optional. Define equality of “place” for paired runs, including what history and allocation facts are held fixed. Step 7 needs explicit transitions for a rejected and accepted dictionary, the identifier, allocation failure, history and resumption. State when `Z_NEED_DICT` stops being final. Give the stage its own acceptance examples.
5. **Separate history from current status.** [Step 3](../../docs/design/milestone-4.md#L540) still says no proof has crossed two calls and calls it scratch work. The spike is in the tree. Step 4 has an executable partial model and no complete milestone implementation yet. Update [the old three-caller account](../../docs/design/milestone-4.md#L735) for [OneCaller.v](../../spikes/shortread/OneCaller.v#L127). Qualify [the early trial's statement about `Z_FINISH`](../../docs/design/milestone-4.md#L125) to allow errors and dictionary requests. Update the obligation lists in Step 6 and criterion 5, and replace superseded open questions after the owner decides.

## What I checked

I used the pinned offline toolchain with the source tree mounted read-only. All changes and tests were outside that checkout.

- Rebuilt the stream-obligations spike using the existing format/API dependencies. Its C trials passed 9,014,977 checks, including 1,579,236 partial-header and 4,872 whole-wrong-check observations. Recompiled scratch law 49, its deliberately wrong version and the stronger variant. The wrong version failed as expected.
- Replayed the saved wrapped checksum cases through the existing model and C driver. All 6,868 cases and 13,214 calls agreed. Additional C checks passed 2,376 valid-header schedules and 29,952 trailer schedules plus the focused examples above.
- Recompiled the two VST caller proofs and their audit against the built piece proof. Rebuilt the pristine two-call comparison with sanitizers. All 92,160 calls agreed and the planted differences were caught. I read the piece contract and proof structure, without rebuilding the underlying VST proof or running its mutation suite.
- Recompiled Trailer.v and OpenQuestions.v. All six printed results were closed under the global context. Proposed clauses occur as explicit hypotheses where used. check.sh repeats the independent proofs and C checks. I did not run the repository-wide build or the full short-read suite.
