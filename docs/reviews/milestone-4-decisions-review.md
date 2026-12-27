# The collaborator's review of the owner's four decisions of Milestone 4

Given to the assistant by the owner on 2026-12-26: "Here are some
responses from our collaborator:". It answers the four things that were
open for the owner after obligations 22 and 23 went in: whether the
design's revision is the one asked for, whether a wider rule goes into
the obligations, whether the second relation is to speak of a header
alone, and the reading of the Rocq. It is of the tree at commit
`3039d5d`.

It is kept word for word but for its links. Links into the repository
are made relative. **Their line numbers are of commit `3039d5d`,** and
the files have changed since. The review came with two Rocq files, a C
program and a script. They are not in the repository, and the links to
them are made plain words. What was taken from them is in
[the response](milestone-4-decisions-review-response.md). Three of
their results are now in
[spikes/streamobligations](../../spikes/streamobligations/README.md):
`short_result` of `UncompressPattern.v`, and `not_all_written` and
`calls_buffer_error_needs_more` of `Unread.v`.

**It is a review, not an instruction.** What the assistant checked of
it, what was done with each point, and what the owner decided are in
the response.

---

# Milestone 4 owner decisions at `3039d5d`

**Fix the design and continue Step 4.** Keep 20–23. Add the short-source guarantee to the standalone relation. I would try the next-output rule below as obligation 24 in the spike. Keep exit criterion 1 open until the new cases and the owner's reading are complete. Exit criterion 2 remains met.

The new findings concern the draft contract. The pinned zlib and the existing Step 4 model agree on consumption in all four examples below.

## 1. The design

The [five requested changes](milestone-4-open-questions-review.md#L93) are present. The [loop assumptions](../../docs/design/milestone-4.md#L446), [numbered test set](../../docs/design/milestone-4.md#L887), [termination alternatives and dictionary stage](../../docs/design/milestone-4.md#L913), [exit criteria](../../docs/design/milestone-4.md#L969) and [current status](../../docs/design/milestone-4.md#L43) give the implementer enough to proceed. Fixing the design still leaves room for the draft obligations to change.

One clarification for Step 5 is worth making now. Compare two histories at [the same place](../../docs/design/milestone-4.md#L901) for the same kind, configuration and dictionary history. Distinguish future decoding observations from allocation and release events. For the latter, either require matching live allocations or check each run against its own history.

I offered the first nine bytes of the ten-byte stream of `aa` with room for two and all allocations granted. Both runs took nine and wrote `aa`. With `Z_NO_FLUSH` the window existed, with `Z_FINISH` it did not. Both ended on the same last byte with `Z_NO_FLUSH`. [inflateEnd](../../upstream/zlib/inflate.c#L1165) freed two pieces in the first run and one in the second. Keep this pair. It demonstrates why equal byte histories alone cannot imply identical cleanup. It leaves the [same-end theorem](../../docs/design/milestone-4.md#L481) intact.

## 2. The wider rule

**The implementer's rule catches the reported stall.** The offer `78 9c 03` can be completed by `00 00 00 00 01` to a stream with empty output. A continuing return with unread input would have to have written fewer than zero bytes. The proof rejects the first call.

**I would strengthen it before adoption.** The difference is visible through `uncompress2`. All rows have zero destination room, successful setup and zero output. Counts are source bytes consumed.

| Source in hex | Pinned wrapper | Step 4 first call | What survives |
|---|---|---|---|
| `78 9c` | `Z_DATA_ERROR`, 2 | 2 | Standalone relation still allows `Z_BUF_ERROR`, 0. The linked calls exclude it |
| `78 9c 03` | `Z_DATA_ERROR`, 3 | 3 | Current obligations allow `Z_BUF_ERROR`, 2. The proposed rule excludes it |
| `78 9c 4b 4c 04 00 01 25 00 c3` | `Z_BUF_ERROR`, 4 | 4 | The proposed rule still allows `Z_BUF_ERROR`, 2 |
| `78 9c 01 04 00 fb ff` | `Z_DATA_ERROR`, 7 | 7 | Even the consumed-prefix length rule below allows `Z_BUF_ERROR`, 4 |

### Which bytes determine the guarantee?

Use the cumulative input **consumed through this return**, `I = all_used (h ++ [e])`, and output `O = all_written (h ++ [e])`. The caller owns the rest of the offer and may replace it. For either stream kind, in the current scope of `meets`, the useful minimum is

```coq
(ret a = Z_OK \/ ret a = Z_BUF_ERROR) ->
used a < length (given c) ->
forall more data, whole k (I ++ more) data ->
  length O < length data
```

Include the empty continuation. Quantify over **every** valid completion. Do not require that a completion exists. A corrupt prefix may have none. Obligation 2 already says that the bytes written are a prefix of each such output. This makes that prefix strict. No extra flush or grant premise is needed. A refusal returning `Z_MEM_ERROR` is outside the two named statuses.

The third row is a complete stream of `aa`. The full offer forces two output bytes, so stopping at the header with nothing written meets the implementer's test. The two consumed bytes alone still admit an empty stream, so the minimum rule rejects that stop. Difference.admitted and separation prove this for both calls, including the current obligations, lifetime, expansion bound and wrapper relations. consumed_implies_offered establishes the implication for arbitrary calls.

The fourth row is a final stored block missing its four payload bytes. After `78 9c 01 04`, the low length byte alone already forces nonempty output in any valid completion. The minimum rule now permits stopping before finishing LEN and NLEN. zlib reads both fields, exhausts the input and the [wrapper](../../upstream/zlib/uncompr.c#L69) reports incomplete data. Residual proves the competing run, the universal length fact and an actual valid completion. This discrepancy changes the error code.

### What I would put in the spike

Try pending beside obligation 17. On a continuing return with unread input, require one of the following to hold across **all** valid completions of `I`.

1. A single byte is the next output byte in every completion.
2. In every completion the continuation has a first byte, and that byte is the next output byte.

The first case covers [a literal](../../upstream/zlib/inflate.c#L1075) and [a match](../../upstream/zlib/inflate.c#L1029) whose output is pending. The second covers [stored copying](../../upstream/zlib/inflate.c#L774). A stored byte stays in the input until it can be copied. The choice of case goes **outside** the quantifier over completions. Neither case mentions an internal mode in the trusted statement.

This implies the minimum rule. Keep that simpler fact as the client lemma. The two proofs also show why the stronger rule excludes the fourth row. Two completions have the same next input byte `00` but first output bytes `00` and `01`. There is no common next output, and the second completion does not copy the next input byte.

I would make the three premature stops rejecting examples and keep the corresponding zlib runs as positive examples. Before promotion, check the rule across all existing positive traces and the Step 4 model, including replacement of unused input, pending matches with an empty continuation and stored blocks. The rule describes what can be inferred about output. It does not determine the exact stopping byte on all inputs, and it says nothing when no completion exists. Keep exact timing in the function and differential comparison. Retain 21–23.

A useful consequence for the standalone wrapper is that on `Z_BUF_ERROR`, every valid completion of `firstn source_len source` requires more than the original capacity. buffer_needs_more proves this from the minimum rule at just the last call. It does not imply the converse. An incomplete source may have been exhausted with output pending.

## 3. The standalone header clause

**Yes.** In [own_results](../../spikes/streamobligations/Uncompress2.v#L124), after successful setup, require the following for any capacity.

```coq
length source <= 2 ->
  result = Z_DATA_ERROR /\ source_len = length source /\ dest_len = 0
```

This includes a complete plain header alone, zero or one byte, invalid pairs and dictionary pairs before the identifier. The same conclusion holds for a valid FDICT pair with only one to three identifier bytes. I would include those too, phrased directly with Layer 1's `zlib_header` and `length source < 6`. Keep the rules for invalid pairs with trailing bytes and full dictionary identifiers. A valid plain header followed by a body falls outside this short-source clause.

Apply through both `Granted` and `No_window`. Zero output rules out a window request by 7. Leave `No_state` unchanged, with both lengths preserved. short_result proves the whole generalization from today's obligations and linked calls with successful initialization. It assumes neither the wider rule nor that all memory was granted. The existing [plain_header_result](../../spikes/streamobligations/HeaderAlone.v#L29) uses `calls_strong`. Use the independent lemma when strengthening [calls_strong](../../spikes/streamobligations/UncompressPattern.v#L600) to avoid a circular dependency.

## 4. Reading the Rocq changes

**Accept 20–23 as written within the stated scope.** I found no change needed to those definitions.

- [20 and 23](../../spikes/streamobligations/InflateStream.v#L293) are guarded by the absence of an earlier final return and by the wrapped kind. The pair guarantee precedes the allocation condition. Cumulative length is sufficient because `taken` selects a prefix and 1 bounds consumption. An already consumed first byte counts once.
- [21 and 22](../../spikes/streamobligations/InflateStream.v#L338) correctly differ. A complete wrong check can be followed by unrelated bytes. A short check must account for the entire current offer and earlier consumption. The room condition includes earlier output. The grant condition applies only when a request was made. The required continuing status matters even if a partial checksum already disagrees. Obligation 9 resolves the choice, including `Z_FINISH` with progress.
- The [standalone short-check clause](../../spikes/streamobligations/Uncompress2.v#L110) and [linked proof](../../spikes/streamobligations/UncompressPattern.v#L389) agree on the result, both lengths and the written prefix. Keep the deliberate allocation-timing limit at a wrong check. The 32 KiB, three-flush, no-installed-dictionary scope remains important.

## Evidence and limits

I rebuilt the obligations spike with the existing format and API dependencies in the pinned offline toolchain. Its 9,078,137 checks passed. The two-call C comparison passed 92,160 calls and caught its planted difference. I did not rerun the full VST suite, repository-wide build or remote workflow.

- Decisions.v and Model.v compiled. All twelve printed results were closed under the global context. Model.v computes two calls at zero capacity. In the stored example `ZFull` coincides with exhausted input. The wrapper checks the remaining input count.
- probe.c ran with address and undefined-behavior sanitizers. It checked 131,586 short-source cases, 52,224 partial dictionary identifier samples, and 8,192 cases covering every plain header followed by every third byte at zero capacity.
- Instrumenting direct `inflate` calls in the spike's trials found 114,628 wrapped and 87,182 raw continuing returns with input left. Every one had no output room and stopped at a literal, positive-length match or positive-length stored copy. This count includes more call paths than the implementer's scratch test.
- Four small streams in both formats supplied known valid completions. Across first and second calls, 202,752 observations agreed on the next output byte. Of the 119,808 second-call observations, 82,944 followed a call with unread input. These are repeated observations under different schedules and offers. Finite checks support the candidate. The general implication from the executable decoder to `pending` remains to be proved.

To repeat the independent checks, run check.sh inside the pinned toolchain with the built checkout at `/fvzlib` and this folder at `/review`. Use `sh /review/check.sh`. The review files are separate from the source checkout.
