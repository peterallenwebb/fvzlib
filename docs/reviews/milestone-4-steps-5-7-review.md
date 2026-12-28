# The collaborator's review of steps 5 and 7

Given to the assistant by the owner on 2026-12-28: "Please address the
following review issues provided by our collaborator, and unless you
have serious objections, take the recommendations as my own
decisions:". It is of two branches, neither merged then: step 5,
`milestone-4-step-5`, one commit, `a859d81`, above `19142ce`; and step
7, `milestone-4-step-7`, nine commits above that, to `1750b2d`.

It is kept word for word but for its links. **Each link is made plain
words: the path from the repository's top, and the line.** The line
numbers are of commit `1750b2d`, and the files have changed since. The
guide it names, under `build/scratch`, was scratch and is not in the
repository. The review came with three Rocq files, three Python
scripts and six shell scripts. They are not in the repository, and are
named here as "the review's". What the owner was given with it is
after it.

[What stands, and what was done](milestone-4-steps-5-7-review-response.md)
is the assistant's account.

## The review

I reviewed `19142ce..a859d81` and the nine commits from there through `1750b2d`, following the review guide (`build/scratch/night-review/GUIDE.md`). The second branch includes the first.

| Decision | Recommendation |
|---|---|
| Step 5, `a859d81` | Merge as an exploration. Accept criteria 3 and 4 for set 1 under the design's existing fixed-input benchmark. Clarify the timing population and the scope of the “same place” experiment. |
| Step 7, `1750b2d` | Correct the tests and add the one-window bound before merging. Keep the phase structure and the stored-block proof technique. Keep the relations in the spike. |
| Output held back | Reopen the common obligations for a new per-call guarantee. Include raw and wrapped data with and without dictionaries. Keep criterion 1 open. |
| Draining with `Z_FINISH` | Require it. The relevant proofs already establish the needed implication. |
| Raw dictionaries | Keep the first data guarantee to one dictionary before the first inflate. Preserve the lifetime and basic call guarantees outside that scope. Leave criterion 9 open. |

## 1. What output must have been delivered?

**The caller can observe a broken promise on the first return.** After a compressor's sync flush, the receiver can be waiting for the message before it sends the next one. Consuming all the bytes and delivering nothing with ample room defeats that use. Future loop termination cannot repair that return. The pinned manual (`upstream/zlib/zlib.h`, line 483) describes this implementation as flushing as much output as possible.

The plain proof (`spikes/dictionary/KeptBackPlain.v`, line 43) covers the original call and one empty retry. The wrapped (`spikes/dictionary/DKeptBack.v`, line 468) and raw (`spikes/dictionary/DKeptBackRaw.v`, line 281) dictionary theorems quantify over arbitrarily many identical empty retries. That distinction matters when reporting what was proven. One bad first call suffices for the decision. Obligation 13 needs all the data in hand, 17 allows using the entire offer, and 24 requires unread input.

### Proposed common rule

For a supported, live call returning `Z_OK` or `Z_BUF_ERROR`, take the cumulative Deflate bytes actually used through the return. Exclude the wrapper header and dictionary ID. Start with the accepted history. For **each complete initial sequence of blocks** in those bits, let `D` be the data produced through its last block, excluding the dictionary. Let `O` be all the output so far, including this call.

1. The shorter of `D` and `O` must be a prefix of the longer.
2. Either `length D <= length O` or this call filled its entire output room.

Apply this to all three supported flush values and re-evaluate on every continuing call, including ones with no new input. Preserve the existing terminal and allocation rules. A compressor flush is a useful test boundary. The decompressor's flush flag and a byte pattern in the input are both unsuitable for identifying that boundary.

Blocks.v (the review's `Blocks.v`, line 13) gives a checked draft. It reuses block_body (`spec/format/Deflate.v`, line 442), passes residual bits between blocks, and crosses a boundary only when the previous block had `BFINAL = 0`. It needs no invented suffix or marker search. I proved that the rule rejects all three recorded examples at the first call. I also reran both shorter-wording tests (`spikes/dictionary/wordings.py`, line 100). Keep them. The second test checks 256 next bytes with a particular continuation. Its universal claim about every possible completion remains a proof task.

**The full-room alternative matters.** Raw `9a 30 71 d2 e4 29 53 01` is a complete nonfinal block (the review's `Blocks.v`, line 89) producing six bytes. With room five, the pinned decoder and model consume all eight bytes and emit five. An empty `Z_FINISH` call with one byte of room emits the sixth and returns `Z_BUF_ERROR`. This is a useful positive test because the flush-marker trial never exercised the branch where the room filled first.

### A further gap in the proposal

**A partially received stored block can still lose visible output.** Give `78 9c 01 04 00 fb ff 77 78` with room 64. The stored block declares four payload bytes, of which `wx` has arrived.

| Behavior | First inflate | After an empty retry, uncompress2 |
|---|---|---|
| Pinned zlib and extracted model | Uses 9, writes `wx` | `Z_DATA_ERROR`, source length 9, destination length 2 |
| Trace admitted by the drafts | Uses 9, writes nothing | `Z_DATA_ERROR`, source length 9, destination length 0 |

Partial.v (the review's `Partial.v`, line 25) proves the trace meets the current plain obligations, the lifetime and expansion conditions, both wrapper relations, and the proposed completed-block rule. No block has finished. This is a difference in the permitted output length with ample room. The executable and C agree.

I would add the small stored-block clause (the review's `Partial.v`, line 114) covering payload bytes already used after a complete, consistent LEN/NLEN. It excludes this trace. For compressed blocks I would initially guarantee completed blocks and list partial compressed items as an explicit limit. If the target is every immediately decodable item, the next step is a relation for complete literals and length/distance pairs with all required bits present. A byte forced only by validity of future bits can legitimately wait.

These are proofs about examples. **Conformance of the function to the proposed block clauses remains open.** Try them in the spike before changing trusted format text. Add cases ending inside the last consumed byte, several blocks per call, incomplete next headers, an empty retry, and a malformed next block. Keep the promise on a call returning a data error a separate decision.

### The flush trial needs correction

In held.py (`spikes/dictionary/held.py`, line 79), the schedules start at `head` even for a wrapped stream without a dictionary. No preceding call has consumed those two bytes. I measured 1,890 of 15,120 intended boundaries two bytes early in the direct, exact-room and half schedules. Correcting the first offers, including the small-room schedules, changed 690 scripts. All 15,120 targeted boundaries then landed exactly. The original 214,065 checks became **217,575 checks with zero failures**. These are repeated predicates over flush boundaries, with several possible per call.

held.check (`spikes/dictionary/held.py`, line 135) also breaks on `Z_STREAM_END` before checking that the stream really ended. I made the first flush report end and it passed. Require the expected row name and count, operation kinds, consumed position, sum of output lengths, and complete expected data at the first end. Check that the final offer actually finishes these valid streams. The replay and negative tests (the review's `trials.py`) are included.

## 2. Dictionary drafts and proof coverage

**Keep the five wrapped phases.** next (`spikes/dictionary/DObligations.v`, line 84) distinguishes waiting for a dictionary from accepting one or more before the next inflate. Each accepted setter must independently match the requested ID. Its history is appended in acceptance order. An incorrect ID preserves the prior acceptance. The rules (`spikes/dictionary/DObligations.v`, line 232) distinguish a refused allocation from a wrong dictionary. This captures the pinned behavior. D7's abstract phase remaining unchanged does not by itself prove identical future observations for every implementation of an underdetermined relation. Keep an executable state-preservation lemma for refused setters.

**Keep the raw data promise narrow.** The manual (`upstream/zlib/zlib.h`, line 918) permits a raw setter at any time. Promise decoding with one initial dictionary first. For a later extension, start with a proved block boundary with no pending literal, match or deferred distance. Append the dictionary to reachable history, truncate appropriately, and keep it out of emitted data and totals. An empty input buffer or byte alignment alone cannot identify a block boundary. For now make the unsupported cases explicit. RFree (`spikes/dictionary/DRawObligations.v`, line 82) currently drops every subsequent call rule, including bounds, status and resource behavior. Preserve basic bounds, accounting and terminal behavior independently of the data theorem. A successful setter after a memory error cannot revive the decoder.

**The proof technique is sound for its purpose.** after_as_block (`spikes/dictionary/DAsBlocks.v`, line 135) embeds history as preceding nonfinal stored blocks. This lets the proof use the original Deflate lemmas. The public data_after (`spikes/dictionary/DStream.v`, line 42) cleanly separates compressed data from arbitrary trailing bytes. The synthetic blocks must remain outside caller-visible input, output, checksum, allocation and progress accounting. Keep the byte and history theorems (`spikes/dictionary/DBytes.v`, line 262). Require byte-valued history at the trusted boundary. A whole dictionary contributes to its ID even when only its suffix affects the data.

The wrapped (`spikes/dictionary/DMeets.v`, line 1162) and raw (`spikes/dictionary/DRawMeets.v`, line 459) conformance proofs are about successful `druns` derivations. The wrapped inflate (`spikes/dictionary/DMeets.v`, line 1262) and setter (`spikes/dictionary/DMeets.v`, line 1316) existence results make that meaningful. Raw existence covers the first setter (`spikes/dictionary/DRawMeets.v`, line 488) and byte calls before RFree (`spikes/dictionary/DRawMeets.v`, line 518). This leaves raw mid-stream partiality and a caller-loop bound open. The stored-block reduction does not fill those gaps.

### The two reader concerns

**The lifetime gap is real and reproducible.** lives_with (`spikes/dictionary/DLife.v`, line 65) counts the recorded grants. After a genuine first setter and a genuine raw call through a sync flush, a second setter may claim another successful grant. The relation then requires two window releases. I proved this trace is accepted and impossible for the executable (the review's `Findings.v`, line 24). In the matching C run the second setter made no request and cleanup returned one window and one state.

Keep the common lifetime accounting with separate wrapped and raw predicates. Add `windows_granted (ddone l) <= 1` in the initialized branch, even after leaving the supported data scope. one_window_at_most (`spikes/dictionary/DLifeMeets.v`, line 93) already pays for it. A failed request followed by a successful raw retry must remain possible. Keep release order in the exact model and test. I would promise counts to callers unless order is independently required. Preserve the existing projection to lives for no setters and add the reverse direction on supported traces if equivalence is claimed.

**Setter effects are unobservable in the event type.** Gave (`spikes/dictionary/DObligations.v`, line 45) records a dictionary, grant policy, result and request bit. A setter that temporarily changes `adler`, moves an output pointer or overwrites bytes can project to the same event. The manual (`upstream/zlib/zlib.h`, line 932) says decompression waits for a later inflate. Add an explicit before/after contract for public cursors, available counts, totals, checksum and output contents. Use a richer trace if these guarantees must be read directly from the trace. I proved preservation of both totals and dadler (the review's `Findings.v`, line 50) for any modeled setter that returns an answer. I also instrumented the C driver (the review's `drain.py`) with live buffers and sentinels around setters. The checks passed across the `after.py` campaign. Buffer ownership and contents still need their own contract.

### Draining and tests

**Extend obligation 13 to `Z_FINISH` in all four settings.** Require some output with positive room when the complete data is already consumed and outstanding, under the current live-call and memory assumptions. Keep the return-code distinction. I compiled the strengthened plain call lemmas (the review's `plain.sh`) and both strengthened dictionary conformance proofs (the review's `finish.sh`) in temporary copies. All four closed. The rerun added 70 qualifying finish calls in each dictionary format. That is encouraging evidence for a small change. It does not cover withholding before the full data is consumed.

The negative probes (the review's `trials.py`) exposed additional test gaps.

- after.py (`spikes/dictionary/after.py`, line 249) let a wrong successful-setter checksum and an extra trailing output byte pass the combined checks. The denial-only schedule also accepted a changed setter result and an allocation after failure. Check incoming phase and expected allocation before branching on the observed result. Require exact byte counts. The unread check (`spikes/dictionary/after.py`, line 420) samples three next bytes in its stored path. On its other path, `(not right) or ...` counts a success automatically for a wrong trailer even when the used prefix is still valid. Use the known data until the changed trailer and count exemptions separately.
- life.py (`spikes/dictionary/life.py`, line 135) accepted a missing inflate answer when the recorded grants still balanced. Require one tag-matched answer per scheduled operation before counting requests.
- Add negative runs for the second grant after real output, silence on the first flush, the partial stored block, and positive-room finish draining. Keep the two hand-built counterexamples as positive tests for waiting on missing bits.

## 3. Step 5 and the numbered set

**Accept criteria 3 and 4 with the benchmark population named.** The design (`docs/design/milestone-4.md`, line 1073) ties the minute to the project's fixed inputs. The numbered set (`spikes/callbycall/SET.json`) is a larger, different collection. In my check (the review's `setcheck.py`) I obtained the following.

| Check | Result |
|---|---|
| Saved set 1 | Case digest matched, 327,566 paired rows, 2,784,461 calls. All model rows matched the saved zlib rows byte for byte. I checked requested operation counts, side-row lengths and emitted byte counts. |
| Independent focused rerun | The 16 kept and 9 planted cases matched in checked C, plain C and the model. Reapplying the plant produced exactly the nine expected case, call and field triples. |
| Original fixed inputs, one call each at 15 bits | 2,988 including both empty inputs, all equal, 11.2 seconds for the model. |
| All 4,209 named set inputs, one call each at 15 bits | All equal, 100.8 seconds for the model in this run. |

If the minute is meant to apply to all 4,209, **criterion 3 remains open under that interpretation**. The current benchmark (`spikes/callbycall/test.py`, line 690) times 2,986 nonempty fixed inputs. read (`spikes/callbycall/test.py`, line 181) silently drops the two empty rows. Five inputs longer than 3,000 bytes belong to the benchmark but are absent from the cut schedules. Correct the design's description (`docs/design/milestone-4.md`, line 1125). Include both empty inputs in timing. Treat both timings as single-run observations.

Keep generators, pinned inputs and hashes in version control. There is little benefit in committing 1.3 GB of repeated case text. Check derived identities and complete per-call counts before zipping results (`spikes/callbycall/test.py`, line 585). Failure coverage includes real refusals at every observed first window request position from 1 through 41. Each schedule samples allocator choices. For exhaustive coverage, replay each distinct granting prefix with the first actual request denied. Treat initial state refusal as separate setup coverage, already exercised by the wrapper. Adding cases to set 1 should produce a new set number.

**Keep AnyWindow.** The window selection and accounting (`spikes/callbycall/AnyWindow.v`, line 63) fit the stated configurations. Ensure valid bit settings at the boundary. run_any_15_from_start (`spikes/callbycall/AnyWindow15.v`, line 303) equates runs with the original at 15 bits. That transfers event properties and provides a sound basis for the existing results. It gives no general theorem for smaller windows. Window size and release labels synthesized by the driver (`spikes/callbycall/driver.ml`, line 141) warrant their own comparisons.

### “The same place”

**Keep the experiment, drop it as a proof requirement.** I reran the 1,124,832 runs with a prefix-output check (the review's `places.py`). The original grouping (`spikes/callbycall/place.py`, line 126) checks output length before the cut and hashes only later data. The earlier output bytes agreed in each group on replay. I reproduced 594 differences in 93,736 groups and zero in 95,624 groups after splitting off refused runs. These are groups by input, cut and later schedule. The 23,434 cuts have four schedules each. There were 22,222 distinct triples of input ID, consumed length and written length. The count does not represent 93,736 distinct decoder states.

For the observed property say **32 KiB, no setter, all allocations granted, equal consumed and emitted bytes, same live or refused status, same later calls**. Exclude `data_type`, allocator events and cleanup. Keep it empirical. The same-end theorem needs none of it.

There is a concrete reason to retain the allocator restriction. cases.sh (the review's `cases.sh`) reproduces both examples in C and in the extracted model.

- Raw `00 03 00 fc ff 61 62 63 03 92 00` with the window refused if asked. Rooms three and four both consume ten and write `abc`. One call requests memory and returns `Z_MEM_ERROR`. The other reaches `Z_DATA_ERROR`. Both are refused and the next returns differ.
- Wrapped `78 9c 4b 4c 04 00 01 25 00` with room two. Deny the window in one call, or first give the header separately and deny the window in the second. Both use nine, write `aa`, and return `Z_MEM_ERROR`. The next calls still report different `total_in` values, zero and two. Even distinguishing error codes is insufficient when memory can fail.

## 4. Carried decisions and verification

Keep obligation 24, the short-source and standalone buffer-error clauses, and the existing Step 3 decision for the stored-header contract (`spikes/twocalls/PieceSpec.v`, line 27). It returns ownership of output space without guaranteeing the prior contents. No Step 3 or trusted specification files changed. Keep zero-room read-ahead (`spikes/callbycall/test.py`, line 115) as an explicit limitation and exact-model regression for now. It can change the wrapper result. If callers require exact consumption, specify the first pending item and the compressed bits needed to identify it. The new output rule deliberately allows a full zero-sized buffer. Update criterion 1 (`docs/design/milestone-4.md`, line 1447), which still says the obligation 24 proof is missing. The owner's readings remain separate.

I rebuilt the two spikes' proofs against their existing dependencies in the pinned offline toolchain. The audits closed 23 and 333 results. The focused reproduction script (the review's `check.sh`) also checks the review examples and strengthened lemmas. Run `sh /review/check.sh` with this directory mounted at `/review` and the built repository at `/fvzlib`. Add `all` to run the rebuild, instrumented dictionary trial, saved-result validation, timings and place experiment. The negative probes deliberately reproduce false passes at `1750b2d`. Invert those expectations as the harnesses are corrected.

I did not regenerate all 327,566 model cases, rerun all original mutations, repeat `make full` or check remote CI. The supplied full-check result is for `4a037e2`. The final diff check also flags trailing blank lines in `DKeptBack.v`, `DKeptBackRaw.v` and `KeptBackWordings.v`. No repository files, branches or remotes were changed.

## What the owner was given with it

The owner pasted the collaborator's summary with the words above. It
opens: "**I would merge Step 5 and request corrections to Step 7
before merging it.** The finding about withheld output warrants
reopening the agreed obligations." Its table of recommendations:

| Question | Recommendation |
|---|---|
| Data kept back | Add a common obligation requiring delivery through completed blocks whenever room permits. |
| Dictionary drafts | Keep the phase-based structure and the stored-block proof technique. |
| Raw dictionaries | Initially guarantee decoding with one dictionary supplied before the first call. Preserve basic resource and accounting guarantees thereafter. |
| Stream lifetime | Keep the separate relation and explicitly require at most one successful window allocation. |
| `Z_FINISH` | Extend the draining guarantee to it. |
| Exit criteria 3 and 4 | Accept both under the existing fixed-input benchmark. |
| Same place | Retain as an empirical investigation. Drop it as a theorem required for the milestone. |
| Zero-room read-ahead | Keep as an explicit limitation and regression test for now. |

And, under "Additional findings": that the completed-block proposal
still permits another incorrect decoder, one given two payload bytes
of a four-byte stored block, with a supplementary rule that excludes
it; that both of the reader's remaining concerns are justified; that
the flush trial contains an offset error, and the new test drivers
accept several deliberately incorrect answers; and that the
performance criterion needs precise wording, the original 2,988 fixed
inputs having taken 11.2 seconds in the review's run and all 4,209
named inputs of set 1 taking 100.8 seconds.
