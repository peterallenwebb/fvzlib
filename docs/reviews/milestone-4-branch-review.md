# The collaborator's review of the branch `milestone-4-steps-2-3`

Given to the assistant by the owner on 2026-12-26, in answer to the
question of merging the branch: "Here are some review notes on the
branch from our collaborator". It is of the three spikes of Milestone 4
as they stood at commit `f47ee46`:
[spikes/streamobligations](../../spikes/streamobligations/README.md),
[spikes/twocalls](../../spikes/twocalls/README.md) and
[spikes/shortread](../../spikes/shortread/README.md).

It is kept word for word but for its links. Links into the repository
are made relative. **Their line numbers are of commit `f47ee46`,** and
the files have changed since. Links to the collaborator's own files,
which were outside the repository, are left as plain words. Of those
files, three proofs are now in `spikes/streamobligations` as
`ShortRoom.v`, `NoExpansion.v` and `StillAdmitted.v`, and four computed
runs are in `spikes/shortread` as `Schedules.v`. The others are not in
the repository.

What was done with each finding is in
[the response](milestone-4-branch-review-response.md).

---

# Pre-merge review of `milestone-4-steps-2-3`

Reviewed `main` at `8eee03e` through `f47ee46`, all five commits and all three spikes. The last three commits explore Step 4. The branch adds these experiments to the full build and leaves the accepted specification unchanged.

**I would request changes, then merge the work as spikes.** Fix the split-header gap, settle or explicitly record the exact-room checksum gap, and correct the evidence claimed for the short-read trial. The two-call proof answers the practical question about reusing input. I would proceed with Step 4 while keeping exit criterion 1 open.

## 1. A split dictionary header can still be rejected permanently

**High priority.** [Obligation 5](../../spikes/streamobligations/InflateStream.v#L179), [obligations 18 and 19](../../spikes/streamobligations/InflateStream.v#L262), [definition of a wrapped stream](../../spec/format/ZlibStream.v#L144).

The revised definition handles a six-byte header delivered in one call. Consider two calls with one byte of room, `Z_NO_FLUSH`, and memory granted. Both hypothetical returns below satisfy the revised contract.

| Offered bytes | Admitted return | Used | Pinned zlib 1.4 | Used |
|---|---|---:|---|---:|
| `78 bb` | `Z_DATA_ERROR` | 2 | `Z_OK` | 2 |
| `01 02 03 04` | `Z_DATA_ERROR` | 0 | `Z_NEED_DICT`, identifier `0x01020304` | 4 |

The first two bytes already exclude every *dictionary-free* continuation, so obligation 5 permits the error. Obligation 18 needs six bytes. At the second call the earlier final result disables `always_done`, and obligation 8 requires the error to persist. `early_accepted` proves that the life and expansion bound both admit this run. It does not affect the wrapper proof for a whole header supplied at once.

**Change before merge.** Promote the partial-header check already exercised by [law 43](../../spikes/streamobligations/trials.c#L296) to the active wrapped contract. Look at prior consumption plus the bytes offered now. With fewer than two bytes, or with a valid FDICT pair and fewer than six bytes, consume everything available, write nothing, request no window, and stay active. For ordinary flushes return `Z_OK` on consumption and `Z_BUF_ERROR` otherwise. For `Z_FINISH` return `Z_BUF_ERROR`. Keep 18 and 19 for the decisive call. This also prevents rejecting an invalid first byte prematurely.

Add the rejected trace to `WrongDecoders.v` and positive split traces to `Cases.v`. A useful acceptance theorem would show that a caller offering a dictionary header in arbitrary pieces gets the identifier as soon as byte six is available. I checked all five two-piece cuts, rooms zero and one, and the three flush modes against the pinned C.

## 2. The open checksum question is different from the one in the design

**High priority for the specification.** [The owner’s question](../../docs/design/milestone-4.md#L714), [`set_up` and `with_memory`](../../spikes/streamobligations/Uncompress2.v#L57), [`result_of`](../../spikes/streamobligations/Uncompress2Calls.v#L58).

**The linked run settles the short-room result in terms of input left.** I proved `too_little_room` from the branch. Assume a completed `uncompress2_calls` run of a stream that `lives`, byte input, all requests granted, a valid plain header and complete Deflate payload, and less room than the decoded data requires. The last `inflate` call must return `Z_BUF_ERROR`. No byte beyond the payload can have been consumed. Consequently the wrapper returns

- **`Z_BUF_ERROR`** if at least one byte follows the payload, even a wrong or partial checksum.
- With **no trailer at all**, **`Z_DATA_ERROR`** if all input was consumed, and **`Z_BUF_ERROR`** otherwise.

Obligation 15 prevents reaching the trailer while data is pending. The consumed bytes can therefore be completed with a correct checksum, ruling out a data error from `inflate`. The wrapper converts a buffer error to a data error when input is exhausted. For the 21-letter payload `78 9c 73 c4 06 00` with one byte of room, pinned C used six bytes and returned data error. Appending a single zero changed the wrapper result to buffer error with the same lengths. The proof uses the linked run. The standalone relation is weaker.

**Exactly enough room remains open.** `full_accepted` and `stalled_accepted` establish two cases against `lives`, `expands_within`, `uncompress2_calls` and `uncompress2_strong`, with all allocations granted.

| Source with wrong check | Room | Admitted result and lengths (used, written) | Pinned C |
|---|---:|---|---|
| `78 9c 4b 4c 04 00 01 25 00 c4` | 2 | `Z_BUF_ERROR` (6, 2) | `Z_DATA_ERROR` (10, 2) |
| `78 9c 03 00 00 00 00 00` | 0 | `Z_BUF_ERROR` (0, 0) | `Z_DATA_ERROR` (8, 0) |

The first trace writes both letters of `aa`, stops before the check and then makes no progress with zero remaining room. Obligation 16 applies to a valid stream. Obligation 17 permits stopping when the destination is full. The revised prefix guarantee protects the output in both cases.

**Recommendation.** Record the short-room theorem. For a complete wrong check with enough room, I would require data error, all data written, and consumption through exactly the fourth check byte. State the corresponding active-call rule with memory granted, so that `calls_strong` remains derivable. Treat truncation separately. If exact failure timing belongs only in Step 4, document these two admitted results in the spike now and keep that decision open before moving it to `spec/api`.

## 3. A third raw Deflate timing difference is reproducible

**High priority for Step 4.** [`read_dynamic_codes_z`](../../spikes/shortread/Timing.v#L74), [empty table in zlib](../../upstream/zlib/inftrees.c#L126), [`CODELENS`](../../upstream/zlib/inflate.c#L833).

Give raw input `05 00 00 00` in one call with one byte of room. The reference prints `ok:4:0`. The extracted `timed`, `fast`, `room` and `room-fast` variants all print `bad:?:0`. I also checked the room result directly in Rocq. With zero bytes appended one at a time, C waits through byte 35 and rejects on byte 36 for missing end-of-block.

The four declared code-length code lengths are all zero. The model immediately fails the completeness test. zlib installs two one-bit markers with value zero, then reads their value as a length in this mode. This example needs 29 header bits plus 258 one-bit entries before C reports the error. The [Milestone 2 review](../../docs/reviews/milestone-2-specification-review-findings.md#L111) already recorded this distinction. The valid-stream equivalences remain intact.

**Change before merge.** Preserve the four-byte prefix and the 35/36-byte boundary in a small always-run regression set. Either implement the empty-alphabet timing in the zlib-specific reader or explicitly record the difference as outstanding with the expected outputs on both sides. Keep the existing corpus counts scoped to that corpus. A list of allowed zlib error messages alone cannot detect the four-byte discrepancy because C has yet to issue an error.

## 4. Narrow two claims about the differential tests

**Change before merge.** Both concern what a passing comparison establishes.

- **Sanitizers.** The [trial description](../../spikes/shortread/README.md#L258) says zlib is instrumented. The [Makefile](../../spikes/shortread/Makefile#L76) instruments `pieces.c` and links the ordinary pristine archive. The [library builder](../../tools/check_differential.py#L86) instruments a different, patched build. The pristine archive I checked had no ASan or UBSan references. I rebuilt pristine zlib with both, verified those references in `inflate.o`, and ran the same C driver. Its stdout and stderr matched across 38,412 cuts, 47,556 schedules with room, and both 1,858-case whole-input runs. Add a separately instrumented pristine build using the existing symbol check, or say exactly what is instrumented. Update the [history](../../docs/history/milestone-4.md#L348) too. Even with instrumentation, [the one-byte allocation for zero length](../../spikes/shortread/pieces.c#L73) makes the absolute claim about detecting every read too strong.
- **Input used on rejection.** [C](../../spikes/shortread/pieces.c#L92) and [OCaml](../../spikes/shortread/driver.ml#L186) both print `bad:?:total`. The C count goes to stderr and the model supplies no comparable count. All 6,152 rejecting calls in part two therefore omit that comparison. Keep the qualification already in [Limits](../../spikes/shortread/README.md#L632) in the [summary](../../spikes/shortread/README.md#L46), [bytes-used discussion](../../spikes/shortread/README.md#L345) and [root README](../../README.md#L2698). The trial compares status and cumulative output length per call, the complete output at the end, and consumption on non-rejecting calls. Return an explicit error position in the exact model before claiming all-call agreement.

## 5. Keep the three caller policies distinct

[Formal loop](../../spikes/shortread/RoomPieces.v#L263) · [C driver](../../spikes/shortread/pieces.c#L105) · [OCaml driver](../../spikes/shortread/driver.ml#L191) · [Step 2 caller](../../spikes/streamobligations/InflateLoop.v#L35).

Raw `73 04 00` represents `A`. Cut it after two bytes with one byte of room per call. The first call wants more input and has also filled its room. The two drivers agree on **three** calls, `ok:2:1 buf:0:1 end:1:1`. They retry with an empty piece before offering the last byte. The Rocq loop branches on `RWants`, takes the last byte immediately and ends in **two** calls. Both formal observations are computed here. The Step 2 caller must offer input while any remains and stops on a buffer error. The three-call trace violates both requirements.

Keep the different schedules if useful, name them explicitly, and add this case to the comparison. The [bound actually proved](../../spikes/shortread/RoomPieces.v#L341) counts all supplied pieces plus decoded bytes. For nonempty pieces covering exactly the first member it gives the desired numerical bound. With trailing data, the number of pieces can exceed the first member’s byte length. Qualify the [claim about obligation 14](../../spikes/shortread/README.md#L715) until the exact caller, consumed extent and first-member bound are connected.

**State design for Step 4.** Keep the item reader, replay of a short item, pending output and fast variants. Split caller-owned unread bytes from private replay bits. [`room_call`](../../spikes/shortread/Room.v#L134) carries both in `rest`. The current driver works for a fixed source by supplying only new pieces to that state while C reoffers the unread suffix. For `01 02 00 fd ff 41 42` and room one, C consumes six bytes and writes A. If the caller replaces the unread `B` with `C`, zlib writes `C` on the next call. Passing the entire saved remainder plus the replacement to the current model produces `B`. This is outside the fixed-source driver’s policy and illustrates why the state needs a boundary before it becomes a public call model.

Likewise [`room_written_is_right`](../../spikes/shortread/RoomEnd.v#L409) and [`stream_start_not_refused`](../../spikes/shortread/RoomPieces.v#L409) reason about concatenated **supplied** input. Obligations 2 and 5 concern **consumed** input. I would expose consumption as a count, then prove that the next call depends only on the private state and the bytes the caller offers then. Preserve enough state to relate this abstraction to C’s held bits.

## 6. Accept the Step 3 input result and clarify its limits

I reviewed [`between`](../../spikes/twocalls/Held.v#L58), [`inflate_piece_spec`](../../spikes/twocalls/PieceSpec.v#L27), [both C callers](../../spikes/twocalls/client.c#L11), [`feed2`](../../spikes/twocalls/Feed.v#L85) and [`feed_each`](../../spikes/twocalls/FeedEach.v#L95). The postcondition carries the selected fields and updated input count into the next call. Writing over the first buffer and using a single scratch byte are meaningful checks. I found no reason to delay the next model work for a larger VST slice.

- Both [calls in `feed2`](../../spikes/twocalls/Feed.v#L112) use the same `outp`, share and capacity. I would change [the criterion](../../docs/design/milestone-4.md#L500) to “a fresh input buffer, with the previous input disposable” and mark that met. If both buffers must change, assign a second output pointer and capacity in the caller and prove that version. The generic contract already takes them as parameters.
- Revise [the ownership explanation](../../spikes/twocalls/README.md#L133). The callee needs no permission to the previous input on account of its history. The caller may retain that buffer separately or reuse it. The output permission is `data_at_` on both sides, so the contract preserves pointer and counts without promising equality of the output array contents.
- Say “the same tracked state” in [the conclusion](../../spikes/twocalls/README.md#L337) for fixed surrounding parameters. For instance, `_length` is unspecified before byte five. A zero `_wsize` does not establish a null window pointer. The body proof is for [`f_inflate_split`](../../spikes/twocalls/PieceProof.v#L211), and the caller proofs use its contract. Keep the existing transformation and whole-program qualifications.

## 7. Small changes to make the checks more informative

1. [Spoiled checks](../../spikes/streamobligations/trials.c#L254) derive the payload boundary by subtracting four from the reference wrapped decode. Correct the [description of a separate raw decode](../../spikes/streamobligations/README.md#L244) or actually perform one. Every spoiled input currently ends at or before the fourth check byte. The upper bounds in laws 34 and 38 cannot distinguish a decoder that takes a fifth byte when available. Append two sentinel bytes after a complete wrong check, test cuts across the boundary, and assert both remain. Adjust law 40 to stop at the check. I also ran this modification against the 1,129 wrapped inputs with an instrumented pristine library. All 88,930 checks of law 34 passed, including the unchanged truncated variants.
2. The [planted comparison](../../spikes/twocalls/Makefile#L84) treats any nonzero exit as detection, including allocation failure or a crash. Require normal completion with the expected mismatch category and all 92,160 calls. The current planted run reports 122,880 differences in `bits` and `data_type`. Also check `next_out` in [`held.c`](../../spikes/twocalls/held.c#L131) if both pointers are claimed, and avoid subtracting a pointer whose provenance is unknown on the failure path.
3. Bound the [header cut index](../../spikes/streamobligations/trials.c#L285) and [wrapper loop](../../spikes/streamobligations/trials.c#L174) so that a regression that stops making progress fails cleanly. The [Python timing check](../../spikes/shortread/trial.py#L165) currently measures elapsed time only after a process finishes. Enforce a subprocess deadline and collect diagnostics if a decoder hangs.
4. Correct [the expansion caveat](../../spikes/streamobligations/README.md#L282). For zero **cumulative** input, obligation 2 can be instantiated with a valid empty-output continuation in either format. The output must be a prefix of the empty list. `NoExpansionNeeded.v` proves this and the wrapper corollary for a live, successfully initialized run on bytes. The [existing lemma](../../spikes/streamobligations/WrongDecoders.v#L382) assumes expansion in place of those hypotheses and remains valid. Keep the 1,032 assumption for the general bound on arbitrary input.
5. The allocation and length accounting in [`calls_strong`](../../spikes/streamobligations/UncompressPattern.v#L512) is worth keeping. At the C boundary use the observed call and allocator history as the witness. Merely choosing some admissible life could explain any memory error by an invented initialization refusal. Keep the present size restriction, counter-width conversion, and actual block identities explicit in that later proof.

## Verification and scope

I ran the three changed spikes in temporary directories in the pinned offline toolchain, with the source checkout mounted read-only. I reused the existing unchanged compiled dependencies, pristine library and differential input files. The generated case and client sources were rebuilt. I also ran `git diff --check main...HEAD`.

| Check | Result |
|---|---|
| `streamobligations` | 61 closed audit results. All 4,487,689 checks passed on 1,129 wrapped and 1,859 raw inputs |
| `twocalls` | The VST build, four default wrong-caller checks, 92,160 pristine comparisons and planted comparison passed. Of 27 results, 23 were closed and four used the six allowed axioms |
| `shortread` with `SHARE=1` | 82 closed results and 19 expected proof failures. The existing trial passed with 439,784 calls in part one and 1,091,778 in part two. The two fast whole-input runs took 6.4 s and 6.8 s on 1,858 nonempty inputs. The extra case in section 3 is outside that set |
| Independent evidence | All ten independent Rocq results audited as closed. The C checks passed with pinned zlib 1.4. The instrumented comparisons and extended trailer checks passed |

I did not run the repository-wide `make full` or the twelve opt-in `wrong-piece` builds. The independent evidence uses the branch’s built modules. All files for this review are separate from the source checkout.

To repeat the independent checks in the pinned toolchain, make the review directory available there, build the three spikes and their usual prerequisites, then run the verification script from the review directory. Supply the path to the built repository as the first argument.

```sh
sh verify.sh /fvzlib --sanitizers
```

The script prints the raw examples side by side, including the expected discrepancy. The optional sanitizer pass rebuilds pristine zlib in temporary storage and compares the C driver’s complete output with its ordinary build. It also runs temporary copies of the spoiled-check and two-call trials. The extra output-pointer assertion passed on all 92,160 calls. The script verifies the planted build’s exit code, mismatch categories and totals.
