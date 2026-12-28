# The collaborator's review of the four branches of 2026-12-27

Given to the assistant by the owner on 2026-12-27: "Here are the review
notes from our collaborator. Unless you have any serious objections,
accept the decisions as my own:". It is of five commits: `d3053e4`,
which was then local `main`, and the four branches made in the night
above it, `accbf9f`, `676ea4e`, `6d482e8` and `cdf4c68`. The branches
are stacked, each made from the one before.

It is kept word for word but for its links. **Each link is made plain
words: the path from the repository's top, and the line.** The line
numbers are of commit `cdf4c68`, and the files have changed since. A
path under `spikes/windows`, `spikes/wholecall` or `spikes/dictionary`
is in the tree only once its branch is merged. The review came with
two Rocq files, a C program, three Python scripts and four shell
scripts. They are not in the repository, and are named here as "the
review's". What the owner said with it, and what the review said in
short, are after it.

## The review


Reviewed the five commits above `3039d5d` through `cdf4c68` against the branch guide (`build/scratch/m4-night/GUIDE.md`) and the design (`docs/design/milestone-4.md`). The branches are cumulative. **I would push the local main commit separately and hold the last two branches for corrections.** All merge recommendations below are for exploratory work. Leave the trusted specifications unchanged.

| Commit | Recommendation |
|---|---|
| `d3053e4` · local main | Ready. Keep obligation 24 and the short-source clause. Add the separate buffer-error implication in a follow-up. |
| `accbf9f` · `milestone-4-ob24-function` | Accept the proof. Correct the description of a deferred refusal and the stored example's checksum. |
| `676ea4e` · `milestone-4-windows` | Accept the exploration. Correct the switch argument and qualify the theorem's scope. Retain 32 KiB for the general guarantee. |
| `6d482e8` · `milestone-4-whole-call` | Hold for the order of frees and a regression test. The proof of the stated obligations stands. |
| `cdf4c68` · `milestone-4-dictionary` | Hold for the comparison and rule checks, the declared scope of the partial function, and the coverage claims. Keep the two relations in the spike. |

## Changes before merging the whole call

### 1. The allocator sees the releases in the wrong order

WholeUncompress.v (`spikes/wholecall/WholeUncompress.v`, line 72) constructs `[The_state; The_window]` when the window was made. The cut-short example (`spikes/wholecall/WholeUncompress.v`, line 235) explicitly certifies this order. The pinned inflateEnd (`upstream/zlib/inflate.c`, line 1163) frees the window first. The life record (`spikes/streamobligations/InflateStream.v`, line 479) describes the list as ordered. lives (`spikes/streamobligations/InflateStream.v`, line 502) counts each kind separately, and calls.c (`spikes/wholecall/calls.c`, line 35) checks the net number still live. Both checks miss a reversal.

I observed window then state with the first nine bytes of the `aa` stream and room for two. Changing the function and the example (the review's `order.sh`) compiled without touching the proof of `life_lives`. Use

```coq
match win s with
| Made => [S.The_window; S.The_state]
| _ => [S.The_state]
end
```

Update the source replacement in wrong.py (`spikes/wholecall/wrong.py`, line 182). Compare the ordered callback trace for no state, state only, and state plus window. Keep the public guarantee about counts if that is all callers need. Put the exact order in a separate regression for the pinned implementation.

### 2. The uncompress2 flush mutation is observable

The trial limitation (`spikes/wholecall/README.md`, line 534) is avoidable in the pinned build. alloc.c (the review's `alloc.c`) uses the static library and GNU linker wrapping of `zcalloc`, `zcfree` and `inflate`. This leaves zlib's source unchanged. It checks the real wrapper's flush argument, then optionally substitutes `Z_FINISH` for the test. For `78 9c 4b 4c 04 00 01 25 00` and room two I got the following.

| Run | Result | Allocation requests | Released | Destination |
|---|---|---:|---|---|
| Normal | `Z_DATA_ERROR` | 2 | Window, state | `aa` |
| Deny first | `Z_MEM_ERROR` | 1 | None | Untouched, both lengths unchanged |
| Deny second | `Z_MEM_ERROR` | 2 | State | `aa` |
| Force finish and deny second | `Z_DATA_ERROR` | 1 | State | `aa` |

Add this small test alongside the ordinary wrapper trial. The second request distinguishes the two flush choices even without a denial. To check the extracted wrapper against C, expose the allocation choices and events through its test driver as well.

## Changes before merging the dictionary branch

### 3. The function declines more raw setters than documented

can_seed (`spikes/dictionary/DWhole.v`, line 66) requires an empty pending list and a clear far flag. The raw setter (`spikes/dictionary/DWhole.v`, line 231) applies it even after a terminal failure. FastRoom.v (`spikes/shortread/FastRoom.v`, line 82) puts a pending literal in that list too, and Call.v (`spikes/shortread/Call.v`, line 104) can retain the inner state on refusal. The Rocq lemma (`spikes/dictionary/DRules.v`, line 191) has the guard. The README's two exceptions (`spikes/dictionary/README.md`, line 43) give a narrower impression.

I recorded the pinned decoder's mode immediately before each dictionary request at which the extracted function stopped.

| C mode | Scripts | Meaning |
|---|---:|---|
| `MATCH` | 83 | 77 within the saved history and 6 beyond it |
| `LIT` | 37 | A literal awaits room |
| `BAD` | 21 | A data error has already been reported |
| `MEM` | 10 | An allocation has already failed |

**68 of the 151 stops occur outside the two described match states.** For a minimal example, give raw `73 04 00` with no output room, set dictionary `58`, then give the rest with room. C consumes two bytes, accepts the dictionary and ends with `41`. The model stops at the setter. Denying the setter's allocation also goes untested. Six examples (the review's `probes.py`) cover the different states, including recovery from a deferred distance and a setter after an actual error.

For this exploration it is sufficient to document and enforce the actual domain across the spike (`spikes/dictionary/README.md`, line 618), main README (`README.md`, line 2915) and design (`docs/design/milestone-4.md`, line 1187). If keeping the two-exception claim, distinguish pending literals from interrupted copies and handle terminal states separately. One pending byte can also be the last byte of a match. Permanent failure must survive a successful setter, and the setter can still have its own allocation result.

### 4. Two test drivers accept incorrect answers

**Function comparison.** dtrial.compare (`spikes/dictionary/dtrial.py`, line 123) accepts a `?` at any operation if the preceding answer fields agree. Its comparison omits the accumulated output bytes on that path. I changed the first emitted byte of a partial run from `61` to `ff` and separately substituted `?` for the first inflate of a wrapped stream. Both passed. These were deliberately altered test answers.

Require one row per script, matching names and operation kinds, and exactly one answer per operation on complete runs. Check this before filtering by weight and on the variant paths as well. Permit a stop only for an explicitly identified unsupported raw setter. Require the stop at the expected operation, with no subsequent answers. Compare the entire emitted prefix to the first `sum(wrote)` reference bytes. Make any expansion of the unsupported set fail until reviewed.

**Rule checks.** rules.check (`spikes/dictionary/rules.py`, line 154) pairs operations and answers with `zip`. Its return-code dispatch (`spikes/dictionary/rules.py`, line 193) handles `Z_NEED_DICT` and `Z_MEM_ERROR` before D4, so the check that a request never repeats after acceptance cannot fail when reached. The raw error example (`spikes/dictionary/rules.py`, line 462) checks only the output under D8 (`spikes/dictionary/rules.py`, line 254). I reproduced four false passes in probes.py (the review's `probes.py`).

- A second `Z_NEED_DICT` after a successful setter, with the original ID and total input six.
- A spontaneous `Z_MEM_ERROR` with no request after success.
- A missing final answer.
- A raw stream changing from `Z_DATA_ERROR` to `Z_STREAM_END` after an accepted dictionary, with unchanged output.

Check the incoming phase before classifying a return. Check the position from actual consumption as well as `total_in` at the first request. Validate terminal status, lack of movement, and allocation behavior after errors. Include the D4 counter and checksum assertions on applicable data-error exits. Add negative tests that change the observed answers, alongside the existing changes to the proposed rules. The independent model comparison still catches many of these errors on complete scripts.

### 5. Report exact coverage

I reran the full script generator and comparison (the review's `classify.py`), retaining the existing weight limit and adding the mode and byte checks above. **All 427,857 compared operations and all compared output bytes agreed.** The difference concerns how much was checked.

| Category | Scripts | Operations compared |
|---|---:|---:|
| Complete | 7,482 | 426,139 |
| Prefix only | 151 | 1,718 |
| Above the weight limit | 416 | 0 |
| Total | 8,049 | 427,857 |

Of the 151 partial runs, 145 had output. All 27,456 prefix bytes matched in the independent check. The omitted setters and subsequent operations account for another 2,717 operations in those scripts. The model saw 7,633 scripts, correcting the guide's 7,632. Of those, 1,591 had a refusal *scheduled* and 872 actually returned `Z_MEM_ERROR` at least once in the complete C traces. The reported count (`spikes/dictionary/dtrial.py`, line 135) uses the schedule alone. Separate scheduled, observed, and compared counts in the results table (`spikes/dictionary/README.md`, line 499).

Keeping the 416 expensive scripts out of the routine comparison is reasonable. Retain a few small, hand-computed cases around the history boundary and run long cases separately when incremental checksums make that practical.

## The design and the first two branches

**Keep obligation 24.** next_settled (`spikes/streamobligations/InflateStream.v`, line 167) makes a single choice across every completion of the cumulative *consumed* prefix. The next output is fixed, or it is the first byte of each continuation. The unused offer is replaceable. The trigger (`spikes/streamobligations/InflateStream.v`, line 284) covers both continuing codes with input left. The wrapped result (`spikes/shortread/CallSettles.v`, line 552) invokes that very predicate, with reachability and placement hypotheses. The raw result (`spikes/shortread/CallSettles.v`, line 589) is for a full call from a reachable state represented by `took2`. The whole-call proof connects these to runs. The short-source clause (`spikes/streamobligations/Uncompress2.v`, line 126) covers lengths zero through two and incomplete dictionary identifiers after a valid FDICT header. Setup failure retains its separate result.

**Correct two details in the proof branch.** The three cases are proof categories. In C, COPY (`upstream/zlib/inflate.c`, line 774), MATCH (`upstream/zlib/inflate.c`, line 1029) and LIT (`upstream/zlib/inflate.c`, line 1075) can wait for space. A pending literal and a reachable match share one proof. An impossible distance has no valid completion, so the universal assertion holds vacuously. Contrary to the second table row (`spikes/shortread/README.md`, line 1562), that stop is externally visible. On raw `00 03 00 fc ff 61 62 63 03 92 00` with rooms three then one, C and the extracted whole call both returned `Z_OK` after using ten and writing three, then `Z_DATA_ERROR` with no movement. Also, of_stored (`spikes/shortread/CallSettles.v`, line 619) ends in `04 00 01 02`. The Adler-32 for `wxyz` is `04 b4 01 e3`. Both programs reject the former and accept the latter with room four. The partial-call proof stops before the trailer, so it remains valid.

**Keep both switches for the window experiment.** The argument for the first switch (`spikes/windows/README.md`, line 146) overlooks expired history. With a 256-byte window, 257 earlier bytes and no new output, distance 257 is within all output but beyond reach (`spikes/windows/Window.v`, line 43). Both settings mark it too far. The interesting difference for a valid full-history copy read with zero room is `W < distance <= reach`. One path records a deferred refusal, the other records a pending copy that the second switch (`spikes/windows/Window.v`, line 133) rejects on resumption with room. Prove equal observable answers over resumptions, including repeated zero-room calls, before removing the first switch. Intermediate states can differ.

**Keep general obligations at 32 KiB through Step 6.** window_written_is_right (`spikes/windows/WindowSound.v`, line 208) proves a prefix result for internal calls that pass along residual bits, with a decodable continuation of the concatenated pieces. It does not settle refusal timing or arbitrary replacement of unconsumed offers at the exported interface. For a later cut-independent theorem, require an accepted header where relevant, the usual caller and memory assumptions, and all distances within the effective window. This is sufficient as a history condition. A larger distance can succeed using output from the current call. In trial.py (`spikes/windows/trial.py`, line 174), schedule window-sized cuts from the header when the request is zero. Currently they use 32 KiB even for a smaller header. Also check each program's row count and case names against the submitted jobs.

## What the whole-call result establishes

**The proof reaches the original obligations.** proven_is_always_done (`spikes/wholecall/WholeMeets.v`, line 1176) and proven_is_never_done (`spikes/wholecall/WholeMeets.v`, line 1300) are equivalences. The latter includes the separate output-byte fact. every_run_of_either_kind (`spikes/wholecall/WholeRaw.v`, line 946) gives existence of an actual run for any call list, `meets`, and the expansion bound. It retains the obligations' own byte guards. The loop theorem (`spikes/wholecall/WholeLoop.v`, line 309) gives equal final status, used input and output under its valid-stream, caller and fuel conditions. It makes no claim that the intermediate states, allocations or releases coincide.

**The inflate rules read correctly within the stated configuration.** In Whole.v (`spikes/wholecall/Whole.v`, line 134), distinguish first allocation from updating an existing window. A wrapped call that processes the whole check (`upstream/zlib/inflate.c`, line 1081) accounts for its output there. A raw end can still request a window unless finishing. A failed update (`upstream/zlib/inflate.c`, line 1141) returns before ordinary counter and checksum updates. The movement reported to the caller can be nonzero while those fields stay behind. The call trial warrants a qualified claim of agreement for the fields and cases compared. Keep the 32 KiB, no dictionary installed, supported flush and machine-range assumptions visible. Raw `adler` here starts at zero.

**Keep the shared external statements.** For Step 6, factor out common data, reachability and progress lemmas, with separate raw and wrapped transition proofs. Retain the integrated end-to-end tests. For a negative test, change only the raw arm of step (`spikes/wholecall/Whole.v`, line 84) from `RDone => ZDone` to `RDone => ZRefused`. I rebuilt the prerequisites (the review's `raw.sh`) with the change. The wrapped proof compiled, then whole_call_r (`spikes/wholecall/WholeRaw.v`, line 173) failed. Rebuild the intervening dependencies so a stale compiled import cannot count as a rejection.

### A different wrapper result still meets the draft

ReadAhead.v (the review's `ReadAhead.v`) proves that the following two-call trace satisfies `meets`, `lives`, the expansion bound, `uncompress2_calls` and `uncompress2_strong`. The source is `78 9c 4b 4c 04 00`, the complete body for `aa` without its checksum. Destination room is zero.

| Behavior | First call | Final wrapper result | Source used |
|---|---|---|---:|
| Pinned C and extracted whole call | Stops at a pending literal | `Z_BUF_ERROR` | 4 |
| Trace accepted by the draft | Takes all six bytes and returns `Z_OK` | `Z_DATA_ERROR` | 6 |

In the second row the next call sees no input and returns `Z_BUF_ERROR`. The wrapper maps this to a data error. Obligation 24 has no unread input to act on, and the short-check guarantee requires sufficient room. This is a witness about the permitted traces. I found no such discrepancy between the actual model and C. Keep the example in StillAdmitted.v (`spikes/streamobligations/StillAdmitted.v`) and the Step 5 tests. If callers need exact results for truncated input with insufficient room, specify how far input can be read ahead. A blanket buffer-error rule would incorrectly exclude some exhausted inputs.

**Add the proposed standalone implication** to with_memory (`spikes/streamobligations/Uncompress2.v`, line 82).

```coq
result = Z_BUF_ERROR ->
forall more data,
  zlib_1_4_stream (firstn source_len source ++ more) data ->
  room < length data
```

Unread.v (`spikes/streamobligations/Unread.v`, line 80) already proves it for linked calls. Use the last-call lemma (`spikes/streamobligations/Unread.v`, line 51) earlier in the proof dependency chain as needed. This closes the standalone example (`spikes/streamobligations/StillAdmitted.v`, line 47) with `78 9c 03` and just two consumed bytes. The six-byte trace above returns a data error and remains allowed.

## Dictionary decisions for the owner

**Retain the structure of the two drafts. Defer promotion.** deflate_after (`spikes/dictionary/DHistory.v`, line 283) reuses the block relation with prior history and reduces to the old relation for empty history. zlib_stream_after (`spikes/dictionary/DStream.v`, line 39) checks the full dictionary identifier and the trailer over output alone. Before either becomes trusted byte-level text, address two points.

1. **Constrain the supplied dictionary.** Both drafts accept arbitrary `list Z` history. History.v (the review's `History.v`) proves, through the new run theorems, that the byte-valued wrapped source `78 bb 09 f2 02 f2 03 22 00 04 33 01 cc` and dictionary `[97;98;99;256;101;102]` yield `[256;101;102]`. It also gives a raw example. This is a mathematical domain issue. Keep general helper lemmas if useful, require `all_bytes dict` at the trusted boundary and prove `all_bytes data`.
2. **Prove the history cut.** At 32 KiB, show that replacing any prior history by its last 32,768 bytes preserves the Deflate relation and output, including for longer dictionaries. Keep the full dictionary for the ID. Two dictionaries with equal suffixes can have different IDs. Avoid equating the ID with a unique dictionary.

**The end theorem says what the updated README claims within its scope.** a_run_with_its_dictionary (`spikes/dictionary/DAnswers.v`, line 423) explicitly concludes `W1 = []`, resolving the concern in the guide. ran (`spikes/dictionary/DAnswers.v`, line 138) concatenates consumed prefixes and outputs and tracks the last return. It allows repeated requests before the setter and repeated final calls. It also requires `granted = true` on every inflate, including calls that ask for nothing. Relax that premise to grants on actual requests or prove the unused flag irrelevant. The theorem and its raw counterpart (`spikes/dictionary/DAnswers.v`, line 626) give soundness conditional on reaching the end with one dictionary. A decoder that always stalled after taking a dictionary could satisfy such an end implication vacuously. Add progress, completeness on valid streams, sound refusal, and preservation of consumed prefixes as separate obligations.

| Decision | Recommendation |
|---|---|
| Wrapped D0–D5 and D7 | Adopt with explicit phases and precedence. Obligation 8's repeated request lasts until a successful setter or a fatal allocation error. Refused calls under D1/D2 preserve state, including a previously accepted dictionary. D5 takes precedence over the success rule. Account for the setter's allocation in the lifetime trace. |
| Repeated setters | For the pinned release, permit repeated successful setters before the next inflate leaves `DICT`. Check the requested ID against each supplied dictionary independently. Append each accepted history and retain the final window. Keep the one-dictionary format theorem separate. |
| D6 and window size | For this build without `INFLATE_STRICT`, use the requested size (`upstream/zlib/inflate.c`, line 548) if nonzero and the header's size otherwise. Reject a header larger than an explicit request. State when a match is actually tested with room, including current-call output. Avoid promising immediate refusal whenever distance exceeds the saved window. |
| Raw D3, D5, D6 and D8 | Start the data guarantee with one dictionary before the first inflate. Record raw setter behavior (`upstream/zlib/inflate.c`, line 1200) after failure separately. A setter may allocate and succeed while the next inflate still reports the old error. Defer D8's general mid-copy guarantee until state preserves the remaining length and distance and can resolve a deferred match against the new history. Keep both positive tests. |

## Verification and scope

I checked the ancestry, `git diff --check`, and the clean checkout at `cdf4c68`. No files under `spec/` or `spikes/twocalls/` changed. My Step 3 reading (`spikes/twocalls/PieceSpec.v`, line 27) stands for its limited stored-header slice. It returns ownership of the output space without a byte-preservation assertion. Keep the owner's reading and exit criterion 1 open.

I rebuilt the proofs (the review's `rebuild.sh`) for the five relevant spikes on the combined tree in a temporary copy with the pinned toolchain. The assumption audits reported 636 closed results. I ran the additional Rocq examples, targeted C and extracted-model probes, raw mutation, and dictionary comparison above. The 8,049-script comparison uses the 3,995 common scripts (`spikes/dictionary/dtrial.py`, line 171), 4,000 random scripts and 54 hand cases. The separate rules campaign adds 1,137 window scripts (`spikes/dictionary/rules.py`, line 569) to the common set. I did not repeat the entire rules campaign, the full window and whole-call campaigns, every original mutation, `make full`, or remote CI.

For reproduction, mount the built checkout read-only at `/fvzlib` and this directory at `/review` in a fresh pinned container with writable `/tmp`. Run check.sh (the review's `check.sh`) with `sh /review/check.sh` for the focused checks or `sh /review/check.sh all` to include the dictionary replay. These checks reproduce the findings on the reviewed commits. Reverse the false-pass expectations when converting them to regressions. No source files, branches or remotes were changed.

## What the owner was given with it

The owner pasted the collaborator's summary with the words above. The
summary says, in its table: `d3053e4`, local main, ready to push;
`accbf9f`, obligation 24, accept with minor corrections; `676ea4e`,
smaller windows, accept as exploratory work; `6d482e8`, whole call,
hold for a model correction; `cdf4c68`, dictionary, hold for several
corrections. And: "**I would authorize pushing local main and hold the
last two branches for corrections.**"
