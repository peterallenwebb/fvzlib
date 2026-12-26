# A review of the first text of the obligations of a caller of `inflate`

Given by the owner on 2026-12-25, from the owner's collaborator, a
language model. It is here word for word, but for its links and its
title, which was "fvzlib Milestone 4, Step 2 review". This head is the
assistant's.

- **What it is about.** The first text of step 2 of
  [Milestone 4](../design/milestone-4.md): the obligations of a caller
  of `inflate` and a second relation for `uncompress2`, in Rocq, with a
  guide. The assistant wrote them that day outside the tracked tree, and
  that text is not kept. What is kept is the text revised as this review
  asks: [spikes/streamobligations](../../spikes/streamobligations/README.md).
- **The owner's word on it.** "Here's some feedback on the GUIDE.md from
  our collaborator. You can take their decisions as my own." The seven
  recommendations of its table are so the owner's decisions. They are
  recorded in [the day's record](../history/milestone-4.md).
- **The links.** 16 named files of the repository on the owner's
  machine, and now name the same files here. Those to documents carry no
  line, since the documents have changed; those to the specification
  and to zlib's source keep theirs. 22 named the first text and its
  programs, and twelve named the review's own two files of proofs and
  checks. Neither is in the repository, and those links are now plain
  words.
- **What the assistant checked of it.** It compiled the review's Rocq
  file against the first text: all ten results were closed. It did not
  run the review's C checks. What it changed for each finding is in the
  [spike's README](../../spikes/streamobligations/README.md#what-the-review-found-and-what-was-changed-for-it).
- **Where the review speaks of a file by its old name:** `laws2.c` is
  now `trials.c`, `Audit.v` is `AxiomAudit.v`, and `all.sh` and
  `build.sh` are the spike's `Makefile`. The lines it cites in the
  draft's files are lines of the first text.

---

**Recommendation — keep the work as a spike and proceed with the two-call C experiment. Revise the two trusted definitions before accepting them into `spec/api`.** The client proofs justify keeping obligations 15 and 16. The remaining problems concern what a decoder can do while still satisfying the draft.

I reviewed the guide, the nine Rocq files, the C programs and scripts, [the revised design](../../docs/design/milestone-4.md), the Milestone 2 specifications and the pinned C implementation. The checkout was at `8eee03e` and upstream zlib 1.4 at `99623ef`. The Step 2 draft is outside version control. The separate Rocq checks and C checks refer to that draft.

## What I verified

- In a temporary directory, I regenerated `CaseRuns.v` and rebuilt all nine draft modules with Rocq 9.2 against the project's built specification. The generated file and audit output matched the originals byte for byte. All 30 audited results were closed under the global context.
- I reran both trial sets with the pristine static library. The output matched `laws2-results.txt`, with 330,428 checks and no reported failures.
- I proved ten additional results about the specification, all closed under the global context. They include a transformation that hides dictionary requests, and concrete examples of incorrect results admitted by the draft. These are findings about the specifications. I observed no corresponding error in the pinned zlib build.
- The additional C program checks completion, unused suffixes, counters, allocation outcomes and header handling. Its results are below. Neither the trials nor the audit establish that every execution of C meets the obligations.

## Decisions for the owner

| Question | Recommendation |
|---|---|
| 1. Output on bad input | Adopt the proposed distinction. For a valid wrapped payload with a bad trailer, protect the decoded data independently of the checksum. Require the full data when the bad checksum is reported. For malformed Deflate, keep the earlier prefix guarantees and bounds. Let the exact model determine additional bytes for the specific calls made. |
| 2. Obligations 15 and 16 | Keep both. Apply 15 only to wrapped streams. Keep 16 for all three flush values, including exact room, zero remaining output, a suffix and a successful window request on the finishing call. |
| 3. Stream lifetime | Keep observable resource obligations in Layer 2. Distinguish state and window grants and frees. Leave the request schedule to the function and concrete ownership to Layer 3. |
| 4. Stronger wrapper relation | Accept the two special header results and the initialization-failure convention. Require a link from the reported lengths and memory outcome to an execution before calling the owner's decision fulfilled. |
| 5. Expansion bound | Retain 1,032 as a separate proof target and explicit hypothesis of the any-input bound until established. Keep the other obligations independently usable. |
| 6. Loop stopping rule | Yes, stop at any result except `Z_OK` for the specified loop with ordinary flush modes, positive room and input supplied whenever any remains. A caller waiting for another input chunk or using `Z_FINISH` needs a different rule. |
| 7. Location | Preserve the draft now under `spikes/streamobligations`. After review, promote the agreed definitions and reusable client lemmas to `spec/api`. Keep generators, trials and deliberately incorrect examples separately testable. |

## Findings that affect acceptance

### 1. A decoder can suppress every dictionary request

Obligations 5 and 6 constrain the use of `Z_NEED_DICT` in one direction. The [definition of a whole stream](../../spec/format/ZlibStream.v#L145) requires FDICT to be clear. A valid dictionary request therefore counts as a prefix with no dictionary-free completion. The draft allows `Z_DATA_ERROR` there.

I proved `suppress_dictionary_requests`. Given any meeting trace with no counted output at each dictionary request, replace every `Z_NEED_DICT` by `Z_DATA_ERROR` and set `adler` to 1 on those answers. Every other field stays the same. The resulting trace still meets the obligations. The transformation works online. `masked_dictionary_lives` checks the generated two-call example including the repeat and cleanup. The wrapper cannot detect this substitution because it maps both statuses to `Z_DATA_ERROR`.

**Change.** Protect valid partial dictionary headers against premature rejection. For an active wrapped decoder, when the consumed prefix plus available input contains a valid FDICT header and all four identifier bytes, require consumption up to byte six, no output, no window request, `Z_NEED_DICT` and the exact identifier. Leave the suffix untouched. Keep repeat behavior until dictionary setting is introduced. A companion rule for an invalid two-byte header would make both special wrapper results provable directly.

### 2. The stronger wrapper relation still accepts invented lengths

The [owner's decision](../../docs/reviews/milestone-2-specification-review-response.md) asks for equality with actual consumption and production after setup. `set_up` constrains the reported lengths by bounds and a prefix condition. It has no independent observation of what was used or written.

`zero_source_len_meets` proves that the ten-byte wrapped stream for `aa`, with room for one, admits `Z_BUF_ERROR`, destination `a`, reported output length 1 and reported source length **0**. The pinned build consumes **5** bytes on the first call and reports **5** through `uncompress2`. The zero-length answer is impossible even without knowing the exact consumption, since no output can come from zero consumed bytes under obligation 11.

`run_set_up` supplies the actual history lengths as arguments. This is a useful result about those values. It cannot reject a wrapper that writes a different number into the caller's length cell.

**Change.** Add a companion relation or theorem with independently observed amounts and reported lengths. After successful initialization require `source_len = length(all_used t)`, `dest_len = length(all_written t)`, and the written prefix in the destination, including the call refused a window. Derive the memory case from the actual requests and responses. For failed initialization keep both entry lengths. At the C boundary prove the two reported values from the remaining buffer counts, with the length cells separate as [already agreed](../../docs/reviews/milestone-2-specification-review-response.md). Preserve `strong_is_stronger`.

### 3. A bad trailer permits returning different bytes

With `78 9c 4b 4c 04 00 01 25 00 c4`, the Deflate payload decodes to `aa` and the trailer is off by one. Two checked examples return `bb` and `Z_DATA_ERROR`, using all ten bytes and reporting the correct Adler-32 of the wrong output. Both `meets` and `uncompress2_strong` accept this. The existing `bad_check_meets` proof establishes that the good output is permitted.

**Change.** For a valid non-dictionary header and complete Deflate payload in the consumed input, require the output to be a prefix of the payload's data even if the trailer has become impossible to complete correctly. Once the decoder reports a bad checksum after consuming the trailer, require all that data. Keep the trailer necessary for `Z_STREAM_END`. Apply the corresponding output guarantee to the wrapper. Bytes following a valid trailer belong to the caller.

### 4. A spurious allocation can bypass even the header results

`invented_window_lives` and `invented_window_meets_wrapper` start with `00 00`, zero room and successful initialization. An immediate window request is refused. No bytes move. The resulting `Z_MEM_ERROR` satisfies both `lives` and the `No_window` case. `own_results` is required only under `Granted`.

**Change.** For this no-dictionary-setting profile require a first window request to follow nonempty output on that call. This follows from the [window update condition](../../upstream/zlib/inflate.c#L1140). Require the two header outcomes whenever initialization succeeds. In the exact model, the decision to ask must be independent of the answer to that request. Preserve the distinction between a refusal and a repeated memory error.

The lifetime record has one boolean for the state grant, a boolean per call for a request and a total free count. It cannot distinguish freeing the state twice from freeing each object once, or two requests within one call from one. A small list of tagged requests, responses and frees would express the intended claim. An absent `inflateEnd` after failed initialization is clearer than an unconstrained `end_ret`. Exercise `lives` in the positive examples too. The generated initialization and cleanup observations currently appear only in comments.

### 5. The relation allows unnecessary stops with both buffers available

- `idle_finish_meets` supplies the four-byte raw stream and one byte of room with `Z_FINISH`. A decoder can return `Z_BUF_ERROR` without touching either buffer. zlib consumes four bytes and writes one.
- `spare_both_meets` supplies nine bytes of the wrapped `aa` and room for 64. A decoder can take just one byte, write nothing and return `Z_OK`. zlib takes nine bytes and writes two.

These are valid-input examples. Neither contradicts the proved loop bounds. I recommend adding the [manual's stopping rule](../../upstream/zlib/zlib.h#L405) for this profile. At a nonterminal `Z_OK` or `Z_BUF_ERROR`, require `used = length given` or `length written = room`. This permits `Z_FINISH` to return `Z_BUF_ERROR` after progress and excludes both examples. Retain the rule about draining with no input. If the owner deliberately wants a weaker client contract, record these cases as exact-model requirements.

## Cross-checks requested by the guide

### The two tables

I compared the tables with `never_done` and `always_done`.

| Row | Reading against Rocq |
|---|---|
| 0 | Agrees for the six codes in the abstract domain. Invalid C parameters are excluded. |
| 1 | Add that output consists of bytes. `taken` selects a prefix of the input. |
| 2 | Quantifies over **every** valid continuation. It provides no new constraint on a call that destroys the last valid continuation. |
| 3–5 | Agree for the selected dictionary-free reading. Rule 5 also allows the dictionary substitution described above. |
| 6 | Add the wrapped kind and exactly six cumulative bytes. The implication goes from the return code to the facts about the header. |
| 7 | Agrees for the abstract request events. The per-call boolean needs justification when connected to C. |
| 8 | Say “after END, DATA_ERROR, MEM_ERROR or NEED_DICT”. `Z_BUF_ERROR` permits resumption. The explicit promises are the same return code, no consumption, no output and no request. Raw `adler` is unrestricted. |
| 9 | Agrees. Under `Finish` this row only excludes `Z_OK`. |
| 10 | Add the `Z_NEED_DICT` exception. On wrapped streams that return uses DICTID. Raw `adler` has no obligation. |
| 11 | State the inequality cumulatively at every return. A call may write 20 bytes while consuming zero. |
| 12 | Restrict to `No_flush` and `Sync_flush`. The unrestricted table row is false for the project's own `finish_no_room`. |
| 13 | Same restriction. The premise is about the input consumed **before** the current call. |
| 15 | The formula concerns consumption of a **whole valid wrapped stream**. It cannot by itself rule out reading some trailer bytes early or consuming a bad trailer. |
| 16 | Agrees. Any prefix of the newly supplied bytes may complete the stream. Zero additional input and zero remaining output are both allowed. |

For 12, 13 and 16 require no earlier final result, including a dictionary request, and no actual refusal on the current call. The value of `granted` on a call that made no request is immaterial here.

### Counters, callers and loops

**`counted` is the right abstraction for this profile, subject to counter width.** [The dictionary path](../../upstream/zlib/inflate.c#L702) explicitly increments input. [The trailer path](../../upstream/zlib/inflate.c#L1081) accounts for output and resets the local amount to avoid a second addition, including on a bad checksum. [The ordinary exit](../../upstream/zlib/inflate.c#L1140) restores the pointers before requesting the window and can return a memory error before updating totals. A repeated memory error moves nothing. I tested failures after an earlier two-byte header under all three flush modes. The totals remained 2 and 0 and the Adler value remained 1 despite the new output byte.

Keep mathematical lengths unbounded. The [public fields](../../upstream/zlib/zlib.h#L90) have type `uLong`. Require representable totals for literal equality to the public fields, or prove the C correspondence modulo the field width. A bound on each individual call is insufficient.

**`meets` has one explicit premise.** Its implication requires every input element in the entire trace to be a byte. Empty input is allowed. A later non-byte makes every earlier obligation vacuous. For compositional reasoning use a separate well-formed-input predicate and unconditional per-step predicate, or guard each prefix separately. The type restricts kind and flush. Initialization, preservation of library-owned fields, valid buffers and callbacks, and the exclusion of resets and dictionary setting are scope or C-side conditions. The relation imposes no particular input schedule. The [C check](../../upstream/zlib/inflate.c#L502) permits null `next_in` with zero available input and requires non-null `next_out` even at zero room. Correct the blanket null-pointer sentence.

**`follows` describes finite prefixes.** It gives the next non-skipping prefix but permits reoffering less than all the unused bytes at once. It requires `granted = true` on every call, even when no request occurred. Use `asked → granted` to express the intended condition, or document this normalization. With positive room, input supplied while any is left, and ordinary flush modes, 9 and 12 imply that a buffer error can occur only with no input left. Include `Z_NEED_DICT` among stops.

The length bound rules out arbitrarily long conforming prefixes. The stopping theorem assumes a final non-`Z_OK` call. The empty trace and a trace ending with `Z_OK` both satisfy `follows`. Once a total stepping function exists, prove that the driver can take its next step after each `Z_OK` and therefore reaches a stop within the bound. The cut-independence theorem compares status, output and input consumed for a valid stream. Wrapped checksum equality follows from 10 and can be added as a corollary. This theorem says nothing about equality of malformed-input outcomes.

**`pattern` and `result_of` agree with [`uncompr.c`](../../upstream/zlib/uncompr.c#L51) for the stated size range.** The model supplies all remaining input and room. It maps end to success, dictionary to data error and buffer error with no remaining input to data error. For larger sizes, C refills each side independently up to `UINT_MAX`. Prove the size precondition at the interface or add a chunked caller before claiming the full API. The current proof provides components of the stronger relation. A complete wrapper theorem still needs initialization, observed lengths, allocation classification, the two header results, and a completed execution. The existing proof of implication to Milestone 2 is sound.

### Why 15 and 16 should stay

The buffer-error proof uses 15 to rule out pending output after consuming a complete wrapped stream. It uses 16 to rule out a spurious buffer error when only validation remains. The proof needs the ordinary wrapped cases. Supporting the more general version of 16 also makes the other flush modes useful to callers.

I found no counterexample to 16 in scope. [The implementation](../../upstream/zlib/inflate.c#L471) has no extra block stop for `Z_SYNC_FLUSH`. A successful window allocation preserves the end result. On a wrapped completion the checksum path has already accounted for the output, so a first allocation on that finishing call is a **raw** test case.

I added counters to a temporary copy of the trial. The two numbers in the guide are totals across flush modes.

| Kind | No flush | Sync flush | Finish | Total |
|---|---:|---:|---:|---:|
| Wrapped completions | 1,909 | 1,015 | 324 | 3,248 |
| Raw completions | 2,750 | 1,470 | 484 | 4,704 |
| Raw completions with a new window granted on that call | 700 | 373 | 0 | 1,073 |

Independent C checks made 1,044 exact-room second calls per flush mode on five small streams, with fresh output buffers and with and without a trailing sentinel. Each mode included 90 calls with no room needed. Both ordinary modes included 402 new window grants on completion. All passed.

I independently classified all 65,536 CMF/FLG pairs under [`zlib_header`](../../spec/format/ZlibStream.v#L100). There were 65,470 invalid pairs, 34 valid dictionary pairs and 32 ordinary pairs. For the first two groups I supplied a fixed four-byte identifier and an extra byte, with capacities 0, 1 and 2. All 196,512 wrapper calls returned `Z_DATA_ERROR` and zero output, consuming two or six bytes respectively. Direct `inflate` distinguished the two statuses and preserved the dictionary identifier. These checks support the proposed special results. They sample one identifier and suffix.

## Smaller changes before preserving the spike

- Separate the expansion argument from `never_done`. Prove a bound on calls by actual bytes used plus bytes written plus one first. For the stronger bound, charge a match of at most 258 bytes to at least two code bits, a literal to at least one bit and a stored byte to eight. This suggests 129 output bytes per bit, hence 1,032 per input byte. Prove the accounting for every prefix, including pending copies, refusals, malformed and truncated inputs. A theorem about complete valid streams alone will not cover `loop_calls_any`.
- `holds_back` also violates 16 because the remaining 20 bytes fit in 63. Give it one byte of room to isolate 13. Give `will_not_start` insufficient room for the complete output to isolate 12. `reads_past` also violates 3. The comment about looping forever is inapplicable to `follows`, which stops at the first buffer error. With room one the failure is premature stopping. The comment on `reads_check_early` says zlib consumes six bytes. I measured five.
- The generator emits ten traces. Nine have proofs. List `aa_bytewise` as generated and pending. A configured refusal in `aa_finish_nine` never occurs. Label it accordingly. Encode `Sync_flush` explicitly before adding a sync case. The present formatter maps every non-finish value to `No_flush`.
- `laws2.c` exits successfully even after reporting a broken law. Fail on a broken check or an exhausted iteration limit. Its header tests infer the category from zlib's own answer. Use independent classification. `all.sh` rebuilds the scratch proofs and generated cases against built dependencies. The law trials run separately. The helper `build.sh` pipes compiler output through `head`, which can hide failure.
- Update [Step 6 and the exit criteria](../../docs/design/milestone-4.md) to name 0, 15, 16 and the agreed lifetime obligations. Clarify the scope of the [cut-independence claim](../../docs/design/milestone-4.md) and record the manual-versus-code choices for the four API entries. The current inline notes are a start.

## Reproducing the additional evidence

StreamReview.v uses the scratch modules under the `stream2` logical path and the same project load paths as `Audit.v`. I compiled it against a fresh build of those modules. Its ten `Print Assumptions` checks should all be closed on this draft. After strengthening the contract, the relevant positive witnesses should cease to compile and become rejection tests.

StreamChecks.c uses the headers and `libz.a` under `build/differential/pristine`. I compiled the driver with `-O1 -g -Wall -Wextra -fsanitize=address,undefined` in the offline project toolchain. All C checks ran against the pinned library. I left the project checkout and its scratch files unchanged.
