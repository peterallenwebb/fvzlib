# The collaborator's review of the branch `milestone-4-step-4`

Given to the assistant by the owner on 2026-12-26: "Take a look at this
review of the milestone-4-step-4 and let me know what you think". It is
of [spikes/shortread](../../spikes/shortread/README.md) as it stood at
commit `766f394`, the third of the branch.

It is kept word for word but for its links. Links into the repository
are made relative. **Their line numbers are of commit `766f394`,** and
the files have changed since. The review came with five Rocq files and
five scripts. Two of the Rocq files are now in
the spike, with their heads rewritten: `OneCaller.v` and `TotalCalls.v`,
and the links to them go there. The others are named in plain words:
they are not in the repository, and what was taken from them is said in
[the response](milestone-4-step-4-review-response.md).

**It is a review, not an instruction.** What the assistant checked of
it, what was done with each finding, and what the owner decided are in
the response.

---

# Pre-merge review of `milestone-4-step-4`

Reviewed all three commits from `main` at `9a1b53f` through `766f394`. The work is a spike. It leaves the accepted specification unchanged.

**I would request changes before merging.** Fix the early refusal in §1 and keep a regression test that fails on this branch. I would also correct the coverage claims in §2 and take the small performance improvement in §3. The owner can decide the contract change in §5 separately.

The decision to leave unread bytes with the caller works well. I checked a stored block containing `AB` with one byte of output room. After the call took six bytes and wrote `A`, I replaced the unread `B` with `C`. The next call ended with `AC`. The computed example (`ExamplesReview.v`, with the review) is worth retaining alongside the branch’s example that offers the same byte again.

## 1. An empty distance alphabet makes the model refuse one byte early

**High priority.** [Call.v](../../spikes/shortread/Call.v#L76) counts the shortest prefix on which its item reader refuses. This inherits a timing discrepancy in [Timing.v](../../spikes/shortread/Timing.v#L107), [Items.v](../../spikes/shortread/Items.v#L100) and [Fast.v](../../spikes/shortread/Fast.v#L102). The new wrapper exposes it too.

Use the raw bytes `0d c1 81 08 00 00 00 00 20 7f eb af`. This final dynamic block gives codes of length one to symbols 256 and 257. Both distance lengths are zero. The last available bit selects 257, which needs a distance. There are no bits left to read it.

| Input offered | Pinned zlib 1.4 | Step 4 model |
|---|---|---|
| 12 bytes | `Z_OK`, took 12 | `Z_DATA_ERROR`, took 12 |
| Append `00`, offer all 13 | `Z_DATA_ERROR`, took 13 | `Z_DATA_ERROR`, took 12 |
| Same 13, split 12 + 1 | `Z_OK` took 12, then `Z_DATA_ERROR` took 1 | `Z_DATA_ERROR` on call one |
| Change `af` to `2f` to select 256 | End, took 12 | End, took 12 |

All wrote zero bytes. I reproduced this with 1 and 258 bytes of room. Prepending `78 9c` gives the same discrepancy at 14 and 15 bytes. The wrapped control ends normally with checksum `00 00 00 01`.

[The format reader](../../spec/format/DeflateDecode.v#L161) finds no possible code, so even an empty bit string produces `Bad`. [zlib’s table builder](../../upstream/zlib/inftrees.c#L126) creates two invalid entries of width **one**. [The distance step](../../upstream/zlib/inflate.c#L985) obtains that bit before reporting the invalid entry. The previous review found similar timing in the code-length alphabet. This one occurs later, while decoding a match. Update the [claim about zlib](../../spikes/shortread/Call.v#L27) to explain that the minimum is relative to the item reader.

[Refusal soundness](../../spikes/shortread/CallRefuse.v#L710) still holds. No continuation of this prefix can complete a valid stream. The observable difference is *when* the caller learns that and which bytes remain available.

**Suggested fix.** At the distance read in both zlib-timed item readers, turn `Bad` on zero available bits into `Short`. Preserve all successes and leave the general Milestone 2 reader alone. Rejecting the table at construction would break the valid control. `Distance.v` (with the review) proves the local success, continuation and short-read properties. The temporary extraction (`prototype.sh`, with the review) changed the fast path and matched C on every row above and its wrapped counterpart. The integrated slow and fast proofs still need to be updated.

Add these to the [kept raw cases](../../spikes/shortread/trial.py#L115) and an always-run wrapped set. Update [the comparison against the plain reader](../../spikes/shortread/trial.py#L380) to expect this additional timing difference. Keep the exact counts on the refusing calls.

## 2. The wrapped trial often changes something other than the checksum

**Medium priority.** [The generator](../../spikes/shortread/ztrial.py#L67) flips the last file byte or removes one to four bytes. [The README](../../spikes/shortread/README.md#L1254) and [design](../../docs/design/milestone-4.md#L653) describe a stronger test. I classified all 1,127 eligible original inputs using the pinned C driver with room to spare.

| First call | Count |
|---|---:|
| End exactly at the file boundary | 112 |
| End with a suffix | 90 |
| Still waiting for input | 750 |
| Data error | 170 |
| Dictionary request | 5 |

For `bytes_after_the_stream`, zlib ends at byte 9 of `789c4b040000620062070707`. Flipping byte 12 leaves the checksum intact. All 90 such suffix cases still end, as do two more after the flip. Of the nonempty truncations, 62 still end successfully. The comparisons are useful. Their count cannot establish how many wrong or partial checksums were tested.

Keep these byte mutations under descriptive labels. For each original that reaches end, use the pinned consumed length `u`. Flip byte `u - 1` (zero based) and cut at each of `u - 4` through `u - 1`. Include exact output room and one extra byte. [The independent C trial](../../spikes/streamobligations/trials.c#L267) already uses the correct boundary.

**Header coverage.** [The default stride of eight](../../spikes/shortread/ztrial.py#L238) picks 8,184 invalid headers, eight dictionary headers and **zero of the 32 valid plain headers** in this dedicated sweep. Other inputs do exercise plain headers. Each sweep record contains eight bytes, including an empty body and a checksum. The cuts are 8 and 1+7. Always include all 66 valid pairs, sample the invalid ones, and test the bare pairs as well as the records. Print the actual coverage and check both output line counts against the number of input cases. For dictionary cases, comparing the identifier in `ZAsked` with `z.adler` would complement the current status and byte counts.

**Supplementary result.** I ran all 65,536 bare pairs whole and split after one byte. All 131,072 cases matched C. For the 202 inputs reaching end, I also tried a wrong fourth byte, a wrong first byte with two sentinel bytes, each correct prefix of length 0–3, and each conflicting prefix of length 1–3. All 6,868 cases (13,214 calls) matched. This is a gap in what the current trial demonstrates. I found no checksum or header discrepancy in those additional tests.

## 3. Checking the trailer reverses the full output in quadratic time

**Medium priority.** [check_part](../../spikes/shortread/ZCall.v#L105) calls [data_f](../../spikes/shortread/ZCall.v#L525) to compute Adler-32. Its extracted `rev` repeatedly appends a singleton. The driver’s efficient output conversion does not help this path. The raw time check misses the wrapper, and [ztrial.py](../../spikes/shortread/ztrial.py#L170) omits the longest wrapped input.

Replace `rev newest_first` with `rev_append newest_first []`. same_data (`ExamplesReview.v`, with the review) proves the equality using `rev_append_rev` and `app_nil_r`. Apply the same rewrite in [data_f_same](../../spikes/shortread/ZCallOne.v#L244). I extracted both versions and compared every trace with C. The first three runs used 65,536 bytes of room. The last two include the longest corpus input.

| Case | Current | Linear reversal |
|---|---:|---:|
| 16,384 copies of A | 1.85 s | 0.077 s |
| 32,768 copies of A | 11.93 s | 0.144 s |
| `built_window_filled_in_one_call`, 32,802 bytes | 12.54 s | 0.565 s |
| All 1,128 nonempty wrapped inputs, room for all output | 23.13 s | 9.11 s |
| Same inputs, 4,096 bytes of room per call | 24.78 s | 9.63 s |

These are individual wall times during a concurrent build. A second run on the corpus example gave 12.62 s and 0.559 s. Both versions finished each wrapped sweep within a minute. Add that sweep to the trial and report its time separately. If extracting `zok`, use the change in room to detect output progress, with [call_room](../../spikes/shortread/CallAny.v#L77) as the starting point. Reconstructing both complete outputs at each call is expensive even with linear reversal.

## 4. State both halves of obligation 14 for one caller

[CallGives.v](../../spikes/shortread/CallGives.v#L623) proves the valid-stream theorem for `zgives`. It continues on `ZFull` and `ZWants`. [CallAny.v](../../spikes/shortread/CallAny.v#L435) uses `zok` for the arbitrary-input bound. It also requires progress before continuing. For a valid stream, positive offers and positive room, this distinction can be eliminated.

- [OneCaller.v](../../spikes/shortread/OneCaller.v) proves `valid_stream_ok` for the fast, exact `zok` caller. A schedule of at least `N + M + 1` positive offers suffices. The loop reaches `ZEnd` within the bound, writes exactly the specified data and leaves precisely the suffix. The branch’s `step`, `took_within` and `call_takes_or_writes` supply the main argument.
- [TotalCalls.v](../../spikes/shortread/TotalCalls.v) proves that the exact wrapped call returns `Some` at every state reachable from the start through `calls_take`, even for incomplete input or zero room. Each successful item consumes bits, which justifies the internal recursion limit. I would add both results to the axiom audit.

**Preserve the distinction between a bound and termination.** [The arbitrary-input inequality](../../spikes/shortread/CallAny.v#L577) is valid for any finite schedule. The output of `zok` can also represent a schedule that ran out. For the first five bytes of `of_21_a`, the schedules `[(2,1),(3,1)]` and `[(5,1),(1,1)]` have the same observed result (`ExamplesReview.v`, with the review). The first ran out after a productive call. The second stopped on a no-progress return. The `None` branch also counts a call, though the reachable-state proof rules it out here.

For [Step 6](../../docs/design/milestone-4.md#L421), return separate outcomes for a real stop, an exhausted schedule and an internal failure. Show that extending the schedule after a real stop changes nothing. Use an independently established expansion bound for eventual termination on arbitrary input. I would keep this as follow-up work. The scope here remains a 32 KiB window, `Z_NO_FLUSH`, no allocator model and no dictionary installation.

## 5. Owner decision on an incomplete checksum

**Adopt the proposed rule for zero to three checksum bytes**, under the same active-history and allocation conditions as [obligations 16 and 21](../../spikes/streamobligations/InflateStream.v#L313). [The existing example](../../spikes/streamobligations/StillAdmitted.v#L79) shows why the exact-room case still matters.

For a wrapped call let `A = all_used h ++ given c`. Suppose `data_in A data after`, `length after < 4` and enough room for the remaining data. Require that cumulative input used is `A`, cumulative output is `data`, and the return is `Z_OK` or `Z_BUF_ERROR`. Let obligation 9 choose between them. This covers a partial checksum already inconsistent with the correct value. For example, `78 9c 4b 04 00 00 63` still waits after producing `a`. Requiring only that consumption and output reach the right lengths would allow a premature data error in that case.

[Law 48](../../spikes/streamobligations/trials.c#L242) checked the lengths on 24,208 calls, including whole wrong checks. Nearby checks constrain the status and output. `Trailer.v` (with the review) formalizes the narrower proposal as an **extra premise** and proves its consequence. For a completed linked `uncompress2` run with memory granted and exact or spare room, the result is `Z_DATA_ERROR`, the whole source is consumed, and the destination begins with the complete data with the correct reported length. This is a conditional result. The owner still needs to accept the rule, and a decoder must satisfy it.

## Small corrections

- [ZCall.v](../../spikes/shortread/ZCall.v#L43) still calls the three `took` conditions outstanding. Point to [CallTook.v](../../spikes/shortread/CallTook.v#L452). Update the [README summary](../../spikes/shortread/README.md#L1434) that still lists the wrapper and its checksum as missing.
- When summarizing [Needs.v](../../spikes/shortread/Needs.v#L35), retain the hypothesis that the extended input yields a successful read. A short read alone promises no such extension.
- Both [the C driver](../../spikes/shortread/pieces.c#L140) and [the model driver](../../spikes/shortread/driver.ml#L374) retry on a full output buffer, including zero bytes written into zero room. Reject an all-zero cyclic room list or impose a call limit before expanding zero-room tests. The current generated room lists avoid this loop.

## Checks and reproduction

I ran `git diff --check main...HEAD` and rebuilt the two spike targets in scratch space in the pinned offline toolchain, reusing the existing format/API build products, pristine source and differential corpus. The source checkout was read-only. The stream-obligations C trial passed 9,014,977 checks on 1,129 wrapped and 1,859 raw inputs. The default `shortread` build passed both trials. All 48 deliberately wrong versions failed as expected. All 217 audited results were closed. The raw trial sampled one in four inputs for cuts and ran all 1,858 nonempty inputs whole. The wrapped trial sampled one in eight and compared 187,608 calls. The additional examples in §1 fall outside those runs.

All five review files compiled in Rocq. The printed results were closed under the global context. The rule in `Trailer.v` is an explicit argument. The prototype exercises the modified fast reader on selected cases. It supplies no full-model equivalence proof. I did not run the repository-wide `make full` or the unsampled `trial-all`.

To reproduce, use the project toolchain with the built branch at `/fvzlib` and this directory mounted at `/review`. The source and review directories may both be read-only. The scripts build in temporary directories.

```sh
sh /review/verify.sh
sh /review/prototype.sh
sh /review/bench.sh
cd /fvzlib/build/shortread
python3 -B /review/coverage.py
```

`verify.sh` (with the review) checks the proofs, prints the branch discrepancies beside the C results and classifies the corpus. `prototype.sh` (with the review) requires exact agreement on the focused examples (`cases.py`, with the review). `bench.sh` (with the review) extracts the linear variant. `coverage.py` (with the review) compares bare pairs and mutations at measured stream boundaries. The computed branch discrepancies in `ExamplesReview.v` intentionally describe `766f394` and should change after the fix.
