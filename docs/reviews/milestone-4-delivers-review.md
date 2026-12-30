# The collaborator's review of the branch with rules 25 and 26 proven

Given to the assistant by the owner on 2026-12-29: "Incorporate the
following review notes, and take the recommendations as my own
decisions unless you find significant issues with them:". It is of the
branch `milestone-4-delivers`, four commits above `a19858e`, to
`989b11c`, none of them merged or pushed then.

It is kept word for word but for three things. **Each link is made
plain words: the path from the repository's top, and the line.** The
line numbers are of commit `989b11c`, and the files have changed
since. **One section is left out, "Scratch tables".** It is of work on
the tables of codes that is scratch and is not in the repository, and
it stays with that work until the tables are a spike; what the owner
decided from it is in the account below. Where the rest speaks of the
tables it is kept. **And the path of the repository on the reviewer's
machine, in the command at the end, is written `<the repository>`.**

The files it names under `build/scratch` were scratch and are not in
the repository. The review came with Rocq files, Python scripts and
shell scripts of its own. They are not in the repository, and are
named here as "the review's". What the owner was given with it is
after it.

[What stands, and what was done](milestone-4-delivers-review-response.md)
is the assistant's account.

## The review

I reviewed the four commits from `a19858e` through `989b11c`, the owner’s questions (`build/scratch/night-review-2/OWNER.md`), and the scratch table proofs (`build/scratch/tables/NOTES.md`). The branch leaves `spec/` and set 1 unchanged. The scratch work has a separate disposition below.

**Hold the merge for three test fixes.** Require complete dictionary comparisons, replay the kept cases with refusals, and use the header the caller actually supplied. Correct the descriptions of bad input and `Z_FINISH` in the same pass. I found no disagreement between the model and zlib in the recorded or additional comparisons. I would keep the existing decision on exit criteria 3 and 4. The tighter proof and the tables can proceed separately.

### Findings on the branch

#### 1. The dictionary trial passes with no model answers

loop.py lines 272–277 (`spikes/dictionary/loop.py`, line 272) uses `zip(lines, outs, md)` without checking the length of `md`. run_all (`spikes/dictionary/rules.py`, line 77) checks the process status, then concatenates whatever lines it received. A model that reads its input and exits successfully without printing anything passed the trial with **356 loops and 85,412 calls**. It made zero comparisons. Extra trailing rows also disappear.

The recorded full run (`build/scratch/full-98.txt`, line 1833) does show 356 comparisons. I got the same count with the real model. This is a defect in what the test will accept on a later run.

Require one answer per script, in order, in each batch. Check names and operation counts on the initial dictionary search (`spikes/dictionary/loop.py`, line 140) too. Use strict zipping and assert that the comparison count equals the number of scripts whenever a model is requested. Add empty, missing-last, extra and reordered output tests. Reproduction (the review's `trial.sh`)

#### 2. Eight granting prefixes still lack a refusal replay

The rerun (`spikes/callbycall/test.py`, line 693) transforms the generated schedules and appends all 16 kept runs unchanged. The README acknowledges that exception. It matters to the previous review’s request to cover every distinct first request.

Ten kept runs grant a window. I compared the actual input slices, window, room and flush through the first request against the generated denial runs, ignoring allocator choices before a request. Only `far_copy_exact_room` and `f1_review_256` had an equivalent denial. The missing eight were

- `pending_copy`, `raw_end_asks`, `far_copy_exact_room_finish` and `changed_unused`
- `header_own`, `f1_beyond_256`, `f1_beyond_257` and `f1_review_257`

I replayed all 16 with denials (the review's `prefix.py`). Both zlib builds and the extracted model agreed on every row. Keep the original 16 as controls, add separately named denial copies, and check that each original grant is denied at the same first request. Changing every answer to refusal works here because the state allocation is granted and a failed window request is terminal.

There is also a reproducibility issue. The file writer (`spikes/callbycall/test.py`, line 644) runs before the substitution. `again/cases.txt` holds 327,566 original cases while `again/zlib.txt` and `again/model.txt` hold 245,624 rows with different names and policies. Keep the original set hash. Write the cases actually run or a compact manifest of their names, transformation, count and digest. Assert that no replay was lost or left granting. The current coverage gate (`spikes/callbycall/test.py`, line 875) skips the refusal run.

#### 3. The independent window check reads stale header bytes

own_window (`spikes/callbycall/test.py`, line 454) reads the original input once. Both the C harness (`spikes/callbycall/calls.c`, line 125) and the model driver (`spikes/callbycall/driver.ml`, line 101) allow edits relative to the current unconsumed position. This legal case makes the problem visible.

```text
edit zlib 0 0053000100feff41 0:4:n:g,8:4:n:g:0.28
```

The first call consumes nothing. The second changes the header to `28 53`. Both zlib builds and the model ask for **1,024 bytes**. The checker rejects that row and accepts it if I replace 1,024 with 32,768. Reproduction (the review's `header.py`)

Apply edits before each offer, advance by that row’s consumed count and retain the first two bytes actually used. At setting zero, require a valid header before a request. Use the same effective header for the coverage counters. This fix needs no change to the answer type. I found no size disagreement in the saved rows when I accounted for edits.

**Related checks.** refused_once (`spikes/callbycall/test.py`, line 398) accepts an initial `Z_MEM_ERROR` with no request. It skips mixed policies, and `own_window` records grants only. Together they accept a grant followed by a second, refused request. The two examples (the review's `trial.sh`) also pass the row shape checks. The differential comparison can still catch a one-sided error. Track unrequested, granted and refused states for every policy. Require a request on the first memory error, actual output on a requesting call, no further requests, and the documented idle replies after a denial. Check the release against that state. Several existing “right” rows have requests with zero output and should be updated together with the checks.

### Decisions on the streaming model

**Adopt the correction and integrate 25 and 26.** deflate_part (`spikes/streamobligations/Delivered.v`, line 119) applies to all raw bytes and to bytes after a valid plain zlib header. An identifier has no Deflate meaning. After dictionary acceptance, the phase rules (`spikes/dictionary/KeptBackRules.v`, line 43) supply the history and restart the data count. The common correction affects both rules. Keep the identifier regression (`spikes/streamobligations/DeliveredRuns.v`, line 230), partial stored block (`spikes/streamobligations/DeliveredRuns.v`, line 145) and three withheld-output examples (`spikes/dictionary/KeptBackRules.v`, line 116).

run_delivers (`spikes/wholecall/WholeDelivers.v`, line 162) and the dictionary proofs (`spikes/dictionary/DDelivers.v`, line 451) establish the proposed clauses on the modeled runs. I found no extra premise that assumes the desired output. The scope is continuing calls, cumulative used bytes, byte-valued inputs and the supported history phases. It does not prescribe timing inside an unfinished coded block or arbitrary raw dictionary replacement. Join the clauses to all three drafts and recheck the witnesses against the combined statements. Correct the stale comment (`spikes/wholecall/WholeDelivers.v`, line 10) saying the dictionary proofs are missing.

**Separate late detection from invented output.** BadData.v (`spikes/streamobligations/BadData.v`, line 114) establishes a finite trace with two `Z_OK` replies followed by `Z_BUF_ERROR` on empty input. Replace “for ever” (`docs/design/milestone-4.md`, line 1947) with the finite claim or prove a family of traces of arbitrary length. The late dynamic-header example rules out demanding a valid completion after every continuing call. It gives no reason to allow arbitrary output.

I proved an extra counterexample (the review's `ReportsAndInvents.v`) against the current drafts. On `78 9c 07` the decoder can return the correct `Z_DATA_ERROR` immediately **and write `hi`**. It meets the obligations, life, expansion bound and both delivery rules. A rule about the return code alone will leave this behavior admissible.

For the first block, I recommend a narrow clause like the invalid-header clause. At a fresh raw start or after a valid no-dictionary header, when the first Deflate byte is available and its block type is reserved, consume through that byte, return `Z_DATA_ERROR`, write nothing and request no window. Use the accumulated header across calls. The decoder dispatch (`upstream/zlib/inflate.c`, line 724) supports it. I checked 3,072 schedules (the review's `firstblock.py`) across every such byte, cuts before the byte, all three flushes, zero or ample room and both allocator policies at 32K. Both builds and the model agreed. This is evidence for a candidate clause, with a proof still owing. Keep exact general error timing in the function. A general guarantee on output before an error needs a relation to the successfully decoded items. A blanket ban on output at errors would lose legitimate preceding data.

**Keep the dictionary caller and tighten the bound.** zlib_common (`spikes/dictionary/DLoop.v`, line 341) and raw_common (`spikes/dictionary/DLoop.v`, line 688) derive the ten clauses from the drafts. The caller is realistic for a buffered finite source with the right dictionary, a granted window, positive output space, no `Z_FINISH` and some input whenever any remains. The draft theorems bound traces and identify their stopping answers. DCaller (`spikes/dictionary/DCaller.v`, line 240) supplies termination of the executable model. Count only `inflate` calls in `N + M + 1`.

The extra 1,031 comes from rounding up the initial history in DExpands (`spikes/dictionary/DExpands.v`, line 46). I proved (the review's `InitialHistory.v`, line 97) `length W ≤ 1032 × length U` in both going phases by carrying the initial history length separately. I also recompiled both caller proofs (the review's `tighter.sh`) with `1033 × length inp < allowed` per loop. A loop that exhausts its allowance returned only `Z_OK`, so every call did work. All these proofs are closed under the global context. Generalize the shared invariant and specialize it to zero for ordinary streams. This supplies a sufficient model bound and makes no claim of tightness for C.

**Keep the refusal suite beside set 1.** Keep all 13 mutant checks in the original suite. The four targeted checks in the refusal suite are reasonable. Require known differences for the four additional mutants the fixed sample already detects if that sample is pinned. Report the other five as undetected on that sample. I checked (the review's `controls.py`) that the 6,000-case sample contains no kept runs. The smaller build sample includes five granting controls. They account for every observed difference there in `asks-twice`, `window-kept` and `both-off`. Draw mutants from the denial cases separately. The window-dependent decoding changes need a separate argument before claiming equivalence across all refusal schedules. Add a Rocq predicate for admissible settings at the boundary, 8–15 for raw and 0 or 8–15 for wrapped. The edge trial (`spikes/callbycall/edge.c`, line 72) covers the intended settings. Its negative control failed as expected.

**Correct the trace before marking coverage.** I counted 97 entries in the five passages, 62 pending and 35 excluded. The strict checker passed. I found no missing passage or material split error. Lines 323 (`trace/inflate.toml`, line 323) and 422 (`trace/inflate.toml`, line 422) overstate `Z_FINISH`. It converts an otherwise `Z_OK` reply to `Z_BUF_ERROR`. A request for a dictionary or an error still wins. See the branch in C (`upstream/zlib/inflate.c`, line 1159) and the retained `dictionary_split_finish` and `bad_check_exact_finish` cases. Include the active-call and memory conditions on obligation 16. Obligation 10 (`trace/inflate.toml`, line 92) constrains counters after calls. The life record has no initial counter snapshot.

I would send nothing upstream now. Of the five observations, the missing `Z_MEM_ERROR` for inflateSetDictionary (`upstream/zlib/zlib.h`, line 929) is the clearest documentation suggestion. The incomplete-`Z_FINISH` window promise and the input-short return deserve clarification too. Treat “deferred to the first call” as imprecise and explain the distinction between bytes copied and bytes counted by `total_out` for Adler-32. The four fixed entries are intentional.

### What I checked

- Rebuilt the three proof groups (the review's `proofs.sh`) in temporary directories with the pinned toolchain and existing dependencies and generated case data. Their audits reported 166, 156 and 434 closed results, respectively. The scratch build (the review's `tables.sh`) produced 52 closed printouts in the default chain and 64 with `Inffixed`, `Fixed`, `FinalExamples` and my three checks. Add the boundary examples and fixed tables to the default target before promotion.
- Checked the saved full result files (the review's `saved.py`) against the set 1 digest and independently derived refusal schedules. Set 1 matched on 327,566 cases and 2,784,461 calls. The additional 245,608 matched on 2,087,555 calls. There were 160,182 actual requests across positions 1 through 41. I checked window size, one request at most, denials, later idle behavior and release. The SHA-256 of the derived cases in order, one LF per row excluding the 16 controls, is `5c1ad9afd798c95eb83d43b8b186babd8a237820400d7392485501d44285f01e`.
- Checked the saved sorting results (the review's `artifacts.py`) against independent stable ordering for non-invalid rows. The 3,164 cases comprise 2,170 builds, 30 room failures and 964 invalid lists. Invalid rows report the return code only. All seven altered outputs differ. The scratch runner (`build/scratch/tables/sortx/run.sh`) prints differences without enforcing the expected outcomes. Make those results affect exit status when promoting the spike.
- The existing full log (`build/scratch/full-98.txt`) ends with success in 7,014 seconds. I did not repeat the two-hour build, regenerate all long comparisons or replay the entire proof mutation suite. I ran the targeted checks above. `git diff --check main..HEAD` also found trailing blank lines at the ends of `DLoop.v` and `trace/inflate.toml`. The checkout remained clean.

After the fixes, rerun the focused regressions, strict trace check and affected spikes. Reuse the saved full rows for checker changes and rerun any schedules that change. Keep the five owner readings open. No merge, push or external message was made.

#### Repeating the checks

From the directory containing this report, review.sh (the review's `review.sh`) runs the checks in temporary directories. The commands depend on the project’s existing build, including generated `CaseRuns.v`, dependencies, scratch sources and saved rows. The following runs the focused checks.

```sh
podman run --rm --pull=never --network none --read-only \
  --userns=keep-id:uid=1000,gid=1000 \
  --volume <the repository>:/fvzlib:ro \
  --volume "$PWD":/review:ro --workdir /tmp \
  localhost/fvzlib-toolchain:c379c89c5e70 sh /review/review.sh focused
```

Use `archived` for both full saved suites and the extra denial cases, `trial` for dictionary and edge controls, `tables` for the extended scratch build, or `proofs` for the three branch audits. The negative tests document behavior at `989b11c`. Once the test defects are corrected, those checks should change their expectations.

## What the owner was given

The owner pasted the collaborator's summary with the words above. It
opens: "I reviewed all four commits through `989b11c` and the scratch
table proofs. **I would hold the merge for three test fixes.** The
underlying proofs look sound within their stated scope." Its table,
under "Before merging":

| Finding | Recommendation |
|---|---|
| The dictionary trial passes even when the model produces zero answers. | Require exactly one answer per script. |
| Eight hand-written granting cases lack equivalent refusal tests. | Add their refusal replays. I ran them independently and all matched. |
| The window checker can use obsolete header bytes after a caller edits unused input. | Calculate the window from the bytes actually consumed. |

And, under "Recommendations for the owner":

- "**Adopt the correction to rule 25 and integrate rules 25 and 26.**"
- "**Reconsider the bad-data decision.** I proved another
  counterexample in which a decoder reports the correct error
  immediately while inventing output. I propose a narrow additional
  obligation that excludes this behavior for a reserved first block
  type."
- "**Remove the extra 1,031 from the dictionary expansion bound.** I
  proved the tighter bound in Rocq and successfully recompiled both
  caller termination proofs using it."
- "**Keep refusal testing alongside set 1.** Retain the existing
  milestone decisions."
- "**Promote the table work to a separate spike.** Prioritize proving
  the 852- and 592-entry capacity bounds."

It says that the four entries of the fixed table that the scratch work
had not accounted for are resolved: "zlib's own generator deliberately
substitutes those values. I proved that applying its substitution
reproduces the literal table exactly." And that the reviewer rebuilt
and audited the three affected proof groups and the scratch proof
chain, read the log of the full build without repeating it, and left
the checkout unchanged.

One sentence of the summary is of the same scratch work as the section
left out above, and is left out with it.
