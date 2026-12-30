# The collaborator's review of `main` and the two branches of 2026-12-30

Given to the assistant by the owner on 2026-12-30: "Here is a review
from our collaborator. Take the recommendations and decisions as my
own, unless you have a strong objection." It is the eighth review of
Milestone 4. It is of local `main` at `432cfee`, then six commits
above the remote, and of the two branches off it, `dictionary-reserved`
at `6d7a07d` and `tables-of-codes` at `3deadad`, neither merged or
pushed then.

It is kept word for word but for two things. **Each link is made plain
words:** the review's own files are named as "the review's". **Its
title line is left out.** The line numbers are of the commits it
names, and the files have changed since.

The review came with five Rocq files, Python scripts and shell scripts
of its own. The proofs of the five Rocq files are taken into the
repository, as the account says; the scripts are not in the repository. The files it
names under `build/scratch`, and the scratch proof about zlib's C,
`TableRefused.v` and `c.sh`, are scratch and are not in the repository
either.

[What stands, and what was done](milestone-4-branches-review-response.md)
is the assistant's account. What the owner was given with the review
is after it.

## The review

30 December 2026 · Commit references below are local. Paths and line numbers refer to the named commit. The checkout was clean on `main`. I made no changes to it.

## Recommendation to the owner

| Revision | Decision |
|---|---|
| `main` at `432cfee`, including `milestone-4-delivers` at `32f5b2b` | **Yes, authorize a normal push of these six commits** if the remote still points at `a19858e`. The last commit only records the merge. I found no reason to rewrite it or hold the tested changes for the two follow-ups. |
| `dictionary-reserved` at `6d7a07d` | **Keep the rule and fix the test before merging.** I would merge this one first. It also fixes the dictionary counts in the top README from 109/434 to 119/459. The corresponding counts on local main are 110/437. |
| `tables-of-codes` at `3deadad` | **Keep the spike and harden its comparisons before merging.** Keep it in the top-level `SPIKES` list. The table room proof is substantial enough to stand on its own. Completing the C proof can be separate work. |

Both follow-ups are one commit from `432cfee`. A three-way merge preview found conflict markers only at the end of `docs/history/milestone-4.md`. Preserve both entries in chronological order and check the automatically combined README for both rows. Run each corrected spike, the tables long test and one `make full` on the combined candidate with all 37 spikes. The push workflow omits spikes. The recorded full run covers 36.

## Fix before merging the follow-ups

### 1. A table decode check can pass without any results

`3deadad` · `spikes/tables/test.py` lines 66–94, 145–158 and 177–213 · `driver.ml` lines 65–84

I ran the test on 138 lists with a single change to the ordinary decode output. I kept all 95 table names and stripped all 20 fields after each name. The suite printed zero for all four outcomes, claimed that every code gave its entry, passed all eight altered answers and exited **0**. The test checks the number of lines and sums whichever fields happen to exist. A missing error field counts as zero. Separately, a bad reckoning followed by a good duplicate for the same name is accepted. An empty response to the deliberately wrong reckoning can satisfy `wrong == rows`.

Require one complete row per expected successful name, in order or by unique key. Validate labels, booleans, nonnegative counters and exactly 50 draws per table across the six draw outcomes. Check all three error counters on each good row. Verify names, result shape and coverage on the wrong versions before crediting a semantic difference. Reject missing, duplicated, truncated and relabelled rows in regression tests. Reproduction (the review's `guards.py`) · Runner (the review's `guards.sh`) · Stricter replay (the review's `tables.py`)

**The actual run was good.** I matched every saved model row to its input and zlib row, including 8,151,536 entries. I reran the built model's decode and count passes. All 71,969 successful tables accounted for 3,598,450 draws. There were zero differences, unwritten lookups or wrong code entries. All 57,859 complete-code counts matched.

### 2. The dictionary memory test cannot accept its own expected answer

`6d7a07d` · `spikes/dictionary/reserved.py` lines 95–136 and 147–177

The ordinary test requires `req == 0`. The altered rule then conjoins `req == 1`. I supplied an otherwise correct row with each of those two values. The altered rule failed both. Its reported 23,994 failures provide no evidence about the memory check. Choose one expected value before comparing. Include a changed answer that requests memory and verify that the ordinary rule rejects it and the altered rule accepts it. Keep the separate Rocq mutation tests and the new intermediate compilation support in `wrong.py`.

The outer runner verifies the script names and row count. Inside a row, `zip` silently drops a missing final operation and the parsed output bytes go unused. I reproduced acceptance of both a truncated row and a row with a stray output byte. Use `dtrial.well_formed`, validate the parsed output, and require the intended dictionary acceptance and exactly one first-byte check. Report malformed trial data separately from an expected failure of an altered rule.

I replayed all **23,994** ordinary scripts with additional validation. All passed, with 16,974 wrapped and 7,020 raw. The generator at lines 45–90 never gives an empty input call between acceptance and the reserved byte. The wrapped case immediately reoffers the whole stream, including in its nominal bytewise schedule. That misses the transition from `Asked _ (Some _)` into `Going _ [] W`. Add empty calls and preserve the chosen cuts after acceptance. I ran **768** additional scripts covering all 64 reserved bytes, both kinds at 32 KiB, three flushes and two room settings after two empty calls. zlib and the model agreed. Reproduction and extra schedules (the review's `dictionary.py`) · Runner (the review's `dictionary.sh`)

## Clarify before accepting the specifications

### A complete lifetime currently gives a weaker promise than the call rules

`432cfee` · `spikes/streamobligations/InflateStream.v` lines 635 and 692–699 · `spikes/dictionary/DLife.v` lines 72–83 on both revisions

A caller given only `lives` gets `meets`. Likewise `dlives` and `rlives` instantiate `lives_with` with `dmeets` and `rmeets`. Those interfaces omit rules 25–27. I proved that the existing `reports_and_invents_life` satisfies `lives` while its calls fail `obliged`. It reports a reserved first block immediately and writes two invented bytes in that very call.

Keep the weaker predicates for existing proofs. Give clients a named conjunction of `lives k l` and `obliged k (calls l)`, and use `lives_with dobliged` and `lives_with robliged` for the dictionary versions. The review's `Lives.v` proves the gap and the three positive composition results for model runs. This is an interface issue. The model proofs already supply what is needed.

### Keep the expansion bound separate and explicit

The review's `Expansion.v` proves that `obliged` alone admits a raw call that uses the four bytes from `BadData.four`, reports `Z_DATA_ERROR` and returns any chosen byte list within the offered room. In particular, 4,129 bytes exceed the 4,128 allowed by `expands_within`. No stream can start with those four bytes, the call is final, and the first block type is dynamic. Rules 2, 25–26 and 27 therefore do not constrain this output.

This is an abstract counterexample within the owner's deliberate limit for other malformed data. Keep it with the examples the design asks for under exit criterion 1. Keep the earlier decision to state the bound separately. Cite the model proofs wherever a caller relies on it, especially termination on arbitrary input. The example says nothing about actual output from zlib or the executable model. The tighter dictionary proof correctly excludes initial history from produced data.

In the Rocq comments and README, replace “1 to 24” by the design's actual numbering, 0–10, 13 and 15–24. Update “to be established” to distinguish the proved model bound from the outstanding C work. In `InflateStream.v` near line 580, the references for the end and data error should be 3/16 and 5. Rule 6 concerns a dictionary.

## Advice on the five readings

1. **Stream obligations and the two `uncompress2` relations.** Keep rule 24 and the corrected 25–27. Rule 24 constrains the next byte when input remains unread. Rules 25–26 require delivery through whole blocks and the available data of a partially read stored block, subject to room. The header guard correctly excludes a dictionary identifier. Rule 27 adds consumption, output and allocation to the error requirement. Retain the stated limits on read-ahead with no room and on unfinished coded blocks. Read `Uncompress2.v` together with `Uncompress2Calls.v`. The latter connects the lengths to actual calls, including a call denied a window. Keep the short-source, wrong-check and cut-check clauses. Resolve the two interface points above before freezing this text.
2. **Dictionary drafts.** Keep the third conjunct in both drafts. Before acceptance the applicable ordinary rule remains in force. After acceptance the test is for the first Deflate byte, even following idle calls. Keep `data_after` as a relation allowing an arbitrary byte suffix until the check is considered. Keep one window across both operations and the promise of data for a raw stream given one initial dictionary. Later replacements retain the stated bounds, counter and memory rules. Update the description of criterion 9 in `docs/design/milestone-4.md` and the exclusions in both drafts to reflect rule 27. Describe `RFree` precisely. The sentence “nothing is said” in the dictionary README at about line 1523 is too broad.
3. **Step 3.** Accept the existing slice. `between`, `inflate_piece_spec`, `feed2` and `feed_each` show why an earlier input buffer may be overwritten and why a second call may have new buffers. The slice consumes up to the five bytes of a nonempty stored block's header and lengths. It produces no payload. Keep the existing criterion decision and leave preservation of produced output and history for a later proof.
4. **The short reader and whole call.** Keep the split. The short reader retains bits of taken bytes and leaves untouched bytes to the caller. The whole call handles flush, allocation, counters and final status. An allocator refusal may leave bytes written but counters unchanged. Keep this distinction visible in caller proofs. Exact timing of rejection by the C implementation still rests on comparison. Retain the loop bound and the distinction between a real stop, exhausted fuel and an unanswered call.
5. **`AnyWindow.v`.** Keep it as the tested step 5 model. The theorem at `AnyWindow15.v:304` identifies runs starting with 15 bits with the 32 KiB model. Carry an explicit domain predicate for further theorems, 8–15 for raw and zero or 8–15 for wrapped. Zero selects the wrapped header's window. Keep the smaller-window results scoped to the tested cases. The 2,988 fixed inputs took 22.3 s and 10.7 s, both below 60 s. Retain the criterion, record the run conditions and repeat timings before claiming a performance change.

These are review recommendations. The owner's own readings remain open.

## Tables and the scratch C proof

The room argument addresses the hard direction. `Room.v:251–317` covers the possible histograms, justifies the packed key and computes bounds inside Rocq. `Count.v:55–69` and `Enough.v:247–289` connect an attempted early capacity failure to that count and exclude it for the default dynamic roots and symbol limits. The exact examples cover both maxima. Keep the separate treatment of fixed tables.

- **State the count theorem narrowly.** The README at lines 159–166 describes the loop's count from any state. `make_count` has invariant hypotheses and its successful branch concludes `True`. It suffices to exclude early failure. The review's `Returned.v` adds the complementary result that any successfully returned literal/length and distance lists have lengths at most 852 and 592 and a combined length at most 1,444. This gives a useful model lemma for the later proof of placement in C. It does not prove exact equality to the search count.
- **Distinguish builder tests from caller coverage.** There were 117 code-length lists above seven bits, all rejected, and 20,356 successful literal/length tables without symbol 256. Keep such tests and label them. The generator at `gen.py:72` caps a perturbed length at 15 even for the code-length alphabet. The 756 capacity refusals all used other roots or exceeded the default symbol limits. Clean up trailing whitespace at `Fixed.v:237`.
- **Reuse the small proofs.** The review's `TableReview.v` still compiles against this branch. It gives the literal-code equivalence under the end-of-block guard, the fixed generator's four-entry adjustment and the all-zero code-length example. Next tie `safe` to the actual `make` transitions and prove how the consumers interpret reachable entries, including the all-zero case.
- **Keep the VST result scoped to its contract.** I rebuilt `TableRefused.v:191` against a byte-identical copy of the branch model. It proves return −1 for the refusal path of the split Clight body, with valid lengths and the stated count, root and share premises, preserving the lens and bits resources. The six allowed assumptions were the only ones printed. The review's `Refusal.v` proves the scratch predicate equivalent to the model returning `Invalid` at any root. Share that definition when promoting the result. The converse for C, successful construction and return +1 remain open. In scratch, `c.sh` pipes the compiler through filters and prints a time regardless of status. Check the compiler exit directly and require each wrong version to fail for its intended reason. A proof script ceasing to match its statement is weaker evidence.

## Verification record

- Rebuilt the proof groups from the named Git revisions in temporary directories using the pinned offline toolchain, existing dependencies and generated case file. The axiom audit closed 175 stream, 241 whole-call, 459 dictionary and 73 table results. The ten additional results checked in the five companion Rocq files also closed without axioms. Rebuild (the review's `rebuild.sh`) · Review proofs (the review's `proofs.sh`) · Scratch check (the review's `vst.sh`)
- Reconstructed the refused inputs from set 1 and verified both manifest hashes. Compared the complete saved rows, counts and window accounting for 327,566 cases with 2,784,461 calls and 245,640 replay cases with 2,087,613 calls. The latter comprise 245,608 derived cases, 16 original controls and 16 refused copies. Replay (the review's `saved.py`)
- Reran 135,936 ordinary reserved-block schedules, the edited-header check, and 356 dictionary loops with 85,412 inflate calls. The dictionary trial now rejects a model returning no rows. Focused tests (the review's `main.sh`) · Header (the review's `header.py`)
- The recorded before/after tree digests matched for each of the three check sequences. I inspected the full, mainline and mutation logs. I relied on the existing logs for the full builds and the complete mutation suites. I did not contact the remote, merge or push. The companion scripts assume the project's built artifacts under `/fvzlib` and a writable temporary directory. The branch tips and the remote-tracking ref describe the local repository at review time.

## What the owner was given with it

The owner gave the review with this summary of it, also the
collaborator's. Its two links, to the review and to its files, are
left out.

> ## Branch recommendations
>
> | Branch | Recommendation |
> |---|---|
> | `main` at `432cfee` | **Authorize the push.** The previous review's corrections hold up. |
> | `dictionary-reserved` | **Fix two test deficiencies, then merge.** Keep rule 27 as the third conjunct. |
> | `tables-of-codes` | **Harden the test harness, then merge.** The room proof is convincing. |
>
> Run `make full` on the combined result with all 37 spikes. I confirmed that the merge conflict is confined to the history file.
>
> ## Principal findings
>
> - **The tables test can pass without decoding anything.** I removed every result field from 95 decode rows and the test still exited successfully. A stricter replay of the actual 71,969 tables passed.
> - **The dictionary memory mutation is contradictory.** It requires the request count to equal both zero and one. The checker also accepts truncated answers. All 23,994 original scripts passed my independent validation, as did 768 additional scripts exercising empty calls after dictionary acceptance.
> - **The lifecycle relations omit rules 25–27.** I proved that `lives` still accepts an existing invented-output example that `obliged` rejects. I supplied proofs showing how to strengthen the lifecycle guarantees.
> - **The expansion bound remains genuinely separate.** I constructed a Rocq counterexample satisfying `obliged` while exceeding the bound. This falls within the deliberate limitation concerning malformed data and should be recorded explicitly.
>
> ## The five outstanding readings
>
> I recommend retaining all five designs, subject to the specification clarifications above. In particular, I would retain the dictionary phases, the limited scope of step 3, the separation between the short reader and whole call, and `AnyWindow.v` as the tested smaller-window model.
>
> I also supplied proofs of the combined 1,444-entry table bound and the equivalence between the scratch VST refusal predicate and the model's `Invalid` result.
>
> **Verification:** I independently rebuilt the four relevant proof groups, covering 948 audited results, and compiled ten supplementary results without axioms. I verified the saved whole-set comparisons and reproduced the scratch VST proof. I relied on the existing logs for the complete long builds and mutation suites.
>
> Nothing was merged or pushed. The fvzlib checkout remains clean.
