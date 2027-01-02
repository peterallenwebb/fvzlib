# The collaborator's second review of the table builder, and of the reading clients

Given to the assistant by the owner on 2027-01-01, late in the evening:
"Take a look at the review comments below and treat them as my own
unless you find mistakes." It is of `9f711a4` on the branch
`inflate-table-proven`, which took [the first review](inflate-table-review.md),
and of its child `c567c4a` on the branch `inflate-table-client`, which
holds the two clients that read back what `inflate_table` wrote. Neither
was merged or pushed then.

It is kept word for word but for two things. **Each link is made plain
words:** the review's own files are named as "the review's". **Its
title line is left out.** The line numbers are of the commits it
names, and the files have changed since.

The review came with three Rocq files, a patch, five Python scripts, a C
file and three shell scripts of its own. What was taken from them is in
[the response](inflate-table-followup-review-response.md). The scripts
are not in the repository.

Reviewed `9f711a4` on `inflate-table-proven` and its child `c567c4a` on `inflate-table-client`. The common mainline base is `581d50d`. The two earlier builder commits were covered in the previous review.

**I would take both branches as exploratory work, in order. I would hold the local merge for one short revision to the shared checker and a correction to the client guide.** None of my findings invalidates a current proof. Keep the switch decision and acceptance of trusted statements separate from merging the spikes.

## Findings

### 1. The check for every result can pass without checking a result

`9f711a4` · `tools/check_axioms.py:135–175,190–208`

The previous finding about execution axioms on printed C contracts is fixed. A printed `body_*` proof is held to the ordinary six even under `--also`. Each new spike also puts VST program verification in its ordinary audit. Keep both protections and the 12 self-tests.

The new check for **which proofs are printed** still has two gaps that I would close before merging a repository-wide checker.

- **An unused audit counts.** `--complete` collects names from every `*Audit.v`, while the Makefiles compile only `AxiomAudit.v` and `ExecutionAudit.v`. I put a result using an execution-only axiom in an ordinary module and its only print in `OldAudit.v`. The check passed. The result disappeared from the audit totals. A stale local file can therefore change the result of a build.
- **A mention of a filename counts as generation.** The exception for `onescript` applies to arbitrary files. I compiled two modules containing `body_same`. The first depended on an execution-only axiom. The second was closed and had the comment `(* Compare A.v. *)`. Printing only the second satisfied the default coverage check. This matters in directories without `--complete`. The actual `onescript` generator gives a much stronger test. It appends the source script verbatim to a generated module.

Three further cases passed under the current checker. It missed a `Local Lemma`, let a nested result stand for a top-level one of the same name, and accepted duplicate prints across the two audits. The last case inflates counts. The first two can hide omissions. Ten regression cases, including controls (the review's `audit_cases.py`)

**Current tree verified separately.** I checked the declarations and Rocq compiler indexes against the two actual audit files for each spike, then ran the audits. Every scanned result appears once. `TwoMain.first_table`, an opaque proof packaged as a `Definition`, is explicitly printed as well. Inventory check (the review's `inventory.py`)

| Spike | Ordinary list, closed | Ordinary list, nonempty | Execution file | Total |
|---|---:|---:|---:|---:|
| `switchended` | 41 | 7 | 10 | 58 |
| `tableproven` | 148 | 24 | 4 | 176 |
| `tableread` | 26 | 7 | 8 | 41 |
| **Total** | **215** | **38** | **22** | **275** |

Proposed checker patch (the review's `audit.patch`) · Patch test (the review's `try_patch.sh`)

The patch makes one complete invocation run both audits with their separate lists, rejects unrecognized audit files and duplicate prints, and narrows the script exception to generated modules with the source script as their exact suffix. It uses exact `File.result` names for the current flat modules. The original 12 self-tests passed on the branch. For the patch I adjusted one completeness test's printed control to be closed, since the combined check now reserves the additional list for the execution file. The patched 12 tests and all ten additional cases passed. I also reran the patched checker on `onescript` and the three split directories, and checked coverage of contract names across the tracked audit directories. It is a focused proposal for this tree. It still scans source text and assumes the current declaration and naming conventions. The other mixed directories retain their wider allowance for results outside the `body_*` naming rule. For nested modules or more varied syntax, use qualified compiler information. For an intentionally separate policy on execution theorems, review additions to `ExecutionAudit.v` in every change. A file name cannot establish a theorem's subject.

The patch targets the combined tip. Put its checker and first two Makefile changes on the parent branch and its `tableread` Makefile change on the child. Add the regression cases to the maintained tests.

### 2. The reading clients do not use the new size inequality

`c567c4a` · `spikes/tableread/README.md:256–267`, `OneMain.v:151–152`, `TwoMain.v:77–123,249–253,292–313`

Both client proofs destruct the successful `shown` result as `[Hc _]`. They retain the memory equality and discard the size inequality. In the two-call proof, `ltab_length` and `after_first` compute the 514-entry prefix and the original 930-entry suffix. `RoomExact.enough_after_lens` genuinely supplies the second call's room premise. The distinction matters because the guide claims the fixed clients demonstrate a general size argument.

I would replace that paragraph with the following.

> For these fixed inputs, the proof computes the table size and the unchanged suffix from the model. It uses the contract's memory equality to split the array and the general room theorem for the distance call. The size inequality is used in the general read-back proof in `tableproven/ReadBack.v`.

**Keep the size clause.** I proved the general result it enables, including the VST memory split.

- SplitBack.v (the review's `SplitBack.v`) uses `shown` for arbitrary initial contents and a successful table. The prefix has exactly the table length and preserves the encoded model entries. The suffix is precisely the corresponding suffix of the old array. For a root-9 LENS success in 1,444 entries it supplies the root-6 DISTS room premise on that suffix.
- SplitVST.v (the review's `SplitVST.v`) proves the corresponding `data_at` equality at the very pointer returned by `table_after`, given field compatibility and the original array length. It requires no concrete table computation. This discharges the split step for a future caller. The caller still has to establish the premises and prove its loads.

The two pure results are closed. The VST result uses five ordinary axioms. These are review proofs, outside the project. The fixed proofs can stay as they are.

### 3. Explain which part of a dynamic block the client represents

`spikes/tableread/readtwo.c:24–56` · `build/zlib-patched/inflate.c:793–795,887–909`

The client correctly demonstrates the shared output array, the two roots, the second table starting at the returned pointer and the linked reads. The 11-symbol LENS input is a valid builder exercise. It cannot be the LENS input passed by `inflate` for a dynamic block. That caller requires at least 257 symbols and requires a nonzero length for symbol 256, the end-of-block marker. Add this to the guide's limits alongside the separate length arrays. I would keep the small client.

I made a 23-byte raw Deflate example (the review's `vector.py`) with 258 LENS lengths, two DISTS lengths and the same link at 511. It reads both linked literals, then copies three bytes at distance two and ends. Both the RFC and zlib readings accept it. The resulting bytes are `09 0a 09 0a 09`.

- Dynamic.v (the review's `Dynamic.v`) proves both format relations, the decoded header lengths, the root sizes and the relevant model entries. All three results are closed.
- The C check (the review's `clients.py`) ran a variant with the lengths together, the second input at `lens + 258` and 288 work entries. All 21 checks passed. I also ran the public decoder (the review's `decode.c`) built from the project's patched sources. It consumed all 23 bytes, produced the expected five and returned `Z_STREAM_END`.

This is a useful next integration test. I proved the format and model facts and ran the C variant. The branch's VST proofs cover the original two fixed clients.

## Answers for the owner

**Merge order.** Ask for the checker revision on `inflate-table-proven` first. Bring that revision into `inflate-table-client`, correct its guide and check the combined tree. Then merge locally in that order. Keep the two spikes and the separate client spike. I would run one `make full` on the revised combined tip before publishing. There is no reason to wait for a general decoder proof or a return-value theorem to merge the exploratory work.

**Switch decision.** Choose the transformation. Preserve upstream C and distance coverage. After your reading, promote `EndSwitch.v` and its proof separately with T0005. Keep the census and test programs in spikes. Limit its initial application to explicitly named functions and check the computed result in the composed program.

Read `end_program` together with `leaves`, `end_stmt` and `end_cases`, then `EndSwitchSound.v:609–671`. In plain terms, if the changed whole Clight program never goes wrong, the original is safe and the two programs have the same observable behaviours. The new converse has the intended safety premise. This is a good statement to accept. It covers the switch change. The composition that also undoes structure splitting gives the inclusion needed to carry safety back. An unmatched selector with no default remains a separate case.

**Builder contract.** I would accept the revised shape for this proof. Read both `Whole.v:17–60` and `WholeEnded.v:16–58` with `WholeDefs.v:11–49`, `Bridge.tabv`, `RoomFor.room_for` and `RoomExact.room_exact_on_success`. The split-copy function excludes DISTS. The function with the additional break covers all three kinds. A successful return writes the overlay, advances by the table length, sets the root and now exposes the bound. Invalid preserves the table, pointer and root. Exceeding the fixed builder limit preserves the latter two and the table extent. Work contents are unspecified. The proof concerns partial correctness. The caller must still supply the lengths, constant tables, buffer ownership and room.

**Clients.** I accept both `main_spec` declarations for their purpose. The VST proofs rule out each early error return and establish zero on return. The split preserves the first table while the second call works on the suffix. The loads really do follow the stored link. The program equalities, the initial-memory proof and the unused `inflate_fixed` contract are appropriate.

For each original program, `OneWhole.v` and `TwoWhole.v` lines 89–111 give safety and behaviour inclusion under `more_permission_same_call`, `inline_calls_deterministic` and `outside_calls_within_reach`. These hypotheses are separate from the audit counts. Neither termination nor an execution-level zero exit code follows from those statements. For the next theorem, first aim for **every terminating execution returns zero** on the verified program. The existing inclusion transfers that property to the original. Termination is a separate proof.

**Five earlier readings.** These branches leave those texts unchanged. I would retain the previous recommendations. Your own readings remain open.

| Reading | Recommendation |
|---|---|
| Stream obligations and `uncompress2` | Use `lives_obliged` for all rules, retain 24–27 and the separate expansion bound, and read the standalone relation alongside the one over calls. |
| Dictionary drafts | Use `dlives_obliged` and `rlives_obliged`. Keep the first-byte rule across idle calls, the lifetime window rule and the limited guarantees after later raw replacements. |
| Step 3 | Accept the buffer-independence result for the five header and length bytes. Leave payload and history preservation open. |
| Short reader and whole call | Keep the separation between bit-buffer consumption and whole-call accounting, especially bytes written versus counters after allocation refusal. |
| `AnyWindow.v` | Use `Taken.taken` for the input domain. Distinguish the general window properties from equality of complete runs at 15 bits. |

## Smaller changes and checks

- **Switch census.** The current 15 units, 12 switches and nine syntactic candidates are correctly described. Four defaults are unreachable on this target. Keep `units.py`, but tighten its text check. I removed `uncompr_clight.prog` from the census and put the name in a comment. Both the script and Rocq then passed. Generate the list for the census or check the actual census expression with comments removed. Reproduction (the review's `units_case.py`)
- **Proof maintenance.** Keep the opaque first-table witness and `weaken_conjunct`. The two clients now repeat the positional processing of five globals followed by two skipped ones in `OneMain.v:94–95` and `TwoMain.v:178–179`. Move that into a common tactic which checks the identifiers. Localize the generated `__1195` type name. These improvements can follow the merge.
- **Tests.** Keep the failed first full run in the history. The corrected build covers the four scripts producing ten modules. Keep the negative tests with their stated interpretation as failures of particular proofs. I independently inverted each of the 30 source checks in turn, separately from the eight stock native variants. All returned their own check number. The C programs here include `inftrees.c` directly. The configured-library comparison in the normal build still covers only `adler32.c`.

## Verification record

I used the pinned offline toolchain with a read-only checkout. The rebuild (the review's `rebuild.sh`) used a Git archive of `c567c4a` and prebuilt dependencies. I rebuilt the switch spike including its ten negative tests, recompiled the three new table helper modules, verified the eight permitted differences in the two builder proofs, regenerated and compared the client translations, built both clients' VST and execution proofs, and reran all six audit files. Both stock clients and the eight altered native expectations passed under the configured sanitizers. The combined Makefile registers 40 spikes, with the intended dependencies of `tableread`.

I checked the saved logs and before/after digests. The first parent full run failed in `onescript` after 1,252 seconds. The repeat passed all 39 spikes in 8,749 seconds. The child spike's own build passed in 796 seconds, and its mainline run passed in 897 seconds. I did not repeat the complete repository builds, CI, the 34 table mutations or the 15 client proof mutations. No full run on the child was reported.

For reproduction, use the pinned image with the built branch mounted at `/fvzlib` and these files in a working directory. Examples and proof checks (the review's `examples.sh`) and the other scripts use temporary files. The unpatched audit demonstration reports five unexpected acceptances on purpose.

```sh
python3 -B audit_cases.py
sh try_patch.sh
sh examples.sh
sh rebuild.sh
```

The project checkout was left unchanged. No merge, push or external message was made.
