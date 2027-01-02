# The collaborator's review of the three spikes about a dynamic block's tables

Given to the assistant by the owner on 2027-01-02, in the morning:
"Collaborator's recommendations. Take them as my own if there are no
mistakes in them". It is of local `main` at `2aca761`, which held the
table builder and the reading clients and was eight commits ahead of
the remote, and of three commits above it, each on its own branch and
none merged or pushed: `a262426` on `inflate-table-fed`, `7209fe7` on
`table-lookup` and `3430172` on `tables-asked`.

It is kept word for word but for two things. **Each link is made plain
words:** the review's own files are named as "the review's". **Its
title line is left out.** The line numbers are of the commits it
names, and the files have changed since.

The review came with four Rocq files, three patches, two Python scripts
and five shell scripts of its own. What was taken from them is in
[the response](dynamic-tables-review-response.md). The scripts are not
in the repository.

Reviewed 2027-01-02 against local `main` at `2aca761` and the three commits through `3430172`. Source references below use those revisions. The checkout was clean. I made no changes to it or to any Git refs.

## Recommendation to the owner

Keep all three spikes. The strongest new result is that the caller can meet the builder's actual preconditions inside transformed `inflate`, including the variable offset and remaining room for the second table. I found two ways checks can pass without doing all the intended work and two overstatements about the dynamic header. I found no reason to discard the proofs.

| Branch | Recommendation |
|---|---|
| Local `main` · `2aca761` | Add the audit scanner fix below and rerun its tests and affected audits. Then push just `main` by normal fast-forward after refreshing the remote ref. The local `origin/main` was `581d50d`, eight commits behind. There is no need to wait for the new spikes. The older builder and reading-client tips are already ancestors. |
| `inflate-table-fed` · `a262426` | Accept for its stated purpose. Clarify the comment on `main_spec`. Merge first. A stronger client result can follow separately. |
| `table-lookup` · `7209fe7` | Fix the comparison and add a regression test before merging second. Remove the extra final blank lines in `LookCases.v` and `LookProof.v`. |
| `tables-asked` · `3430172` | Correct the coverage and all-zero claims, and take the small proof generalization. Merge last after a combined check. No reason to wait for all of `CODELENS`. |

Keep the commits distinct. Bring the corrected parent into each child before testing it. The lookup proof does not require the input-fed client. The third actually uses `tableinput`'s split lemmas but does not import `tablelookup`. Run one `make full` on the final candidate with all 43 spikes before publishing the combined work. The normal push workflow omits them. Retire branch names once the corresponding tips and corrections are preserved on published main.

## Findings to address before landing

### 1. A comment can still hide a declaration from the audit

`tools/check_axioms.py:90–119` removes comments without leaving a separator. Rocq accepts `Lemma(* contract *)body_gap`. The scanner sees `Lemmabody_gap`. In a small compiled example the checker accepted an audit printing just a different, closed lemma. It missed an unprinted contract depending on a further axiom in ordinary mode. With `--complete` it also missed an unprinted lemma with a nested comment as its separator.

Leave a space when entering an outer comment. Patch with both tests (the review's `checker.patch`) · Reproduction (the review's `audit.sh`). The existing 31 cases passed. With the new cases, the original scanner passed 31 of 33 and the revised one passed 33 of 33. Comparing all 576 tracked Rocq files at the tip gave identical declarations, module matches and audit sentences. I found no missing current result due to this issue.

The earlier fixes work. All ten follow-up cases behaved as expected. The switch census covered the 15 translated units and rejected all six altered copies. Keep the explicit manual review of proofs ending a `Definition` or `Instance` and of the subjects assigned to `ExecutionAudit.v`.

### 2. The random lookup comparison accepts missing answers

`spikes/tablelookup/run.py:93–110,188–211,307–318` checks the number of lines, then pairs words and answers with `zip`. With lengths `[1,1]` and words `[0,1]`, the response `0 1 2` supplied success, root and size alone. The comparison returned zero words checked and no mismatch, which the caller treats as success. A correct prefix, an extra answer, a zero root or zero entries also passed. The fixed examples use whole-list equality and do catch truncation.

Require exactly three fields plus one per word, validate root and size for the generated complete codes, zip strictly and check the final total. Patch (the review's `lookup.patch`) · Regression cases (the review's `lookup_rows.py`) · Replay (the review's `lookup.sh`). The corrected check rejects all five malformed rows and still detects a wrong symbol. It distinguished all three changed implementations. All 616 fixed comparisons and 30,463 random words passed, including 14,803 random words through links. The reported counts are credible.

### 3. The three LENLENS paths have different entry conditions

`spikes/tablesasked/AskedShort.v:23,46,70,111` requires `0 < nin`. An exhausted originally nonempty buffer qualifies. A call starting with zero input and fewer than three held bits can satisfy neither that premise nor the sufficient-input premise when one length remains. The spike README acknowledges the extra restriction at lines 172–177. The headlines at lines 53–55 and 83–99, top README row 3223 and history around line 3912 need the same care.

The four-line patch (the review's `empty.patch`) allows `0 <= nin`. The existing tactics prove it. I rebuilt the changed file and reran the full spike audit (the review's `short.sh`) with the revised scanner. The same 85 results passed, 60 closed and 25 using only the six ordinary axioms. Keep the other conditions visible. The buffer must still be a compatible non-null pointer, while `inflate.c:503` permits null input with zero available. Cleanup here assumes the raw, no-window, `Z_FINISH` setting, initial return zero and no output yet. In the sufficient-input resumed cases the final nineteen must match the supplied list of lengths at most seven. An arbitrary saved prefix is insufficient.

I would say “The three lemmas cover build, refusal and input exhaustion from the stated LENLENS states. The pure model relates the lengths across buffers.” The short path saves a precise residual word and count, position, mode and partial lengths. There is no VST return-to-reentry theorem yet.

### 4. A built code-length table need not represent a full code

`spikes/tablesasked/README.md:223–230` suggests the model's build answer supplies the format's fullness clause. Its later limits and `AskedLooked.v` correctly require a nonzero length. Keep that qualification wherever construction and decoding are connected.

For lengths bounded by seven I proved that the builder succeeds **exactly when the code is full at seven or every length is zero**. Nineteen zeros build a root of one with two `(64,1,0)` entries. This input fails the format's fullness rule. Classification (the review's `Header.v`) · Concrete example (the review's `Continuation.v`).

This affects the next proof. At `inflate.c:834–843`, the loop uses `here.bits` and `here.val`. With this table it consumes one bit per zero length when available. It may run out of input before the missing end-of-block check. Keep a separate all-zero case through that loop. An immediate refusal at table construction would model a different execution.

## Answers to the three README reading lists

**Input-fed client.** Accept `fed.c`, the count and length functions, `outcome` and the four contracts in `FedDefs.v` for a client starting from expanded lengths. The low five bits give the counts, the low four give each length, and the count limits and symbol 256 check precede the two calls. It skips the compressed representation and repeat decoding. `build_spec` relates the answer to the actual supplied bytes and preserves the input. The split uses the new size bound and `RoomExact.enough_after_lens`. The three writable arrays come back with unspecified contents.

The comment at `FedDefs.v:160–169` says “the bytes that were taken”. The outer postcondition only supplies **some** bytes. ResultRange.v (the review's `ResultRange.v`) proves the existential over `outcome` is equivalent to an integer in 0 through 6, using the seven existing witnesses. Keep that scope, already recognized in the guide. `next_byte` reuses `next_funspec` and the model, with a credible witness for the renamed external and reach condition. `FedSafe.v:166–190` establishes safety and behaviour inclusion under the permission, builtin, external-call and reach hypotheses. Neither termination nor an execution-level result tied to a specific input trace follows.

**A useful test now.** I compared the native client against a prefix-space calculation (the review's `fed_oracle.py`) on the 63 fixed, 3,000 random and two directed inputs. All 3,065 agreed. The changed client asking for LENS in place of DISTS also agreed on every return code. On a two-symbol one-bit distance tree the first stored entry was `(16,1,1)` in the original and `(0,1,0)` in the variant, in op, bits, value order. Add that readback and a directed distance refusal. The random set never returned 6. A failed proof script alone cannot establish that a variant violates the return-value contract. If this client is to support a verified lookup, expose both tables, the split and both roots on success.

**Lookup.** Accept `look.c`, `lookz`, the packed result and `look_spec` for the 32-bit, fully supplied literal/length lookup with requested root nine. The link test, second index and sum of consumed lengths match the LEN lookup. The pure model covers distance tables too. `lookz_is_look` covers built tables including the special incomplete cases, while `lookz_decodes` requires a full code. The C helper lacks the live bit count and refill behaviour of `inflate`. Layout.v (the review's `Layout.v`) shows how the combined array of `both_built` meets the first table's `shown` predicate by choosing the updated suffix in the ghost original array. This resolves the pure layout question without another copy or a weaker lookup contract.

**Dynamic header.** Accept `tables_at`, the field conversions, `src`, the order and length functions, and the eight path statements under their premises. The format equalities establish the order, zero fill and source bit prefix. The two TABLE lemmas start with fourteen bits already held. The three LENLENS lemmas establish the stores, consumption and disposition under the conditions above. The last three CODELENS lemmas start after expansion with the end-of-block test satisfied and distinguish failure of either call from success of both. They preserve the first table on a second refusal and locate both starts, roots and next pointer on success.

`AskedJoined.v` uses the VST sequence rule on the extracted statements. It genuinely joins successful TABLE to successful LENLENS. It does not cover a refusal or an intervening return. `Delta_table` uses the transformed caller and the switch-ended builder contract. Linking and transferring a complete caller proof back to the original program remains separate.

## What I would do next

**Continue path by path, with a shared statement now for the dynamic header from TABLE to LEN_, BAD or input exhaustion.** This gives each path a destination and tests that the assertions fit. A whole dynamic-block contract also brings in output, history and payload decoding. Leave that larger proof until this part composes.

1. Carry the effective counts `257 ≤ nlen ≤ 286`, `1 ≤ ndist ≤ 30`, `4 ≤ ncode ≤ 19`, the decoded prefix, exact remaining bits, saved table and owned arrays. The terminal lemmas permit counts as small as zero. With a short first code, a positive array slot 256 need not be a literal/length symbol. Derive its membership from the counts in the connecting invariant.
2. Use Continuation.v (the review's `Continuation.v`) for the nonempty code. `codes_across_input` carries a held success to the whole source with the exact remaining bits. Conversely, given a successful full-stream read, `cell_for_next_symbol` proves that the current cell gives that symbol and width when they fit, and otherwise requests more bits. This closes the model question for a next symbol. The actual loads and refill still need VST.
3. Prove one loop turn, then iterate. Include repeat 16 with no predecessor, repeats crossing the literal/distance boundary, overruns of the combined count, and starvation between a repeat symbol and its extra bits. `inflate.c:845–870` checks availability **before** dropping the repeat symbol. A retry must see those symbol bits again.
4. Join a short return to reentry. Header.v (the review's `Header.v`)'s `saved_source` proves that using the exact saved shift and residual count with new bytes reconstructs the source of the concatenated buffers. Apply `nineteen_lengths_resumed` and establish the separate VST step from `returned` to the next `loop_at`, including a replaced input buffer. Then join refusal and exhaustion and handle TABLE with fewer than fourteen bits.

**Carried readings.** I still recommend the switch transformation. Read `EndSwitch.v` and `EndSwitchSound.v:612–671` together. Safety of the transformed program is the premise for safety of the original and equality of behaviours. Promote the transformation and proof separately with T0005 after the owner's reading. Keep the census and trials in spikes. Accept the builder contracts with `WholeDefs.shown` and `room_for` in view. The switch-ended version covers DISTS. A successful build gives the overlay and size, invalid preserves the table, and insufficient room preserves its extent. The five earlier readings are unchanged. Keep the previous positions on stream obligations, dictionary drafts, the five-byte step 3 result, short reads versus whole-call accounting and the `AnyWindow` input domain. None of this records an owner reading as completed.

## Verification record

I used the pinned offline toolchain with the checkout mounted read-only. The rebuild (the review's `rebuild.sh`) extracted the three spikes at `3430172`, used prebuilt dependencies, regenerated and compared both client translations, ran both native suites and rebuilt the proof files and audits. For the input-fed and dynamic-header spikes I used parallel compilation with explicit prerequisites. I reran the 15 lookup proof mutations. For the 17 input-fed and 79 dynamic-header mutations I checked the existing logs. The four dropped trials remain inconclusive.

| Audit | Results | Closed | Remaining |
|---|---:|---:|---|
| Input-fed ordinary | 135 | 116 | 19 under the ordinary policy |
| Input-fed execution | 8 | 0 | 8 under the extended policy |
| Lookup | 64 | 63 | 1 under the ordinary policy |
| Dynamic header | 85 | 60 | 25 under the ordinary policy |

The seven results checked by the supplementary proof run (the review's `proofs.sh`) in the four additional Rocq files were all closed under the global context. The three proposed patches apply together. These are review materials outside the project.

I checked the saved full-run logs for the earlier 40 spikes and the 42-spike tree, and the separate latest spike and mainline logs. The before and after digests match for each recorded tree. The 42-spike run took 12,619 seconds and included the lookup sources on top of `a262426`. It ran before the lookup commit and final documentation edits. The last spike took 1,436 seconds and mainline 1,074 seconds. No full run covered the top branch. I did not run repository-wide builds or remote CI. The weekly job has a 300-minute timeout. Check peak memory on a smaller runner too. The reported 3,525 MB is for one process, while four negative tests can run together.

For reproduction, mount a built checkout of `3430172` at `/fvzlib` in the pinned image with these files in a working directory. Run `sh rebuild.sh`, `sh audit.sh`, `sh lookup.sh`, `sh short.sh`, `sh proofs.sh` and `python3 -B fed_oracle.py`. The audit demonstration intentionally shows the two failures before applying the fix. The lookup demonstration prints the original acceptances before checking the corrected answers.
