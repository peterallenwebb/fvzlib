# The collaborator's review of the branch `inflate-table-proven`

Given to the assistant by the owner on 2027-01-01: "Incorporate the
changes recommended by the following review by our collaborator, unless
you find issues with the review." It is of the two commits of the
branch `inflate-table-proven`, `5643bd4` and `0e1b929`, above `main` at
`581d50d`, neither merged or pushed then. They hold two spikes:
`inflate_table` proven of zlib's C, and a `break` at the end of a
`switch`.

It is kept word for word but for two things. **Each link is made plain
words:** the review's own files are named as "the review's". **Its
title line is left out.** The line numbers are of the commits it
names, and the files have changed since.

The review came with five Rocq files, a patch, a Python script and six
shell scripts of its own. The proofs of four of the Rocq files and the
patch are taken into the repository, as
[the response](inflate-table-review-response.md) says, and the fifth
file's check is done by the build. The scripts are not in the
repository.

Reviewed `5643bd4` and `0e1b929` against `581d50d`. All source references below are to the branch tip. The companion files are review material, separate from the checkout.

**Yes to collaborator review before merge. I would merge both commits as exploratory work after tightening the assumption audit and correcting the scope of the claims.** I found no flaw in the two stated VST results or in the direction of the simulation. Keep the two spikes, the distance client, the build registrations and the separate commits. The review of the implementation and the owner's acceptance of trusted statements are separate decisions.

**Choose the Clight transformation.** Keep distance codes in scope and leave zlib unchanged. Promote the small transformation and its proof separately, after the owner reads the statements, with the next transformation ledger entry, currently T0005. This branch establishes feasibility for part 3 of question 4 in `docs/design/milestone-3.md` lines 343–353. It leaves a real zlib caller and a general claim for the original C outstanding.

## Revisions in priority order

### 1. Enforce the axiom policy on each result before merge

`spikes/tableproven/Makefile` lines 62–67, `spikes/switchended/Makefile` lines 37–42, `tools/check_axioms.py` lines 120–128 and 145–161, `audit/execution-axioms.txt` lines 1–14

Both directories mix C contracts with execution theorems. Each Makefile passes the execution list through `--also` for the entire directory. The checker confirms that a `body_*` name was printed, then accepts the union of the two lists for every result. I reproduced the difference with a small lemma named `body_policy_probe` that uses `Eqdep.Eq_rect_eq.eq_rect_eq`. The ordinary check rejected it and the invocation used for these directories accepted it. This tests the checker with a synthetic `body_*` name. Reproduction (the review's `check-policy.sh`)

**The current proofs pass a stricter audit.** I checked the printed name and statement of each dependency against the project lists. Both groups' function bodies and `ended_verified` use only the six ordinary axioms. The extra dependencies occur where expected.

| Group | Results printed | Closed | Ordinary axioms only, nonempty | Also use execution axioms |
|---|---:|---:|---:|---:|
| `tableproven` | 165 | 137 | 24 | 4 |
| `switchended` | 36 | 25 | 3 | 8 |

Use the ordinary list by default. Allow the five additional axioms only for explicitly named execution and simulation results, or run separate audits. Check qualified names, including in the body coverage test. Keep a negative test for an execution-only axiom in a contract. Per-result audit and exact names (the review's `audit.py`)

Correct both audit headers. The table header mentions only the ordinary list. The switch header says “Every result” even though 17 named helpers in `EndSwitchSound.v` have no separate print. Dependencies of printed results are checked transitively. I checked the 17 separately too. Twelve are closed, four need only ordinary axioms, and `external_call'` also uses the two CompCert properties for external calls and assembly. Helper audit (the review's `Helpers.v`)

### 2. Distinguish the three results in the public summary

| Proof | What I would tell the owner |
|---|---|
| `Whole.v:17–60` | VST proves the contract of the function with its four structure copies split, for CODES and LENS. The premise excluding DISTS is real. |
| `WholeEnded.v`, `Applied.v` | After the added break, the same argument covers CODES, LENS and DISTS. The computed function matches the transformation. The build checks the eight textual differences between the proofs. |
| `DistProgram.v`, `DistMain.v`, `DistWhole.v:110–183` | A single translation unit includes `inftrees.c` and calls it on DISTS, lengths `[1,1]`, requested root 6. For the original Clight program, under three hypotheses, every behaviour is safe and is also a behaviour of the verified program. |

The client proof checks the translated function and composites, applies the copy split and then the switch change, verifies the resulting program, and proves that initial memory exists. Safety transfers back in reverse order. Giving the unused `inflate_fixed` a vacuous specification is appropriate here. That function gains no usable contract.

Name the three hypotheses in the summary. They are `more_permission_same_call` and `inline_calls_deterministic` in **Soundness.v** lines 60–77, plus `outside_calls_within_reach` in **Reach.v** line 64. The table README attributes the first two to `Executions.v`. They quantify over external calls, and are separate from the printed axiom counts. `never_goes_wrong` excludes failure to start and stuck execution. It allows divergence. The VST postcondition for the changed `main` gives zero on return. The theorem for the original program does not establish termination, a particular exit status, or a standalone `semax_body` for original DISTS.

In the top README around lines 3217–3219, remove the old table row's “not begun” sentence. Qualify “nothing changed” on −1 to exclude the scratch area. Describe +1 as exceeding the builder's fixed limit. Update the two new rows to record this review while leaving owner acceptance open.

### 3. State exactly what switch preservation and the count mean

`EndSwitch.v:22–83`, `EndSwitchSound.v:443–627`, `Count.v`, `InZlib.v` in `spikes/switchended`

The published implication is the right one for carrying safety back. Given safety of the changed program, **every original behaviour occurs in the changed program**. The two short theorems give this inclusion and safety. If the guide says “the same behaviours,” add the reverse inclusion. I proved the resulting equivalence under exactly the same premise in SwitchReview.v (the review's `SwitchReview.v`). It uses the same four ordinary axioms and two CompCert execution properties as the existing switch theorem. This equivalence concerns the switch step alone. The composed client theorem still gives one inclusion. That is enough to transfer universal safety properties, and it says nothing by itself about the contents of a caller's private memory.

The extra steps are accounted for by a decreasing measure. The simulation handles labels, continuations, `break` and `continue`. Its direction from changed to original is intentional. Receptiveness and determinacy supply the backwards simulation. Restrict application to named functions and retain a computed check of each intended change. The recursion visits nested switches even inside an outer case that already leaves.

**Twelve switches, nine syntactic candidates** is accurate. A final conditional whose arms both leave is still flagged. Four candidates are defaults in `zlibCompileFlags` testing sizes that already match explicit cases on the pinned target. Avoid saying nine paths are reachable or require repair. `InZlib.v` checks eight translation units. My `other_units` example verifies the remaining seven have empty counts. Include that check so a switch added elsewhere is caught.

The pinned VST 2.17 rule uses `RA_normal := FF` in `switch_ret_assert` and routes `break` to the continuation (`veric/SeparationLogic.v` lines 969–976 and 1567–1578). This explains the DISTS obstruction. An unmatched selector with no default selects an empty suffix even after the transformation. For this function the three typed cases exhaust the allowed values. Where another valid caller can miss every case, address that separately, for example with a proved default insertion. Preserve the caller's valid domain.

## Reading the contract

**I would accept its shape and make the successful size directly available.** Read `Whole.v:17–55` with `WholeDefs.v:11–49`, `Bridge.v:28–42`, `RoomFor.v:9–17` and the corresponding `WholeEnded.v` declaration. The VST statement is a partial correctness contract.

- The caller gives readable lengths, each at most 15. The symbol limits are 19, 288 and 32. These are capacities for the builder. A dynamic block has additional format restrictions. The requested root fits an unsigned integer.
- The caller supplies the writable pointer and root cells, writable space for 2 to 65,536 entries, work space at least as long as the lengths, and the relevant read-only base and extra tables for LENS or DISTS. CODES requires no such tables. The constant initializer equalities in `Constants.v` are useful. Each actual caller must still establish the resources.
- On success the pointer advances by four bytes per model entry and the root becomes the model's root. `tabv` replaces every `Some` entry and preserves each `None` and the unused suffix. Invalid returns −1 with the table, pointer and root preserved. A fixed-limit refusal returns +1 with pointer and root preserved and the same extent of table memory, with contents unspecified. Work contents are unspecified throughout. `shown Stuck = False` excludes the fuel fallback despite the dummy integer in `ret_of`.

### Make successful size easy to use

`tabv` stops at the end of the old array. Its length lemma alone would also hold for an oversized model table. The existing hypotheses already exclude truncation. I proved in RoomReview.v (the review's `RoomReview.v`) that for a successful build, under the length and symbol bounds and `2 <= N`, `room_for` is equivalent to `Z.of_nat (length t) <= N`. Keep the present precondition for the general case. The equivalence concerns successful builds only.

The internal return assertion already carries the bound in `Frame.v:161–164`. Make it a conjunct of the successful `shown` case so users of the contract can split the array without reconstructing the loop argument.

```coq
| Table.Built t _ => c = tabv old t /\ Z.of_nat (length t) <= Zlength old
```

I tested this change in a temporary copy. The eight-difference check passed, both VST body proofs retained the six ordinary axioms, and the existing `DistMain` and `DistWhole` proofs recompiled unchanged. The new proof step handles the special all-zero table. I did not run the mutation suite on this optional patch.

Proposed patch (the review's `size.patch`) · Independent recompilation (the review's `stronger.sh`)

The room lemmas give sufficient space of 852 for LENS, 592 for DISTS, and 128 for CODES with root 7 and lengths at most 7. They do not guarantee success. The C function never receives `N`. Three checked examples (the review's `Examples.v`) distinguish the cases.

- For the client's two one-bit distances, two entries satisfy `room_for`.
- The complete CODES list `[1,2,3,4,5,6,7,7]` at root 7 builds 128 entries, so 127 fails the room requirement.
- For DISTS lengths `[1,2,3,4,5,6,7,8,9,10,10]` and requested root 10, the room premise holds with 2,048 entries and the model still returns `Not_enough`. This is a contract example outside the ordinary root-6 call.

### What the next client should prove

Start with the present client. It currently returns the status and discards the data. Make it check the returned root 1, `next == table + 2` and the two entries `(16,1,1)` and `(16,1,2)`. Prove those checks from the call's postcondition. Then construct LENS followed by DISTS in one 1,444-entry array, and read at least one linked entry.

Two steps toward that client are already checked in this review. `enough_after_lens` uses `Returned.built_fits` to give the actual DISTS room predicate for the suffix after a successful root-9 LENS request. ReadBack.v (the review's `ReadBack.v`) combines the **current** postcondition with `Written.first_table_written` and `Written.second_tables_written`. Every corresponding first-level or linked index in the returned list contains the model entry encoded as C values. These results are closed under the global context. They leave the VST array split, address arithmetic and actual caller loads to prove.

## Promotion and maintenance

- **Ledger.** Record the selected identifiers, `Clight.semantics2`, the safety premise, exact behaviour direction, assumption audit, and the order with T0004. Recheck composition when using the jump transformation in `inflate`. Keep the census and clients in spikes. Record the owner's reading when it happens. A one-line patch adds a maintained source difference and would leave the same rule issue in `inflate`. Dropping DISTS would remove a case the proposed approach already handles.
- **Source correspondence.** `DistProgram.table_same` and `composites_same` compare two Clight translations. The client includes the source file directly. A separately linked library remains outside the result. `proofs/zlib.mk:14` currently selects only `adler32.c` for `tools/check_build.py`. I ran that check (the review's `source.sh`) with `inftrees.c` included temporarily. Static and shared builds both matched 7,573 tokens after the project's allowed normalization. Keep checking this source if claiming configured-build correspondence. Use a separate source-check list for spikes since `tools/check_survey.py:313–331` removes files marked verified from its survey.
- **Proof maintenance.** Keep `leave_globvar` in `DistMain.v:80–89`. It preserves the unused globals as resources. Replace the positional five-then-two traversal near line 107 with selection by identifier before reuse. The anonymous structure number also depends on generated names. Rename `switchended/Count.v` or qualify the modules before more integration. Both it and `tables/Count.v` are visible as `Count` under the table spike's flags.
- **Test interpretation.** The 28 and 8 negative tests establish failures of particular scripts. Replacing a premise with `True` and then encountering a hypothesis type mismatch is weak evidence for necessity. Keep the tests, add concrete boundary witnesses like the 127-entry case, and give intermediate compiles the timeout already used for the last compile in `tableproven/wrong.py:247–268`.
- **Build hygiene.** A reported peak of 2,437 MB is for the largest child. Four mutation workers can overlap under the outer parallel build. Measure the aggregate on a small host or lower `WRONG_JOBS` there. `git diff --check` reported one extra blank line at `WholeDefs.v:205`.

## Earlier owner readings

The branch leaves these texts untouched. My recommendations take account of the changes already on `581d50d`.

| Reading | Recommendation |
|---|---|
| Obligations and `uncompress2` | Use `lives_obliged` for a full life, with the expansion bound separate as in `WholeLife.life_lives_obliged`. Keep rules 24–27 and the dictionary guard. Keep the clause that every stream completing the consumed prefix must exceed the room on buffer error. Read `Uncompress2Calls.v` alongside the standalone relation for actual counts and allocation failure. |
| Dictionary drafts | Use `dlives_obliged` and `rlives_obliged`. Keep the first Deflate byte rule after dictionary acceptance even across empty calls, and the single window over the lifetime. Preserve the limits on payload guarantees after later raw replacements. |
| Step 3 | Accept the demonstration of state and buffer independence over the five bytes of a nonempty stored block's header and lengths. Payload and window preservation need a later caller. |
| Short reader and whole call | Keep the split. Distinguish bytes taken into the bit buffer from bytes left to the caller. Preserve the separate accounting for bytes already written and counters when a window allocation fails. |
| `AnyWindow.v` | Use `Taken.taken` for the supported domain, 8–15 for raw and 0 or 8–15 for wrapped. Zero selects from the header. `Taken.v:364–392` establishes window properties. `AnyWindow15.v:304` proves equality of runs at 15 bits. Keep the evidence for smaller windows scoped to those properties and the comparisons actually run. |

## Verification record

- I rebuilt the two spikes from a Git archive of `0e1b929` in the pinned offline toolchain. I used prebuilt dependencies, freshly generated both Clight clients, compared them with the working copies, checked the two proof texts, and reran both assumption audits. The switch build included all eight negative tests. The table rebuild used a temporary parallel compilation order. Rebuild script (the review's `rebuild.sh`)
- I inspected the saved full, spike and mainline logs. The full run for `5643bd4` passed all 39 spikes in 7,775 seconds. The saved tree digests match before and after the full and mainline runs. At the second commit the table build passed in 1,086 seconds including its 28 negative tests, and mainline passed in 889 seconds. The recorded CI success belongs to `581d50d`. I did not rerun all 28 table mutations, repository-wide builds or CI. I found no spike depending on `tableproven`. Run `make full` on the final revised tip once, particularly if changing the build or audit.
- Supplemental checks (the review's `checks.sh`) compiled the review proofs, reproduced the audit distinction and compared the configured sources. The deliberate rejection printed by `check-policy.sh` is expected. The optional size patch is independent of those proofs. Run the supplemental checks against the original tip.

For reproduction, use the project's pinned image with an already built checkout of `0e1b929` mounted read-only at `/fvzlib`, a writable temporary directory and a copy of these files as the working directory. The commands below operate in temporary directories or read the built artifacts.

```sh
sh checks.sh
python3 -B audit.py
sh rebuild.sh
sh stronger.sh
```
