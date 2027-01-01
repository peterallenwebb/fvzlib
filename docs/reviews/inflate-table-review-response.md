# The review of the branch `inflate-table-proven`: what stands, and what was done

Written 2027-01-01 by the assistant, for the owner.

On the morning of 2027-01-01 the branch `inflate-table-proven` was two
commits above `main`, neither merged nor pushed: `inflate_table` proven
of zlib's C, and a `break` at the end of a `switch`, as two spikes. No
one but the assistant had read either.

[The review](inflate-table-review.md) is of both commits. The owner
gave it with the words "Incorporate the changes recommended by the
following review by our collaborator, unless you find issues with the
review." The assistant read each finding against the files. **It found
no issue with the review:** each finding is as the review says. So the
changes it recommends are made.

**The owner's words are of the changes. They are not taken here as the
owner's acceptance of a contract or a theorem, or as a decision about
the `switch`, or as a word to merge.** The review keeps those apart
too: "The review of the implementation and the owner's acceptance of
trusted statements are separate decisions."

## In short

- **The audit let through what it should have refused, and is
  corrected.** Both spikes were checked against the six allowed axioms
  and the five for executions together, for every result. A proof in
  VST resting on one of the five would have passed. None did. Each
  spike now has two audit files, and the proofs in VST are held to the
  six.
- **The checker itself is stricter, for every directory.** It refuses
  the proof of a contract that rests on one of the five whatever list
  it is given, looks for each such proof under its file's name, and
  tests itself at each build. The ten other directories that mix
  contracts and executions and are built pass it as they are.
- **The three results are told apart** in the two guides and the top
  guide: two in VST of two functions, and one about the executions of
  one whole program, under three hypotheses that are now named with
  the right files.
- **The contract says the size of a table that is built,** by the
  review's patch. Both proofs of the function and the client's proofs
  compile with it, the client's unchanged.
- **The review's proofs are taken in:** the converse of the `switch`
  theorem, so that the two programs have the same behaviours; the
  room by the table built; three cases at the room's edges; and what a
  caller reads back.
- **The count of `switch`es is said for what it is:** nine last cases
  that do not end by leaving, counted from the text over all fifteen
  files. Four of them cannot be reached on this target.
- **No fault of zlib's is among the review's findings,** and in the
  work done on them no zlib crash, out-of-bounds access, hang or
  sanitizer report was found. Each finding is of the assistant's
  audit, of its documents or of what its contract leaves hard to use.
- **Not merged, not pushed.** The review recommends merging after
  these changes. That waits for the owner's word.
- **Still the owner's:** whether to take the transformation, the
  reading of its theorem and of the contract, and the five earlier
  readings. The review gives a recommendation on each.

## 1. The audit

**The finding.** Both spikes hold proofs of C contracts and theorems
about executions. Each Makefile gave `tools/check_axioms.py` the list
for executions with `--also`, and the checker then allowed all eleven
axioms to every result in the directory. The review showed it with a
lemma named `body_policy_probe` that uses an axiom of the five: the
ordinary check refuses it, and the check as these two spikes ran it
takes it.

**It stands.** The checker's text did as the review says. The
assistant did not run the review's probe on the checker as it was; it
made the probe a case of the checker's own test, and ran that on the
checker as corrected.

**No proof was in fact let through.** The review checked each of the
201 results, and the split below checks the same at every build.

**What was done to the checker,** `tools/check_axioms.py`.

| Rule | Before | Now |
|---|---|---|
| A result named `body_`, the proof of a contract | Allowed whatever lists the run was given | Held to the six, whatever lists are given |
| Where such a proof has to be printed | Any printed name ending in the lemma's name served | Looked for under its file's name; two files with a lemma of one name need two printed names. The one exception is a script that modules are made from, as in `spikes/onescript`: its lemma is looked for in a printed module whose file names the script |
| A result printed twice | Not noticed | Refused |
| Which file is compiled | `AxiomAudit.v` | `AxiomAudit.v`, or with `--audit` another file |
| Every result printed | Not asked | With `--complete`, every lemma, theorem and example of the directory has to be printed in one of its audit files |
| The checker's own test | None | `--self-test`: twelve small cases, each of which has to be refused or taken as it should be. Run first by `make proofs`, so by `make mainline` and `make full` |

**The other directories.** Thirteen Makefiles give the list for
executions: these two spikes, ten other spikes, and
`proofs/adler32_client`. One of the ten, `spikes/inflateclient`, is
kept and no longer built. The stricter rule for proofs of contracts
applies to all. The assistant ran the corrected checker on the ten
others that are built, and each passes as it is. They still give one
list for the
whole directory, so a lemma there that is neither a contract's proof
nor about executions may still rest on the five. Only these two spikes
are split.

**What was done to the two spikes.**

| | `spikes/tableproven` | `spikes/switchended` |
|---|---|---|
| `AxiomAudit.v`, held to the six | 172 results: 148 on no axiom, 24 on the six | 48 results: 41 on no axiom, 7 on the six |
| `ExecutionAudit.v`, allowed the five as well | 4 results | 10 results |
| Every result printed | Yes: it already was, and the build now checks it | Yes: the 17 helpers the review names are added, and the build now checks it |

- **The headers are corrected.** The table spike's said only the six
  though the run allowed eleven. The switch spike's said "Every result"
  with 17 lemmas not printed.
- **The 17 helpers are as the review found:** twelve on no axiom, four
  on the six, and `external_call'` on the two of CompCert's about
  external calls, so it is in the file for executions.

## 2. The three results, told apart

The review's table is taken as the plan of both guides. Each guide now
opens its answer with it, and the top guide's two rows are rewritten
to it.

- **The three hypotheses are named with the right files.** The guide
  had put the first two in `proofs/lib/Executions.v`. They are
  `more_permission_same_call` and `inline_calls_deterministic` in
  `proofs/lib/Soundness.v`, and `outside_calls_within_reach` in
  `proofs/lib/Reach.v`. They are about outside calls and are not among
  the axioms the audit counts.
- **"Never goes wrong" is said for what it is:** the program does not
  fail to start and does not get stuck. It may run for ever.
- **What the client's statement does not give is said:** that it ends,
  what it returns, or a proof in VST of zlib's function as written for
  distances.
- **The top guide,** as the review asks: the tables row no longer says
  the third part "is not begun"; -1 is said of the table, the pointer
  and the root, with the work area's contents not said in any case;
  and 1 is said to be the builder's fixed limit, not the caller's
  room. Both new rows record the review and leave the owner's reading
  open.

## 3. The `switch`: what is preserved, and what is counted

- **The theorem is an inclusion, and the guide now says so.** Given
  that the changed program never goes wrong, every behaviour of the
  program as written is one of the changed program. That is the
  direction that brings safety back.
- **The other direction is taken in:** `forward_safe_only` and
  `same_behaviours_if_ended_safe`, the review's, in
  `EndSwitchSound.v`. Under the same premise the two programs have the
  same behaviours. It rests on the same axioms as the theorem. The
  client's theorem in the table spike is still the one inclusion.
- **"Twelve, and nine of them" is said of the text.** In nine the last
  case does not end by leaving. The guide no longer says nine "run off
  the end" as if a run did. Four are the `default`s of
  `zlibCompileFlags`, each for a size no type has on this target. The
  review's example of a counted `switch` that cannot run off its end
  is kept: `counted_though_it_cannot_run_off`.
- **Every file is counted.** The review's `other_units` is kept as
  `in_the_other_files`: the seven files not counted one by one have no
  `switch`. A script, `units.py`, checks at each build that the
  fifteen files named are every file `spikes/forwardjumps` translates.
- **A value that no case names** selects nothing after the
  transformation as before: the review's example, kept as
  `still_no_case_for_it`. The guides say that a `switch` a caller can
  miss needs an answer of its own.
- **`Count.v` is renamed `SwitchCount.v`.** The table spike reads both
  this spike and `spikes/tables`, which has a `Count.v` too, and both
  were seen there under one name.

## 4. The contract

**The size of a table that is built is now said.** The review's patch
is applied as given: `shown`, for a table built, says also that the
table is no longer than the room. Both proofs of the function compile
with the review's added step, on the six axioms; the check that the
two proofs are one text but for eight places still passes; and the
client's `DistMain.v` and `DistWhole.v` compile unchanged.

**The review's three files are taken in,** under names that meet no
other file on the spike's path.

| The review's | Here | What |
|---|---|---|
| `RoomReview.v` | `RoomExact.v` | `room_exact_on_success`: where a table is built, the room is exactly that the table fits. `enough_after_lens`: room for a table of distance codes after one of literal and length codes, in 1,444 entries |
| `Examples.v` | `RoomWitness.v` | Two entries are room for the client's call; 127 are not room for a complete code of the code lengths; a code with ample room that is still refused |
| `ReadBack.v` | `ReadBack.v` | `first_read`, `linked_read`: every entry a decoder reads is in the contract's memory as the model has it |

- **`ReadBack.v` is changed in one proof.** The review proved it from
  the contract as it was, through `room_exact_on_success`. With the
  size said by the contract, `written_in_memory` needs three of the
  six hypotheses the review gave it, and the proof is four lines. The
  statements are the review's.
- **The guide's account of the contract follows the review's
  reading:** partial correctness; the numbers of symbols as what the
  builder holds; the work area not said in any case; and the room as
  the caller's promise, which the function is never told.

## 5. What the review recommends to the owner

These are recorded as the collaborator's recommendations. None is
taken here as decided.

| | The review | Here |
|---|---|---|
| The `switch` | "**Choose the Clight transformation.** Keep distance codes in scope and leave zlib unchanged. Promote the small transformation and its proof separately, after the owner reads the statements, with the next transformation ledger entry, currently T0005." | Both guides give the recommendation and its reasons. Nothing is moved to `proofs/lib`, and no ledger entry is written: the review puts the owner's reading first |
| The contract | "**I would accept its shape and make the successful size directly available.**" | The size is made available. The acceptance is the owner's |
| The merge | "I would merge both commits as exploratory work after tightening the assumption audit and correcting the scope of the claims." | Both are done, on the branch. The merge waits for the owner's word |
| The five earlier readings | A recommendation on each, to keep the design | Still the owner's. The table is in the review, under "Earlier owner readings" |

## 6. Promotion and upkeep

| The review | Done |
|---|---|
| A ledger entry that records the functions named, `semantics2`, the premise, the direction, the audit and the order with T0004; compose again with the removal of jumps in `inflate` | Not written: it goes with the promotion. The switch guide lists what the entry would say |
| That the client's function is zlib's compares two translations; `make build-check` covers `adler32.c` only | Said as a limit in the table guide, with the review's own run of that check on `inftrees.c`. No list for spikes is added |
| Keep `leave_globvar`; take the variables by name and not by place before the proof is used again; the structure's number comes from generated names | Kept. Said as a limit. Not changed: the proof is not used again here |
| Rename `switchended/Count.v` | Done |
| The wrong versions show that scripts fail; a premise taken away is weak evidence; add cases at the edges; give the compiles between a time limit | Both guides say what the wrong versions show and do not. The review's cases at the edges are taken in. Both scripts give every compile the limit |
| The memory reported is of the largest child; four workers can overlap | Said in the table guide. Not measured |
| One blank line too many at the end of `WholeDefs.v` | Removed |

## What the assistant had said that was not so

- **That each result was held to the axioms it should be.** The two
  spikes' audits allowed eleven axioms to every result, and the table
  spike's header said six.
- **"Every result", in the switch spike's audit.** 17 lemmas were not
  printed. What they rest on was checked only through the results
  that use them.
- **That the client's first two hypotheses are "the two of
  `proofs/lib/Executions.v`".** They are in `Soundness.v`.
- **That 9 of zlib's `switch`es "run off the end".** In nine the last
  case does not end by leaving. Four of those cannot be reached here.
- **That -1 comes "with nothing changed".** The work area's contents
  are not said.
- **That 1 is returned "where the room is not enough".** It is
  returned where the table would pass zlib's own limit. The room is
  another thing.
- **"Whatever the program as written does, the changed program
  does",** said as if it were the whole of what holds. It is one
  direction. The other holds too, and the review proved it.

- **That the corrected checker took `spikes/onescript` as it is.** The
  assistant had tried the new rule for where a contract's proof is
  printed on the text of every audited directory, and then made the
  rule stricter without trying it again. The first full check refused
  that spike after 21 minutes: its four scripts are no modules, and the
  ten modules made from them had taken every printed name. The rule now
  looks for a script's lemma in a printed module whose file names the
  script, three cases were added to the checker's own test, the rule
  was tried again on all 42 audited directories, and the full check was
  run again from the start.

## Done without asking

- **The rule that every result is printed,** `--complete`, and its use
  in both spikes. The review asked for the switch header to be
  corrected; the assistant printed the 17 and made the build keep it
  so.
- **The stricter rule for a contract's proof is made to hold in every
  directory,** and the corrected checker was run on the ten others
  that are built.
- **`units.py`.** The review asked for the check that every file is
  counted; the script is the assistant's.
- **Eight wrong versions:** six for the table spike, of the size, the
  room by the table built and what is read back; two for the switch
  spike, of the converse and of the count over the other files.
- **`ReadBack.v`'s shorter proof,** as above.
- **The checker's own test is run by `make proofs`.**
- **One `make full` was run,** as the review recommends, before the
  commit.

## Not done

- **No merge and no push.**
- **The transformation is not moved to `proofs/lib`,** and no ledger
  entry is written.
- **The next client** the review describes: one that checks the root,
  the pointer and the two entries it is given, and then one that
  builds two tables in 1,444 entries and reads a linked entry.
- **The client's start of `main` is not rewritten** to take variables
  by name.
- **`make build-check` is not widened** to `inftrees.c`.
- **The other directories that mix the two are not split** into two
  audits.
- **The memory of four wrong versions at once is not measured.**
- **Nothing is sent to zlib's maintainers.**

## Checks

- **The full check passed on the final tree of code,** hashed the same
  before and after: `make full`, exit 0 in 8,749 seconds, all 39
  spikes built, no line of error. In it:
  - `tools/check_axioms.py --self-test`: 12 of 12 cases as they
    should be.
  - `spikes/tableproven`: all 34 wrong versions fail as they should;
    172 results audited against the six, 148 on no axiom and 24 on
    the six; the 4 results about executions audited apart.
  - `spikes/switchended`: all 10 wrong versions fail as they should;
    48 results audited against the six, 41 on no axiom and 7 on the
    six; the 10 results about executions audited apart; `units.py`
    finds all 15 translated files counted.
  - `spikes/onescript`, which the first run refused: 13 results
    audited, each of the ten made files under its own name.
  - Every other audited directory passed the stricter checker as it
    is.
- **The first full check failed,** exit 2 in 1,252 seconds, on the
  audit of `spikes/onescript`, with the tree hashed the same before
  and after. What it found, and what was changed, is under "What the
  assistant had said that was not so". Nothing of that run is counted
  here.
- **Before the full checks,** on the tree as it then was: the table
  spike's own build, `tools/build_spike.py tableproven`, exit 0 in
  1,102 seconds; the switch spike's own build, exit 0; the stricter
  checker on each of the ten other directories with two audits, exit
  0. The gap the review reproduced, a contract's proof on a further
  axiom taken where the further list is given, is the fourth case of
  the checker's own test, and is refused there. The review's own
  file for it was not run.
- **The review's supplementary proofs were compiled here** as they
  were brought in, and are in the counts above. The review's bundle
  was not rebuilt as a bundle.
- **The documents were written from those outputs.** This section and
  the history's last bullet were filled in after the full check, and
  the quick checks, `make check numbers claim`, passed on the tree
  with them.
- **Not run:** continuous integration, which a push starts; nothing is
  pushed.

## For the owner

1. **Whether the branch `inflate-table-proven` is merged into `main`.**
   The review recommends it, as exploratory work, after the changes
   made here.
2. **The `switch`.** The review recommends the transformation, taken
   into `proofs/lib` with ledger entry T0005 after the owner has read
   `end_program` and the three theorems: 62 lines and 12.
3. **The contract,** if the function's proof is to be stood on:
   `inflate_table_spec`, 40 lines, with the words it is said in. The
   review's reading of it is in the review, under "Reading the
   contract".
4. **The five earlier readings.** The review recommends keeping each
   design, and gives what to read each with.
