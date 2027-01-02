# The second review of the table builder, and of the reading clients: what stands, and what was done

Written in the night of 2027-01-01 to 2027-01-02 by the assistant, for
the owner.

On the evening of 2027-01-01 two branches stood above `main`, neither
merged nor pushed. `inflate-table-proven`, at `9f711a4`, held
`inflate_table` proven of zlib's C and a `break` at the end of a
`switch`, with the changes of
[the first review](inflate-table-review.md). `inflate-table-client`, at
`c567c4a`, held two clients that read back what `inflate_table` wrote,
which no one but the assistant had read.

[The review](inflate-table-followup-review.md) is of both. The owner
gave it with the words "Take a look at the review comments below and
treat them as my own unless you find mistakes. I'll be away until
8:30AM. Proceed independently until then." The assistant read each
finding against the files and ran the review's cases. **It found no
mistake in the review:** each finding is as the review says.

**So the review's recommendations are the owner's decisions.** To merge
both branches into local `main`, in order, after the changes here. To
choose the transformation for the `switch`. To accept the shape of the
contract as revised. To keep each of the five designs whose readings
are owed. **No reading is taken here as done,** because the review does
not take one as done: it puts the owner's reading before the move of
the transformation, and says of the five that "Your own readings
remain open." And the words are not a word to push.

## In short

- **The check that every result is printed could pass with one left
  out, in five ways.** None had happened: the review checked all 275
  results of the three spikes against Rocq's own index. The checker is
  written again where it finds what is proven and what is printed, and
  refuses each of the five.
- **The assistant did not apply the review's patch as given.** It
  wrote the same changes and some more. Two further ways of leaving a
  result out pass under the patch and are refused now.
- **The guide of the reading clients said the size clause is used
  there. It is not.** Both proofs throw the inequality away and
  compute the sizes. The guide is corrected in the review's words.
- **The guide now says which part of a dynamic block the second client
  is,** and that its literal and length code cannot be one that
  `inflate` passes.
- **The count of `switch`es took a name in a comment for a file
  counted.** It now counts by statement.
- **No fault of zlib's is among the review's findings,** and in the
  work done on them no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.
- **Both branches are to be merged into local `main`, in order,** when
  the full check of the two together has passed. The history says when
  that is done. **Nothing is pushed.**
- **Still the owner's:** the reading of the `switch` theorem, after
  which the transformation moves to `proofs/lib`; the reading of the
  contract; and the five earlier readings.

## 1. The check that every result is printed

**The finding.** The first review's fault, a proof in VST allowed the
axioms for executions, is mended, and the review says to keep what
mended it. But the new rule, that every result of a directory is
printed, could pass with a result not printed.

| Way | What was taken |
|---|---|
| An audit file that no build compiles | A result on an axiom for executions, in an ordinary file, with its only print in `OldAudit.v`. The rule counted every file named `*Audit.v`; the build compiles two |
| A file that mentions another | Two files each with a `body_same`, the first on an axiom for executions. The second held the comment `(* Compare A.v. *)`. Printing the second's served for the first's. This was the exception made for `spikes/onescript` on 2027-01-01, which asked only that the printed module's file name the other |
| A `Local Lemma` | Not seen, so not asked for |
| A module inside a file | A result inside it, printed, served for one of the same name outside it |
| Both audit files | A result printed in each was counted twice |

**It stands.** The assistant ran the review's ten cases against the
checker as it was. Five passed that should have been refused, the five
above, and the five controls did as they should.

**No result was in fact left out.** The review checked what each of
the three spikes declares, and Rocq's own index of each file, against
the two audit files: 275 results, each printed once.

**What was done.** `tools/check_axioms.py` is written again where it
finds what is proven and what is printed.

| Rule | Before | Now |
|---|---|---|
| What an audit file may hold | Anything | `Require` and `Print Assumptions` only, and no `Require Import`. So a printed name is the name of a result of a file of that name. All 46 audit files of the repository were so already |
| A file named `*Audit.v` that the run does not compile | Counted as printing what it prints | Refused, in every directory |
| A script and the modules made from it | The printed module's file had to name the script | The module is named `made_`, says in its first line which script it is made from, and ends with the script's whole text. That is what `spikes/onescript/form.py` writes |
| How a proven result is found | `Lemma` or `Theorem` and five more, at the start of a line | The same words anywhere on a line, with comments and strings taken out, whether or not `Local`, `Global`, `Program` or an attribute comes first |
| With `--complete`: the files compiled | `AxiomAudit.v`; the second file in a run of its own, with `--audit` | Both in one run, `AxiomAudit.v` against the six and `ExecutionAudit.v` against the five more. `--audit` is gone |
| With `--complete`: the name looked for | `File.name`, or a longer name that began and ended so | `File.name` exactly |
| With `--complete`: a result in both files | Counted twice | Refused |
| With `--complete`: a proof of a contract in the second file | Refused if it rested on one of the five | Refused whatever it rests on |
| With `--complete`: a module inside a file | Not noticed | Refused: the names inside it cannot be told from the text |
| With `--complete`: a file with the name of a file of another directory, loaded under the same logical name | Not noticed | Refused |
| The checker's own test | 12 cases | 31 cases |

**Beyond the review's patch.** The patch closes the five ways. The
assistant tried what else it let by, on a copy of the old checker with
the patch applied.

- **A result outside a module, printed, served for one of the same
  name inside it,** on an axiom for executions. That is the review's
  fourth way the other way round. The patch asks for `File.name`
  exactly, and both results have that name in the text.
- **A lemma that does not start its line** was not seen.

Both pass under the patch and are refused now. Each is a case of the
checker's own test.

**What is still not found.** A proof that ends a `Definition` or an
`Instance`. The checker's own text says so. The one that matters in
these spikes, `TwoMain.first_table`, is printed by hand, as the review
notes. The review's remark stands too: the check reads the text of the
files, and "A file name cannot establish a theorem's subject." Whether
a result belongs in the second file is still read by a person, at each
change to `ExecutionAudit.v`.

**The other directories.** The rules of the first four rows apply to
every audited directory. The checker was run, compiling each audit,
on each of the 41 directories of `proofs/` and `spikes/` that had an
audit on the first branch: 2,285 results, and each directory passed.
The survey's audit, which the checker is run on in another way,
passed. The reading clients' spike passed with its two files.

**Where the changes are.** As the review asks: the checker and the two
Makefiles of the parent branch are on `inflate-table-proven`, and the
Makefile of the reading clients on `inflate-table-client`.

## 2. The reading clients do not use the size inequality

**The finding.** The guide said "The size clause the review asked for
is used." Both proofs take the postcondition apart as `[Hc _]`: they
keep the equation of memory and throw the inequality away. In the
second client, `ltab_length` and `after_first` compute the 514 entries
of the first table and the 930 left as they were. What is general in
that proof is the room for the second call, which does come from
`RoomExact.enough_after_lens`.

**It stands.** `OneMain.v` and `TwoMain.v` read as the review says.

**What was done.** The paragraph is replaced with the review's:

> For these fixed inputs, the proof computes the table size and the
> unchanged suffix from the model. It uses the contract's memory
> equality to split the array and the general room theorem for the
> distance call. The size inequality is used in the general read-back
> proof in `tableproven/ReadBack.v`.

**The size clause is kept,** as the review says. The review proved
what the clause is for: from the postcondition alone, for any contents
and any table built, the array is the table's entries and then what
was there, in the model and in VST's memory at the pointer the
function returns. **Those two proofs are not taken into these
branches.** The review says the fixed proofs can stay as they are.
The proofs belong with a caller that uses them, which is the next
piece of work: see the end.

## 3. Which part of a dynamic block the second client is

**The finding.** The second client's code of 11 literal and length
symbols is a fair test of the builder. It cannot be what `inflate`
passes for a dynamic block: `inflate` asks for at least 257 symbols,
and for a length for symbol 256, the end of a block.

**It stands.** In `inflate.c` the count of literal and length symbols
is 257 and a number of five bits more, and a block with no code for
symbol 256 is refused before a table is built.

**What was done.** The guide's limits say so, beside the limit that
the two arrays of lengths are apart where `inflate`'s are one.

**The review's example is recorded and not yet used.** A block of 23
bytes with 258 and 2 lengths and the same link at entry 511, which
both readings of the format take, and which zlib decodes to five
bytes. The review ran the client's checks on it with the lengths in
one array. It is the input of the next client.

## 4. Smaller changes

| The review's point | What was done |
|---|---|
| The count of `switch`es: a file left out and named in a comment was taken as counted | `units.py` counts a file only where the statement of an example applies the count to it, with comments taken out, and each once. It tries six changed copies of the count at each build |
| The two clients repeat the taking of five globals and the skipping of two, by position | Not done. The review says it can follow the merge. It goes with the next client, which needs it a third time |
| The generated type name `__1195` | Not done, for the same reason |
| Keep the failed first full run in the history | Kept |

## 5. What the review recommends to the owner, now decided

| Point | The decision, by the review taken as the owner's | What was done |
|---|---|---|
| The two branches | Merge into local `main`, `inflate-table-proven` first, after the changes here, with one full check on the two together | Done when that check has passed; the history records it. Not pushed |
| The `switch` | The transformation. zlib's C is not changed and distance codes are kept. After the owner's reading, `EndSwitch.v` and its proof go to `proofs/lib` with ledger entry T0005; the count and the test programs stay in spikes; it is first applied to functions named one by one | Recorded. The move waits for the reading |
| The contract of `inflate_table` | Its shape as revised is accepted | Recorded. The owner has not said the text is read; the review names what to read |
| The two `main_spec` | Accepted for their purpose | Recorded |
| The five earlier readings | Each design is kept, as in the table of the review | Recorded. "Your own readings remain open" |

## What the assistant had said that was not so

- That the build "fails unless every lemma, theorem and example of the
  spike is printed in one of the two files". It could pass with one
  not printed, in five ways, and in two more that the assistant found
  while mending those.
- That in the reading clients "The size clause the review asked for is
  used." It is thrown away there.
- That `units.py` checks that no file is left out of the count. A name
  in a comment served.

## Done without asking

- Everything in the checker beyond the review's patch: what an audit
  file may hold, the text read without comments and strings, a lemma
  found anywhere on a line, the refusal of a file's own module and of
  a shadowed name, a closed contract refused in the second file, and
  `--audit` taken away.
- `units.py` made to test itself on changed copies.
- The merge of the first branch into the second as a merge commit, so
  that the commits the review names keep their names.

## Not done

- **No push.**
- **The transformation is not moved to `proofs/lib`.** It waits for
  the owner's reading.
- **The review's two proofs of the split, and its block of 23 bytes,**
  are not in these branches. They go with the next client.
- **The common tactic for the clients' globals, and the name
  `__1195`.**
- **The other directories that mix contracts and executions are not
  split into two audit files.** The review says they "retain their
  wider allowance".

## Checks

- **The full check passed on the final tree of code,** which is the
  two branches together, hashed the same before and after: `make full`,
  exit 0 in 9,581 seconds, all 40 spikes built, no line of error. In it:
  - `tools/check_axioms.py --self-test`: 31 of 31 cases as they should
    be.
  - `spikes/tableproven`: all 34 wrong versions fail as they should;
    172 results audited against the six, 148 on no axiom and 24 on
    the six; the 4 results about executions audited apart.
  - `spikes/switchended`: all 10 wrong versions fail as they should;
    48 results audited against the six, 41 on no axiom and 7 on the
    six; the 10 results about executions audited apart; `units.py`
    finds all 15 translated files counted, and refuses 6 of 6 changed
    copies of the count.
  - `spikes/tableread`: all 15 wrong versions fail as they should; 33
    results audited against the six, 26 on no axiom and 7 on the six;
    the 8 results about executions audited apart, in the same run.
  - Every other audited directory passed the checker as it now is.
- **Before the full check,** on the first branch's tree: the checker
  run, compiling each audit, on every directory of `proofs/` and
  `spikes/` that has one, 41 directories and 2,285 results, each with
  exit 0, in 2,218 seconds; and `make survey`, exit 0 in 56 seconds.
  On the second branch's tree: the reading clients' audit by itself,
  exit 0 in 133 seconds.
- **After it,** the quick checks, `make check numbers claim`, passed on
  the tree with the figures above written in. Nothing but these
  figures, here and in the history, was changed after the full check.
- **Not run on the remote.** Nothing is pushed.

## For the owner

- **To read, before the transformation moves:** `end_program` with
  `leaves`, `end_stmt` and `end_cases` in
  `spikes/switchended/EndSwitch.v`, then the three theorems at the end
  of `EndSwitchSound.v`. In the review's words: "if the changed whole
  Clight program never goes wrong, the original is safe and the two
  programs have the same observable behaviours."
- **To read, of the contract:** `inflate_table_spec` in `Whole.v` and
  in `WholeEnded.v` of `spikes/tableproven`, with `WholeDefs.v`.
- **The five earlier readings,** as before.
- **Whether to push.**
