# Spike: `inflate_table`, proven of zlib's C

Run on 2026-12-30 and 2026-12-31 on the project's first target, x86-64
Linux, in the toolchain container, with Rocq 9.2.0, CompCert 3.18 and
VST 2.17. Exploratory. Not part of `make check`. It is run by
`make full`.

This is the third part of question 4 of
[the design of Milestone 3](../../docs/design/milestone-3.md): whether
zlib's `inflate_table` can be proven, in VST, to build the table that
the model of [spikes/tables](../tables/README.md) builds. It was done
in scratch in the night of 2026-12-30 while the owner was away, and put
on the branch `inflate-table-proven` on 2026-12-31. The whole program
of ["A whole program"](#a-whole-program) was added later that night.

**Nothing here is text to be trusted. The contract is the assistant's.
The collaborator reviewed the branch on 2027-01-01: rebuilt both
spikes, read the contract, and found no flaw in the two results in VST
or in the client's argument. The owner has not read the contract or
accepted it.** The review is
[docs/reviews/inflate-table-review.md](../../docs/reviews/inflate-table-review.md),
and what was done with it is in
[the response](../../docs/reviews/inflate-table-review-response.md).
The review asked for a stricter audit, for the three results to be
told apart, and for the size of a table that is built to be said by
the contract. All three are done here.

**Why now.** The tables spike left this part as "the risk that is
left, and it is the largest of the three". The owner's rule of
2026-12-19 is that the most unclear and risky steps are done first.
What is open in the streaming work waits on the owner's readings.

## The question

`inflate_table` is 266 lines of C: it counts the code lengths, checks
them, sorts the symbols, and fills a table that has tables inside it.
The tables spike has a model of it in Rocq, tested against zlib, and
theorems about the model. Nothing there is about the C. Can VST prove
that the C returns and writes what the model answers?

## The answer

**Yes, for two of the three kinds of code. For distance codes, of a
function changed by one statement, and of zlib's own in one small whole
program.**

**There are three results, and they are not of one kind.**

| Result | What it is about | What it says |
|---|---|---|
| `body_inflate_table`, in `Whole.v` | zlib's function with its four structure copies split | In VST: it keeps the contract, for the code of the code lengths and for literal and length codes. The contract's premise that the kind is not distances is a real one |
| `body_inflate_table_ended`, in `WholeEnded.v`, with `ended_is_the_transformation`, in `Applied.v` | That function with a `break` added at the end of its `switch` | In VST: it keeps the contract for all three kinds. Computed: it is what the transformation makes of the function above. The build checks that the two proofs differ in eight places and no more |
| `client_never_goes_wrong` and `client_behaves_as_ended`, in `DistWhole.v` | One whole program: `inftrees.c` as zlib compiles it, in one file with a `main` that asks once for a distance table, with lengths 1 and 1 and a root of 6 | Of the Clight program as written, under three hypotheses about outside calls: every behaviour is one that does not go wrong, and is a behaviour of the program that VST verified |

**None of them is a proof in VST of zlib's function as written, for
distance codes.** VST cannot give one: see ["The `switch`"](#the-switch).

1. **For the code of the code lengths and for literal and length
   codes, zlib's function does what the model says:**
   `body_inflate_table`, in `Whole.v`. The function is zlib's with its
   four structure copies split, which is what VST can take. It is
   proven with no other function's contract.
2. **For distance codes VST's rules stop at the `switch`.** zlib's
   last case, `case DISTS:`, runs off the end of the `switch` with no
   `break`. VST's rule for a `switch` gives no way out of a last case
   that does. See ["The `switch`"](#the-switch).
3. **With a `break` added there, the same proof goes through for every
   kind of code:** `body_inflate_table_ended`, in `WholeEnded.v`. That
   function is not zlib's. It is what the transformation of
   [spikes/switchended](../switchended/README.md) makes of zlib's:
   `ended_is_the_transformation`, in `Applied.v`. That transformation
   is proven there to keep the behaviour of a whole program.
4. **The room that the contract asks of a caller can be had:**
   `room_lens`, `room_dists` and `room_codes`, in `RoomFor.v`. **For a
   table that is built, the room is that the table fits:**
   `room_exact_on_success`, in `RoomExact.v`. And the contract says
   itself that a table built is no longer than the room given.
5. **The program's own constant tables are given the model's
   values:** `lbase_is`, `lext_is`, `dbase_is` and `dext_is`, in
   `Constants.v`.
6. **One whole program that asks for a distance table never goes
   wrong, as written,** under three hypotheses about outside calls:
   `client_never_goes_wrong`, in `DistWhole.v`. The program is
   `inftrees.c` as zlib compiles it with a `main` after it. See
   ["A whole program"](#a-whole-program).
7. **What a caller reads back is what the model wrote:** `first_read`
   and `linked_read`, in `ReadBack.v`. After a call that built a
   table, every entry of the first table, and every entry of a second
   table that a link points to, is in memory as the model has it. They
   are about the list of the contract's postcondition; no caller's
   loads are proven.
8. **Every result rests on axioms that are allowed, or on none, and
   each is held to its own list.** All 176 lemmas, theorems and
   examples are audited. 172 are not about how a program runs, and are
   checked against the six allowed axioms alone: 148 rest on no
   axiom and 24 on the six, every proof in VST among them. The 4
   statements about how the client runs may also rest on the five that
   such results may use. See ["The audit"](#the-audit).

## The contract, in words

`inflate_table_spec`, in `Whole.v`. The words it is said with are in
`WholeDefs.v`, `RoomFor.v` and `Bridge.v`.

**What the caller has to give.**

- A kind of code that is not distances.
- A list of code lengths, each 15 at most, readable in memory. No more
  of them than zlib's tables of base values have symbols for: 19 for
  the code lengths, 288 for literals and lengths.
- A root asked for, which fits an `unsigned`.
- `*table` pointing at writable room for `N` entries, with `N` from 2
  to 65,536.
- A writable work area at least as long as the list.
- For literals and lengths, zlib's two constant tables, readable,
  holding the model's values.
- **Room:** `room_for`. Every state of the model's loop that is safe,
  that leads to what the function answers, and whose size zlib does not
  refuse, is within `N` entries.

**What the function is said to do,** by what the model answers for the
same list and root.

| The model answers | Returns | `*table` | `*bits` | The table's memory |
|---|---|---|---|---|
| A table `t` with root `r` | 0 | moved on by the length of `t` | `r` | The model's entry wherever the model wrote one; what was there elsewhere (`tabv`). And `t` is no longer than the room |
| Refused (`Invalid`) | -1 | as it was | as it was | As it was |
| Past zlib's fixed limit (`Not_enough`) | 1 | as it was | as it was | The same length; its contents are not said |

- The lengths and the two constant tables are left as they were.
- **The work area's contents after the call are not said, in any of
  the three cases.** So "as it was" for a refusal is of the table, the
  pointer and the root, and not of the work area.
- **The answer 1 is zlib's own limit and not the caller's room.** The
  function is never told `N`. It returns 1 where the table would pass
  852 entries for literals and lengths, or 592 for distances. The room
  is the caller's promise that `N` entries hold whatever is written
  before that.
- **The size of a table that is built is said outright:** it is no
  longer than the room, so a caller can split the array at its end
  without going back into the proof. The collaborator asked for this
  clause and proved it fits both proofs.
- The model has a fourth answer, `Stuck`, for a loop that runs out of
  steps. The contract says it does not arise, and the proof shows so.
- **It is a contract of partial correctness:** what holds if the
  function returns. That it returns is not said here.
- **The numbers of symbols are what the builder can hold.** 19, 288
  and 32 are the sizes of the function's tables. A dynamic block's
  format allows fewer, and that is the caller's to check.

## The room

zlib checks the room for literal, length and distance codes itself, and
returns 1. It does not check it for the code of the code lengths. So
the contract asks the caller for `room_for`, and three lemmas show
where it holds. They are about the model only.

| Lemma | Says |
|---|---|
| `room_lens` | For literals and lengths, 852 entries are room, whatever the list |
| `room_dists` | For distances, 592 |
| `room_codes` | For the code of the code lengths at a root of 7, with lengths of 7 at most, 128 |

`inflate` asks for the code of the code lengths at a root of 7, and
reads each of its lengths from three bits. That is read from the
source, and not proven of `inflate` here.

**The three lemmas give room that is enough. They do not say a table
is built.** What the room comes to for a call that does build one is
in `RoomExact.v`, and three cases at its edges are in `RoomWitness.v`.
All are the collaborator's, from the review, and are about the model
only.

| Result | Says |
|---|---|
| `room_exact_on_success` | Where the model builds a table, `room_for` holds exactly when the table is no longer than `N` |
| `enough_after_lens` | After a table of literal and length codes built at a root of 9 at the start of 1,444 entries, what is left is room for a table of distance codes at a root of 6 |
| `main_two_enough` | Two entries are room for the client's call. The client gives 592, which is more than it must |
| `too_small_127` | 127 entries are not room for a complete code of the code lengths on eight symbols, which builds 128. So the 128 of `room_codes` cannot be made less |
| `ample_but_refused` | A distance code asked for at a root of ten bits has room in 2,048 entries and is still refused: it passes zlib's limit of 592. `inflate` does not ask for that root |

## What a caller reads back

`ReadBack.v`, from the review. The contract says the memory holds
`tabv old t`: the model's table laid over what was there.

- **`first_read`:** each of the `2^r` entries of the first table is one
  the model wrote, and is in memory as the model has it.
- **`linked_read`:** where an entry of the first table is a link, each
  entry of the second table it points to is too.
- **What they leave.** They are about the list in the postcondition. A
  caller in VST still has to split the array, do the arithmetic of the
  address, and load. No such caller is proven.

## How the proof is made

The function's statement is cut where its parts meet, and each part is
proven for whatever statement follows it.

| Where | What is proven |
|---|---|
| `part_a_ok` to `part_d_ok` | One pass of the loop that makes the entries, in four pieces: the entry and its places; the next code; the next symbol; a new table inside the table |
| `the_loop`, in `Body.v` | The loop: each pass is one step of the model's `make` |
| `the_tail`, in `Tail.v` | After the loop: the marker entry of an incomplete code, and the values returned |
| `switch_ok`, `from_set`, `from_sorted`, in `SetUp.v` | From the sorted symbols to the return: the choice of the tables of base values, the first check of the room, the loop and the tail |
| `body_inflate_table`, in `Whole.v` | The start, proven in place: the counts, the longest and shortest lengths, the two checks of the lengths, the offsets and the sort. Then the join to `from_sorted` |

What the proof takes from the tables spike: the model and its loop a
step at a time; `every_run_safe`, which gives what each pass needs;
`sort_symbols_is` and the model of zlib's two sorting loops; and
`model_answers`.

**One thing about VST had to be worked around.** VST's
`start_function` ends by forgetting which contracts the function is
proven with. The pieces are stated for the function proven with none,
and after that last step the two no longer meet. `start_function_keep`,
in `WholeDefs.v`, is VST's tactic without its last step.

**The two proofs are one text.** `WholeEnded.v` is `Whole.v` with eight
changes, which `ended.py` names, and the build fails unless it is.

## The `switch`

zlib's function chooses the tables of base values so:

```
    case LENS:
        base = lbase;
        extra = lext;
        match = 257;
        break;
    case DISTS:
        base = dbase;
        extra = dext;
    }
```

- **VST's rule.** Its rule for a `switch` proves the chosen cases
  against `switch_ret_assert R`, and that is defined with
  `RA_normal := FF`: the cases may leave by `break`, and may not run
  off their end. This is in `veric/SeparationLogic.v` of VST 2.17.
- **So the last case cannot be passed as zlib wrote it.** The wrong
  version `zlibs-own-switch-for-every-kind` gives the proof of the
  ended `switch` zlib's own, and it stops at the end of that case.
- **With a `break` added it passes.** `Ended.v` makes the function
  with that one statement added: `end_cases`, `ended_differs`. Nothing
  else differs: `ended_frame`.
- **The function so made is a transformation's.**
  [spikes/switchended](../switchended/README.md) has a transformation
  of Clight that ends the last case of a `switch` with a `break`, in
  the functions named, and a proof that a program so changed, if it
  never goes wrong, does whatever the program as written does.
  `Applied.v` computes that it makes `Ended.v`'s function from zlib's.
  A small whole program of the same shape is taken through it there.
- **zlib has more of them.** In 9 of its 12 `switch`es the last case
  does not end by leaving, and `inflate` has one. That spike counts
  them, from the text: four of the nine cannot be reached on this
  target.
- **The three kinds are every value the contract allows,** so no call
  under it misses every case. A `switch` with no `default` that a
  caller can miss is another limit of VST's rule, which the
  transformation does not answer.
- **This is VST's limit and no fault of zlib's.** The C is correct as
  written.

**What it leaves to decide.** Three ways are open. The first is tried
in a spike, and none is taken. **The collaborator recommends the
first:** it leaves zlib unchanged and keeps distance codes; a patch
would be a difference from zlib's source to keep up, and would leave
the same to do in `inflate`; and leaving distances out would drop a
case the first way already handles. The decision, and the reading of
the theorem that goes with it, are the owner's.

1. The transformation of [spikes/switchended](../switchended/README.md),
   taken into `proofs/lib` as the removal of jumps and the split of
   structure copies are. It would be a third transformation there, with
   a ledger entry, and its theorem would be text to be read.
2. A patch of one line to `inftrees.c`, at the cost the top guide gives
   for patches.
3. Leaving distance codes out of what is proven of the C.

## A whole program

`dclient.c` is `inftrees.c`, read as zlib compiles it, with a `main`
after it. `main` holds two code lengths, both 1, a work area, and room
for 592 entries, which is the room zlib keeps for a distance code. It
calls `inflate_table` for a distance code and returns what it returns.

| Step | Where | What |
|---|---|---|
| The client's function is zlib's | `table_same`, `composites_same` | Computed: `inflate_table` in the client is the one clightgen gives for `inftrees.c` alone |
| The two transformations apply | `both_apply`, `table_is_ended` | Computed: the split of copies and then the `break` make, of the client's function, the one `WholeEnded.v` proves |
| `main` keeps the contract | `body_main` | In VST: the lengths, the work area, the room by `room_dists`, and the two constant tables as the program is given them at its start |
| The whole program is verified | `ended_verified` | VST's statement for the client with its copies split and its `switch` ended |
| It never goes wrong | `ended_never_goes_wrong` | By `proofs/lib/Soundness.v` |
| Nor does the client as written | `client_never_goes_wrong` | The `break` taken away by the theorem of `../switchended`; the copies put back by T0004 |

- **Its three hypotheses are in the statement,** and are not among
  the axioms the audit counts. All three are about calls of outside
  functions.
  - `more_permission_same_call` and `inline_calls_deterministic`, in
    `proofs/lib/Soundness.v`: the first is the hypothesis of VST's own
    soundness theorem, and the second is the project's.
  - `outside_calls_within_reach`, in `proofs/lib/Reach.v`, which the
    theorem about copies asks.
- **What "never goes wrong" says.** The program does not fail to
  start, and no run of it gets stuck. A run may go on for ever: the
  statement does not say the client ends.
- **Whatever the client does, the verified program does:**
  `client_behaves_as_ended`. That is an inclusion, in the direction
  that brings safety back.
- **What the statement about the client as written does not say.**
  That it ends, or what it returns. That `main` returns 0 is in VST's
  postcondition for the changed program. And there is still no proof
  in VST, standing alone, of zlib's function as written for distances.
- **`inflate_fixed` is not proven.** It is the other function of
  `inftrees.c`. It is given a contract that can never be used, and
  VST's statement says this program never calls it.
- **Two variables are left as the program is given them:** the fixed
  tables of `inflate_fixed`, 512 and 32 entries of three fields. VST's
  own start of `main` unpacks every variable of the program, and did
  not end on these in forty minutes. `leave_globvar` leaves one as it
  is, and the start of `main` is done by hand with it.

## Wrong versions that have to stop a proof

`wrong.py` makes 34, each by one change, and each has to fail inside
the named proof with the named error. One that took longer than 1,500
seconds would not count as refused, and neither would one whose other
files took longer than that to compile.

| What is made wrong | How many | Stops |
|---|---|---|
| What the function is said to return: 0 where the room is not enough; 0 for a refusal; 1 for a table built | 3 | `body_inflate_table` |
| What it is said to write: `*table` not moved, or moved one entry too far; `*bits` left as asked; the table left as it was when one is built, or when the room is not enough; the work area left as it was | 6 | `body_inflate_table` |
| The base values read from the table of extra bits | 1 | `body_inflate_table` |
| What is asked of the caller, taken away: lengths of 15 at most; no more symbols than the kind has; a table of two entries; a work area as long as the list; the room; a writable table | 6 | `body_inflate_table` |
| Distances allowed in the contract | 1 | `body_inflate_table` |
| zlib's own `switch` given to the proof of the ended one | 1 | `switch_ended_ok` |
| The transformation said to give zlib's own function back | 1 | `ended_is_the_transformation` |
| The program's table of extra bits said to hold the base values | 1 | `lext_is` |
| The room: 851 for lengths; 591 for distances; 127 for the code lengths; code lengths up to 8 | 4 | `room_lens`, `room_dists`, `room_codes` |
| The client: its `switch` not ended; the model's table said to have a third entry; `main` said to return 1; the hypothesis about outside calls taken away | 4 | `table_is_ended`, `the_table`, `body_main`, `client_never_goes_wrong` |
| The size of a table built: said to be less than the room, where it may fill it; not said, so that what is read back cannot be had | 2 | `body_inflate_table`, `written_in_memory` |
| An entry the model did not write, said to be read back | 1 | `written_in_memory` |
| The room by the table built: said to be more than the table; a complete code said to build 127 entries; the refused code said to be built | 3 | `room_exact_on_success`, `full_code`, `ample_but_refused` |

**What that shows and does not.** A contract made wrong stops the
proof because the C does otherwise or because the proof uses what was
taken away. It does not show the contract complete. Nothing here runs
zlib: the model is tested against zlib in the tables spike.

- **Each shows that one script fails,** in the proof named. None shows
  that no other proof could be found.
- **A premise taken away shows little.** Where a premise is taken from
  a statement and the proof then stops because its text no longer
  fits, that shows the proof uses the premise. It does not show the
  statement false without it.
- **A case at the edge shows more.** `too_small_127` is a proof that
  127 entries are not room. Where there is such a case, it is the
  evidence, and the wrong version is only a check on the build.

## The audit

The axioms are checked in two files, in one run. The build fails unless
every lemma, theorem and example of the spike is printed in one of the
two, once, and the spike holds no other audit file.

| File | What it prints | Checked against |
|---|---|---|
| `AxiomAudit.v` | 172 results that are not about how a program runs. The two proofs of the function, the client's `main` and the client's whole verification in VST are here | The six allowed axioms alone |
| `ExecutionAudit.v` | The 4 statements about how the client runs | The six, and the five of `audit/execution-axioms.txt` |

- **Before the review both were one file, checked against the eleven.**
  A proof in VST that used one of the five would have passed. None
  did: the collaborator checked each result, and the split now holds
  them to it.
- **`tools/check_axioms.py` now refuses the proof of a contract that
  rests on one of the five,** in any directory, and tests itself on
  that at each build.
- **After the second review the check of what is printed is stricter.**
  The collaborator showed five ways it could pass with a result left
  out or counted twice: a print in an audit file that is never
  compiled, a file that only mentions another, a `Local Lemma`, a
  module inside a file, and a result printed in both files. No result
  of this spike was left out: the collaborator checked each against
  Rocq's own index. Each of the five is now refused, and is a case of
  the checker's own test.
- **What is proven is still found in the text of the files.** A proof
  that ends a `Definition` is not found that way, and is printed by
  hand where it matters.

## Limits

- **The owner has not read the contract.** The collaborator has
  reviewed it, and would accept its shape. That is a review of the
  work, and not the owner's acceptance of a statement to be trusted.
- **Distance codes are proven of the function with a `break` added.**
  That function is tied to zlib's by a transformation whose theorem is
  about whole programs and is in a spike. The collaborator has reviewed
  it; the owner has not read it. One whole program is taken through
  it, the client.
- **The function is the one with its structure copies split.** That a
  program so split behaves as the program written is a theorem of
  `proofs/lib`, [T0004](../../ledger/T0004-structure-copies.md), and
  [spikes/copiesproven](../copiesproven/README.md) computes that the
  split it proves gives this function. That theorem is about whole
  programs, with a premise about memory. One whole program is taken
  through it, the client.
- **The client is one small program.** One list of two lengths, one
  kind of code, one call. Its statement is that it does not get stuck.
  That `main` returns 0 is in VST's postcondition and not in the
  statement about executions. The client is one file that includes
  `inftrees.c`, not `inftrees.c` compiled apart and linked.
- **The client throws the table away.** It returns what the function
  returns and reads nothing back. The next client should check the
  root, the pointer and the two entries, from the call's
  postcondition; and then build a table of literal and length codes
  and one of distance codes in one array of 1,444 entries, and read a
  linked entry. `enough_after_lens` and `ReadBack.v` are steps toward
  that.
- **That the client's function is zlib's is a comparison of two
  translations.** `table_same` and `composites_same` compare what
  clightgen gives for the client with what it gives for `inftrees.c`
  alone. `make build-check`, which compares the source given to
  clightgen with the source zlib's own build compiles, is run for
  `adler32.c` only. The collaborator ran it once by hand with
  `inftrees.c` added, and the static and the shared build both
  matched. It is not part of any build here.
- **The client's start of `main` is written for this program.** It
  takes the program's variables by their place in the list, five and
  then two, and names the structure of an entry by the number
  clightgen gave it. Both have to be said by name before the proof is
  used for another client.
- **No caller in zlib is proven to keep the contract.** `inflate` calls
  the function in three places, one for each kind of code, and
  `inflateBack` in the same three. That each call gives what is asked
  here, the room first, is read from the source and not proven.
- **The two constant tables are premises of the contract.**
  `Constants.v` computes that the translated program gives the four
  tables the model's values to begin with, and marks them constant. The
  client's `main` has them from the program's start and passes them
  on. That a caller deep in zlib still holds them is not proven.
- **Where the room is not enough, the table's contents are not said.**
  zlib has written some of it by then.
- **The work area after the call is not said.** In `inflate.c` it is
  named only where it is passed to this function.
- **The model's truth to zlib is by test, in the tables spike.** Here
  the C is proven to do what the model does, for the lists the contract
  covers. That is a stronger tie than the test, for those lists and
  those two kinds.
- **The proof is long and hard to read.** 5,148 lines of Rocq of the
  spike's own, and 810 more that are a copy with eight changes. The
  proof of the start is one lemma of 750 lines, nested deep.
- **The memory the build reports is of its largest single step.** The
  wrong versions are tried four at a time, and on a machine with little
  memory they could hold more together than that figure says.
  `WRONG_JOBS` sets how many.
- **One target and one configuration:** the default build, x86-64
  Linux.

## What was said beforehand

- **That this part might not be done in a night.** The assistant
  judged, at the start, that the whole function was unlikely to be
  proven by morning. **Not so:** it was proven by about one in the
  morning.
- **That VST would take the function's `switch`.** Nothing in the
  record said otherwise. **Not so for distances.**
- **That the state after sorting would be said with the length of the
  sorted values in memory.** It is said with the length of the model's
  sorted list.

## What it means

**Question 4's third part has an answer in a spike, for two kinds of
code.** `inflate_table` can be proven in VST against the model, with
the method of pieces that the spikes on `inflate` use, on the six
allowed axioms.

**For distances there is a decision to take,** about the `switch`.
The way that changes no line of zlib is shown to work in
[spikes/switchended](../switchended/README.md), and here on a whole
program with `inflate_table` in it.

**A caller can keep the contract.** The client's `main` gives every
premise, the room and the constant tables with it. That is one caller,
of ours, and not `inflate`.

**What is still to do for the question.** A caller in zlib, and a
statement for zlib's C as written that is not about one program of
ours. This spike shows the third part of question 4 can be done; it
does not close it.

**What a proof of `inflate` could take from it:** a contract for each
call of `inflate_table`, by the model's answer; with the tables spike,
what a lookup in the table gives; and with `tabv`, which entries were
written.

## For the owner to read

Nothing here is trusted text, so nothing has to be read for a claim.
If the function's proof is taken up, these are what it would rest on,
in order.

1. `inflate_table_spec` in `Whole.v`, 40 lines, with `ret_of`,
   `table_after`, `bits_after`, `shown` and `kind_tables` in
   `WholeDefs.v`. `shown` now says the size of a table built.
2. `room_for` in `RoomFor.v`, and `tabv` in `Bridge.v`.
   `room_exact_on_success` in `RoomExact.v` says what `room_for` comes
   to where a table is built, and may be the easier way in.
3. The decision about the `switch`, and with it the theorem of
   [spikes/switchended](../switchended/README.md), 7 lines.

The collaborator's reading of the contract is in the review, under
"Reading the contract".

## Files

| File | What it holds |
|---|---|
| `Loop.v`, `Parts.v` | The function's statement, cut into its parts |
| `Bridge.v` | The model's values as the C holds them |
| `Frame.v` | What every piece is stated with: the things that stay fixed, and the loop's invariant |
| `PartA.v` to `PartD.v`, `Body.v` | The loop that makes the entries |
| `Tail.v`, `SetUp.v` | After the loop, and from the sorted symbols to the return |
| `CountsZ.v`, `Pre.v`, `SortV.v` | What the proof of the start needs: the counts, the model's first loops a step at a time, the offsets and the sort |
| `RoomFor.v` | The room a caller gives, and where it is met |
| `RoomExact.v`, `RoomWitness.v` | The room by the table that is built, room for a second table after a first, and three cases at the edges |
| `ReadBack.v` | What a caller reads back after a call that built a table |
| `WholeDefs.v`, `Whole.v` | The contract's words, the contract, and the proof of zlib's function |
| `Ended.v`, `WholeEnded.v`, `ended.py` | The function with a `break` added, its proof, and the check that the two proofs are one text |
| `Applied.v` | That function is what the transformation of `../switchended` makes of zlib's |
| `Constants.v` | The program's four constant tables are given the model's values |
| `dclient.c`, `DistProgram.v` | The client that asks for a distance table, and the two transformations on it |
| `DistMain.v` | The client's program and contracts, and `main` proven |
| `DistWhole.v` | The whole client verified, and carried to the client as written |
| `wrong.py` | The wrong versions that have to stop a proof |
| `AxiomAudit.v`, `ExecutionAudit.v` | What each result rests on: those held to the six axioms, and the four about executions |

## Building

In the toolchain container, after `make differential` at the top:

```
make -C spikes/tableproven
```

It builds the spikes it reads and `proofs/lib`, compiles the proofs,
checks that the 34 wrong versions fail, and checks the axioms twice. Each of
the two proofs of the whole function takes about 140 seconds and holds
2.4 GB, and the proof of the client's `main` about 200 seconds. The
spike's own files take about 18 minutes when built alone.
