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
of ["A whole program"](#a-whole-program) was added later that night. **Nothing here is
text to be trusted. The contract is the assistant's, and no one else
has read it or any of the proofs.**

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
   `room_lens`, `room_dists` and `room_codes`, in `RoomFor.v`.
5. **The program's own constant tables are given the model's
   values:** `lbase_is`, `lext_is`, `dbase_is` and `dext_is`, in
   `Constants.v`.
6. **One whole program that asks for a distance table never goes
   wrong, as written:** `client_never_goes_wrong`, in `DistWhole.v`.
   The program is `inftrees.c` as zlib compiles it with a `main` after
   it. See ["A whole program"](#a-whole-program).
7. **Every result rests on axioms that are allowed, or on none:** 165
   results are audited, 137 on no axiom and 28 on allowed axioms. The
   results about the function rest on the six; those about the
   client's executions rest also on the five that results about
   executions may use.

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
| A table `t` with root `r` | 0 | moved on by the length of `t` | `r` | The model's entry wherever the model wrote one; what was there elsewhere (`tabv`) |
| Refused (`Invalid`) | -1 | as it was | as it was | As it was |
| Not enough room | 1 | as it was | as it was | The same length; its contents are not said |

- The lengths and the two constant tables are left as they were.
- The work area's contents after the call are not said.
- The model has a fourth answer, `Stuck`, for a loop that runs out of
  steps. The contract says it does not arise, and the proof shows so.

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
- **zlib has more of them.** Of its 12 `switch`es 9 run off the end,
  and `inflate` has one. That spike counts them.
- **This is VST's limit and no fault of zlib's.** The C is correct as
  written.

**What it leaves to decide.** Three ways are open. The first is tried
in a spike, and none is taken.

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

- **Its hypotheses are in the statement:** the two of
  `proofs/lib/Executions.v`, and `outside_calls_within_reach`, which
  the theorem about copies asks.
- **Whatever the client does, the verified program does:**
  `client_behaves_as_ended`.
- **`inflate_fixed` is not proven.** It is the other function of
  `inftrees.c`. It is given a contract that can never be used, and
  VST's statement says this program never calls it.
- **Two variables are left as the program is given them:** the fixed
  tables of `inflate_fixed`, 512 and 32 entries of three fields. VST's
  own start of `main` unpacks every variable of the program, and did
  not end on these in forty minutes. `leave_globvar` leaves one as it
  is, and the start of `main` is done by hand with it.

## Wrong versions that have to stop a proof

`wrong.py` makes 28, each by one change, and each has to fail inside
the named proof with the named error. One that took longer than 1,500
seconds would not count as refused.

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

**What that shows and does not.** A contract made wrong stops the
proof because the C does otherwise or because the proof uses what was
taken away. It does not show the contract complete. Nothing here runs
zlib: the model is tested against zlib in the tables spike.

## Limits

- **No one but the assistant has read the contract or the proofs.**
- **Distance codes are proven of the function with a `break` added.**
  That function is tied to zlib's by a transformation whose theorem is
  about whole programs and is in a spike, read by no one but the
  assistant. One whole program is taken through it, the client.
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
- **The proof is long and hard to read.** 4,924 lines of Rocq of the
  spike's own, and 808 more that are a copy with eight changes. The
  proof of the start is one lemma of 750 lines, nested deep.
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
   `WholeDefs.v`.
2. `room_for` in `RoomFor.v`, and `tabv` in `Bridge.v`.
3. The decision about the `switch`, and with it the theorem of
   [spikes/switchended](../switchended/README.md), 7 lines.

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
| `WholeDefs.v`, `Whole.v` | The contract's words, the contract, and the proof of zlib's function |
| `Ended.v`, `WholeEnded.v`, `ended.py` | The function with a `break` added, its proof, and the check that the two proofs are one text |
| `Applied.v` | That function is what the transformation of `../switchended` makes of zlib's |
| `Constants.v` | The program's four constant tables are given the model's values |
| `dclient.c`, `DistProgram.v` | The client that asks for a distance table, and the two transformations on it |
| `DistMain.v` | The client's program and contracts, and `main` proven |
| `DistWhole.v` | The whole client verified, and carried to the client as written |
| `wrong.py` | The wrong versions that have to stop a proof |
| `AxiomAudit.v` | What each result rests on |

## Building

In the toolchain container, after `make differential` at the top:

```
make -C spikes/tableproven
```

It builds the spikes it reads and `proofs/lib`, compiles the proofs,
checks that the 28 wrong versions fail, and checks the axioms. Each of
the two proofs of the whole function takes about 140 seconds and holds
2.4 GB, and the proof of the client's `main` about 200 seconds. The
spike's own files take about 18 minutes when built alone.
