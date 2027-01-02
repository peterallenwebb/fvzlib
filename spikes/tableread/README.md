# Spike: a caller reads back what `inflate_table` wrote

Run on 2027-01-01 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

This follows [spikes/tableproven](../tableproven/README.md), which
proves zlib's `inflate_table` against the model of
[spikes/tables](../tables/README.md). There the one client calls the
function and throws away what it wrote. The collaborator's review of
2027-01-01,
[docs/reviews/inflate-table-review.md](../../docs/reviews/inflate-table-review.md),
recommended the next step: a client that reads the table back and
checks it, proven from the call's postcondition, and then a client
that asks for two tables in one array, as `inflate` does, and reads an
entry through a link. Both are here. It was done in scratch in the
afternoon of 2027-01-01 while the owner was away, and put on the
branch `inflate-table-client`, which stands on `inflate-table-proven`.

**Nothing here is text to be trusted. The two clients and the contract
of each `main` are the assistant's. No one but the assistant has read
any of it.**

**Why now.** The owner's rule of 2026-12-19 is that the most unclear
and risky steps are done first. What was unclear: whether the
contract of `inflate_table` says enough for a caller to use the table,
and whether a second call can be given what is left of the array.

## The question

The contract of `inflate_table` says what the function returns and
what is in memory after it. A contract can be proven and still be of
no use to a caller: it may say too little, or say it in a way a caller
cannot read. Can a caller, in VST, read the entries of a table back
and know what they are? Can it give a second call the room the first
one left, in the same array, and read an entry of a second table
through the link that points to it?

## The answer

Yes to each, for two clients with codes fixed in their text.

| | `readone.c` | `readtwo.c` |
|---|---|---|
| Calls | One, for a distance code | Two: a literal and length code, then a distance code where the first table ended |
| Array | 592 entries | 1,444 entries, for both tables |
| Codes | Two symbols, each of length 1 | Eleven symbols of lengths 1 to 9 and 10, 10; then two symbols, each of length 1 |
| Tables the model gives | 2 entries, root 1 | 514 entries, root 9: a first table of 512 and a second of 2; then 2 entries, root 1 |
| What `main` reads back | What was returned, the root, where the pointer stands, both entries | What each call returned, both roots, where the second table starts, where the pointer stands, the link, the two entries it leads to, both distance entries |
| Checks in `main` | 9 | 21 |
| Proven in VST | `main` returns 0 | `main` returns 0 |
| Of the program as written | It never goes wrong, under three hypotheses | It never goes wrong, under three hypotheses |
| Compiled and run against zlib | Returns 0 | Returns 0 |

- **Each `main` returns 0 only if every check passes.** A check that
  fails returns its number. So "`main` returns 0", proven in VST, says
  that each thing `main` reads is what it expects.
- **What `main` expects is what the model answers,** for these codes.
  In the proof each value comes from the postcondition of the call and
  from the model, by computation. Nothing about the table is assumed.
- **The second call is given what the first left.** After the first
  call the pointer stands 514 entries on. The array is split there, in
  VST, and the second call is given the 930 entries from that place.
  That 930 entries are room enough for any distance code is
  `RoomExact.enough_after_lens` of the table spike, the
  collaborator's: what is left of 1,444 entries after any literal and
  length table is enough.
- **The link is followed.** The entry for nine one bits is a link: it
  says one more bit, and an offset of 512. `main` reads the offset and
  reads the entries at that offset and the next, and they are the
  codes for the symbols 9 and 10.
- **The statement about executions is weaker than what VST proves.**
  Of each client as written, it says the program never goes wrong:
  it starts, and it does not get stuck. That it returns 0 is in VST's
  postcondition for `main` and is not in that statement.

## The two clients

Each is `inftrees.c`, read as zlib compiles it, with a `main` after
it. No line of zlib is changed.

**`readone.c`** asks for a distance table for two symbols of length 1,
with a root of 6 and room for 592 entries. Then:

| Check | Returns if it fails |
|---|---|
| The call returned 0 | 1 |
| The root is 1 | 2 |
| The pointer stands at `table + 2` | 3 |
| `table[0]` is (16, 1, 1) | 4, 5, 6 |
| `table[1]` is (16, 1, 2) | 7, 8, 9 |

**`readtwo.c`** holds one array of 1,444 entries, which is zlib's
`ENOUGH`. It asks for a literal and length table at its start with a
root of 9, keeps where the pointer then stands as the start of the
distance table, and asks for a distance table there with a root of 6.
Those are the two roots `inflate` asks for. Then:

| Check | Returns if it fails |
|---|---|
| The first call returned 0 | 1 |
| The second call returned 0 | 2 |
| The first root is 9, the second is 1 | 3, 4 |
| The second table starts at `table + 514` | 5 |
| The pointer stands at `table + 516` | 6 |
| `lencode[511]`, the link, is (1, 9, 512) | 7, 8, 9 |
| The entry at the link's offset is (0, 1, 9) | 10, 11, 12 |
| The entry after it is (0, 1, 10) | 13, 14, 15 |
| `distcode[0]` is (16, 1, 1) | 16, 17, 18 |
| `distcode[1]` is (16, 1, 2) | 19, 20, 21 |

The entry at the link's offset is read as `lencode[lencode[511].val]`:
the offset is the one read from the link, and is not written in the
client.

An entry is (`op`, `bits`, `val`). In the first table `op` 16 marks a
base value of a distance with no extra bits; `op` 0 a literal; and an
`op` from 1 to 15 whose top four bits are clear is a link, with that
many more bits to read and `val` the offset of the second table.

## How the proof is made

- **The call** is by the contract `inflate_table_ended_spec` of
  [`../tableproven/WholeEnded.v`](../tableproven/WholeEnded.v), which
  is proven there of zlib's function with its copies split and a
  `break` added, for every kind of code.
- **The model's answer** for each code is one lemma, by computation:
  `the_table` in `OneMain.v`, and `first_table` and `the_dtable` in
  `TwoMain.v`.
- **The literal and length table is kept closed.** It has 514 entries.
  `first_table` says of it what `main` needs and no more: that it is
  the model's answer, that it has 514 entries, that what is in the
  array after the call is those entries and then what was there, and
  what three of the entries are. Its proof ends with `Qed`, so no
  tactic can open the table.
- **The array is split** where the first table ends, by VST's
  `split2_data_at_Tarray_app`, and the second call is given the second
  part.
- **Each check** is a read and an `if`. After the read the value is
  known, and the branch that returns early is shown to be impossible.
- **Two pointers are compared** in each client. C asks that both point
  into the array; the proof shows they do.
- **The array is given back as one** when `main` returns, by the same
  lemma that split it.
- **To the program as written** exactly as in the table spike: VST's
  statement, then executions by `proofs/lib/Soundness.v`, then the
  `break` taken away by the theorem of
  [spikes/switchended](../switchended/README.md), then the copies put
  back by the theorem of `proofs/lib`, T0004.

### What was found about VST on the way

Three steps of VST took minutes each, and each has a way round that is
now in the proofs. With them the proof of `readone.c`'s `main` takes
22 seconds and that of `readtwo.c`'s 63; without, 340 and
650.

- **When the result of a call is taken in, VST looks at each new fact
  for a contradiction.** On `shown` of the model's function it ran the
  model, inside the proof, and for the table of 514 entries it did not
  end in ten minutes. The model's answer is now put in place before
  the result is taken in.
- **`cancel` is slow to turn an array of hundreds of entries into an
  array of which nothing is said,** which a function has to do with
  its own arrays as it returns: 280 seconds for 592 entries. The
  tactic `weaken_conjunct` of `ClientStart.v` does that one step by
  hand.
- **`sep_apply` took 500 seconds** to put the two parts of the array
  together. The proof now says the array that is given back as its two
  parts instead.

The second of these is also in `../tableproven/DistMain.v`, the table
spike's client, whose proof of `main` takes 329 seconds in the full
check. It is left as it is.

## Run against zlib

`run.py` compiles each client with a C compiler, with the address and
undefined-behaviour sanitizers, and runs it.

- **Both return 0,** with no report. So for these codes the model's
  answers are what zlib's own `inflate_table` writes. This is a test,
  on this machine, and not a proof.
- **Each of 8 clients with one check made wrong returns the number of
  that check.** So the checks can fail, and each is the check it is
  numbered as.

## Wrong versions that have to stop a proof

`wrong.py` makes 15 wrong versions, each by one change, and each
has to fail in the proof named.

| Kind | Versions | Has to fail in |
|---|---|---|
| A client that expects something that is not so: a refusal, the root as it was asked for, the pointer or the second table an entry off, another value in an entry, the link leading an entry early, another symbol through the link | 8 | `body_main` |
| A client that reads past the end of the array | 1 | `body_main` |
| `main` said to return 1 | 2 | `body_main` |
| The model said to answer otherwise: another root, another entry through the link, a table of 515 entries | 3 | `the_table`, `first_table` |
| The second call given one entry more than is left | 1 | `body_main` |

The first 8 are the same changed clients that `run.py` runs. So each
of those checks is refused twice: the compiled client returns its
number, and the proof that `main` returns 0 fails.

## The audit

41 results, in two files. `AxiomAudit.v` has 33, each held to
the six allowed axioms: 26 rest on none and 7 on the six,
the proofs in VST among them. `ExecutionAudit.v` has the 8 statements
about how the two clients run, which may also rest on the five of
`audit/execution-axioms.txt`. The two files are checked in one run.
The build fails unless every lemma, theorem and example of the spike
is printed in one of the two, once, and the spike holds no other audit
file.

- **After the second review the check of what is printed is
  stricter.** The collaborator showed five ways it could pass with a
  result left out or counted twice. None of this spike's results was
  left out: the collaborator checked each against Rocq's own index.
  Each of the five is now refused. The ways and the rules are in the
  audit section of [the table spike's guide](../tableproven/README.md).

## Limits

- **That `main` returns 0 is not in the statement about executions.**
  It is in VST's postcondition. The statement about the program as
  written is that it never goes wrong. The project has no theorem yet
  that carries a value returned by `main` from VST to executions.
- **Two clients, each with its codes fixed in its text.** Nothing here
  is of a caller whose codes come from its input, as `inflate`'s do.
  For such a caller the values cannot come by computation; the
  theorems `first_read` and `linked_read` of
  `../tableproven/ReadBack.v` are meant for it, and are not used here.
- **The tables are small.** The larger has one link and a second table
  of two entries.
- **Not `inflate`.** The clients do what `inflate` does with the two
  calls and the one array, and nothing else of it. They decode
  nothing.
- **The code lengths are in two arrays.** `inflate` keeps them in one,
  and gives the second call a pointer into it.
- **The second client's first code is not one `inflate` can pass.** It
  has 11 symbols. For a block with its own codes `inflate` asks for
  257 literal and length symbols and a number of five bits more, and
  refuses a block with no code for symbol 256, the end of a block. The
  code here tries the builder and a link; it is not the header of a
  block. The second review found this.
- **The work area has 11 entries,** the number of symbols. `inflate`'s
  has 288.
- **Each client is one file that includes `inftrees.c`.** It is not
  `inftrees.c` compiled apart and linked.
- **The three hypotheses** are those of the table spike's client: the
  two of `proofs/lib/Soundness.v`, and the one of `proofs/lib/Reach.v`
  that the theorem about copies asks. They are in the statements.
- **`inflate_fixed` has a contract no caller can use.** Nothing is
  proven of it. VST's statement says that neither client calls it.
- **The run against zlib is of two codes,** on one machine.
- **The collaborator reviewed this on 2027-01-01,** and found no
  problem with the proofs. The owner's own reading of the two
  contracts for `main` is open.

## What was said beforehand

- The review expected the first client to be the easier and the second
  to need the array split. That was so.
- Nothing said beforehand expected VST to run the model inside a
  proof, or `cancel` and `sep_apply` to take minutes. The first
  attempts at the second client did not end; each was stopped and the
  cause looked for.
- The assistant expected a load through an entry it could not compute
  to be refused by VST. It is taken: VST leaves the question of the
  value's type as a goal, and the three lemmas answer it.

## What it means

- **The contract is usable.** A caller reads from it what was returned,
  the root, where the pointer stands, and entries, and needs nothing
  else about the function.
- **For these fixed inputs, the proof computes the table size and the
  unchanged suffix from the model.** It uses the contract's memory
  equality to split the array and the general room theorem for the
  distance call. The size inequality is used in the general read-back
  proof in `tableproven/ReadBack.v`. These are the second review's
  words. The guide had said here that the size clause "is used"; both
  proofs of `main` set it aside.
- **The room theorem is usable as it is stated.** The second call's
  room comes from `enough_after_lens` with no more work than a
  rewrite.
- **What is not yet reached:** a caller with codes from its input, and
  a statement about executions that says what `main` returns.

## For the owner to read

Nothing here is trusted text, and nothing is proposed for the trusted
base. If the branch is taken up, what there is to read is short:

- [`readone.c`](readone.c) and [`readtwo.c`](readtwo.c), 38 and 77
  lines: what each client checks.
- `main_spec` in [`OneMain.v`](OneMain.v) and in
  [`TwoMain.v`](TwoMain.v): 6 lines each. Each says `main` returns 0.
- `client_never_goes_wrong` in [`OneWhole.v`](OneWhole.v) and
  [`TwoWhole.v`](TwoWhole.v): 4 lines each.

## Files

| File | What it is |
|---|---|
| `readone.c`, `readtwo.c` | The two clients |
| `cversions.py` | The clients with one check made wrong, for `run.py` and `wrong.py` |
| `run.py` | Compiles the clients and runs them against zlib |
| `ClientStart.v` | What the two proofs share |
| `OneProgram.v`, `TwoProgram.v` | Each client and the two transformations on it, by computation |
| `OneMain.v`, `TwoMain.v` | The model's answers, and `main` proven in VST |
| `OneWhole.v`, `TwoWhole.v` | The whole program verified, and carried to the program as written |
| `AxiomAudit.v`, `ExecutionAudit.v` | What the results rest on |
| `wrong.py` | The wrong versions |

`readone_clight.v` and `readtwo_clight.v` are made by clightgen and
are not kept.

## Building

```bash
tools/in-container.sh make -C spikes/tableread
```

That builds the table spike and what it stands on first. The spike's
own files, with the run against zlib, the wrong versions and the two
audits, take about 13 minutes when built alone, and hold
2.6 GB at most. It has 1,132 lines of Rocq of its own.
