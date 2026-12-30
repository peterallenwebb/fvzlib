# Spike: the tables of `inflate_table`

Run from 2026-12-28 to 2026-12-30 on the project's first target, x86-64
Linux, in the toolchain container, with Rocq 9.2.0. Exploratory. Not
part of `make check`. It is run by `make full`.

An exploration for question 4 of
[the design of Milestone 3](../../docs/design/milestone-3.md), done
in scratch while the owner was away, and put on the branch
`tables-of-codes`. **Nothing
here is text to be trusted, and nothing is proven of zlib's C.** It uses
no VST. The model is tested against zlib's function, and the theorems
are about the model. **No one but the assistant has read the proofs.**
The collaborator's review of 2026-12-29 read an earlier state of the
model and of some statements, in scratch, and asked for what is listed
under "What the review of 2026-12-29 asked". **The owner has read none
of it.**

**Why now.** The owner's decision of 2026-12-29 is that the tables
become a spike of their own after the streaming work, with the room a
table needs proven first. What is open in the streaming work waits on
the owner's readings, so this was taken up next. The room is proven
here, of the model. It was brought out of scratch on the morning of
2026-12-30, on a branch that is not merged.

## The question

zlib decodes a Huffman code with a table. `inflate_table`, in
`inftrees.c`, builds the table from a list of code lengths: a first
table that the next bits of the input are an index into, and second
tables for the codes longer than the first table's index. `inflate`
calls it three times for a block with dynamic codes. The design of
Milestone 3 asks, as its question 4:

> **4. Do the tables that `inflate_table` builds decode exactly the
> specification's codes?** Risk C. A model of the table in pure Rocq
> with a theorem that it decodes exactly the specification's code;
> whether the room zlib allows, 852 and 592 entries, can be proven
> enough; and `inflate_table` proven to build the model's table.

And its risk C says what stands behind the room: the two numbers come
from a search by a program in zlib's distribution, `examples/enough.c`,
and nothing in the project had checked them.

## The answer

**The first two parts: yes, of a model. The third is not begun.**

- **A model.** `Table.v` follows `inftrees.c` line by line: the counts,
  the checks of the lengths, the order of the symbols, and the loop
  that fills the table and opens the second tables. It answers as the
  C does: a table and its root, or "invalid", or "not enough room".
- **The model is zlib's function on every list tried.** On 21,018
  lists it gives what pristine zlib's `inflate_table` gives: the same
  return, root and number of entries, and the same entry in every
  place, 1,646,340 entries. zlib was built with the address and
  undefined-behaviour checkers, and neither reported anything on
  these lists. 22 wrong versions of the model are each told from
  zlib. On 100,000 lists the same: see "The test against zlib".
- **A lookup gives exactly what the specification reads.** For every
  complete code of lengths up to 15, if the model builds a table then
  a lookup in it finds the very entry zlib makes for the symbol that
  the specification's reader reads, takes the bits of that symbol's
  code and no more, and wants more bits exactly when the
  specification's reader does (`inflate_table_decodes_exactly`).
- **Every answer of the model is accounted for.** For any list of
  lengths up to 15 (`model_answers`): the model's loop does not run
  out. It says "invalid" only for a list that is not a complete code,
  not all noughts, and not one that zlib takes as a code of one
  symbol. It says "not enough room" only for a complete code. A table
  is that of a complete code, as above; or the two entries of a code
  of one symbol; or the two entries of no code at all.
- **The room is enough.** For lengths up to 15, with at most 286
  symbols at a root of 9 bits, and with at most 30 symbols at a root
  of 6, **the model never answers "not enough room"**
  (`lens_room_is_enough`, `dists_room_is_enough`). Those are the
  numbers of symbols and the roots that `inflate` passes. So a
  complete code gets its table (`lens_table_built`,
  `dists_table_built`). The two numbers are tight: `FinalExamples.v`
  has a code that needs all 852 entries and one that needs all 592.
- **zlib's search is not trusted for that.** `Room.v` has a search of
  its own, with a theorem that what it comes to is at least the count
  of entries of every complete code (`room_bounds`), and it is run
  inside Rocq: it comes to 852 and 592.

**What this does not give.** Nothing ties zlib's C to the model but
the test. The theorems on the room are of the model, at the two roots
`inflate` asks for, in the default build. A lookup is the one this
spike defines, not the code of `inflate` and `inflate_fast` that does
it. See "Limits".

## What is proven, of the model

All 73 results printed in `AxiomAudit.v` are closed under the global
context: none rests on an axiom.

**What the model answers.**

| Result | File | What it says |
|---|---|---|
| `model_answers` | `Total.v` | Every answer, for any list of lengths up to 15, and what the list then is |
| `too_many_refused`, `too_few_refused`, `too_few_codes_refused`, `full_not_refused` | `Accepts.v` | Which lists the model refuses: over-subscribed, and incomplete but for the two it takes |
| `refuses_as_zlib_checks` | `Checks.v` | For literals and lengths, and for distances: the model refuses a list exactly when the specification's record of zlib's check of a distance code does (`zlib_checks` of `spec/format/DeflateZlibFacts.v`) |
| `single_code_is`, `no_code_decodes` | `One.v` | The two lists that are not complete codes and that zlib takes, and what a lookup in their tables gives |

**What a lookup gives.**

| Result | File | What it says |
|---|---|---|
| `inflate_table_decodes_exactly` | `Final.v` | For a complete code: the entry of the symbol read, with the code's bits taken, by one entry or by a link and a second entry |
| `inflate_table_decodes` | `Final.v` | The same in the weaker words of `Agrees.v`: an entry that means what the symbol's entry means |
| `litlen_entries`, `dist_entries`, `code_length_entries` | `Means.v` | The entry made for a symbol means what the specification says the symbol stands for: a literal, the end of a block, a base and extra bits |
| `link_is_link`, `litlen_not_link`, `dist_not_link` | `Fast.v` | The four tests by which zlib's C takes an entry for a link agree on the entries the model makes |
| `lenfix_decodes`, `distfix_decodes` | `Fixed.v` | zlib's two fixed tables, as `inffixed.h` has them, decode the specification's fixed codes |
| `model_builds_distfix`, `model_and_lenfix` | `Fixed.v` | The model builds the fixed distance table as it is. For literals and lengths it builds a table that is `inffixed.h`'s but at four entries, 99, 227, 355 and 483, and means the same at each |

**What zlib's C needs of the loop.**

| Result | File | What it says |
|---|---|---|
| `every_run_safe` | `Safe.v` | For every list of lengths up to 15 that is not refused and not all noughts, with no more symbols than zlib's tables of base values have: every place written is within the entries used, no count goes below nought, no exponent goes below nought, every shift is of 15 bits at most |
| `code_lengths_room` | `Safe.v` | For the code of the code lengths, lengths up to 7 at a root of 7: the table has 128 entries at most. zlib makes no check of room for it |
| `never_unwritten`, `first_table_written`, `second_tables_written`, `links_say_root` | `Written.v` | Every entry a lookup reads was written: all of the first table, and all of each second table that the first links to |
| `sort_symbols_is`, `sort_writes_within` | `Sort.v` | zlib's two loops that sort the symbols by length give the order the model takes, and write within the first places of the work area, one for each symbol that has a code |

**The room.**

| Result | File | What it says |
|---|---|---|
| `room_bounds` | `Room.v` | What the search comes to is at least the count of entries of every complete code of no more symbols and no longer codes |
| `lens_room`, `dists_room` | `Room.v` | So that count is at most 852 for 286 symbols at a root of 9, and 592 for 30 at a root of 6 |
| `grow_exact` | `Exact.v` | A second table of the model is exactly as large as the longest code under it needs |
| `make_count` | `Count.v` | From any state of the loop: the model builds a table, or says "not enough room" and the entries its tables need are then over the limit. This covers the early return, before a table is written |
| `opens_closes`, `closes_reckon` | `Opens.v`, `Lengths.v` | The second tables counted as the loop opens them are the count made length by length that `Room.v` bounds |
| `lens_room_is_enough`, `dists_room_is_enough` | `Enough.v` | The model never says "not enough room" for the lists `inflate` can pass, complete or not |
| `lens_table_built`, `dists_table_built` | `Enough.v` | So a complete code gets a table, and a lookup in it gives exactly what the specification reads |
| `needs_852`, `needs_592`, `needs_854`, `needs_594` | `FinalExamples.v` | A code that needs all 852 entries, and one all 592: the model builds both. With two symbols more, 288 and 32, a code needs 854 and one 594, and the model says "not enough room" |

## The room, in more words

**The count.** For a complete code, `Room.v` reckons the entries of
its tables from the number of codes of each length alone: the first
table, and at each length past the root the second tables opened
there, each as large as the patterns still free need. `reckon` names
no table.

**The search.** Any search over codes has to cover every way of
choosing how many codes each length has. `Room.v` goes length by
length. Its state is the number of symbols used and the number of
patterns still free, and for each state it keeps the largest count
reached. At each length it tries every number of codes that leaves a
code that can still be completed. `tried` proves that every complete
code's own number is among them, and `room_bounds` that the largest
kept is at least the count of every complete code. There is no fuel:
the search is by recursion on the lengths. It is not the search of
zlib's `enough.c`, which this replaces as the ground for the two
numbers; it finds the same two.

**The model's own count.** The search bounds a sum over lengths. The
model counts entries as its loop opens second tables, and returns
early when the next would not fit. Four files tie the two: a second
table is exactly as large as its longest code needs (`Exact.v`); the
loop's count from any state is the first table and the second tables
still to open (`Count.v`); those, counted where each ends, are a sum
over the codes in order (`Opens.v`); and that sum is the sum over
lengths (`Lengths.v`).

**Run in Rocq.** The two searches are computed by `vm_compute` inside
the proof, in about a minute. No number from outside enters.

## The test against zlib

`make test` builds pristine zlib 1.4, unchanged, with the address and
undefined-behaviour checkers, and refuses the build unless
`inftrees.o` holds both. `tables.c` calls its `inflate_table` on each
list and prints the table. The model is written out as OCaml and
prints the same. The lists are made by `gen.py`, the same every time:
the three kinds of code with the numbers of symbols and the longest
lengths that zlib's callers give; complete codes, codes made
over-subscribed or incomplete, lengths drawn at random, one symbol,
two, none; the two fixed codes; and the four codes of
`FinalExamples.v`. Four roots in five are the one zlib asks for, and
the rest are from 1 to 10.

On the 21,018 lists of `make test`:

| What is compared | Result |
|---|---|
| The table: return, root, number of entries, each entry, the places not written | The model's is zlib's on all 21,018. zlib returns 0 for 14,348, -1 for 6,499 and 1 for 171. 3,454 tables have second tables. The largest are 128 entries for the code lengths, 852 for literals and lengths, 592 for distances |
| A lookup beside the specification's reader, on bit strings drawn by a fixed seed and on every code | Of 14,348 tables none differs, none comes to a place not written, and every code gives its symbol's entry |
| The work area after zlib's sorting, beside `Sort.v`'s | The same on all 21,018 |
| The count of `Room.v` beside the entries zlib used | The same on all 11,518 complete codes that zlib built a table for, 3,454 of them with second tables |

**Wrong versions that the test has to tell from zlib.** 22 of the
model and 4 of the sorting, each one change to the text, built as a
program: all 26 are told. Three of them are told by one list each,
a code at the edge of the room: zlib's two limits made one less, and
the limit for distances taken as the limit for lengths.

**Answers made wrong.** The model's own answer is changed by its
driver, 8 ways, and each comparison has to refuse it: an entry, the
number of entries and the root of a table; an entry for the lookup;
two places swapped, one place not written and one place too many in
the work area; a count one more. All 8 are refused.

**On 100,000 lists,** `make test-all`: 105,018 lists with the fixed
ones, in 2,029 seconds. The model's table is zlib's on all 105,018:
zlib returns 0 for 71,969, -1 for 32,293 and 1 for 756; 17,318 tables
have second tables; 8,151,536 entries in all. Of 71,969 tables no
lookup differs. The work area is the same on all 105,018. The count is
the same on all 57,859 complete codes that zlib built a table for. All
26 wrong versions are told and all 8 answers made wrong are refused.

## Wrong versions that have to stop a proof

`make wrong` makes 56 changes, one at a time, and each has to stop a
named proof with a named error: 22 changes to the model, 11 to what
`Safe.v` says the loop needs, 4 to the statements of `Written.v`, 6 to
`Sort.v`, and 13 to the room: the search, the count and the
statements. Among them: the search leaving out the most or the fewest
codes it may try; the room one entry less; one symbol more; a root of
ten bits; zlib's limits 851 and 591.

**One of the 22 stops no theorem, only an example.** With the limit
for distances taken as the limit for lengths the room is larger, and
every theorem on the room still holds. What stops is the example of
a distance code of 32 symbols that needs 594 entries, which the model
then builds.

**What that shows and does not.** A change to the model stops a proof
because the proofs follow the model's text. That alone does not show
the theorem false of the changed model. The test against zlib tells
each of the 22 from zlib.

## Limits

- **Nothing is proven of zlib's C.** The model is tested against
  `inflate_table`, on lists made by one script with one seed. That
  `inflate_table` builds the model's table is the third part of the
  question and is not begun.
- **The model is zlib's C on fewer lists than the theorems cover.**
  zlib's counts are 16 bits wide, and its tables of base values end
  at symbol 287 for lengths and 31 for distances. So a proof of the C
  needs: fewer than 65,536 lengths; at most 288, 32 and 19 symbols;
  each length at most 15. Every call in `inflate.c` and `infback.c`
  is within that, as read from the source: 19 symbols for the code
  lengths; `nlen` and `ndist` at most 286 and 30, by the check before;
  lengths that come out of the code-length code, 0 to 15. **That
  reading is not proven.** The test's lists are within it.
- **The room is proven at two roots, in the default build.** 9 bits
  for literals and lengths with at most 286 symbols, and 6 for
  distances with at most 30. With `PKZIP_BUG_WORKAROUND` zlib's limits
  are 854 and 594 and `inflate` passes up to 288 and 32 symbols:
  nothing here is of that build. Nothing is said of another root.
- **That the table area is large enough is a sum that is not made
  here.** `inflate` puts the two tables in one area of 1,444 entries,
  852 and 592. That it places them one after the other is `inflate`'s
  C.
- **The theorems are about the lookup this spike defines,** `look` in
  `Table.v`: one entry, or a link and a second entry. That the C of
  `inflate` and `inflate_fast` does that lookup is not shown. `Fast.v`
  shows only that their tests for a link agree on the model's
  entries.
- **A lookup is compared with one read of one symbol.** Extra bits,
  the end of a block and what follows are the decoder's business.
- **One symbol and no symbol.** The specification allows a code of
  one symbol of one bit, and no code, for distances only. zlib's
  `inflate_table` and the model take both for literals and lengths
  too. `inflate` itself first requires that symbol 256 has a code,
  which is `inflate`'s C and is not modelled. The collaborator's
  review says it proved that with that check the two readings agree.
  That proof is not read or taken in here.
- **"Safe" is the assistant's reading of what the C needs.** `safe` in
  `Safe.v` lists, for each pass of the loop, what a C proof would
  have to show: the places written, the counts, the exponents, the
  shifts. No tool has checked the list against `inftrees.c`. It
  repeats the loop's steps beside `make` and is not derived from
  them. It is of the loop only: nothing is said of the counting
  before it, `count[lens[sym]]++`. It bounds writes by the entries
  used, and the entries used by 852 and 592 only at the roots above.
- **The model fills a table upward and the C downward.** The tables
  are the same on every list tried. That the two write the same
  places is not proven.
- **The fixed tables are `inffixed.h`'s text, written out by a script
  that is not kept here.** The four entries where the model's table
  differs are the ones zlib's own generator sets to an invalid code:
  `inftrees.c` prints op 64 where the low seven bits of the index are
  99, as the review pointed out. That rule is not in the proof.
- **Lengths over 15 are outside every theorem.**
- **The code of the code lengths, all noughts.** `inflate` reads the
  value of the entry there. What it then does is not modelled.
- **The lists are drawn by chance.** Apart from the four of
  `FinalExamples.v`, no list is made to sit at an edge.
- **No review of the proofs.**

## What was said beforehand

- **That the room would rest on zlib's search, proven.** The notes of
  2026-12-29 said the search "could be proven" and tested it. **Not
  so in the end:** a search of another shape, by lengths, was easier
  to prove complete, and zlib's is not used.
- **That the model's count would be the reckoning of `enough.c`.**
  Tested first, on 23,008 complete codes, and so. The proof then
  showed more than was said: the model's early return is covered too.
- **That a limit one less would be told by the test.** Not so on
  lists drawn by chance: no list sat at 852 or 592. The four codes at
  the edge were added for it.
- **That one wrong version was not a wrong version.** The index of
  the first link begun at nought gives the same tables, and was left
  out. One more, the room for distances taken as the room for
  lengths, was told by no list drawn by chance and was left out; with
  the codes at the edge it is told, and is back.

## What it means

**Question 4's first two parts have an answer in a spike.** The table
can be said in Rocq, short enough to read beside the C, and the
specification's code can be proven of it. The room does not have to
become an assumption that the claim names: it is a theorem, of the
model.

**The third part is the risk that is left,** and it is the largest of
the three: `inflate_table` in VST, 266 lines of C with tables inside
tables. What a proof of it needs of the model is here to be used: the
places written, the order after sorting, the count that bounds the
writes.

## What the review of 2026-12-29 asked

The collaborator's review of the branch `milestone-4-delivers` read
the tables in scratch, as they then were. What it asked, and what is
done.

| Asked | Done |
|---|---|
| Promote the model to a spike of its own after the streaming work | This spike. The streaming work is not closed: see the top |
| Prove the room first: the two bounds, for 286 symbols at a root of 9 and 30 at a root of 6 | Done: `lens_room_is_enough`, `dists_room_is_enough` |
| Couple the builder's count of entries, with the early return, to the count by lengths | Done: `make_count`, `opens_closes`, `closes_reckon` |
| Prove that the search covers every permitted list of counts, that equal states have the same futures, that the packed key tells states apart; bound the fuel; then compute | Done another way: `tried`, `room_bounds`, `key_back`; no fuel; computed in Rocq |
| Handle the fixed shapes apart | `model_builds_distfix`, `model_and_lenfix`: the model builds both, at 32 and 512 entries |
| Document the callers' preconditions and prove them | Written under "Limits". **Not proven** |
| Prove which entries a lookup can reach, with the invalid marks, and relate both consumers to it | **Not done** |
| Connect the steps `safe` repeats to the steps of `make` | **Not done** |
| The C's side: counting, integer widths, pointer ranges, the same places written upward and downward | **Not done.** It belongs to the proof of the C |
| Take in the guarded equivalence for literals | **Not done.** The review's proof is not read |
| Handle the code of the code lengths, all noughts, apart | **Not done** |
| Keep the generator's rule in the proof of the fixed tables | **Not done.** The four entries are in the statement |
| Put the examples at the edge and the fixed tables in the default build | Done: both are compiled by `make`, and the four codes at the edge are in the test |
| Give the sorting test an exit status | Done: it is part of `test.py` |

## For the owner to read

Nothing here is trusted text, so nothing has to be read for a claim.
If the tables are taken up, these are what a claim would rest on, in
order.

1. `Table.v`, 261 lines: the model, beside `inftrees.c`.
2. `model_answers` in `Total.v` and `agrees_exactly` in `Final.v`:
   what a table is said to give.
3. `lens_room_is_enough` and `dists_room_is_enough` in `Enough.v`,
   and `reckon` in `Room.v`.
4. `safe` in `Safe.v`: the list of what the C is taken to need.

## Files

| File | What it holds |
|---|---|
| `Table.v` | The model: `inflate_table`, its loop `make`, and the lookup `look` |
| `Lemmas.v`, `Accepts.v` | Facts about the model's pieces; which lists it refuses |
| `Single.v`, `InOrder.v`, `Walk.v`, `Filled.v`, `Tile.v`, `Agrees.v`, `Decodes.v` | A code with no code longer than the root: one table, and the lookup in it |
| `Order.v`, `Multi.v`, `General.v`, `Final.v` | Codes with second tables, and the theorem for every complete code |
| `One.v`, `Total.v` | The two codes that are not complete; every answer of the model |
| `Means.v`, `Fast.v`, `Checks.v` | What an entry means; the C's tests for a link; the refusals beside the specification's record of zlib's checks |
| `Inffixed.v`, `Fixed.v` | zlib's fixed tables and the fixed codes |
| `FinalExamples.v` | A small code, and the four at the edge of the room |
| `Safe.v`, `Written.v`, `Sort.v` | What the C needs of the loop; every entry read was written; zlib's sorting |
| `Room.v`, `Exact.v`, `Count.v`, `Opens.v`, `Lengths.v`, `Enough.v` | The room |
| `Check.v`, `Extract.v`, `driver.ml`, `tables.c`, `gen.py`, `programs.py`, `test.py` | The test against zlib |
| `wrong.py` | The wrong versions that have to stop a proof |
| `AxiomAudit.v` | What each result rests on |

## Building

In the toolchain container, after `make differential` at the top:

```
make -C spikes/tables
```

It compiles the proofs, about two minutes; checks that the 56 wrong
versions fail; checks the axioms; and runs the test on 21,018 lists.
The whole takes about twelve minutes and holds 746 MB at most.
`make -C spikes/tables test-all` runs the test on 100,000 lists.
