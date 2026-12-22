# Spike: the split of a structure copy, and a copy that overlaps

Run on 2026-12-22 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

This is the first step of part two of question 3 of
[Milestone 3](../../docs/design/milestone-3.md), and the least clear
one: whether the theorem that part asks for is true.

## The question

VST refuses a statement that copies a structure. `inflate`,
`inflateBack` and `inflate_table` have eighteen.
[spikes/structcopies](../structcopies/README.md) splits each into three
loads and three stores, and every contract the spikes prove for
`inflate` is about the function so split.

Part two asks for a proof "that the split keeps behaviour where the
split function does not get stuck". The question here was whether that
is true as it stands.

## The answer

**No, as it stands. Yes, it seems, for copies of the shape zlib's
eighteen have, and that is not yet proven.**

**Since then.** It was proven later the same day, with the condition
below and a premise that the second example here made necessary: see
[spikes/copiesproven](../copiesproven/README.md). The second example,
in `Wrap.v`, was added then. What follows is as it was written before
the proof, but for the section on that example.

1. **The split has steps where the copy has none.** In CompCert's
   semantics a copy of a structure has a step only if source and
   destination are in different blocks, or at the same place, or do not
   overlap: `copy_needs_apart`. The split does all its loads before its
   stores, and has steps whatever the overlap.
2. **The smallest example.** One block of six bytes, the destination two
   bytes after the source. From that state the copy has no step:
   `copy_is_stuck`. The same function, split by the function that
   splits `inflate`, runs to its end: `split_runs`. There is such a
   state: `such_a_state`.
3. **So a program could run without going wrong once split, and go
   wrong as written.** The theorem needs a condition: that no copy is
   onto a place that overlaps its source in part.
4. **CompCert's interpreter says the same of a whole program.**
   `overlap.c` as written: "Undefined behavior". With the copy split:
   it ends, with the value that shows the bytes were moved. The Makefile
   checks both.
5. **All eighteen of zlib's copies have a variable of the function on
   one side, whole.** Four in `inflate_table` copy the variable `here`
   to a place in the table. Five in each of `inflate` and `inflateBack`
   fill `here` from a table, and two copy `here` to `last`. Rocq
   computes that.
6. **With such a side, an overlap in part cannot arise where the split
   runs.** The variable's block is four bytes, the size of the
   structure. Four bytes that can be reached in a block of four bytes
   are the whole block: `only_four_bytes`. So if the other side is in
   the variable's block, it is at its start, which is the same place,
   and CompCert allows that.

## A second example: fields that wrap round

Found while the theorem was being thought through, after the answer
above was written.

- **The address of a field is computed in the arithmetic of pointers,
  which wraps round at 2^64. CompCert's memory has no such bound.**
  Where a structure starts two bytes before 2^64, its third field is at
  offset 0. The split reads it there. The copy reads four bytes on from
  where the structure starts, past 2^64, and does not wrap.
- **The example is proven.** A block with as many bytes as a pointer
  can address, the source two bytes before its end, the destination
  another block. From that state the copy has no step:
  `wrapped_copy_is_stuck`. Its split runs to the end:
  `wrapped_split_runs`. There is such a state: `such_a_wrapped_state`.
- **There is no overlap in it,** and a variable of the function on one
  side does not rule it out. So the theorem needs something more: that
  no byte of memory is at the last offset a pointer can hold.
- **No program compiled for a real machine has such a block.** Clight's
  semantics allows one, and a theorem about all programs has to say
  that there is none.

## What point 6 rests on, and what is not proven

- **Proven:** `local_destination_is_apart`. In one memory, if the block
  of the variable has only its four bytes, and the three loads of the
  split have values, then CompCert's condition for the copy holds.
- **Not proven: that the block of a variable has only its own bytes all
  the while the function runs.** It has them when the function is
  entered. Nothing in Clight adds a permission to a block that exists:
  a store keeps them, freeing takes them away, and CompCert asks of an
  outside call that it add none. So it should be an invariant of every
  execution. It is not stated or proven here.
- **Not proven: the theorem.** A simulation between the split program
  and the program as written, with that invariant, and with the fact
  that storing three fields that were loaded writes the bytes that were
  there. Neither is done.
- **Not needed, as it turns out: that no pointer reaches the
  variable.** `here` and `last` are named nowhere but whole in a copy
  or by a field, so their address is never taken: Rocq computes that
  too. The argument above does not use it.

## Ways on, for the owner

Said before the work: a test put in front of each split copy; an
invariant that no pointer reaches a local variable; or the patch. The
work found a fourth, which is lighter than the first two.

| | What | What it costs | What it leaves |
|---|---|---|---|
| 1 | The theorem, for a split that is applied only where one side is a variable of the function | The invariant about a variable's block, and the simulation. The split then checks one thing more, which all eighteen copies pass | The functions the spikes use are unchanged |
| 2 | A test in front of each split copy that is stuck on an overlap, as the arithmetic guards of T0003 are | The functions the spikes prove contracts for change, and those proofs are done again | A theorem for any copy, not only zlib's shape |
| 3 | The patch to zlib's source that the owner accepted as the fallback: each copy written as three assignments | No theorem. Eighteen statements of zlib are changed | The result is about a patched zlib |

The first is what the work points to. No choice is made here, and
nothing of the three is begun.

## What was tried against it

Two wrong versions, each one change to `Overlap.v`. Both fail.

- **The destination four bytes after the source, so that the two do not
  overlap.** The proof that the copy is stuck fails at the last case of
  CompCert's condition. So it is the overlap that the proof uses.
- **A block two bytes larger than the structure.** The proof of
  `only_four_bytes` fails. So it is the size of the variable's block
  that the argument uses.

The wrong versions are not kept.

## What was said beforehand

Said to the owner before the work began, on 2026-12-22.

- **That the example exists.** So.
- **That none of the eighteen copies can overlap in fact.** So, by the
  argument of point 6, which is not a proof about programs.
- **That an invariant would be heavy.** That was said of another
  invariant, that no pointer reaches a variable whose address is never
  taken. It is not needed. The one that is needed is about the size of
  a variable's block, and looks light. It was not foreseen.
- **That the step would be short.** So.

## Limits

- **The example is one state, not a whole program.** That an execution
  from `main` reaches such a state is not proven in Rocq. The
  interpreter's run of `overlap.c` is a test of CompCert C, on one
  program, and CompCert C is not Clight.
- **The invariant and the theorem are not proven.** Point 6 is an
  argument with one proven lemma in it.
- **Nothing here is about zlib's behaviour.** No copy of zlib is run.
  What is computed about the eighteen is their shape.
- **The other half of part two is not looked at:** whether zlib only
  copies entries that were written. The split is also stuck on a field
  that was never written, and the copy is not.
- **One structure.** `code`, four bytes with no padding. The lemmas say
  four where they could say the size.
- **One target and one configuration.**

## Files

| File | What it holds |
|---|---|
| `overlap.c` | A copy of a `code` onto a place two bytes on, as written and, with `SPLIT`, as the split writes it |
| `Overlap.v` | The example: `copy_needs_apart`, `such_a_state`, `copy_is_stuck`, `split_runs`. And `only_four_bytes` and `local_destination_is_apart` |
| `Wrap.v` | The second example: `such_a_wrapped_state`, `wrapped_copy_is_stuck`, `wrapped_split_runs` |
| `Shapes.v` | The eighteen copies by what stands on each side, the types of `here` and `last`, and that neither is named in any other way |
| `AxiomAudit.v` | 19 results with what each rests on |

## Building

```
make -C spikes/splitoverlap
```

It needs the pinned toolchain and the patched zlib tree. It builds
`spikes/structcopies` first.

**What it rests on.** Ten of the nineteen results rest on no axiom. The
nine about CompCert's semantics rest on four of the six allowed ones,
which CompCert's libraries bring in.
