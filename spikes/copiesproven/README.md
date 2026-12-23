# Spike: the split of structure copies, proven

Run on 2026-12-22 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

This is part two of question 3 of
[Milestone 3](../../docs/design/milestone-3.md), but for one half of
it: whether zlib only copies entries that were written is not looked
at here. (Since then: it was tested later the same day, and not proven.
See [spikes/writtenentries](../writtenentries/README.md).) It was given five days and was done the day it was begun, while the
owner was away.

The theorem itself is not here. It is a foundation, and is in
[proofs/lib](../../proofs/lib/README.md): `Copies.v`, `CopiesSound.v`
and `Reach.v`. Its ledger entry is
[T0004](../../ledger/T0004-structure-copies.md). This directory holds
what was done with it.

## The question

VST refuses a statement that copies a structure. `inflate`,
`inflateBack` and `inflate_table` have eighteen, and every contract the
spikes prove for `inflate` is about the function with those copies
split into loads and stores of the fields. Nothing was proven of the
split.

Part two asked for a proof that the split keeps behaviour where the
split function does not get stuck. [spikes/splitoverlap](../splitoverlap/README.md)
found, earlier the same day, that this is not true as stated, and that
zlib's copies have a shape for which it might be. On 2026-12-22 the
owner chose that way: "The theorem".

## The answer

**Yes, for copies of zlib's shape, under a premise about memory that
was not foreseen.**

1. **If the split program never goes wrong, the program as written
   never goes wrong,** and whatever it does the split program does:
   `copies_split` and `copies_split_behaviour`. Both are about any
   program, in CompCert's semantics of Clight.
2. **The premise.** Every memory the split program reaches is within
   the reach of a pointer: no byte is at the last offset a pointer can
   hold, or past it. Without it the theorem is false, in a second way
   that was found while it was being thought through: see below.
3. **The premise can be had** from a computed check on the program and
   one hypothesis about outside functions: `reachable_within_reach`, in
   `proofs/lib/Reach.v`.
4. **It joins to VST.** `copy.c` is a small whole program with a
   function that copies a structure in the three ways zlib does. The
   program with the copies split is verified in VST, and so never goes
   wrong. By the theorem the program as clightgen translates it never
   goes wrong: `written_never_goes_wrong`, in `Join.v`.
5. **The split that is proven gives the functions the spikes use,** for
   `inflate`, `inflateBack` and `inflate_table`, and all its checks pass
   on them. `Real.v`.
6. **The two transformations apply in turn to the whole of
   `inflate.c`:** the removal of jumps, and then the split. `Real.v`.

**No program with `inflate` in it has been taken through the theorem.**
That is part three.

## Three ways the split is not the copy, and what rules each out

| | The difference | An example | What rules it out |
|---|---|---|---|
| 1 | A copy onto a place that overlaps its source in part has no step in Clight. The split runs | Proven, in [spikes/splitoverlap](../splitoverlap/README.md) | One side of every copy is a variable of the function, whole. Its block is as large as the structure, so another place of that size in it is the same place |
| 2 | The address of a field wraps round at 2^64. The copy reads four bytes on from where the structure starts, and does not | Proven, in the same spike: a structure two bytes before 2^64 | The premise about memory |
| 3 | The split finds the destination before each of its three stores, and the copy once. If finding it reads memory the first store changed, the later stores go elsewhere | Not proven. It was seen while the proof was written | Where the destination is not a variable, it is reached through a pointer whose value does not depend on memory |

A fourth was known from 2026-12-15: the split is stuck on a field that
holds no defined value, and the copy is not. It needs no check, since
the theorem is about a split program that never goes wrong.

**The first and the third are new checks of the split.** All eighteen
copies of zlib pass them. **The second is a premise of the theorem,**
and is not a check on the function at all.

## The premise about memory, and the hypothesis it leads to

- **Why it is needed.** CompCert's memory lets a block have bytes at
  any offset. A pointer holds an offset below 2^64. Clight computes the
  address of a field in the pointer's arithmetic, and reads a whole
  structure in the memory's.
- **Where it comes from, for a program.** Every variable and every
  global is no larger than a pointer can reach: a check that Rocq
  computes, and that holds of `inflate.c`. And no outside function
  makes a block that is larger: a hypothesis,
  `outside_calls_within_reach`.
- **That hypothesis is new, and is the owner's to accept or not.** It
  is of the kind of the two that `proofs/lib/Soundness.v` takes: it
  says something of what CompCert leaves open. It is not an axiom:
  it stands in the statement of `copies_split_checked`. The theorem
  `copies_split` does not take it, and takes the premise about memory
  itself.

## How the proof goes

- **A backward simulation,** in CompCert's sense. Each step of the
  program as written is one or more steps of the split program; and
  where the split program can step, the program as written can.
- **For a copy, the split program runs six statements.** That they run
  is taken from the split program never going wrong. They are followed
  one by one, and each gives a fact: three loads, three stores.
- **Three fields that were loaded, stored back, are the bytes that were
  there.** So the memory the six statements leave is the memory the
  copy leaves.
- **That the copy has a step at all** is where the conditions are used:
  the two places are apart or the same, and the fields do not wrap.
- **No simulation in the other direction is needed,** and so nothing
  about Clight being determinate, which the theorem for jumps did need.

## What was tried against it

**Nineteen wrong versions of the split, each compiled against the
proof. All fail.**

| | What was changed | The proof |
|---|---|---|
| W5 | Neither side of a copy need be a variable of the function | Fails, where the two places are shown apart |
| W6 | The destination may be reached by reading memory | Fails, where an expression is shown to have the same value in two memories |
| W7 | The variable need not be declared by the function | Fails, where its block is shown to hold one structure |
| W10 | The two sides need not have the type of the structure | Fails, where the two places are shown apart |
| W12 | Memory need not be within the reach of a pointer | Fails, in the copy |
| D1 | The check that the temporaries differ is empty | Fails, where the six statements are followed |
| D2 | The check that no temporary is a parameter is empty | Fails, where a function is entered |
| D3 | The check that no temporary is read is empty | Fails, at the first expression that is carried across |
| D4 | The check on a copy is empty | Fails, where the two places are shown apart |
| D8 | The structure is eight bytes | Fails, where the stores are shown to be the copy |
| D9 | The structure is copied at an alignment of four | Fails, at the same place |
| D11 | The third field is at offset 3 | Fails, where the six statements are followed |

- **Twelve were tried first, each taking one check away,** W1 to W12.
  All failed. But seven of them, W1 to W4, W8, W9 and W11, failed in
  the two lemmas that take the checks apart, before any use of what was
  taken away. That shows little.
- **For those seven a deeper version was made,** D1 to D11 above: the
  check is made empty, or a number of the structure's shape is changed
  in the check and in every statement of the proof that names it. Each
  then fails where the fact is used.
- **This was the mistake of the day before, made again.** The first
  wrong versions of the removal of jumps failed for the same reason of
  no weight. It was caught the same way, by looking at where each
  failed.
- **The wrong versions are not kept.**

## What was said beforehand

Said to the owner on 2026-12-22, before they left.

- **That the simulation would be the least sure part,** with one step
  of the copy against six of the split and memory half-written in
  between. It was avoided. The proof follows the six statements inside
  one lemma, from the fact that the split program is never stuck, and
  no state in the middle of a copy is ever related to anything.
- **That the fact about bytes would need facts about CompCert's
  encoding that had not been looked up.** So. It is about 80 lines.
- **That the invariant about a variable's block would be easy.** So.
- **That it would be of the order of the theorem for jumps,** 1574
  lines. The three files are 2955 lines.
- **Nothing was said of fields that wrap round, nor of a destination
  that moves.** Both were found while the proof was thought through.
  The first changed the statement of the theorem.

## Limits

- **`pass` is not covered with one entry as both source and
  destination.** The contract asks for the two apart. The C allows the
  call: it reads the source into a local before it writes. Found by
  the review of 2026-12-23.
- **No program that has `inflate` in it is taken through the
  theorem.** (Since then: one small client of `inflate` was, later the
  same day. See [spikes/inflateclient](../inflateclient/README.md).)
- **Whether zlib only copies entries that were written is not looked
  at.** It is the other half of part two. Where zlib copied an entry
  with a field never written, the split function would be stuck, and no
  VST proof of it could pass. (Since then: tested, on 638 streams, and
  not met. See [spikes/writtenentries](../writtenentries/README.md).)
- **The hypothesis about outside functions is new** and no one has
  accepted it.
- **One shape of structure.**
- **One small program** has gone the whole way, and what is said of it
  is that it does not get stuck and behaves as the split program does.
  It makes no outside call, and its statement takes the hypothesis
  about them all the same.
- **The third difference has no proven example.**
- **The owner has not read the statements.** The theorem is a
  foundation, and the work was done while the owner was away.
- **One target and one configuration** for what is computed of zlib.
  The theorem does not depend on either.

## Files

| File | What it holds |
|---|---|
| `copy.c` | The small program: `pass`, which copies a `code` from a pointer to a variable, from that to another, and from that to a pointer; and a `main` that calls it |
| `Join.v` | The program with the copies split, shown to be what the split computes; a contract and a proof for each of its two functions; the whole of it verified; and the theorem about the program as written |
| `Real.v` | zlib's three functions held to the checks; the functions the proven split computes for them; both transformations applied to the whole of `inflate.c` |
| `AxiomAudit.v` | 23 results with what each rests on |

## Building

```
make -C spikes/copiesproven
```

It needs the pinned toolchain, including VST, and the patched zlib
tree. It builds `proofs/lib` and `spikes/structcopies` first.
