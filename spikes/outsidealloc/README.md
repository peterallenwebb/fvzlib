# Spike: memory from an outside function, and whether its contract can be met

Run on 2026-12-22 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

**Changed on 2026-12-24.** `OutsideSound.v` is no longer copied here. It
is now [`proofs/lib/OutsideSound.v`](../../proofs/lib/OutsideSound.v),
by the owner's word of that day. The rest of the spike is as it was,
but for the lines that read it.

Done before any proof of part three of question 3 of
[Milestone 3](../../docs/design/milestone-3.md), at the owner's word,
because its answer could have changed the contracts the owner had just
said stand: those of [spikes/initclient](../initclient/README.md).

## The question

The client drafted for part three lets zlib make its state. zlib asks
for memory through a function pointer in the stream, and in a one-file
program the functions behind it, `zcalloc` and `zcfree`, are outside
functions whose contracts are assumed. Two things were not known.

1. **Whether the path to executions closes for such a program.** The
   only outside function taken that way so far was `memcpy`, which
   makes no memory and is called by name.
2. **Whether any function can meet the contracts drafted for `zcalloc`
   and `zcfree`.** The statement about executions takes as a hypothesis
   that the outside functions meet their contracts. If nothing could
   meet them, the statement would be about nothing. The drafts said
   this was not checked.

## The answer

**Yes to both.**

1. **The path closes.** `alloc.c` gets a block through a function
   pointer in a structure, sets it to zero with `memset`, reads a byte,
   and gives the block back. Its `main` is proven against the three
   drafted contracts, the whole program is verified in VST, and
   `alloc_program_never_goes_wrong` says it never goes wrong, whatever
   the token is, under the three hypotheses of
   [spikes/outsidecall](../outsidecall/README.md).
2. **A model of the two functions meets the contracts,** for one token.
   `model_zcalloc_meets` and `model_zcfree_meets`, in `Model.v`.

## The model

- **The token** is what is left of the block when the share the
  contract hands out is taken away. VST gives the whole of a new block,
  and the contract gives the caller a part of it that is enough to read
  and write. The token is the rest. With both, the block is whole
  again, and only then can it be freed.
- **`zcalloc`** answers null and changes nothing, or makes a new block
  of as many bytes as were asked for, as CompCert's `Mem.alloc` makes
  one, and answers its start.
- **`zcfree`** frees the bytes of the block, as CompCert's `Mem.free`
  does. How many bytes that is, is what the token says.

Of each the theorem says what the hypothesis asks of an outside
function: wherever VST's precondition holds, the model has a result;
the change of memory is one VST allows; and VST's postcondition holds
in every memory VST can build over what the model left.

## What it took

The hypothesis is in VST's words, about VST's own view of memory. The
spike on an outside call had said a proof of it from a claim about
bytes "is a proof inside VST's model of memory", that it was not tried,
and that it was "not known how large it is". For these two functions it
is now known: four files, about 640 lines with the two theorems and
their comments, in the lowest layer of VST.

- **`Rebuilt.v`:** what VST's view holds after the call, place by
  place. A new block is owned whole. Where nothing changed, nothing
  changed.
- **`Ghost.v`:** VST keeps a piece of ghost state for the outside
  world, and sets it anew after every outside call. The hypothesis
  speaks of every memory in which the precondition holds, and so of
  memories whose ghost state is not the usual one. What such a memory
  holds of that piece is always a part of the whole piece. Without that
  the hypothesis would ask the impossible.
- **`Split.v`:** the memory after the call is the frame of the call and
  one more part, in which the postcondition is then shown.
- **`Model.v`:** the two theorems.

VST's own lemmas about `Mem.alloc` and `Mem.free` did much of the work.

## What was tried against it

**Four wrong versions of the model, each tried against the theorems.**
All fail. Where the proof script names the size or the pointer, it was
changed to match, so that each fails where the contract is not met.

| | What was changed | The proof |
|---|---|---|
| W1 | The token is the same share again, so that the contract hands out more than the block | Fails where the two shares have to make the whole block |
| W2 | `zcalloc` makes a block one byte too long | Fails where what is owned has to be what the contract says |
| W3 | `zcalloc` answers a pointer one byte into the block | Is left to show that 8 divides 1 |
| W4 | `zcfree` frees one byte fewer than the token says | Fails where the bytes freed have to be the block that is held |

- **For W3 what is left is plainly false and is not proven false.**
- **The first W4 failed for a reason of no weight,** a name used twice
  in the changed script. It was made again.
- **No wrong version of the toy program was tried.** Its proof is of
  the kind [spikes/inflateclient](../inflateclient/README.md) tried
  eight against.
- **The wrong versions are not kept.**

## A scare that came to nothing

Midway it looked as if the hypothesis could be met by no contract at
all, that of `memcpy` included: after a call VST sets the outside
world's ghost state anew, and a postcondition that owned no ghost state
could not then hold. That would have made the statement of
[spikes/inflateclient](../inflateclient/README.md), which is pushed,
a statement about nothing.

It is not so. In this version of VST a predicate about memory says
nothing of ghost state, so the part in which the postcondition holds
may carry whatever is missing. `Ghost.v` proves the fact that makes
this work, and the two theorems use it. For `memcpy` and `memset` it is
still not shown that the contract can be met.

## A correction to what was recorded

The spike on an outside call said, in its README and in a comment of
`OutsideSound.v`, that the hypothesis asks that a call "changes no
permission". It does not ask that. It asks for a change VST allows: a
place may go from no permission to full permission, or from full to
none, and is otherwise as it was. A function that makes or frees memory
would meet nothing otherwise. Both places are corrected. The definition
was never wrong.

## What was said beforehand

Said to the owner on 2026-12-22.

- **That the spike would settle the two questions, the second with
  "a bounded effort" that would end in the lemma or in what stood in
  the way.** It ended in the lemma.
- **That the model would allocate "as CompCert's own `malloc` does".**
  Not so. CompCert's `malloc` keeps the size of a block in a header
  before it. The model has no header.
- **That a first look at VST's code was "encouraging but proves
  nothing".** So, and the look had missed the ghost state.
- **That the work is in VST's lowest layer, which this project had not
  touched.** So. It went faster than feared because VST has the lemmas.

## Limits

- **Since then, on 2026-12-23:** the model here cannot be said of the
  bytes of memory alone. How many bytes its `zcfree` frees is what the
  token says, and the token is no part of memory. A model that keeps
  the size before the block, as CompCert's `malloc` does, meets the
  contracts in any program, and `memset` and `memcpy` are done too:
  see [spikes/outsidebytes](../outsidebytes/README.md). The limits
  below are as they were written.
- **A model, not the C library.** It shows that the contracts can be
  met. It does not show that `malloc` and `free` meet them, nor that
  zlib's `zcalloc` and `zcfree` do.
- **Not CompCert's `malloc` either,** which has a header.
- **`memset` is not done,** nor `memcpy`. The claim about bytes that
  the record owes for `memcpy` is still owed, and one for `memset`
  with it.
- **The hypothesis as a whole is not discharged.** It is about
  CompCert's relation for an outside function, which has no definition.
  The theorems say: if that relation does what the model does, the
  contract is met.
- **Proven for the toy program.** Its contracts are the drafted ones
  word for word, but the theorems are about this program's
  specification, and are not carried to zlib's client.
- **One token.** The statement about executions holds for any token.
  That some other token would also do is not looked at.
- **The contracts are still assumed for the real functions,** and no
  one but their author has read the two theorems.
- **`OutsideSound.v` is used by copying it,** as in
  `spikes/inflateclient`.
- **One target.**

## For the proofs of part three

- **In VST, memory must not be rewritten just before a call through a
  function pointer.** The rewriting changes the form of the contract
  VST holds for the pointer, and the call then fails with an error
  that does not say why. It is done inside the call's side condition.
  `inflateEnd` calls `zcfree` in just this way.
- **`make_func_ptr` gives the pointer's contract** for an outside
  function as for one of the program's own.

## Files

| File | What it holds |
|---|---|
| `alloc.c` | The small program |
| `Contracts.v` | The three drafted contracts, and the proof of `main` |
| `Assumed.v` | The whole program verified in VST, for any token |
| `Carried.v` | The statement about executions |
| `Rebuilt.v` | VST's view of memory after an outside call, place by place |
| `Ghost.v` | The outside world's ghost state around a call |
| `Split.v` | The memory after a call as the frame and one more part |
| `Model.v` | The model of `zcalloc` and `zcfree`, and the two theorems |
| `AxiomAudit.v` | 16 results with what each rests on |

## Building

```
make -C spikes/outsidealloc
```

It needs the pinned toolchain, including VST. It builds `proofs/lib`
first. Its own files take about 40 seconds.
