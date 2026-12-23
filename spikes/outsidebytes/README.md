# Spike: the client's outside functions, assumed of bytes alone

Run on 2026-12-23 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

Done on the night of 2026-12-22 to 23, while the owner was away, and
not put to the owner beforehand. It is an addition: nothing that was
proven before is changed by it.

## The question

[The client that lets zlib make its state](../initclient/README.md)
never goes wrong under four hypotheses. One of them,
`outside_functions_meet`, is where `memcpy`, `memset`, `zcalloc` and
`zcfree` are assumed. It is in VST's words, about VST's own view of
memory: a reader has to know VST's model of memory to know what is
assumed.

**Can that hypothesis be had from hypotheses about the bytes of memory
alone, in CompCert's words?** That is the claim about bytes that the
record has owed for `memcpy` since 2026-12-22.

- **The owner decided on 2026-12-22 to keep the hypothesis.** This
  spike does not change that. `client_never_goes_wrong` stands as it
  was. What is here stands beside it.
- **For `zcalloc` and `zcfree` a model was shown to meet the contracts
  on 2026-12-22,** in [spikes/outsidealloc](../outsidealloc/README.md),
  for a small program. For `memcpy` and `memset` nothing was shown.

## The answer

**Yes, for all four, with one change to the model of the two memory
functions.**

`client_never_goes_wrong_bytes`, in `ClientBytes.v`:

```
more_permission_same_call -> inline_calls_deterministic ->
behaves_as memcpy_ef model_memcpy ->
behaves_as memset_ef model_memset ->
behaves_as zcalloc_ef sized_zcalloc ->
behaves_as zcfree_ef sized_zcfree ->
Reach.outside_calls_within_reach ->
never_goes_wrong client_clight.prog
```

- **`behaves_as ef model`** says of CompCert's relation for the outside
  function `ef`, whatever the symbols of the program are: wherever the
  model has a result, the function has one, and every result of the
  function is one of the model's.
- **A model** is a relation between the arguments, the memory before,
  the value returned and the memory after. It is written with
  CompCert's operations on memory and nothing else.
- **Where a model has no result the hypothesis says nothing.** The
  function may do anything there.
- **The token** is no longer "whatever the token is". It is the token
  of the model, `sized_token`.

## The four models

| Function | Where the model has a result | What the result is |
|---|---|---|
| `memcpy(p, q, n)` | `p` and `q` are pointers, the `n` bytes at `q` can be read, the `n` bytes at `p` can be written, and the two ranges do not overlap | The bytes read at `q`, stored at `p`, and all else as it was. The value is `p` |
| `memset(p, c, n)` | `p` is a pointer and the `n` bytes at `p` can be written | The byte `c` modulo 256, stored `n` times at `p`, and all else as it was. The value is `p` |
| `zcalloc(opaque, items, size)` | `items` times `size` fits in 32 bits | Null and nothing changed. Or a new block with eight bytes before it that hold the number of bytes asked for, and a pointer to its start |
| `zcfree(opaque, p)` | `p` points to the start of a block, the eight bytes before it hold a size and can be read, and those eight bytes and that many more can be freed | Those bytes freed |

- **Read, written, stored and freed** are CompCert's `Mem.loadbytes`,
  `Mem.storebytes`, `Mem.load`, `Mem.store`, `Mem.alloc` and
  `Mem.free`.
- **`memcpy` says nothing of a copy onto itself.** C says nothing of
  one either. That the two ranges of a call do not overlap follows from
  the contract: a share that can be written and a share that can be
  read cannot hold the same byte.
- **`zcalloc` says nothing where the product does not fit in 32 bits.**
  The contract asks that it fits.

## The model of the two memory functions had to change

The model of 2026-12-22 freed "as many bytes as the token says". The
token is no part of the bytes of memory. What that model's `zcfree`
does cannot be said of the bytes alone, so no hypothesis in CompCert's
words could say it.

**The model here keeps the size of each block in the eight bytes before
it.** `zcfree` reads it back. That is what CompCert's own `malloc` and
`free` do, and `malloc_is` and `free_is`, in `CanHold.v`, say that the
model is those two relations of CompCert's, with the arguments of the
zlib functions.

**The token** is then: what is left of the block when the share the
contract hands out is taken away; the eight bytes whole, with the size
in them; and that the pointer is to the start of its block.

The README of the allocator spike had listed "not CompCert's `malloc`
either, which has a header" among its limits. That limit is gone here.
The old model stays where it is, for the small program.

## The hypotheses can hold

**A hypothesis that nothing can meet makes a theorem that says
nothing.** CompCert assumes ten properties of its relation for every
outside function, whatever the function is. Among them: the relation
commutes with every injection of one memory into another. If no
relation had the ten properties and did what a model does, `behaves_as`
for that model would ask the impossible.

- **For each of the four models there is a relation with the ten
  properties that does what the model does.** `zcalloc_sem_ok`,
  `zcfree_sem_ok`, `memset_sem_ok`, `memcpy_sem_ok`, and the four
  lemmas named `..._sem_behaves`.
  - **For `zcalloc` and `zcfree`** the relation is CompCert's own for
    `malloc` and `free`, and the ten properties are CompCert's own
    theorems, carried over.
  - **For `memset` and `memcpy`** the relation is the model, and the
    ten properties are proven here, as CompCert proves them of its own
    `memcpy`.
- **One choice of what all outside functions do meets every hypothesis
  about them at once.** `a_semantics_exists`: the four relations for
  the four functions, and for every other function a relation with no
  result. Of that choice the ten properties hold, the four hypotheses
  about bytes hold, and no call makes a block out of a pointer's
  reach.

So the four hypotheses, the reach hypothesis as far as functions
outside the program go, and CompCert's own assumption do not contradict
one another.

## What it took

About 2400 lines in thirteen files, with comments. Three more files are
those of the allocator spike, compiled again for this client.

| Step | Files | What |
|---|---|---|
| What VST's specification says, for one contract and for all | `ExtSpec.v`, `ExtNames.v` | Where the specification's precondition holds, the function is one that has a contract, by a name the program declares. For this client that leaves four |
| Known bytes | `BytesAt.v`, `BytesData.v`, `MemBytes.v`, `SetGet.v` | VST's array of bytes with known contents is known bytes in VST's lowest layer, and back |
| VST's memory after a store, and after a block is made and written in | `AfterStore.v`, `AfterFresh.v` | As the allocator spike did for a block made and a block freed |
| The models meet the contracts, in any program | `SizedModel.v`, `MemsetModel.v`, `MemcpyModel.v` | Four theorems, each of the shape the hypothesis in VST's words asks |
| The hypotheses can hold | `CanHold.v` | As above |
| The client | `ClientBytes.v` | The hypothesis in VST's words from the four, and the statement |

The four theorems about the models are about any program whose list of
contracts has the contract in it. Only `ClientBytes.v` is about this
client.

## What was tried against it

**Thirteen wrong versions.** All fail. Where a proof script names a
count or a value, it was changed to match, so that each fails where the
contract is not met.

| | What was changed | The proof |
|---|---|---|
| B1 | `zcalloc` writes the size plus one before the block | Fails where the bytes before the block have to be the size the token says |
| B2 | `zcfree` leaves the eight bytes | Fails where the range freed has to be all that the caller's part owned |
| B3 | `zcfree` reads the size sixteen bytes before the block | Is left to show a load at a place nothing is known of |
| B4 | The token has no size in it | The lemma that the token and the caller's share give the size fails |
| B5 | The token does not say the pointer is to the start of its block | Is left to show that it is |
| B6 | `memset` stores one byte fewer | Fails where the bytes stored have to be all that the caller's part owned |
| B7 | `memset` stores another byte | Fails where the bytes stored have to be the byte the contract says |
| B8 | `memcpy` loads from one byte further on | Is left to show that a byte past the source can be read |
| B9 | `memcpy` answers the source | Fails at the value returned |
| B10 | The hypothesis does not say that the function has a result | Is left to show that it has one |
| B11 | The hypothesis does not say that every result is the model's | Is left to show that a result is |
| B12 | A relation for `memcpy` that answers an integer | The first of the ten properties fails: the type of the result |
| B13 | A relation for `zcalloc` that makes a block one byte too long | Fails where every result of the relation has to be one of the model's |

- **For B3, B5, B8, B10 and B11 what is left cannot be shown, and is
  not proven false.**
- **Eight first failed for a reason of no weight,** a value or a name
  in the script that no longer matched: B2, B5, B6, B7, B9, B10, B11
  and B13. The scripts were changed and they were run again.
- **B12 first seemed to pass.** The change had been made in a file that
  was not compiled again. It was made again in the file that is.
- **B6 was run before the last changes to other files.** The file it
  changes did not change after.
- **No wrong version of the ten properties for `memset`, of the choice
  of what all outside functions do, or of the lemmas about known bytes
  was tried.**
- **The wrong versions are not kept.**

## What was said beforehand

Nothing was said to the owner of this spike: it was not put to the
owner. These are things the record said.

- **That a proof of the contract from a claim about bytes "is a proof
  inside VST's model of memory", and that it was "not known how large
  it is".** So. For `memcpy` and `memset` together it is about 860
  lines, most of them lemmas about known bytes that both use.
- **That the allocator's model shows the two contracts can be met.**
  So, but that model could not be said of bytes alone. This was not
  seen on 2026-12-22.
- **That "nothing is shown for `memcpy` or `memset`".** Now something
  is.

Things that were thought during the work and were not so:

- **That the hypothesis for `memcpy` could speak of any two ranges.**
  It would then have asked more of `memcpy` than C does, of a copy
  onto itself. The model was cut down.
- **That the hypothesis for `zcalloc` could speak of any two numbers.**
  It would then have spoken of calls the contract does not allow. The
  model was cut down.
- **That the reach hypothesis could be had from the four.** Not as it
  stands: see the limits.

## Limits

- **The four are still hypotheses.** Nothing here shows that the C
  library's `memcpy` and `memset` do what the models do, nor that
  zlib's `zcalloc` and `zcfree` with the C library's `malloc` and
  `free` do. CompCert gives no definition of a function outside the
  program, and no proof here can stand in for one.
- **CompCert's `malloc` is itself a model.** A real allocator need not
  keep the size in the eight bytes before the block. What the theorem
  needs of `zcalloc` and `zcfree` is their contracts. The model shows
  one way to meet them.
- **With no bytes to copy or to set, the models have a result whatever
  the pointers are.** The contracts drafted on 2026-12-22 allow such a
  call with pointers that own no memory, so the models have to follow.
  C asks for valid pointers even then. This is about the contracts,
  which the owner has read, and not about zlib. Whether the contracts
  should ask for at least one byte is not looked at.
- **One token.** `client_never_goes_wrong` holds whatever the token is.
  This statement is for the token of the model.
- **The reach hypothesis stays,** `outside_calls_within_reach`, and it
  is still accepted by no one. It speaks of every outside function and
  of every call. The four models keep within reach. But a hypothesis
  about bytes says nothing of a call for which the model has no result,
  and the program declares five more outside functions that the client
  never calls. The proof that memory stays within reach is about steps
  alone: it cannot know that the four are called only where the models
  have a result, nor that the five are never called. VST's proof knows
  both, and the two proofs are not joined.
- **`more_permission_same_call` and `inline_calls_deterministic`
  stay.** They are about calls CompCert may expand inline, and none of
  the four is one.
- **That the hypotheses can hold is shown for the outside functions.**
  It is not shown that those two hypotheses about inline calls can hold
  beside them. They speak of other functions.
- **The contracts are still the drafted ones,** and they are trusted.
- **No one but its author has read the models or the statement.**
- **`OutsideSound.v` is the client's copy,** and three files of the
  allocator spike are compiled a second time.
- **One target.** That a pointer is eight bytes is used throughout.

## Files

| File | What it holds |
|---|---|
| `ExtSpec.v` | What VST's specification of outside functions says, for one contract |
| `ExtNames.v` | Which outside functions such a specification speaks of |
| `BytesAt.v` | Known bytes, in VST's lowest layer |
| `BytesData.v` | Known bytes are an array of bytes that holds them, and back |
| `MemBytes.v` | Known bytes in a part of memory are in CompCert's memory |
| `SetGet.v` | What CompCert's memory holds after a store of bytes |
| `AfterStore.v` | VST's memory after an outside function has stored bytes |
| `AfterFresh.v` | VST's memory after an outside function has made a block and written in it |
| `SizedModel.v` | The model of `zcalloc` and `zcfree` that keeps sizes, its token, and the two theorems |
| `MemsetModel.v` | The model of `memset` and its theorem |
| `MemcpyModel.v` | The model of `memcpy` and its theorem |
| `CanHold.v` | Relations with CompCert's ten properties that do what the models do |
| `ClientBytes.v` | The client's hypothesis from the four, and the statement |
| `AxiomAudit.v` | 56 results with what each rests on |

`Rebuilt.v`, `Ghost.v` and `AfterCall.v` are made by the Makefile from
the allocator spike's `Rebuilt.v`, `Ghost.v` and `Split.v`.

**Axioms.** The six of `audit/allowed-axioms.txt` and the five of
`audit/execution-axioms.txt`, and no other. The ten properties of the
four relations rest on four of the six at most, and three of them on
none.

## Building

```
make -C spikes/outsidebytes
```

It needs the pinned toolchain, including VST. It builds
`spikes/initclient` first, with all it depends on. Its own files take
about two minutes.
