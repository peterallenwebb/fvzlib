# Spike: the client's outside functions, assumed of bytes alone

Run on 2026-12-23 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

**Moved on 2026-12-24.** `Declared.v`, `DeclaredSound.v` and
`ReachSound.v` are now in [`proofs/lib`](../../proofs/lib/README.md),
by the owner's word of that day, with `OutsideSound.v`, which this
spike read from the client's copy. Where this README names one of the
four, it is there. The rest of the spike is as it was, but for the
lines that read them.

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

A second question came up on the way. Another of the four hypotheses,
`outside_calls_within_reach`, says that no outside function, at any
call, makes a block that a pointer cannot reach. No one has accepted
it. **Can it be had from the same hypotheses about bytes?**

And a third, from the second. **What do the two older hypotheses about
external calls say of the four functions?** They had been taken to say
nothing of them.

- **The owner decided on 2026-12-22 to keep the hypothesis.** This
  spike does not change that. `client_never_goes_wrong` stands as it
  was. What is here stands beside it.
- **For `zcalloc` and `zcfree` a model was shown to meet the contracts
  on 2026-12-22,** in [spikes/outsidealloc](../outsidealloc/README.md),
  for a small program. For `memcpy` and `memset` nothing was shown.

## The answer

**Yes to the first, for all four functions, with one change to the
model of the two memory functions. To the second: not from them alone,
but with what VST's proof knows, down to thirty-six builtins that the
program declares. To the third: more than was seen, and one of the two
is cut down here in the same way.**

`client_never_goes_wrong_from_bytes`, in `ClientReach.v`:

```
more_permission_same_call ->
builtins_one_result client_builtins ->
builtins_within_reach client_builtins ->
behaves_as memcpy_ef model_memcpy ->
behaves_as memset_ef model_memset ->
behaves_as zcalloc_ef sized_zcalloc ->
behaves_as zcfree_ef sized_zcfree ->
never_goes_wrong client_clight.prog
```

**Two hypotheses are asked of thirty-six builtins, by name,** that
clightgen declares in every program: that a call has one result, and
that it keeps memory within a pointer's reach. All the names begin with
`__builtin_`. None of them is `memcpy`, `memset`, `zcalloc` or
`zcfree`: `four_are_not_builtins`. A function outside the program would
be touched by them only if it bore one of those names.

**The older hypothesis that an inline call has one result said more
than was seen.** `inline_calls_deterministic` is about calls CompCert
may expand inline. But CompCert gives a builtin of a name it does not
know the same relation as a function outside the program of that name.

- **So it says of every outside function that a call of it has one
  result:** `inline_det_iff` and `outside_function_has_one_result`, in
  `InlineDet.v`. Of `zcalloc`, that it does not both answer null and
  give a block from the same memory. Of a function that reads input,
  that from the same memory it always reads the same. That is not so of
  a function whose answer depends on the outside world.
- **It is in `client_never_goes_wrong`, in
  `client_never_goes_wrong_bytes` here, and in the claim for
  `adler32.c`.** Nothing here changes those. The program of that claim
  calls no outside function, but the hypothesis is about the functions
  and not about the calls.
- **The statement above does not have it.** It asks one result of the
  thirty-six builtins only.
- **`more_permission_same_call`,** VST's own, speaks of every outside
  function in the same way: a call that can be made can be made with
  more permission. It is VST's theorem that takes it, and it stays.
  What it asks of an outside function, and how far the four relations
  meet it, is said [below](#the-hypotheses-can-hold).

`client_never_goes_wrong_bytes`, in `ClientBytes.v`, is the same with
the two hypotheses as they were, `inline_calls_deterministic` and
`Reach.outside_calls_within_reach`. It was proven first.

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

## What a reader of the statement has to take on trust

`client_never_goes_wrong_from_bytes` speaks of the program, of
CompCert's semantics, of four models and of three hypotheses. To know
what it says, a reader needs:

- **CompCert's semantics of Clight and its memory,** and that
  clightgen's translation of `client.c` is what the C means.
- **`never_goes_wrong`,** in `proofs/lib/Executions.v`.
- **The four models,** as claims about four C functions. The table
  below and `ModelsSay.v` are there to read them by.
- **Three hypotheses about calls CompCert may expand inline.** One is
  VST's own and is in VST's words. It speaks, through the name, of
  every outside function too. Two are about thirty-six builtins by
  name.
- **The eleven axioms,** and Rocq.

**Not the contracts.** They are steps of the proof now, those of zlib's
functions and those of the four outside functions alike. And not VST's
logic, but for the one hypothesis.

What the contracts promise beyond not going wrong is still not in the
statement: what `main` returns, what `inflate` wrote.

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
- **`memcpy` says nothing of a copy of a byte or more onto itself.** C
  says nothing of one either. A copy of no bytes has a result. That the two ranges of a call do not overlap follows from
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
zlib functions. But for one thing: the model also lets `zcalloc` answer
null, and CompCert's `malloc` never does. So the relation that is shown
to exist always gives memory. That a call fails is allowed and is not
witnessed.

**The token** is then: what is left of the block when the share the
contract hands out is taken away; the eight bytes whole, with the size
in them; and that the pointer is to the start of its block.

The README of the allocator spike had listed "not CompCert's `malloc`
either, which has a header" among its limits. That limit is gone here.
The old model stays where it is, for the small program.

## What the models say, read back

A model is only as good as its reading. `ModelsSay.v` has four lemmas
that say what a result of each model is like, in terms of what can be
read from memory afterwards. Nothing else uses them.

| Lemma | What it says of a result |
|---|---|
| `memcpy_says` | The bytes at `p` are the bytes that were at `q`. The value is `p`. Nothing outside the `n` bytes at `p` has changed |
| `memset_says` | The bytes at `p` are the byte, `n` times. The value is `p`. Nothing outside the `n` bytes at `p` has changed |
| `zcalloc_says` | Null and the same memory. Or a pointer to the start of a block that was not there before, whose bytes, as many as were asked for, can be freed, and so read and written; and no block that was there has changed |
| `zcfree_says` | The eight bytes before the block held a size. No byte of them, nor of that many after them, can be read any more. No other block has changed |

## Reach and one result, down to the builtins the program declares

The theorem for the split of structure copies needs every memory the
program reaches to be within a pointer's reach. `proofs/lib/Reach.v`
has that from a hypothesis about every outside function and every call
of one. It is the hypothesis no one has accepted.

- **It cannot be had from the four hypotheses about bytes alone.** A
  hypothesis about bytes says nothing of a call for which the model has
  no result. And the program declares five outside functions that the
  client never calls. The proof in `Reach.v` walks the steps of the
  program and knows neither.
- **VST's proof knows both.** Of every state the program reaches it
  says that the state is safe. A safe state at a call of an outside
  function is one of two kinds: VST's semantics runs the call as a
  step, which it does for calls CompCert may expand inline; or the
  precondition of the call holds.
- **A program with no builtin statement calls only functions it
  declares.** `Declared.v`: a computed check that no function of the
  program has a builtin statement, and `tidy_reachable`, that every
  state it reaches then has none, and is at a call only of a function
  the program declares.
- **`verified_within_reach`, in `ReachSound.v`,** is for any program
  VST has verified that passes the check. It walks the steps as
  `Reach.v` does, with VST's safety beside it. It asks that memory
  stays within reach
  - of the calls of functions the program declares that VST runs as a
    step; and
  - of the calls of other outside functions whose precondition holds.
- **For this client the second follows from the four,**
  `client_pre_reach`: where the precondition holds the model has a
  result, the function's result is the model's, and the model keeps
  memory within reach.
- **A function that has no contract has a precondition that never
  holds.** So reach is not asked of the five the client never calls.
- **Of the first, CompCert defines all but the builtins.**
  `declared_reach_of_builtins`. So what is left to assume is
  `builtins_within_reach client_builtins`: the thirty-six builtins the
  program declares, by name, keep memory within reach.
- **The hypothesis that an inline call has one result is used in one
  place:** where VST's semantics runs a call as a step, CompCert's step
  has to be the same step. In a program with no builtin statement such
  a call is of a function the program declares. `DeclaredSound.v`
  proves again, with one result asked only of those, the two lemmas
  that use the hypothesis and the theorem that rests on them:
  `verified_program_never_goes_wrong_declared`. The proofs are those of
  `proofs/lib/Soundness.v` and of `OutsideSound.v`, with the state
  known to have no builtin statement. Neither file is changed.
- **So what is left of that one is** `builtins_one_result
  client_builtins`.

**The first form of this part said what was not so.** It asked reach
"of a builtin CompCert does not know", and said that nothing was then
assumed of the four functions but what the models say. A builtin of a
name CompCert does not know has the relation of the outside function of
that name. So that hypothesis spoke of `memcpy` and of every other
outside function, at every call: it was the old hypothesis in other
words. The same form restated `inline_calls_deterministic` as about
such builtins, as if that made it less. It did not. What makes both
less is asking them of the builtins the program declares, by name.

It was found by asking, for the events of the small program of
[spikes/outsidereport](../outsidereport/README.md), whether its
hypotheses can hold together. They could not. The full check was
running on that form, and was stopped. Nothing of it was committed.

## The claim for `adler32.c` could do without the older hypothesis

**Shown, and nothing of the claim is changed.** The claim names four
results about executions. (Since 2026-12-24 it names seven more, about
the end of its program. They take the same hypotheses and are not
proven again here.) Three take `inline_calls_deterministic`. The
fourth, `guards_removed`, takes no hypothesis about external calls.

- **The two that are about the claim's program are proven again
  without it,** in `AdlerDeclared.v`:
  `client_never_goes_wrong_declared` and
  `remainder_operand_not_negative_declared`. In its place is
  `builtins_one_result`, asked of thirty-six builtins by name.
- **They are the same thirty-six.** The program of
  `proofs/adler32_client` has no builtin statement, nor has the same
  program with its guards, and each declares the builtins the client of
  zlib declares: `adler_builtins_are`, `guarded_builtins_are`.
- **The third is about any program.**
  `verified_program_never_goes_wrong_declared` is that one proven
  again, for a program with no builtin statement.
- **The proofs of the functions of `adler32.c` are used as they are.**
  So is the proof that the guards can be removed.
- **The claim, the files it names and `proofs/lib` are not changed.**
  Whether the claim should take the narrower hypothesis is the owner's.
  `more_permission_same_call` would stay in it either way.

## A way to say more than "does not get stuck"

The statement says that the program does not go wrong, and no more.
Two facts were read off VST during this work. They bear on whether
more can be said, which is the owner's question.

- **VST's theorem for a whole program cannot carry what `main`
  returns.** It takes a condition on the exit of the program,
  `postcondition_allows_exit`, and asks it of every value `main` could
  return, with every memory. So the condition cannot tell one returned
  value from another.
- **It does carry the precondition of every call of an outside
  function,** and that is what the proof about reach uses. The proof
  that the model of `memcpy` meets its contract goes from such a
  precondition to the bytes that CompCert's memory holds at the source.

So a program that hands its output to an outside function, with a
contract that says what the bytes are, has a statement in CompCert's
words of this kind: at every call of that function the program makes,
the memory holds those bytes.

- **That is shown on a small program of ours,** in
  [spikes/outsidereport](../outsidereport/README.md). It uses
  `reachable_osafe` of `ReachSound.v` here: every state a verified
  program reaches is safe.
- **With a hypothesis that the function puts the bytes in an event,**
  it is a statement about what the program is seen to do: every such
  event, in every behaviour, carries those bytes. That is shown on the
  same small program.
- **It is not done for a client of zlib.** That needs another client
  and another contract, which are for the owner to read first.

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
  about them at once, but for VST's own, of which the limits speak.**
  `a_semantics_exists`: the four relations for
  the four functions, and for every other function a relation with no
  result. Of that choice the ten properties hold, the four hypotheses
  about bytes hold, no call makes a block out of a pointer's reach, and
  every call has at most one result: one value and one memory, if it
  has any. Nothing is asked of traces.

So the four hypotheses and CompCert's own assumption do not contradict
one another, nor the two hypotheses about the builtins by name. The
same choice gives every call one result, so it also meets what
`inline_calls_deterministic` asks of outside functions, for the
statements that keep it.

**VST's own hypothesis, looked at.** `more_permission_same_call` is
asked of every call CompCert may expand inline, a builtin among them.
So it speaks of every outside function, as the older hypothesis of one
result does. It asks two things of a call that can be made on a memory,
when another memory has the same contents and more permission. That
is VST's `mem_sub`, which asks too that the two have as many blocks.

- **That the call can be made on the other memory too,** with the same
  events and the same result, and that the memory it leaves has again
  the same contents and more permission.
- **That the list of memory events VST's axiom gives is the same for
  both calls.** Nothing is known of what that axiom gives but that each
  list, carried out, gives the memory after. So there is nothing to
  prove this from, for a relation that has a result.

`more_permission_same`, in `MorePerm.v`, is what can be proven: the
first, and that one list of memory events does for both calls.

- **The hypothesis asks it of the relation of every name CompCert does
  not know as a builtin:** `more_permission_asks`.
- **The four relations have it:** `four_more_permission_same`. Each
  call is explained by a list of reads, writes, a block made or a block
  freed, and any memory on which the list can be carried out has the
  same call. VST's own lemma `ev_elim_sub` carries the list to a memory
  with more permission.
- **So has the whole choice of `a_semantics_exists`:**
  `a_semantics_more_permission`.
- **A relation can fail it:** `picky_not`, of a relation that has a
  result only where one place of memory has no permission.

**This does not show that the hypothesis can hold.** It shows that what
the hypothesis asks of the four functions, as far as it can be proven
of anything, is so of the relations that do what the models do. That
one choice of lists does for all calls at once, which is what the
hypothesis needs of VST's axiom, is not shown.

## What it took

About 4000 lines in twenty-one files, with comments. Three more files are
those of the allocator spike, compiled again for this client.

| Step | Files | What |
|---|---|---|
| What VST's specification says, for one contract and for all | `ExtSpec.v`, `ExtNames.v` | Where the specification's precondition holds, the function is one that has a contract, by a name the program declares. For this client that leaves four |
| Known bytes | `BytesAt.v`, `BytesData.v`, `MemBytes.v`, `SetGet.v` | VST's array of bytes with known contents is known bytes in VST's lowest layer, and back |
| VST's memory after a store, and after a block is made and written in | `AfterStore.v`, `AfterFresh.v` | As the allocator spike did for a block made and a block freed |
| The models meet the contracts, in any program | `SizedModel.v`, `MemsetModel.v`, `MemcpyModel.v` | Four theorems, each of the shape the hypothesis in VST's words asks |
| The hypotheses can hold | `CanHold.v` | As above |
| The models, read back | `ModelsSay.v` | As above |
| The client | `ClientBytes.v` | The hypothesis in VST's words from the four, and the first statement |
| Memory within reach, and one result | `Declared.v`, `DeclaredSound.v`, `ReachSound.v`, `InlineDet.v`, `ClientReach.v` | As above, and the second statement |
| What VST's own hypothesis asks | `MorePerm.v` | As above |
| The claim for `adler32.c`, with one result asked only of builtins | `AdlerDeclared.v` | As above |

The four theorems about the models are about any program whose list of
contracts has the contract in it, `Declared.v` is about any program,
`DeclaredSound.v` and `ReachSound.v` are about any program VST has
verified, and `InlineDet.v` and `MorePerm.v` are about no program at
all. Only `ClientBytes.v` and `ClientReach.v` are about this client.
`AdlerDeclared.v` is about the program of `proofs/adler32_client`.

## What was tried against it

**Twenty-two wrong versions.** All fail. Where a proof script names a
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
| B14 | The program is not checked for builtin statements | Fails where a step has to leave the code free of them |
| B15 | A model of `zcalloc` that makes a block longer than a pointer can reach | Is left to show that the block is within reach |
| B16 | Reach is asked of a call whose precondition is not known to hold | Is left to show that the model has a result |
| B17 | Reach is asked of no builtin | Fails at the builtins the program declares |
| B18 | The hypothesis that an inline call has one result is said to ask nothing of a name CompCert does not know | Is left to show that a builtin of such a name has one result |
| B19 | One result is asked of no builtin | Fails at the builtins the program declares |
| B20 | VST's hypothesis is said to ask the same of every name, known to CompCert as a builtin or not | Fails where the relation of a builtin has to be that of the outside function |
| B21 | The list of memory events for `zcfree` has no read of the size | Is left to show that the size can be loaded from the memory with more permission |
| B22 | For the program of the claim for `adler32.c`, one result is asked of no builtin | Fails at the builtins the program declares |

- **For B3, B5, B8, B10, B11, B15, B16, B18 and B21 what is left
  cannot be shown, and is not proven false.**
- **B14 to B19 were run on the files after the first form of that part
  was put right.** B14 to B17 were run before `DeclaredSound.v` was
  written. The lemmas they change were not changed by it, but for the
  statement B17 changes, which got one hypothesis more.
- **Nine first failed for a reason of no weight,** a value or a name
  in the script that no longer matched, or a type that could not be
  found: B2, B5, B6, B7, B9, B10, B11, B13 and B16. The scripts were
  changed and they were run again.
- **B20 and B21 first failed for a reason of no weight too,** a name
  and a pattern in the script that no longer matched. The scripts were
  changed and they were run again. B20 to B22 were run on `MorePerm.v`
  and `AdlerDeclared.v` as they are now.
- **B12 first seemed to pass.** The change had been made in a file that
  was not compiled again. It was made again in the file that is.
- **B6 was run before the last changes to other files.** The file it
  changes did not change after.
- **No wrong version of the ten properties for `memset`, of the choice
  of what all outside functions do, of the lemmas about known bytes, or
  of the lemmas that read the models back was tried.**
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
- **That the reach hypothesis could be had from the four.** Not from
  them alone. With VST's proof, and the check that the program has no
  builtin statement, it comes down to thirty-six builtins by name.
- **That it came down to "builtins CompCert does not know", and that
  nothing was then assumed of the four but the models.** Not so: see
  above.
- **That the two hypotheses about inline calls say nothing of the four
  functions.** The first account of this spike said "none of the four
  is one". True, and beside the point: they speak of the four through
  builtins of the same names.
- **That nothing more could be done about reach that night.** That was
  written into the first account of this spike, with the reason: the
  two proofs were not joined. They were joined an hour later.

## Limits

- **The four are still hypotheses.** Nothing here shows that the C
  library's `memcpy` and `memset` do what the models do, nor that
  zlib's `zcalloc` and `zcfree` with the C library's `malloc` and
  `free` do. CompCert gives no definition of a function outside the
  program, and no proof here can stand in for one.
- **CompCert's `malloc` is itself a model, and this statement asks for
  exactly it.** A real allocator need not keep the size in the eight
  bytes before the block, and keeps more of its own: glibc rounds the
  size, keeps flags beside it, and may set `errno` when it fails. The
  older statement, `client_never_goes_wrong`, needs of `zcalloc` and
  `zcfree` their contracts only. This one needs that they change
  CompCert's memory as the model does, size word and all. To say that
  of a real allocator would take an account of how that word stands
  for what the allocator keeps. None is given. Found by the review of
  2026-12-23.
- **The model of `zcfree` frees what the size word says, whatever the
  block is.** In a memory where a block is longer than the word before
  it says, the model frees a part of it. C's `free` takes a whole
  block, from its start, that `malloc` gave. CompCert's own `free` is
  as the model is: its memory keeps no record of what was allocated.
  The hypothesis is asked of every memory, and so of ones the client
  never makes. Found by the same review.
- **With no bytes to copy or to set, the models have a result whatever
  the pointers are.** The contracts drafted on 2026-12-22 allow such a
  call with pointers that own no memory, so the models have to follow.
  C asks for valid pointers even then. This is about the contracts,
  which the owner has read, and not about zlib. The two calls in the
  proofs have at least one byte: the lemma that calls `memcpy` takes
  `0 < n`, and `memset` is called with 7176. So contracts that asked
  for at least one byte would still be met. They are not changed.
- **One token.** `client_never_goes_wrong` holds whatever the token is.
  This statement is for the token of the model.
- **The two hypotheses about the thirty-six builtins are hypotheses.**
  For the builtins CompCert knows they could be proven, and were not.
  For the others they cannot be.
- **`more_permission_same_call` stays, and speaks of every outside
  function.** It is VST's own, and VST's theorem takes it. What can be
  proven of what it asks is so of the four relations. The rest compares
  two lists of memory events that VST takes from an axiom, and there is
  nothing to prove it from.
- **The older statements keep the older hypothesis,** which says of
  every outside function that a call has one result:
  `client_never_goes_wrong`, `client_never_goes_wrong_bytes`, the first
  client, the small programs, and the claim for `adler32.c`. Whether
  that is acceptable, and whether they should be proven again as this
  one is, is the owner's. For the two results of the claim that are
  about its program it is shown that they can be: `AdlerDeclared.v`.
  The claim is not changed.
- **All of this is for a program with no builtin statement.** This
  client has none. A program with one would need more.
- **That the hypotheses can hold is shown for all but one.** It is not
  shown that `more_permission_same_call` can hold beside the others,
  but only that the choice of `a_semantics_exists` meets the part of it
  that can be proven of a relation. That one choice of lists of memory
  events does for all calls at once is not shown. Nor is anything shown
  of what it asks of the calls CompCert defines, or of inline assembly.
- **The lemmas that read the models back are the author's reading.**
  They say what seemed worth saying. They are not all a model says.
- **The statement is still that the program does not get stuck.** The
  contracts are no longer part of what it says, and what they promise
  is not carried.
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
| `ModelsSay.v` | What a result of each model is like, read back |
| `ClientBytes.v` | The client's hypothesis from the four, and the first statement |
| `Declared.v` | A program with no builtin statement calls only functions it declares |
| `DeclaredSound.v` | A verified program never goes wrong, with one result asked only of what it declares |
| `ReachSound.v` | Every state a program VST has verified reaches is safe, and its memory is within reach |
| `InlineDet.v` | What the hypothesis that an inline call has one result asks of outside functions |
| `ClientReach.v` | The same for this client, and the second statement |
| `MorePerm.v` | What VST's own hypothesis asks of an outside function, and that the four relations have what can be proven of it |
| `AdlerDeclared.v` | The two results of the claim for `adler32.c` that are about its program, with one result asked only of builtins |
| `AxiomAudit.v` | 105 results with what each rests on |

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
`spikes/initclient` first, with all it depends on. `AdlerDeclared.v`
reads `proofs/adler32_client`, which `make proofs` builds. Its own
files take about four minutes.
