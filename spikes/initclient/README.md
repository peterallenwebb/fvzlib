# Spike: contracts for a client that lets zlib make its state

Drafted on 2026-12-22 on the project's first target, x86-64 Linux, in
the toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

This is the reading that comes before part three of question 3 of
[Milestone 3](../../docs/design/milestone-3.md). The owner decided on
2026-12-20 that the contract part three carries through, and the
assumed contract for `memcpy`, are put to the owner with a guide before
part three starts. A [first pass](../inflateclient/README.md) was made
out of that order earlier the same day. The owner then asked whether a
client that calls `inflateInit` would not be more realistic, and asked
for these drafts.

**When the owner read it, nothing here was proven.** Since then all of
it is: the statement that the client never goes wrong, and each
function's contract under it. See the sections after the owner's
answer.

## The owner's answer

**"They stand."** Said on 2026-12-22, when the drafts and this guide
had been put to the owner with the question: once levels 1 and 2 below
are read, do the contracts stand as drafted, or what should change?

- **What it settles.** The contracts are the ones to prove. With them
  stand the choices made in them, which the guide had listed as the
  owner's: zlib's own memory functions, assumed; the token as a
  parameter of the statement; `inflateEnd` in; and a state after init
  whose 23 values are said and whose other bytes are not. That reading
  of the answer is the writer's.
- **What it does not settle.** Whether the first client stays once this
  one closes. Whether "does not get stuck" is the statement wanted. The
  owner did not say how much was read.
- **Both settled on 2026-12-25.** The owner adopted the two
  recommendations of
  [a collaborator's review](../../docs/reviews/initclient-points-review.md):
  "Yes, adopt both". The first client stays in the repository and is no
  longer built by `make full`. "Does not get stuck" was enough for
  Milestone 3, and the eventual claim is to give four guarantees apart:
  safety, termination, functional correctness and resource
  correctness.
- **The guide below is as the owner had it,** but for the places of the
  files, one line on what is computed, and the last three sections.
  Where it says that nothing is proven, that was so when it was read.

## What is proven since

**The init side, on the night of 2026-12-22, while the owner was away.**
Each against the contract as the owner read it, and against the
function as clightgen gives it.

| What | Where | What it says |
|---|---|---|
| The state is its fields and its gaps | `StateWhole.v` | A block of 7176 bytes, placed where a state may be, is the 37 fields and the three gaps. Any list of fields can be taken out of it. The guide had this as "not written" |
| `inflateStateCheck`, two shares | `InitResets.v` | The proof of `spikes/inflatestep`, line for line |
| `inflateResetKeep`, `inflateReset`, `inflateReset2` | `InitResets.v` | Each for its one path |
| `inflateInit2_` | `InitMake.v` | Both outcomes: a state made as `state_made` says, or no memory |

- **What VST did with the 7176 bytes.** Nothing went wrong this time.
  The state is never taken apart as a whole. After `memset` it is
  bytes; the lemma turns the bytes into fields, each holding anything;
  and the functions then write the fields one by one. The lemma is
  checked in 3 seconds, and `inflateInit2_` in under 3 minutes.
- **`inflateInit2_` rests on three assumed contracts:** `zcalloc`,
  `memset`, and `zcfree`, whose call is on a branch never taken. They
  are in the list of contracts it is proven against, and are not
  axioms.
- **Axioms.** The six of `audit/allowed-axioms.txt`, and no other.
  `AxiomAudit.v` prints them. (Since then: the audit has 81 results,
  and those about executions rest on the five further axioms too.)

**Eight wrong versions of the contracts, each tried against the
proofs.** All fail.

| | What was changed | The proof |
|---|---|---|
| W1 | `inflateResetKeep` is said to set `flags` to 0 | The proof of that function is left with the field unmatched |
| W2 | `inflateReset2` is said to leave a window size one more than asked | The same, in that function |
| W3 | The caller's version string begins with another character than zlib's | Fails where the two first characters have to be equal |
| W4 | With no memory, the stream's pointer to a state is said to be null | The no-memory outcome is left unfinished: the function does not write that field |
| W5 | The window bits are positive, as for a stream with a header | The call of `inflateReset2` is left to show that `w` is `-w` |
| W6 | The state is said to be left in the mode `TYPE` | The proof is left with the mode unmatched. It is `HEAD` |
| W7 | `zcalloc` is not said to give an aligned block | Fails where the block has to be a state |
| W8 | A gap of the state is given 8 bytes for 4 | The computed fact about the gaps fails |

- **W6 is the finding of the drafts, seen from the other side:** the
  state init leaves is not the one the first contract for `inflate`
  asked for.
- **The wrong versions are not kept.**

## The statement is proven

**On the night of 2026-12-22 to 23, while the owner was away.**

`client_never_goes_wrong`, in `CarriedInit.v`, is the statement the
drafts set down as `client_statement`: the client, as clightgen gives
it, with `inflate.c` as zlib compiles it, never goes wrong, whatever
the token is, under four hypotheses.

1. **`inflate` is proven from the mode init leaves.** The contract is
   `inflate_raw_stored_spec`, as the owner read it: two shares, and the
   mode `HEAD` or `TYPE`. `body_inflate_raw_stored`, in `HJoin.v`.
   - **From `TYPE`** it is the proof of
     [spikes/pieces](../pieces/README.md) with the second share.
     Thirteen files of that spike are copied here with that one change,
     as `H` and their old name, and each says so at its top. The change
     was made by a script, and all thirteen were then checked as they
     stood but for one hypothesis more to pass in two places.
   - **From `HEAD`** the loop goes round once more at the start. The
     case `HEAD` reads `wrap`, finds a raw stream, sets the mode to
     `TYPEDO` and ends by a `break`: `head_raw`. The state is then the
     first place of the invariant: `blocks_place_head`. The invariant
     of the loop is "the state as init leaves it, or the old
     invariant".
2. **`inflateEnd` is proven,** `body_inflateEnd` in `EndProof.v`. It
   calls `zcfree` through the stream's pointer with the block whole
   again: the three fields it read and the rest of the state.
3. **`main` is proven,** `body_main` in `MainProof.v`. It returns 1, or
   -4 when `zcalloc` gave no memory.
4. **The whole program is verified in VST,** `whole_verified` in
   `WholeProg.v`, for any token. Eight functions by their proofs, four
   outside functions by their assumed contracts, and the other fourteen
   functions of `inflate.c` by a contract that can never be used.
5. **From VST's statement to executions** as in
   [spikes/inflateclient](../inflateclient/README.md): by the theorem
   for a verified program that calls outside functions, and then back
   through the split of copies and the removal of jumps.

## Every assumption the statement leaves

**The four hypotheses of `client_never_goes_wrong`.**

| Hypothesis | What it says | Where it is from |
|---|---|---|
| `more_permission_same_call` | An outside call that can be made can be made with more permission | `proofs/lib/Soundness.v` |
| `inline_calls_deterministic` | An inline outside call has one result | The same |
| `outside_functions_meet` | Each outside function meets the contract it was given, for the token | `spikes/outsidecall`. **This is where `memcpy`, `memset`, `zcalloc` and `zcfree` are assumed** |
| `outside_calls_within_reach` | No outside function makes a block larger than a pointer can reach | `proofs/lib/Reach.v`. Not accepted by anyone. (Since then, on 2026-12-23: with the hypotheses about bytes it is asked only of thirty-six builtins the program declares, and so is `inline_calls_deterministic`, which is found to speak of every outside function. See [spikes/outsidebytes](../outsidebytes/README.md).) |

- **It is asked for one token, whatever the token is.** That a token
  and a behaviour exist for which `zcalloc` and `zcfree` meet their
  contracts is shown for a model, in
  [spikes/outsidealloc](../outsidealloc/README.md), for a small program
  with the same two contracts. It is not shown for this program's own
  specification, and nothing is shown for `memcpy` or `memset`.
  (Since then, on 2026-12-23: shown for this program's own
  specification and for all four functions, with a model that keeps
  the size of each block. The hypothesis then follows from four about
  the bytes of memory. See
  [spikes/outsidebytes](../outsidebytes/README.md).)
- **Of the other outside functions it asks nothing:** `adler32`,
  `crc32`, `inflate_table`, `inflate_fixed` and `inflate_fast` have a
  contract that can never be used.

**Axioms.** The six of `audit/allowed-axioms.txt` and the five of
`audit/execution-axioms.txt`, and no other. `AxiomAudit.v` prints them
for 81 results.

**What is trusted and is no hypothesis.** That clightgen's translation
of `client.c` is what the C means. CompCert's semantics of Clight. The
contracts, which the owner read as drafts.

## What was tried against the new proofs

**Nine wrong versions.** All fail. Where a proof script names a count or
a value, it was changed to match, so that each fails where the contract
is not met.

| | What was changed | The proof |
|---|---|---|
| M2 | `main` does not look at what `inflateInit2` answered | With no memory, the call of `inflate` is left with its precondition unmet |
| M3 | The window bits are 15, as for a stream with a header | The call of `inflateInit2_` is left to show that 15 is -15 |
| M4 | `inflateEnd` is called twice | The second call is left with no state to give |
| M6 | The complement of the length is wrong in the stream | Fails where the bytes written are said to be the bytes of the block |
| M7 | The stream's function to allocate is not set | The call of `inflateInit2_` is left to show that a field never written holds null |
| M8 | Room for one byte of output | The call of `inflate` is left to show that 2 is at most 1 |
| E1 | `inflateEnd` is given a token for one byte fewer than the state | The call of `zcfree` is left with the token unmatched |
| E2 | `inflateEnd` is told nothing of the window | Fails at the test of the window: it may be anything |
| X1 | The case `HEAD` is said to leave the mode `TYPE` | The lemma for the case is left with the mode unmatched |

- **The first E1 failed for a reason of no weight.** It left the token
  out, the contract then no longer named the token, and the list of
  contracts did not typecheck. It was made again.
- **For M3, M7, M8, E1 and E2 what is left is false or cannot be shown,
  and is not proven false.**
- **A client that does not call `inflateEnd` passes.** The contract for
  `main` says nothing of what is left in memory. That is a limit, and
  it is listed below.
- **No wrong version of the last step was tried,** as before.
- **The wrong versions are not kept.**

## What was said beforehand, of the proofs

Said to the owner on 2026-12-22, in the guide and after.

- **That the proof of `inflate` again was the largest piece of work,
  with a known way.** The way was known. It was not large: a script
  made the change of share in thirteen files, and the round from
  `HEAD` is two short lemmas.
- **That the init side was the less clear, because of the 7176 bytes.**
  It went through at the first try.
- **That `inflateEnd` calls `zcfree` in the way the allocator spike had
  warned of.** So, and the warning was needed twice: the pointer has to
  be held with the contract it is called by.
- **Nothing was said of the version string.** `main` owns zlib's
  version string once and has to hand it over twice.

## The files

| File | What it holds |
|---|---|
| `client.c` | The client. 32 lines |
| `InitContracts.v` | The contracts. 630 lines, most of them lists of fields |
| `InitClient.v` | The contract for `main`, the list of all contracts, and the statement to be proven |
| `StateWhole.v` | The state is its fields and its gaps |
| `Ptrs.v` | A function pointer whose contract is known, held as one of which nothing is known |
| `InitResets.v` | `inflateStateCheck` and the three reset functions, proven |
| `InitMake.v` | `inflateInit2_`, proven |
| `HState.v`, `HCaseType.v`, `HCaseTypedo.v`, `HCaseStored.v`, `HCaseCopy.v`, `HCaseCheck.v`, `HCleanup.v`, `HBlocksInv.v`, `HBlocksPlace0.v` to `HBlocksPlace4.v` | The pieces of the proof of `inflate`, copied from `spikes/pieces` with a second share |
| `HCaseHead.v`, `HBlocksPlaceHead.v` | The case `HEAD`, and once round the loop from it |
| `HJoin.v` | `inflate` from `HEAD` or from `TYPE`, proven from the pieces |
| `ClientState.v` | What `inflateEnd` is given of the state; the stream as its fields |
| `EndProof.v` | `inflateEnd`, proven |
| `MainProof.v` | `main`, proven |
| `WholeProg.v` | The whole program verified in VST |
| `CarriedInit.v` | The statement about executions |
| `OldContract.v` | The older contract of `inflate` is a case of the one proven here |
| `AxiomAudit.v` | 81 results with what each rests on |
| [../storedcopy/Memcpy.v](../storedcopy/Memcpy.v) | The assumed contract for `memcpy`, as it has been since 2026-12-21. Lines 24 to 35 |
| [../storedblocks/Blocks.v](../storedblocks/Blocks.v) | What a stream of stored blocks is. Lines 25 to 56 |

When the owner read them they were in `build/scratch`, which git does
not keep. They were put here after the answer, unchanged but for one
line of a comment.

## The client

```c
strm.zalloc = Z_NULL;
strm.zfree = Z_NULL;
strm.opaque = Z_NULL;
ret = inflateInit2(&strm, -15);
if (ret != Z_OK)
    return ret;
strm.next_in = in;      /* 1, 2, 0, 253, 255, 72, 105 */
strm.avail_in = 7;
strm.next_out = out;    /* room for 2 bytes */
strm.avail_out = 2;
ret = inflate(&strm, Z_FINISH);
inflateEnd(&strm);
return ret;
```

- **It calls `inflateInit2` with -15, and not `inflateInit`.** The
  contract proven for `inflate` is for a raw stream. `inflateInit` asks
  for a zlib header and a check value at the end, and no contract here
  covers those.
- **It leaves the memory functions null,** as most users of zlib do.
  zlib then uses its own, `zcalloc` and `zcfree`. In this one-file
  program they are outside functions.
- **It is one file,** `inflate.c` with a `main` after it, as before.
- **Built by gcc with zlib's other files, it returns 1.** Run once.

## What to read, and how closely

The statement to be proven is that the client never goes wrong. A
mistake in a contract that is *proven* cannot make that statement
false: the proof would fail, or the contract would say less than was
meant. A mistake in a contract that is *assumed* can. So the reading
has three levels.

| Level | What | Why |
|---|---|---|
| 1. Closely | The four assumed contracts: `memcpy`, `memset`, `zcalloc`, `zcfree`. And the statement | They are what the statement rests on and no proof checks |
| 2. With care | `inflateInit2_`, `inflate`, `inflateEnd`, and `state_made` | They are what the project would say these functions do. A proof checks them against the code, and cannot check that they say what was meant |
| 3. At a glance | `inflateStateCheck`, `inflateResetKeep`, `inflateReset`, `inflateReset2` | Steps inside the proof of `inflateInit2_`. Each is a list of fields set, one line for one assignment in the C |

About 300 lines for levels 1 and 2, of which half are lists of fields.

## How a contract is written

| Written | Means |
|---|---|
| `WITH a, b` | For every choice of `a` and `b` |
| `PRE [ types ]` ... `POST [ type ]` | What holds before the call, and after |
| `PROP (...)` | Facts about numbers and lists |
| `PARAMS (...)` | The arguments |
| `GLOBALS (gv)` | `gv x` is where the program's global `x` is |
| `SEP (a; b; c)` | The memory the caller hands over, or gets back, in pieces that can be held together: two may be of the same bytes if each owns a part of them, and a piece that can be written shares its bytes with none that can be read. What is not listed, the function does not touch |
| `field_at sh t [StructField f] v p` | Field `f` of the structure at `p` holds `v` |
| `field_at_ ...` | The field is there and may hold anything, or nothing yet |
| `data_at sh t v p` | The same for a whole value, such as an array |
| `memory_block sh n p` | `n` bytes at `p`, contents not said |
| `sh`, `readable_share`, `writable_share` | How much the caller owns of the memory: enough to read, or to write |
| `Ews` | The share VST gives to memory that is not on the stack |
| `func_ptr' any_alloc p` | `p` is a function. `any_alloc` says nothing of what it does, so it cannot be called through this |
| `cstring sh s p` | A C string at `p`, with a 0 after it |
| `EX x` | There is some `x` |
| `!! P && Q` | The fact `P`, and the memory `Q` |
| `emp` | No memory |

## Level 1: what is assumed

### `memcpy` (not new)

`n` bytes that can be read at `q`, and `n` that can be written at `p`.
Afterwards the bytes at `p` are those at `q`, and the answer is `p`.

- **To ask:** is this what `memcpy` does, where the two do not overlap?
- **It asks more than `memcpy` needs:** the length fits in 32 bits, and
  the source bytes are defined.

### `memset` (new)

`InitContracts.v`, line 131. `n` bytes that can be
written at `p`. Afterwards each holds the byte `c`, and the answer is
`p`.

- **Why it is needed.** `inflateInit2_` sets the whole state to zero
  with it.
- **It asks more than `memset` needs:** the length fits in 32 bits, and
  `c` is from 0 to 255.

### `zcalloc` and `zcfree` (new)

`InitContracts.v`, lines 143 to 183.

- **`zcalloc`** answers null, or a block of `items * size` bytes that
  can be written and is aligned to 8 bytes. Its contents are not
  said. The product has to fit in 32 bits; here it is 1 times 7176.
- **`zcfree`** takes a block back. The block is gone afterwards.
- **The token.** `token p n` is meant as: `p` is a block of `n` bytes
  that `zcalloc` gave and that has not been given back. In a proof only
  `zcalloc` makes one and `zcfree` takes it, so the client cannot give
  a block back twice.
- **Nothing says what a token is, and so nothing says it is that.**
  The contracts are true of the C only for a token that stands for a
  live block, from its start and of its whole size. With a token that
  is empty, the contract of `zcfree` would let a pointer into the
  middle of a block be given back, which C forbids. The statement asks
  that the outside functions meet the contracts for one token,
  whichever. It is as true as that can be. Found by the review of
  2026-12-23.
- **To ask:** is this what `malloc` and `free` do? In zlib's `zutil.c`,
  `zcalloc` is `malloc(items * size)` and `zcfree` is `free(ptr)`.
- **What it does not allow:** `zcfree` of null, which `free` allows.
  zlib does not do it on this path.

### The statement

`InitClient.v`, line 71.

```
forall token,
  more_permission_same_call -> inline_calls_deterministic ->
  outside_functions_meet split_prog ->
  outside_calls_within_reach ->
  never_goes_wrong client_clight.prog
```

It is the statement of the first pass, for the new client, with the
token added. The four hypotheses are those of
[spikes/inflateclient](../inflateclient/README.md), and
the table there says what each is.

- **The third is where the four contracts are assumed.** For the first
  pass it asked something of `memcpy` alone. Now it asks it of four
  functions.
- **It still says only that the program does not get stuck.** It does
  not say that `main` returns 1, nor that the two bytes are written.
- **To ask:** is this the statement wanted for part three?

## Level 2: what would be proven

### The state, all of it

`InitContracts.v`, lines 28 to 124.

`inflateInit2_` makes the state and `inflateEnd` gives it back, so
their contracts have to speak of all 7176 bytes, and not only of the
fields they touch.

- **`state_rest named`** is every field of the state that is not in the
  list `named`, each holding anything, and three gaps of four bytes
  that the compiler leaves. That the fields are those 37, and the gaps
  those three, is computed.
- **`state_made strm w state`** is the state as `inflateInit2_` leaves
  it. 24 fields are named, 23 with the value the C gives them and
  `length` with none; the rest is `state_rest`.
- **To ask:** read the 23 values against `inflateInit2_`,
  `inflateReset2`, `inflateReset` and `inflateResetKeep` in
  `inflate.c`, lines 100 to 220. The mode is 16180, which is `HEAD`.
- **It does not say that the rest is zero,** though `memset` made it
  so. The proof for stored blocks does not need it. A proof about the
  tables of codes will: that is the finding of
  [spikes/writtenentries](../writtenentries/README.md).

### `inflateInit2_`

`InitContracts.v`, line 466.

- **The caller gives** a stream whose two memory functions are null;
  `-w` for a `w` from 8 to 15; a version string that begins with the
  character 1; and the size of a stream.
- **It gets** 0 and a state, or -4, `Z_MEM_ERROR`, and none.
- **With 0:** the stream points at a state that is `state_made`, the
  stream's counts are 0, and the caller holds the token.
- **With -4:** the C leaves the stream's other fields as they were. The
  contract does not say so: it gives back `state`, the two counts and
  `data_type` with nothing said of what they hold. A caller that knew
  them no longer does. Found by the review of 2026-12-23.
- **Either way** the stream's memory functions are now zlib's own, and
  its message and `opaque` are null.
- **It asks less than `zlib.h` does.** `zlib.h` says `next_in`,
  `avail_in` and `opaque` must be set by the caller. On this path the
  code reads none of them as the caller left it: it sets `opaque` to
  null and reads that. The contract asks only that `opaque` and
  `next_in` can be written, and does not ask for `avail_in`. The
  client does as the contract allows and not as `zlib.h` asks: it sets
  `next_in` and `avail_in` after the call. So it is not a client to
  copy.
- **The two version strings.** The function compares the first
  character of the caller's string with that of its own, the global
  `___stringlit_1`. The contract asks for both strings. In the client
  they are one string, and the caller owns enough of it to hand it over
  twice.
- **What is not covered:** a caller's own memory functions; a stream
  with a zlib or gzip header; a wrong version or size; a null stream.

### `inflate`

`InitContracts.v`, line 568. It is the contract of
[spikes/storedblocks](../storedblocks/README.md), which is
proven, changed in two ways. **Both changes mean the proof of `inflate`
has to be made again.**

- **The mode may be `HEAD` or `TYPE`.** The proven contract asks for
  `TYPE`, and the first client set it by hand. `inflateInit2_` leaves
  `HEAD`. So the proven contract cannot be used after zlib's own init.
  For a raw stream `inflate` goes from `HEAD` to where it goes from
  `TYPE`, in one more round of its loop.
- **Two shares.** The contracts so far hold the stream and the state
  with one share. Here the stream is a variable of `main` and the state
  comes from `zcalloc`, and VST gives those different shares.
- **The rest is as it was.** Before: one stored block or more, none
  empty, the whole input and no more, room for all the data, no bits
  held, a window of size 0, `flush` is `Z_FINISH`.
  After: the whole stream is read, the data of all blocks is in the
  output, the mode is `DONE`, and the answer is 1.
- **To ask:** [Blocks.v](../storedblocks/Blocks.v), lines
  25 to 56, says what a stream of stored blocks is. Is that what
  RFC 1951 says, but for a block of no bytes, which it leaves out?
- **What a stream is here is the contract's own wording.** Nothing
  relates it to the project's specification.
- **The data are integers, and only what they are modulo 2^32 is
  used.** `stored_blocks` does not ask that each is a byte. A list
  with 4294967368 in it is taken, and stands for the byte 72. Where
  the contract is joined to the specification, in `spikes/specblocks`,
  bytes are asked for apart. Found by the review of 2026-12-23.

### `inflateEnd`

`InitContracts.v`, line 519.

- **Before:** the stream is in order, its function to free is zlib's
  own, the state has no window, and the caller holds the whole state
  and its token.
- **After:** the answer is 0, the stream's pointer to the state is
  null, and the state and its token are gone.
- **What is not covered:** a state with a window. `inflate` makes none
  on the stored-block path with `Z_FINISH`.

### `main`

`InitClient.v`, line 44. It returns 1 or -4. The contract does not say
which when: a program that always returned -4 would meet it. In the C,
-4 is what `zcalloc` answering null leads to. Nothing is said of what is
left in memory, so it does not show that nothing leaks.

## Level 3: the steps inside init

`InitContracts.v`, lines 185 to 443.

| Contract | In one sentence |
|---|---|
| `inflateStateCheck` | The proven one, with two shares. A stream in order gets 0 |
| `inflateResetKeep` | For a raw stream: sets the stream's counts and 14 fields of the state |
| `inflateReset` | For a raw stream whose window size is not changed: 4 more fields, then the one above |
| `inflateReset2` | Asked for a raw stream, with no window yet: 4 more fields, then the one above |

Each is long because it lists every field once before and once after.
A field with `field_at_` before and a value after is one the function
sets.

## What drafting found

- **The proven contract for `inflate` does not fit zlib's own init.**
  It asks for mode `TYPE` and init leaves `HEAD`. The first client hid
  this by setting the mode by hand.
- **The proven contracts tie the stream and the state to one share.**
  That holds only when both are variables of one function, as in the
  first client.
- **The transformations apply to the new client as they did to the
  first.** Its `inflate` is zlib's, term for term, and the removal of
  jumps and the split of copies give the function the contracts are
  about. Computed.

## What was checked, and what was not

- **Checked by Rocq:** that every statement is well formed; that the
  state has those 37 fields and those three gaps; that the new client's
  `inflate` is zlib's; and that the two transformations give
  `split_prog` for it. All but the first are computed, and
  `AxiomAudit.v` prints what they rest on.
- **Checked by running:** the client, built by gcc, returns 1.
- **Checked by reading, by the one who wrote them:** each contract
  against the C, line by line.
- **Not checked:** that any contract can be proven. That the pieces of
  `state_made` add up to the state: the fields and gaps are computed,
  and the lemma that joins them is not written. (Since then: it is
  written and proven, `state_whole` of `StateWhole.v`.) That the
  hypothesis about outside functions can be met for some token. (Since
  then: for
  `zcalloc` and `zcfree` it can, by a model of the two. See
  [spikes/outsidealloc](../outsidealloc/README.md). For `memcpy` and
  `memset` it is not shown.)

## What the proofs would take, riskiest first

1. **`inflate` again, from `HEAD` and with two shares.** The proof by
   pieces of [spikes/pieces](../pieces/README.md) has one
   invariant with five places. It needs a sixth. This is the least
   clear step.
2. **`inflateInit2_`,** where VST meets the 7176 bytes again: `memset`
   gives them as bytes, and 24 fields are carved out.
3. **The three reset functions and `inflateEnd`.**
4. **`main`, the whole program, and the statement.**

## What was put to the owner

The seven points as the guide had them. The owner's answer is at the
top.

1. **The reading itself:** levels 1 and 2 above.
2. **Whose memory functions.** The drafts are for zlib's own, assumed.
   The other way is a client that brings its own, which could be
   proven and is less like real use.
3. **The token.** It is a parameter of the statement. VST has one of
   its own for `malloc`, which is declared with no definition and would
   be an axiom here. The list of allowed axioms is not changed by these
   drafts.
4. **How much `state_made` says.** It gives the 23 values init sets. It
   does not say that the rest is zero.
5. **Whether `inflateEnd` is in.** Without it there are two contracts
   fewer, `inflateEnd` and `zcfree`, and the client leaks its state.
6. **Whether the first client stays** once this one closes. It is
   smaller and is proven. Its contract for `inflate` is the one this
   draft replaces. **Open.** (Decided on 2026-12-25: it stays, and is
   no longer checked.)
7. **"Does not get stuck",** as before: whether that is the statement
   wanted. **Open.** (Decided on 2026-12-25: enough for Milestone 3,
   and not for the eventual claim.)

## Limits

- **The statement is that the program does not get stuck.** That
  `main` returns 1 or -4, that the two bytes are written, and that the
  state is given back are in VST's postconditions. The statement about
  executions carries none of them.
- **The contract for `main` says nothing of what is left in memory.**
  A client that never calls `inflateEnd` passes as well.
- **No one but their author has read the proofs,** and the owner has
  not read the lemma about the state, nor the statement of
  `client_never_goes_wrong` as it is proven.
- **Thirteen files are copies** of those of `spikes/pieces` with one
  change. The contract of that spike is a case of the one proven here,
  with one share for both and the mode `TYPE`; it is not derived from
  it, and both proofs are checked. (Since then, on 2026-12-23: that
  it is a case is proven, `old_from_new` in `OldContract.v`. The
  other way round was tried and fails, as it should. The older proof
  is not replaced by this: it is for a list of contracts in which
  `inflateStateCheck` has one share.)
- **It makes the full check longer:** this spike takes 17 minutes on
  the laptop, where the drafts took a quarter of a minute.
- **One client, one path through each function:** a raw stream, zlib's
  own memory functions, no window, stored blocks only.
- **Four contracts are assumed,** where the first pass assumed one.
- **The statement would say that the program does not get stuck,** and
  no more.
- **One file, not a linked program.** `zcalloc` and `zcfree` are
  outside functions here, and are zlib's own code in `zutil.c`.
- **One target and one configuration.** The three gaps in the state are
  those of this target.

## Building

```
make -C spikes/initclient
```

It needs the pinned toolchain, including VST, and the patched zlib
tree. It builds `proofs/lib` first, and what it depends on. It builds `spikes/pieces` first. Its own files take
about 17 minutes, and the largest check holds 2.9 GB: `MainProof.v`.
The build prints what each check cost.
