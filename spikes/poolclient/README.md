# Spike: a client of zlib over an allocator that is part of the program

Run on 2026-12-24 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

Built by the owner's decisions of 2026-12-24, which are at the end.
**It is a harness for proofs about CompCert's reading of one program.
It is not ISO C, and it is outside what this project claims of ISO C:**
see [Not ISO C](#not-iso-c).

## The question

The client of [spikes/initclient](../initclient/README.md) never goes
wrong if `zcalloc` and `zcfree` meet two assumed contracts. The review
of the spikes' contracts found what those two leave open.

- **Nothing ties the token to a live block.** With a token that holds
  nothing, the contract of `zcfree` allows what C forbids.
- **In bytes, the hypothesis asks for CompCert's own allocator
  exactly,** which no real allocator is shown to be.

**Can a client of zlib be carried to executions with nothing assumed of
an allocator?**

## The answer

**Yes, for one program, by making the allocator part of it.**

- **The program** is zlib's `inflate.c` and `zutil.c` as zlib ships
  them, a pool of ours, and a `main`. zlib's `zcalloc` and `zcfree` call
  `malloc` and `free`, and the program defines those two itself, as
  calls of the pool. No line of zlib is changed and nothing is renamed.
- **`main`** inflates one stored block of two bytes and hands the
  answer, the output and its length to `report`, a function outside the
  program. If `inflateInit2` cannot get memory it hands `report` that
  answer and a length of 0.
- **Three outside functions are left, and each is assumed of the bytes
  of memory alone:** `memcpy`, `memset` and `report`. None is an
  allocator.

**1. The client as clightgen gives it never goes wrong.**
`client_declared`, in `RDeclared.v`:

```
more_permission_same_call ->
builtins_one_result client_builtins ->
builtins_within_reach client_builtins ->
ClientBytes.behaves_as memcpy_ef model_memcpy ->
ClientBytes.behaves_as memset_ef model_memset ->
ClientBytes.behaves_as report_ef model_report ->
never_goes_wrong prog_clight.prog
```

**2. What it hands to `report`.** `client_reports_the_output`, in
`RFits.v`:

```
more_permission_same_call ->
builtins_one_result client_builtins ->
ClientBytes.behaves_as memcpy_ef model_memcpy ->
ClientBytes.behaves_as memset_ef model_memset ->
ClientBytes.behaves_as report_ef model_report ->
forall s, reachable split_prog s ->
forall targs tres cc args k m,
  s = Callstate (External report_ef targs tres cc) args k m ->
  exists b ofs bo,
    args = [Vint (Int.repr 1); Vptr b ofs; Vlong (Int64.repr 2)] /\
    Mem.loadbytes m b (Ptrofs.unsigned ofs) 2
    = Some [Byte (Byte.repr 72); Byte (Byte.repr 105)] /\
    Genv.find_symbol (Genv.globalenv split_prog) prog_clight._pool_out
    = Some bo /\
    Mem.load Mint32 m bo 0 = Some (Vint Int.zero)
```

In every execution of the program with its jumps removed and its copies
split, at every call of `report`:

- **the answer is 1,** which is `Z_STREAM_END`;
- **the length is 2, and CompCert's memory holds the bytes 72 and 105
  at the pointer,** the data of the stored block;
- **the pool's own count of blocks out, the variable `pool_out` of the
  program, holds 0 in CompCert's memory.**

The conclusion has nothing of VST in it.

## Every assumption the two statements leave

- **`more_permission_same_call`.** VST's own hypothesis. It cannot be
  shown to hold, and every statement about executions in this project
  rests on it.
- **`builtins_one_result client_builtins`.** Each of the thirty-six
  builtins the program declares has one result for a call. They are the
  thirty-six clightgen declares in every program, the same as the
  client of `spikes/initclient` has: computed.
- **`builtins_within_reach client_builtins`.** The same thirty-six
  keep memory within the reach of a pointer. The first statement needs
  it and the second does not.
- **`memcpy` and `memset` do with the bytes of memory what their models
  do.** The models are those of
  [spikes/outsidebytes](../outsidebytes/README.md).
- **`report` changes no memory.** `model_report`, in `RCanHold.v`.
  Nothing is assumed of what it answers or emits.
- **The axioms:** the six of `audit/allowed-axioms.txt` and the five of
  `audit/execution-axioms.txt`, by the tree's audit.

**The three hypotheses about bytes can hold together.**
`a_semantics_exists`, in `RWitness.v`: there is a relation for each
outside function with CompCert's ten properties, each keeping memory
within reach and each with one result for a call, of which all three
hold. That the hypotheses about the builtins can hold is not shown.

**What is not assumed.** Nothing about `zcalloc`, `zcfree`, `malloc` or
`free`. No token is a variable of a statement. CompCert's own builtins
for `malloc` and `free` are not in the program: computed
(`no_alloc_builtin`).

## The client

[`client.c`](client.c):

```c
#include "inflate.c"
#include "poolstd.h"
#include "zutil.c"

extern void report(int status, const unsigned char *p, unsigned long n);

int main(void) {
    unsigned char in[7];
    unsigned char out[2];
    z_stream strm;
    int ret;

    in[0] = 1; in[1] = 2; in[2] = 0; in[3] = 253; in[4] = 255;
    in[5] = 72; in[6] = 105;

    strm.zalloc = Z_NULL;
    strm.zfree = Z_NULL;
    strm.opaque = Z_NULL;
    strm.next_in = in;
    strm.avail_in = 7;
    ret = inflateInit2(&strm, -15);
    if (ret != Z_OK) {
        report(ret, out, 0);
        return ret;
    }
    strm.next_out = out;
    strm.avail_out = 2;
    ret = inflate(&strm, Z_FINISH);
    inflateEnd(&strm);
    report(ret, out, 2);
    return ret;
}
```

It differs from the client of `spikes/initclient` in four ways.

- **`zutil.c` and the pool are in the program.**
- **`next_in` and `avail_in` are set before `inflateInit2`,** as
  `zlib.h` asks. That was issue K-3 of the review.
- **It calls `report`** on both paths.
- **It leaves `zalloc` and `zfree` null,** as the other does, so zlib
  puts its own `zcalloc` and `zcfree` in the stream.

## The interface for allocators

[`AllocAPI.v`](AllocAPI.v). One interface, for any allocator. Nothing in
it depends on a program.

- **`mgr gv k`** is the allocator's own memory when `k` blocks are out.
- **`tok gv p n`** is what a caller holds beside a block of `n` bytes
  at `p`: its right to give the block back.
- **`refuses k n`** says when a request for `n` bytes, with `k` blocks
  out, may be answered null.

The contract to allocate takes `mgr` at `k`. It gives back either null,
with `mgr` at `k` and the fact that the allocator may refuse, or a
block with its token and `mgr` at `k + 1`. The contract to free takes
`mgr` at `k`, a block and its token, and gives back `mgr` at `k - 1`.

**The owner adopted it provisionally on 2026-12-24.** Three things it
does not do:

- **`opaque` is tied to nothing.** It is a parameter of both contracts
  and nothing says what it is to the allocator. An allocator that finds
  its memory through `opaque` cannot be described. A trial with two
  allocators chosen through `opaque`, with their calls interleaved, is
  asked for before the interface is fixed. It is not done.
- **It asks nothing of what the count means.** An allocator may have an
  `mgr` that does not depend on the count. `counts_held` is a property
  that ties the count to what is held. The pool has it. It is not part
  of the interface.
- **It keeps no record of what was asked.** See the next section.

A review of 2026-12-24 names three levels of what an allocator may
promise: allocation, which is this interface; a count that is of what
is out, which is `counts_held`; and a record of each allocation with
its size and its life, which nothing here has.

## The pool

[`pool.h`](pool.h): `NCELLS` cells of `CELLW` words of 8 bytes, and a
list of the cells given back. Every request gets a whole cell.
`pool_out` counts the blocks out. [`poolstd.h`](poolstd.h) puts it
beneath `malloc` and `free`. The design is that of the allocator in
"Verifiable C" (Software Foundations, volume 5); the code is ours.

**`make` builds 2 cells of 32768 bytes.** zlib's state is 7176 bytes
and a window is at most 32768.

What is proven of it, none of it assumed:

- **It meets the interface.** `body_my_alloc` and `body_my_free`, in
  `PoolContracts.v`. A request is refused only when every cell is out
  or it is larger than a cell.
- **A token is only of the start of a cell,** and a token with its
  block is one whole cell. No one holds two blocks with their tokens
  for one cell. `PoolFacts.v`.
- **The count is of what is held.** `out_at_least`, in `PoolCount.v`:
  whoever holds the pool at count `k` with some blocks and their tokens
  holds at most `k` of them. `none_out_none_held`: with the count at 0
  no block with its token is held.
- **With the count at 0 the pool owns the whole of its array again.**
  `none_out_whole_pool`. This is a statement in VST's logic. It is not
  carried to CompCert's memory: what is carried is that `pool_out`
  holds 0.
- **The pool's variables at the start of the program are the pool with
  none out,** and a pool that gave a block was not one that may refuse
  it. `PoolStart.v`.

**A token of the pool does not keep the size that was asked.** Found
and proven by the review of 2026-12-24. `repartition_cell`, in
`PoolExtent.v`: whoever holds a block of `n` bytes with its token can
hold instead a block of any `m` bytes up to a cell, with a token that
says `m`.

- **For the pool it is harmless.** It hands out whole cells, and this
  gives no one a second copy of one.
- **For proofs it matters.** A proof that reads the pool's definition
  could use the room a cell has beyond what was asked, and pass where
  it would fail over another allocator.
- **So the proofs of zlib's functions do not read it.** They are for
  any allocator of the interface: see the next section.

## zlib's functions, proven for any allocator

Four proofs know nothing of an allocator but the interface. None reads
the pool's definition.

- **`inflateInit2_`.** `body_init_any`, in `ZInitAny.v`, for any two
  allocators: the default, which is what `zcalloc` and `zcfree` are,
  and the caller's. One contract for both of the function's branches,
  `inflateInit2_keep_spec` in `ZBothKeep.v`. On -4 the stream's
  `state`, `total_in`, `total_out` and `data_type` hold what they held
  on entry.
- **`inflateEnd`.** `body_end_any`, in `ZEndAny.v`, against
  `inflateEnd_given_spec` in `ZClient.v`: a state the allocator gave,
  with no window.
- **zlib's `zcalloc` and `zcfree`.** `body_zcalloc_any` and
  `body_zcfree_any`, in `ZutilAny.v`: each meets the interface's
  contract for an allocator, given that `malloc` and `free` meet the
  contracts of `MallocStd.v` for the same one. The branch of `zcalloc`
  that calls `calloc` is shown not to be taken.

The contracts of `inflateStateCheck`, the three reset functions and
`inflate` are those of `spikes/initclient`, unchanged. The proof of
`inflate` is that spike's. The four proofs of the others are that
spike's word for word, on a list of their four contracts alone
(`ZResets.v`).

**Three contracts follow from the one `inflateInit2_` is proven
against,** so nothing that uses an older one changes:
`both_from_keep`, `given_from_both` and `tree_from_both`.

## The contracts of `report` and `main`

In `RStatement.v`. **These two were changed after the owner read the
guide to the draft,** to do what the owner decided on 2026-12-24: the
failure is reported too.

`may_refuse` says that the pool may refuse a block of the size of
zlib's state when none is out: it has no cell, or a cell is smaller
than the state.

**`report(status, p, n)`.** What the caller must have:

- `n` bytes at `p` that it may read, and the pool with **no block
  out**;
- and one of two things. The answer is 1, the bytes are 72 and 105,
  and the pool is not one that may refuse. Or the answer is -4, there
  are no bytes, and the pool is one that may refuse.

It gives back what it was given. Nothing is said of what it does with
the bytes.

**`main`.** It returns 1, and then the pool is not one that may
refuse; or -4, and then it is. It ends holding the pool with no block
out.

`report`'s contract has the outside world's state in it, which the
earlier spikes' contracts do not. `GhostNext.v`, `SplitNext.v` and
`AfterNext.v` are what the proof that the hypothesis about `report` can
hold needs for that. They are about any program.

## The whole program

`whole_verified`, in `RAssemble.v`: VST's statement for the client with
its jumps removed and its copies split, with no hypothesis.

- **The program has 31 functions.**
- **Fourteen are proven:** `inflateStateCheck`, the three reset
  functions, `inflateInit2_`, `inflate`, `inflateEnd`, zlib's `zcalloc`
  and `zcfree`, the pool's two, the program's `malloc` and `free`, and
  `main`.
- **Seventeen have a contract that can never be used.** Nothing is
  proven about them, and VST's statement says this program never calls
  them.
- **`memcpy`, `memset` and `report` are given their contracts with
  nothing proven of what they do.** That is where they are assumed.

**Two steps of VST's tactic are taken out.** In a program whose
functions are named `malloc` and `free`, two attempts that
`semax_func_cons` makes, and that cannot succeed here, do not fail in
reasonable time. With any other two names they fail at once. Why the
names matter was not found. `sfc` in `RAssemble.v` is VST's tactic
without them. What is proven is not changed.

The jumps and copies are as in `spikes/initclient`. The client's
`inflate` is the function clightgen gives for `inflate.c` alone, and
the two transformations give the function the contracts are about:
computed, in `ZWhole.v` and `ZClient.v`. The program has variables that
hold addresses, zlib's table of messages among them, and `StartAddr.v`
shows it has a memory to start in.

## When the pool cannot give the state

`make refused` builds the same files for a pool of 2 cells of 4096
bytes, which is smaller than zlib's state. `client_reports_no_memory`,
in `RRefused.v`: in every execution, at every call of `report`, the
answer is -4, which is `Z_MEM_ERROR`, the length is 0, and `pool_out`
holds 0.

- **No statement about executions here said before what happens when
  `inflateInit2_` cannot get memory.** The path was proven in VST's
  logic, in `spikes/initclient`.
- **It is by the same proofs.** No file differs but the one that says
  which of the two outcomes the pool's sizes leave.
- **It is not part of `make`,** and so not of `make full`: it builds
  nearly everything again for another program. It was run on
  2026-12-24.
- **Not done:** a pool that gives the state and refuses the window.
  This client asks for no window.

`make large` builds the same for 8 cells of 262144 bytes. It was run on
2026-12-24.

## What is and is not shown about leaks

The README's requirement is that no memory is leaked. A review of
2026-12-24 sets out four results, each stronger than the one before.

1. **Whenever `report` is called, the pool's count is 0.** Shown, of
   CompCert's memory: `pool_out` holds 0 there.
2. **Whenever `report` is called, every cell of the pool is the
   pool's.** Shown in VST's logic only (`none_out_whole_pool`, and the
   precondition of `report`). Not carried to CompCert's memory.
3. **Every execution that ends calls `report` once, after its last
   call of the allocator.** Not shown. Nothing here says that `report`
   is called.
4. **Every execution that ends, of the client as written, ends with no
   block out.** Not shown. VST's theorem asks nothing at a program's
   end that could say it.

**The owner takes the first as a step, and keeps the fourth as the
aim.**

## What was tried against it

- **A client that does not call `inflateEnd`.** `make leak` builds
  [`leak.c`](leak.c) with the client's contracts unchanged. The proof
  of `main`, word for word up to the call it no longer makes, then has
  to call `report` with one block out. VST's step for the call leaves
  to be proven that `main` holds the pool with none out, and the two
  tactics that settle such things fail on it (`WrongLeak.v`). That
  does not show that no proof exists; `none_out_none_held` is the
  reason none does. It was run on 2026-12-24.
- **Whether the hypotheses can hold.** See above.

## Not ISO C

Two things in the program are outside the C standard. The project's
principles name what ISO C guarantees, so this spike is not part of
what is claimed of ISO C until both are settled.

- **The program defines `malloc` and `free`.** The standard keeps those
  names for the library. CompCert translates the program all the same.
- **The pool's cells are an array of `long`, read and written through
  other types.** The standard's rule of effective types does not allow
  that. CompCert's semantics gives it a meaning, and the proofs are
  about that.

Another way to put the pool beneath zlib avoids the first: the caller
puts the pool's two functions in the stream. It was tried outside the
tree on 2026-12-24 and is kept as the alternative; it is not in this
spike. The contract for it is `inflateInit2_given_spec`, which follows
from the one proven.

## Limits

- **It is one program,** one stored block and two bytes.
- **It is about zlib over this pool.** zlib over the C library's
  allocator is still what `spikes/initclient` and `spikes/outsidebytes`
  say, with their hypotheses. That question is open.
- **The second statement is about the program with its jumps removed
  and its copies split.** The two theorems that carry "never goes
  wrong" to the program as written do not carry a statement about
  states.
- **Nothing says `report` is called,** or that the program ends.
- **The event `report` emits carries none of the bytes.** The relation
  shown for it emits the answer and the length. A statement about what
  is seen from outside, as `spikes/outsidereport` has for a small
  program, is not made here.
- **No one has read the contracts of `report` and `main` as they are
  now.** The owner read a guide to the draft before them, and took the
  others with qualifications.
- **`inflateInit2_given_spec` has no proof of zlib's function against
  it by a client that uses it.** It follows from the proven contract.
- **The hypotheses about the thirty-six builtins have no witness.**
- **Not part of `make`:** the pool that refuses, the large pool, and
  the wrong client.

## The owner's decisions of 2026-12-24

The owner read a guide to a draft of this client, had it reviewed, and
took the review's recommendations as final: "adopt their recommended
decisions as my final decisions."

1. **Which client:** this one, with its five proofs made.
2. **How `malloc` and `free` are supplied:** the program defines them,
   for the trial in CompCert. The form in which the caller gives the
   pool's functions is kept as the alternative.
3. **The contracts:** accepted with the qualifications in this file.
4. **The interface:** adopted provisionally, to be extended for
   `opaque`.
5. **The four fields on -4:** kept.
6. **No block out at `report`:** accepted as a step. No leak at the
   program's end stays the aim.
7. **The failure is reported too:** the answer, and a length of 0.
8. **The pool's sizes:** 2 cells of 32768 bytes, with the larger pool
   as a separate test.
9. **Where it lives:** here.

## Files

| File | What it holds |
|---|---|
| `client.c`, `pool.h`, `poolstd.h` | The program's own C. |
| `leak.c`, `WrongLeak.v` | The wrong client, and the proof that fails. |
| `AllocAPI.v` | The interface. |
| `Base.v` | The structures and variables of the client. |
| `PoolContracts.v`, `PoolFacts.v`, `PoolCount.v`, `PoolStart.v` | The pool: it meets the interface, and what its token and count mean. |
| `PoolExtent.v` | A token of the pool does not keep the size asked. |
| `MallocStd.v` | The interface under the shapes of `malloc` and `free`. |
| `StartAddr.v` | A program whose variables hold addresses has a memory to start in. |
| `ZWhole.v`, `ZClient.v` | The transformations on the client, and the program the proofs are about. |
| `ZBoth.v`, `ZBothKeep.v` | The contracts of `inflateInit2_`. |
| `ZResets.v`, `ZInitAny.v`, `ZEndAny.v`, `ZutilAny.v` | The proofs of zlib's functions. |
| `RStatement.v`, `RMain.v`, `RAssemble.v` | Every contract of the program, `main`, and the whole program in VST. |
| `IntLoaded.v`, `GhostNext.v`, `SplitNext.v`, `AfterNext.v` | Lemmas about any program. |
| `RCarried.v` | The statements with hypotheses in VST's words. |
| `RCanHold.v`, `RWitness.v` | The hypotheses about bytes can hold. |
| `RBytes.v`, `RDeclared.v` | The statements with hypotheses about bytes, and then about the declared builtins only. |
| `RFits.v`, `RRefused.v` | What is reported, for a pool that can hold the state and for one that cannot. |
| `AxiomAudit.v` | What each result rests on. |

## Building

```
make -C spikes/poolclient
```

It builds `spikes/outsidebytes` and all that reads first. `make refused`,
`make large` and `make leak` are run by hand.

**It makes the full check longer.** On 2026-12-24, on a laptop, its own
files took about 13 minutes and its axiom audit about 9. The audit
prints 157 results, and one that rests on the whole program's proof is
slow to print; no time was taken for each. The largest check holds 5.3 GB, `RMain.v`,
so the top `Makefile` names the spike in `SPIKE_HEAVY`.
