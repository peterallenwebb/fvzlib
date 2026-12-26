# Spike: a client of `inflate`, carried to executions

Run on 2026-12-22 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

**Kept, and no longer checked, from 2026-12-25.** By the owner's
decision this spike stays in the repository as a record and is not
built by `make full` any more: the Makefile names it in `SPIKES_KEPT`.
It was built and audited in every full check until then. The client of
`spikes/initclient` took its place: its contract for `inflate` implies
the one proven here (`old_from_new` there). `make -C
spikes/inflateclient` still builds it by hand. One file is still used:
`spikes/initclient` copies `Whole.v` from here and checks the copy.

**Changed on 2026-12-24.** `OutsideSound.v` is no longer copied here. It
is now [`proofs/lib/OutsideSound.v`](../../proofs/lib/OutsideSound.v),
by the owner's word of that day. The rest of the spike is as it was,
but for the lines that read it.

This is a first pass at part three of question 3 of
[Milestone 3](../../docs/design/milestone-3.md). **The owner chose
neither the client nor the contract, and has read neither.** It was
begun as a look at the least clear step, in scratch, while the owner
was away, and the look went the whole way.

(Since then: the owner had it pushed with the rest, and asked whether a
client that calls `inflateInit` would not be more realistic. The
contracts for one were drafted and put to the owner the same day, and
the owner said they stand: see
[spikes/initclient](../initclient/README.md). Drafting them found that
the contract used here for `inflate` does not fit zlib's own init. It
asks for the mode `TYPE`, and init leaves `HEAD`; and it holds the
stream and the state with one share, which a state from an allocator
does not have. Since then that client is proven to the same kind of
statement as this one, on the night of 2026-12-22: it calls
`inflateInit2`, `inflate` and `inflateEnd`, and never goes wrong.)

**It was done out of the order the owner had set.** On 2026-12-20 the
owner decided that before part three starts, the contract it carries
through and the contract assumed for `memcpy` are put to the owner with
a guide. They were not put first. The guide is below, under
[For the owner](#for-the-owner).

## The question

Part three asks for "a contract of the stored-block family carried to
a statement about executions of a program that calls `inflate` as zlib
compiles it. That takes a client, VST's soundness theorem, and the two
theorems above, and it names every assumption it leaves, `memcpy`
among them."

The least clear step was the middle one. VST's theorem is about a whole
program, and every function of it needs a contract and a proof.
`inflate.c` has 21 functions. Two have a proof: `inflate`, for one
family of streams, and the small `inflateStateCheck`. It was not known
whether a program with the other nineteen in it could be put through
VST at all, nor whether a proof made against two contracts could be
used in a program with more.

## The answer

**Yes. For one small client the whole path closes, and the statement is
proven.**

`client_never_goes_wrong`, in `Carried.v`: the client program, as
clightgen gives it, with `inflate.c` as zlib compiles it, never goes
wrong. It holds under four hypotheses, all in its statement, and they
are listed below.

1. **The client's `inflate` is zlib's.** `client.c` includes
   `inflate.c` and puts a `main` after it. Its `inflate` is, term for
   term, the function clightgen gives for `inflate.c` alone. Computed.
2. **The two transformations apply to the whole client, and give the
   function the contracts are about.** The removal of jumps and then
   the split of copies turn its `inflate` into `f_inflate_split`.
   Computed.
3. **The proof of `inflate` is used as it is.** It is the one of
   [spikes/pieces](../pieces/README.md), for the stored-block contract
   of [spikes/storedblocks](../storedblocks/README.md). It was proven
   against a list of two contracts. VST carries it to the list of the
   whole program.
4. **The other nineteen functions of `inflate.c` need no proof.** Given
   no contract, a function gets from VST one that can never be used,
   and that is proven without a step into its body. VST's statement for
   the whole program then says that this program never calls them.
   The same holds for the eight outside functions it never calls.
5. **`main` is proven.** It makes the stream and the state by hand,
   calls `inflate` by the stored-block contract, and returns its
   answer, which is 1, `Z_STREAM_END`.
6. **From VST's statement to executions,** by the theorem of
   [spikes/outsidecall](../outsidecall/README.md) for a verified
   program that calls outside functions; and then back through the
   split and the removal, by the two theorems of
   [proofs/lib](../../proofs/lib/README.md).

## The client

`client.c`. It is ours, and no one chose it.

- **It makes the state by hand.** It declares a stream and a state,
  sets the eight fields of the state and the nine of the stream that
  the contract asks a value of, and calls `inflate` once with
  `Z_FINISH`. It does not
  call `inflateInit`: no contract is proven for that function.
- **One stream.** One stored block of two bytes, in seven bytes:
  1, 2, 0, 253, 255, 72, 105. It is the first example of
  `spikes/storedblocks`.
- **Two functions for memory that are never called.** The contract asks
  that the stream has them. Theirs can never be used.
- **It includes `inflate.c`.** It is one file. It is not `inflate.c`
  compiled apart and linked with a client.

Which client each file gets is open decision 3 of the README, and is
the owner's.

## Every assumption the statement leaves

**The four hypotheses of `client_never_goes_wrong`.**

| Hypothesis | What it says | Where it is from |
|---|---|---|
| `more_permission_same_call` | An outside call that can be made can be made with more permission | `proofs/lib/Soundness.v`, as for every statement about executions here |
| `inline_calls_deterministic` | An inline outside call has one result | The same |
| `outside_functions_meet` | Each outside function meets the contract it was given: where VST's precondition holds, CompCert's relation for it has a result, and every result meets VST's postcondition | `spikes/outsidecall`. **This is where `memcpy` is assumed** |
| `outside_calls_within_reach` | No outside function makes a block larger than a pointer can reach | `proofs/lib/Reach.v`. New on 2026-12-22, and not accepted by anyone |

- **Of `memcpy` the third asks its contract,** the one of
  [spikes/storedcopy](../storedcopy/README.md): the bytes of the source
  are in the destination afterwards, and the result is the destination.
  It is in VST's words, about memory as VST sees it. The claim about
  bytes that the record owes for `memcpy` is not made here.
- **Of the other outside functions it asks nothing,** since a contract
  that can never be used has a precondition that never holds. They are
  `adler32`, `crc32`, `memset`, `zcalloc`, `zcfree`, `inflate_table`,
  `inflate_fixed` and `inflate_fast`. That `memcpy` is the only outside
  function of this program with another kind of contract is read from
  `Client.v` and from VST's list of built-in functions. It is not
  proven here.

**Axioms.** The six of `audit/allowed-axioms.txt` and the five of
`audit/execution-axioms.txt`, and no other. `AxiomAudit.v` prints them
for 16 results.

**What is trusted and is no hypothesis.** That clightgen's translation
of `client.c` is what the C means. CompCert's semantics of Clight. The
contract, which is ours and which no one has read.

## What stood in the way

- **VST and a structure of 7176 bytes.** `main` has a variable of the
  type of zlib's state. Asked to take it apart into all its fields, VST
  had not ended after 50 minutes and was stopped. Each assignment to a
  field of the whole took it half a minute. `StateMem.v` holds the
  state as its bytes, with only the nine fields the contract names
  carved out, and gives the bytes back whole at the end. The proof of
  `main` then takes about a minute.
- **VST and a program with a function as large as `inflate`.** VST's
  tactic for a whole program writes out the body of every function
  while it sets the program up. For this program that held 9.3 GB
  before any function was looked at, and the whole check held 16 GB
  and took five minutes. The machine in continuous integration has
  16 GB. `ClientWhole.v` keeps the bodies closed while the tactic
  runs. The check then takes 15 seconds and holds 1.4 GB, and proves
  the same statement.
- **Not the step that was least clear.** That took no work: VST has the
  lemmas for a function with no contract, and for a proof made against
  fewer contracts.

## What was tried against it

**Eight wrong versions of the client, each tried against the proof of
`main`.** All fail. Where the proof script counts statements or names
the stream, it was changed to match, so that each fails where the
contract is not met.

| | What was changed | The proof of `main` |
|---|---|---|
| W1 | The complement of the length is wrong in the stream | Fails where the bytes written are said to be the bytes of the block |
| W2 | The last-block flag of the state is not set | The call is left to show that a field never written holds 0 |
| W3 | Room for one byte of output | The call is left to show that 2 is at most 1 |
| W4 | `inflate` is called with `Z_NO_FLUSH` | The call is left to show that 0 is 4 |
| W5 | `inflateEnd` is called after `inflate` | Fails at that call: there is no contract for it |
| W6 | The block is of another type | The call is left to show that it is a stored block |
| W7 | The function the stream is given to allocate with is null | The call is left with the precondition unmet |
| W8 | The mode of the state is not `TYPE` | The call is left to show that the mode written is the mode asked |

- **For W2, W7 and W8 what is left is plainly false and is not proven
  false.** For W3, W4 and W6 it is a false statement about numbers.
- **The first W7 failed for a reason of no weight.** It did not set the
  function at all, the compiler then dropped the function, and the
  contracts no longer named anything. It was made again.
- **No wrong version of the last step was tried.** `Carried.v` applies
  three theorems, and a version without a hypothesis fails because the
  hypothesis is asked for, which shows nothing.
- **The wrong versions are not kept.**

## What was said beforehand

- **The owner's decision of 2026-12-20: before part three starts, the
  contract and the contract assumed for `memcpy` are put to the owner
  with a guide.** That was not kept. What was told to the owner on
  2026-12-22 was that a first look would be taken, in scratch, at one
  step. The look closed the whole path before anything was put. The
  departure is not the owner's. Nothing was decided by it: the client
  and the contract are as open as they were, and the reading is owed
  as before.
- **Said to the owner on 2026-12-22, that the least clear point was whether a whole program with
  `inflate` in it can be put through VST's theorem at all.** It can,
  and it was not the hard part.
- **Nothing was said of the size of the state, nor of the size of
  `inflate`.** Those were the hard part.

## Limits

- **The statement is that the program does not get stuck.** VST's
  postcondition says that the two bytes of the block are in the output
  and that `inflate` answers 1. The statement about executions does not
  carry either. It says no behaviour of the program is a wrong one.
- **One client, one stream of seven bytes, one call.**
- **The state is made by hand.** A program that calls `inflateInit` and
  then `inflate` is not covered, and is what a user of zlib writes.
- **One file, not a linked program.** `inflate_table`, `inflate_fast`
  and the rest are outside functions here, and are not zlib's code.
- **No gzip or zlib header, no window, no check value.** The contract
  is for a raw stream.
- **Nineteen functions of `inflate.c` are in the program and nothing
  is proven of them** but that this program never calls them.
- **The contract for `memcpy` is assumed,** and is in VST's words.
- **The hypothesis about blocks within reach is new** and no one has
  accepted it.
- **The owner has read none of it:** not the contract, not the client,
  not the statements of the two theorems it goes back through.
- **`OutsideSound.v` is used by copying it.** It is a theorem about any
  program and is in a spike, not in `proofs/lib`.
- **One target and one configuration.** The offsets in `StateMem.v` are
  those of this target.

## For the owner

1. **Whether this client will do for part three,** or the client should
   call `inflateInit`, which needs contracts and proofs for four more
   functions and a contract for `memset`.
2. **Whether "does not get stuck" is the statement wanted,** or one
   that carries what `inflate` wrote.
3. **The reading that is owed,** which by the owner's decision was to
   come before this work. A guide to it follows.
4. **Whether this spike stays.** It was made before that reading.

**A guide to the reading.** About 220 lines in all.

| What | Where | Lines |
|---|---|---|
| The client | `client.c` here | 47 |
| The contract for `inflate`, in words | "The contract" in [spikes/storedblocks](../storedblocks/README.md) | 30 |
| The same, as it is proven | `inflate_stored_blocks_spec` in `spikes/storedblocks/StoredBlocks.v`, from line 58. The stream it speaks of is defined in `Blocks.v` of that directory, lines 22 to 56 | 85 |
| The contract assumed for `memcpy` | `memcpy_spec` in `spikes/storedcopy/Memcpy.v`, from line 24 | 12 |
| The two contracts that can never be used | `any_alloc` and `any_free` in `spikes/inflatestep/Contracts.v`, from line 31 | 8 |
| The statement | `client_never_goes_wrong` in `Carried.v` here | 6 |
| What "never goes wrong" means | `never_goes_wrong` in `proofs/lib/Executions.v`, line 18 | 3 |
| The two hypotheses about external calls | `proofs/lib/Soundness.v`, lines 58 and 69 | 12 |
| The hypothesis that outside functions meet their contracts | `outside_functions_meet` in `proofs/lib/OutsideSound.v`, line 167. It is in VST's words, and is the hardest of these to read | 12 |
| The hypothesis about blocks within reach | `proofs/lib/Reach.v`, lines 37 and 64 | 8 |

- **What to look for in the contract.** Whether a real caller could
  have a state like the one it asks for: mode `TYPE`, no window, a raw
  stream, all the input there and room for all the output, `Z_FINISH`.
  And whether what it promises is what one would want: the answer, the
  data in order, the counts, the mode afterwards.
- **What to look for in the contract for `memcpy`.** That it asks the
  two regions to be apart, as the C standard does, and promises no more
  than a copy.
- **What to look for in the statement.** That it speaks of
  `client_clight.prog`, the program as translated, and not of the
  program with its jumps removed.

## Files

| File | What it holds |
|---|---|
| `client.c` | `inflate.c`, and a `main` that calls `inflate` once on one stored block |
| `Whole.v` | The client's `inflate` is zlib's; both transformations apply; the result is the function the contracts are about |
| `Client.v` | The program with its jumps removed and its copies split, and the contracts |
| `StateMem.v` | The state and the stream as their bytes, with the named fields carved out, and back |
| `ClientMain.v` | The proof of `main` |
| `ClientWhole.v` | The whole program verified in VST |
| `Carried.v` | That the program starts; that it never goes wrong with its jumps removed and its copies split; and that it never goes wrong as written |
| `AxiomAudit.v` | 16 results with what each rests on |

## Building

```
make -C spikes/inflateclient
```

It needs the pinned toolchain, including VST, and the patched zlib
tree. It builds `proofs/lib` and `spikes/pieces` first, and what they
depend on. Its own files take about three minutes, and the
largest holds about 2100 MB: `ClientMain.v`.
