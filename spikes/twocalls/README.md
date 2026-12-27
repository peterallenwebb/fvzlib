# Spike: two calls of `inflate`

Run on 2026-12-26 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

Step 3 of [the design of Milestone 4](../../docs/design/milestone-4.md).
**The contract and the state it is written with are the assistant's.**
The collaborator reviewed them on 2026-12-26 and accepted the result,
with corrections that are made here: see
[what the review found](#what-the-review-of-2026-12-26-found). The
owner has not read them. The section "For the owner to read" says
where they are.

## The question

Every proof about `inflate` before this one is of a single call. A
caller of zlib gives the input in pieces, and `inflate` returns in the
middle of a stream and is called again. No proof had gone through a
call that leaves mid-stream and a second call that takes it up. The
design of Milestone 3 recorded that as a risk, and the design of
Milestone 4 put it before the model.

The design says what counts as success:

- the postcondition of the first call gives the precondition of the
  second;
- the second call has buffers of its own;
- the state inside is carried, and is not rebuilt from the input;
- the counters are right after each call.

It allowed three days.

## The answer

**Yes, for the first five bytes of a stored block, cut anywhere.**

1. **One predicate says what zlib holds between two calls.** `between`
   is a function of the bytes read so far and of nothing else: not of
   the buffer they came from, and not of how they were cut.
2. **One contract for `inflate` serves every call.** Before the call
   the state is `between` of the bytes read. After it the state is
   `between` of those bytes and the bytes just given. So what one call
   leaves is what the next call asks for.
3. **Two callers written in C are proven against that one contract.**
   One calls `inflate` twice. The second call has an input buffer and
   a room for output of its own, and the first input buffer is written
   over between the calls. The other calls it once for each byte,
   through a single buffer of one byte.
4. **The counters are in the contract.** After each call every byte
   given is counted as used, and `total_in` has moved by that many.
5. **However the five bytes are cut, the end is the same.** One call,
   two calls and a call a byte all end in `between` of all the bytes
   given, with the same count.
6. **Pristine zlib holds what `between` says.** A program runs zlib as
   it is built on all sixteen ways of cutting the five bytes, and
   compares the fields after each call: 92,160 calls, none differs.

It took one night, of the three days allowed.

**What it shows is that the state does not depend on the buffers.** It
is strongest for input: the first input buffer is written over before
the second call. For output it shows less. No call in this slice
writes a byte, so a second room for output shows that nothing of the
first room is kept in the state, and nothing about output carried from
one room to another. **Until the review of 2026-12-26 both calls had
the same room for output,** and this file said the second call had
buffers of its own. That was so of the input only.

## What was built

| File | Contents | Result |
|---|---|---|
| `Held.v` | `between`, and the numbers it is written with | Fifteen facts proven, on no axioms |
| `PieceSpec.v` | `inflate_piece_spec`, the contract | A definition |
| `PieceProof.v` | The proof that `inflate` meets it | Proven, in about seven minutes alone and eleven beside other proofs, holding 7.5 GB at most |
| `client.c` | `inflate.c` with two callers after it | 33 lines of its own |
| `Feed.v` | The caller of two calls | Proven, in 7 seconds |
| `FeedEach.v` | The caller of a call a byte, with a loop invariant | Proven, in 6 seconds |
| `wrong.py` | Seventeen wrong versions, each one change | All seventeen fail, each where it is expected to |
| `held.c` | zlib as built, compared with `between` | 92,160 calls, none differs; a planted difference is caught, and nothing else is reported |
| `AxiomAudit.v` | What the 27 results rest on | The three proofs of contracts and one rule used in them on the six allowed axioms, the other 23 on none |

The function is `f_inflate_split` of `spikes/structcopies`: `inflate`
as clightgen translates it, with its jumps removed and its structure
copies split. The rules, the tactics and the facts about bits of the
spikes before are used as they are.

## The state between calls

A stored block starts with five bytes: a header, a length of 16 bits,
and the complement of the length. `between` says what the stream and
its state hold when some of the five have been read and no call is
running.

| Bytes read | Mode | Last block | Bit buffer | Bits held | Stored length |
|---|---|---|---|---|---|
| None | TYPE | 0 | 0 | 0 | not said |
| The header | STORED | bit 0 of the header | 0 | 0 | not said |
| The header and 1 to 3 more | STORED | bit 0 of the header | those 1 to 3 bytes, least significant first | 8, 16 or 24 | not said |
| All five | COPY | bit 0 of the header | 0 | 0 | the length |

The other fields it names do not change with the bytes read:

- the stream and its state point at each other;
- the stream has its two functions for memory, of which nothing is
  said, so the contract can never be used to call them;
- `wrap` and `total` are whatever they were;
- there is no window: `wsize` is 0.

**Five bits of the header are passed over,** and `between` keeps
nothing of them. After the header alone the bit buffer is empty.

**What `between` does not hold** is the caller's side: the input and
output pointers, their counts, and `data_type`. The contract says
those.

## The contract

`inflate_piece_spec`, in `PieceSpec.v`.

**Before.**

- The state is `between` of the bytes `done`, which are none to four
  of the five.
- The caller gives the bytes `new`: at least one, and no more than are
  left of the five. They are in a buffer of exactly that size, which
  need only be readable.
- The first of the five is the header of a stored block: its bits 1
  and 2 are 0.
- If `done` and `new` together are all five, the length and its
  complement agree, and the length is not 0.
- There is room in the output for at least one byte.
- The argument `flush` is not `Z_FINISH` and not `Z_TREES`.

**After.**

- The function answers `Z_OK`.
- The state is `between` of `done ++ new`.
- `next_in` is past the bytes given, `avail_in` is 0, and `total_in`
  has moved by their number.
- The output pointer, its count and `total_out` are as they were.
- `data_type` is the bits held, and 64 more if the block is the last.
- The input buffer is given back as it was.

**Nothing in what the call asks for is about the buffer that `done`
came from.** The contract gives the call no permission to that buffer:
what the call needs of the bytes read is in `between`, which is about
the state. So the proof of the function cannot read the buffer, and
the caller is free to keep it, write over it or give it back. An
earlier text here said the caller "does not own" the buffer during the
call. That was wrong: the caller may well own it. What matters is that
the call is not given it.

**Of the output the contract keeps the pointer and the counts, and
nothing of what the room holds.** The room is given and given back
with nothing said of its bytes.

## The two callers

Both are in `client.c`, after `#include "inflate.c"`.

**`feed2`** takes two input buffers and a second room for output. It
gives `inflate` the first buffer, with the room the stream came with.
It returns if the answer is not `Z_OK`. It writes 0 over the first
byte of the first buffer, sets the stream's `next_in` and `avail_in`
to the second buffer and its `next_out` and `avail_out` to the second
room, calls `inflate` again, and returns its answer.

- Its contract: from `between` of `done`, with the two pieces `first`
  and `second` in the two buffers, it answers `Z_OK` and ends in
  `between` of `done ++ first ++ second`, with `total_in` moved by both
  lengths.
- The first buffer comes back with nothing said of what it holds.
- The first room for output comes back to the caller. It is never
  given to the second call.
- At the end the stream's `next_out` and `avail_out` are the second
  room's.
- Its proof calls the one contract twice. The second call is given
  `done ++ first` as the bytes read, `total_in` as the first call left
  it, and the second room.

**`feed_each`** takes the bytes in one array and a buffer of one byte.
For each byte it copies the byte into the buffer and calls `inflate`
with that one byte.

- Its contract: from `between` of `done`, with `bytes` in the array, it
  answers `Z_OK` and ends in `between` of `done ++ bytes`, with
  `total_in` moved by their number.
- Its loop has an invariant: after `i` bytes, the state is `between` of
  `done` and the first `i` of them, and `total_in` has moved by `i`.
- Every call's input is written over before the next call.

**The same end.** A single call with all the bytes, `feed2` with any
cut, and `feed_each` end in the same predicate of the same bytes, and
the same `total_in`. That is read off the three contracts. No theorem
states it.

## The proof of the contract

`PieceProof.v`, 623 lines.

**One statement is proven once and used twice.** `Round` says: from
the head of the loop of `inflate`, in the mode STORED, with any number
of the bytes given already pulled, the function reads the rest of the
bytes given and returns as the contract says.

- It is stated inside the proof, at the head of the loop. A tactic
  takes the state as it stands there and makes five of its values
  variables: the number of bytes pulled, the bit buffer, the bits
  held, the mode and the last-block flag.
- Its proof is that of [spikes/lengths](../lengths/README.md), with
  the loop of `NEEDBITS(32)` given an invariant that starts from any
  number of bytes. The loop is left in one of two ways: the bytes run
  out, and the function returns from the middle of the lengths; or all
  are held, the lengths are checked and stored, and the function
  returns from COPY.

**Then two cases.**

- **The header was read by an earlier call.** The state at the head of
  the loop is as `Round` asks, with no byte pulled.
- **It was not.** The loop is gone round once and the header is read,
  as in `spikes/lengths`. The state is then as `Round` asks, with one
  byte pulled, and five bits held that are dropped.

**Before the loop the two cases are one.** `inflate` takes the mode
TYPE on to TYPEDO before its loop and leaves any other mode. The proof
takes both branches of that test to one state, so the head of the loop
is reached once.

## Wrong versions

**Seventeen, each a small change to a file that is kept: one change,
or for `each-count` two that belong together. All fail.**
`wrong.py` makes each in a directory of its own, and requires it to
fail in the file, at the place and with the error named there. A
version that failed for another reason would be reported.

**Five wrong callers,** in every build:

| Version | The change | Where it fails |
|---|---|---|
| `old-history` | The second call is told that only `done` has been read | At the second call, which asks for `between` of the first bytes alone. The state is `between` of those and the first piece |
| `old-count` | The second call is told that `total_in` has not moved | At the second call. `total_in` has moved by the first piece |
| `old-room` | The second call is told that its room for output is the first call's | At the second call. The stream's `next_out` is the second room |
| `swapped` | `feed2`'s contract ends with the two pieces in the other order | At the end. The state is `between` of the pieces in the order given |
| `each-count` | `feed_each`'s invariant keeps a count that does not move | After a call, where the invariant has to hold again |

**Twelve wrong versions of the state and the contract,** by
`make wrong-piece`, which is not part of `make`: each takes up to
eleven minutes to fail, and six at once take about twenty.

| Version | The change | Where it fails |
|---|---|---|
| `hold` | `between` says the bit buffer is empty | At the return in the lengths. The bit buffer holds the bytes read |
| `bits` | `between` says no bits are held | At the return in the lengths. The count of bits held is not 0 |
| `mode` | `between` says the mode stays STORED after all five | At the return from COPY. The mode is COPY |
| `last` | `between` says the last-block flag is never set | At the return in the lengths. The flag is bit 0 of the header |
| `length` | `between` says the stored length is the complement | At the return from COPY. What is stored is the length |
| `count` | The bytes given are not counted as used | At the return in the lengths. `total_in` has moved |
| `agree` | The length and its complement need not agree | At the check of the length against its complement |
| `zero` | The length may be 0 | In COPY. With a length of 0 the function goes on to the next block |
| `none` | A call may give no byte, once the header has been read | Before the loop, at the test of the input pointer against null. With no byte, nothing shows that the pointer may be compared |
| `finish` | `flush` may be `Z_FINISH` | At the leave. With `Z_FINISH` the answer becomes `Z_BUF_ERROR` |
| `answer` | The answer is said to be `Z_BUF_ERROR` | At the return in the lengths. The answer is `Z_OK` |
| `header` | The byte asked to be a stored block's header is the second | At the switch on the block's kind. Nothing says what kind the first byte names |

They were run on 2026-12-26 and all twelve failed.

## zlib as it is built

`held.c`, by `make held`.

- A zlib stream is started with `inflateInit`, and its two header
  bytes are given in a call. That leaves the decoder at the start of a
  block, as `between` of no bytes has it.
- The five bytes are then given in each of the sixteen ways of cutting
  them. Each piece is in a buffer of exactly its size, which is freed
  as soon as the call returns.
- After each call the program compares the mode, the last-block flag,
  the bit buffer, the bits held, the stored length and the window size
  with `between`, and the answer, the pointers, the counters and
  `data_type` with the contract.
- It does so for all 64 headers of a stored block, six lengths, and
  the five values of `flush` that the contract allows and `zlib.h`
  names.

**92,160 calls, none differs.** After each call the output pointer is
also required to be where it was, which the review of 2026-12-26 asked
for.

**zlib itself is built with the address and undefined-behaviour
checkers,** from the pristine source unchanged, and the build stops if
`inflate.o`, `inffast.o` or `inftrees.o` does not hold both. Until the
review only `held.c` was built with them, and linked with a zlib that
had neither.

**Built with a difference planted on purpose, the program has to
report that difference and nothing else.** The Makefile requires that
it runs to its end with the answer 1, prints nothing on the error
stream, reports differences in `bits` and in `data_type` and in no
other field, and counts 122,880 of them in 92,160 calls. Until the
review, any failure of the planted program counted as a catch, a crash
or a report from a checker among them.

The formulas of `Held.v` are written again in C by hand. That the two
are the same is by reading.

## Limits

- **Five bytes of one kind of block.** The slice ends where the copy
  of the data begins. No call here writes output.
- **So the second room for output shows little.** It shows that the
  state between calls keeps nothing of the first room. Output written
  to one room and carried on in another is not here.
- **`between` does not say every field.** The stored length is not
  said before the fifth byte. That the window size is nought does not
  say the window pointer is null. Fields `between` does not name are
  not in the contract at all.
- **"A function of the bytes read" is of the fields `between` names,**
  for a fixed stream, state, pair of functions for memory, shares,
  `wrap` and `total`. `held.c` looks at some fields of zlib's state,
  and not at all of them.
- **The room for output comes back as room.** The caller can use it
  again. Nothing is promised of the bytes in it, before or after.
- **The counters are machine numbers.** `total_in` is said as the
  count before plus the bytes given, cut to 64 bits. To read it as
  that number, take it that the sum does not wrap.
- **The caller of a byte to each call makes at most five calls,**
  since no call may be given a byte past the five.
- **`flush` may be any value that fits an `int` but 4 and 6.** The two
  callers use `Z_NO_FLUSH`.
- **The window and its allocation are not reached,** since nothing is
  written. Those stay after the model, as the design says.
- **Before the header no bits are held.** That is so at the first
  block of a stream, and after a stored block. After a compressed
  block the next header may start in the middle of a byte, which this
  does not cover.
- **`flush` is not `Z_FINISH` and not `Z_TREES`.** With `Z_FINISH` the
  answer is `Z_BUF_ERROR`, and with `Z_TREES` the function leaves
  before COPY.
- **A length of 0 and a wrong complement are left out.** Each is
  another path. [spikes/badlengths](../badlengths/README.md) goes the
  second way in one call.
- **No call may be given a byte past the five,** and none may be given
  no byte.
- **The contract does not keep what the output holds,** as in the
  spikes before.
- **Nothing is proven of the two transformations here.** The contract
  is proven for `inflate` with its jumps removed and its structure
  copies split. The callers are proven against that contract. That
  `client.c` holds zlib's `inflate` is by computing.
- **The callers are proven function by function.** There is no `main`,
  no whole program, and no statement about executions.
- **Nothing is said of termination.**
- **`between` is not tied to a model.** The function of step 4 does not
  exist yet. What this gives it is the C side: for this slice, the
  state between calls is a function of the bytes read.
- **Nothing ties the calls to the obligations** of
  [spikes/streamobligations](../streamobligations/README.md). No call
  here is written as one of its calls with its answer.
- **`held.c` runs one configuration:** a zlib stream with the 32K
  window, at its first block. Raw streams start in another mode.
- **`held.c` is a test.** It shows that zlib as built does what the
  contract says on the runs tried, and that the contract's
  precondition is met by a real stream. It proves nothing.
- **The proofs print the places they reach,** 26 lines beginning
  "REACHED:". `wrong.py` reads them to see where a wrong version
  stopped.
- **The proof names temporaries by their numbers,** as before.
- **One target and one configuration.**
- **It adds to the full check:** about eleven minutes, and it is one
  more spike that holds much memory, so where memory is short it is
  built apart from the others.

## What was said beforehand

- **That it might take three days,** and that the work would stop if
  the mode and the held bits were not tied to a state by then. One
  night.
- **That the slice would be a header cut partway through its length
  or the length's complement.** It is that, and the header byte as
  well.
- **Nothing was said of where it would stop.** The first contract,
  for the four bytes of the lengths, went through in about half an
  hour. Widening it to the header took longer than the first proof,
  for one reason: the two ways into the loop had to be brought to one
  statement.
- **A guess that was wrong:** that sharing the round between the two
  cases would need the script written twice. Stating it once at the
  head of the loop served, and the proof takes no longer than before.

## What it means

- **The risk the design of Milestone 3 recorded is answered for this
  slice.** A proof can go through a call that leaves mid-stream and a
  second call that takes it up, with no new rule and no new axiom.
- **The shape that served:** a predicate over the bytes read, used as
  both the precondition and the postcondition of one contract. A
  caller's loop then has that predicate as its invariant.
- **It supports the hypothesis of step 1 on this slice.** That the
  place in the stream alone decides what follows is proven here for
  the C: two runs that have read the same bytes are in the same
  tracked state, whatever the calls. Tracked: what `between` says, for
  the same stream, the same functions for memory and the same `wrap`
  and `total`. It is not every field of zlib's state.
- **What it asks of the model.** The state of the function of step 4
  has to say at least what `between` says: the mode, the last-block
  flag, the bits held and their number, and the stored length.
- **What has not been met:** a second call that writes output, and so
  the window; a pause inside a compressed block, where the bits held
  are not whole bytes; and a pause with output pending and no input.
- **No decision is made here.**

## For the owner to read

Four pieces of text are new and are the assistant's.

1. **`between`,** in `Held.v`: lines 19 to 79, from "Numbers" to the end
   of its definition. The table above is that text in words.
2. **`inflate_piece_spec`,** in `PieceSpec.v`: lines 27 to 71. The
   section "The contract" above is that text in words.
3. **The two callers,** at the end of `client.c`: 33 lines of C.
4. **Their contracts,** `feed2_spec` in `Feed.v`, lines 39 to 96, and
   `feed_each_spec` in `FeedEach.v`, lines 18 to 62.

Questions for the owner:

1. **Is this slice enough for the second exit criterion of the
   milestone,** "the two-call proof of step 3 is done"? The assistant
   recommends yes. The next pauses worth a proof are those the model
   needs first, and they are not known until the function is written.
   **Answered on 2026-12-26:** the owner took the collaborator's
   answer, that it is, for this slice of input.
2. **Should the spike be read by the collaborator before it is
   merged?** The collaborator has, on 2026-12-26: see below.

## What the review of 2026-12-26 found

The collaborator's review of the branch is
[docs/reviews/milestone-4-branch-review.md](../../docs/reviews/milestone-4-branch-review.md),
and what was done with each finding is in
[the response](../../docs/reviews/milestone-4-branch-review-response.md).
It read `between`, the contract, both callers and their contracts, and
**accepted the result for input.** Of this spike it found:

| Finding | What was done |
|---|---|
| Both calls of `feed2` had the same room for output, so "the second call has buffers of its own" was so of the input only | `feed2` now gives the second call a second room, and is proven so. A wrong caller that tells the second call it has the first room fails. What that shows, with nothing written, is said above |
| The explanation of why the function cannot read the earlier buffer was wrong | Corrected, under "The contract" |
| "The same state" said too much | Now "the same tracked state", with what `between` leaves unsaid in the limits |
| The planted comparison counted any failure as a catch, and `held.c` did not check the output pointer | The planted program has to report what was planted and nothing else. `held.c` checks `next_out` |

The review did not run the twelve wrong versions of the state and the
contract.

## What the review of the open questions said

Later on 2026-12-26 the collaborator read `between`, the contract and
both callers again, to answer whether the contract is ready for the
owner's reading:
[docs/reviews/milestone-4-open-questions-review.md](../../docs/reviews/milestone-4-open-questions-review.md).
The owner took its answers as the owner's own.

- **The contract is accepted for this slice,** and the second exit
  criterion of the milestone stays met. The review found no state
  missing that the next call needs.
- **"The first postcondition gives the second precondition" has a
  qualification.** The caller gives the next buffers, sets the pointer
  and the count again, and gives the facts about the next piece. The
  state is what is carried.
- **Three things are to be said wherever the result is quoted,** and
  the limits above now say each: which fields are tied to the bytes
  read; that the room comes back as room and the counters are machine
  numbers; and that "a call for each byte" is at most five calls, in
  proofs of functions with no whole program and nothing about a loop
  ending.
- **The head of the `Makefile` said four wrong callers.** There are
  five. Corrected.

The review compiled the two proofs of the callers against the built
proof of the contract, and ran the comparison with pristine zlib. It
did not build the proof of the contract again, or run the twelve wrong
versions.

## Files

| File | Contents |
|---|---|
| `Held.v` | `between` and the facts about its numbers |
| `PieceSpec.v` | The contract |
| `PieceProof.v` | `Round`, the two cases, and `body_inflate_piece` |
| `client.c` | `inflate.c`, `feed2` and `feed_each` |
| `Feed.v` | That the client's `inflate` is zlib's, `feed2_spec` and `body_feed2` |
| `FeedEach.v` | `feed_each_spec` and `body_feed_each` |
| `wrong.py` | The seventeen wrong versions |
| `held.c` | The comparison with pristine zlib |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/lengths`, then these files; checks the wrong callers and the axioms; runs `held.c` |

## Building

`make check` and `make differential` at the top of the repository
first, for the patched zlib tree and for pristine zlib. Then, in the
toolchain container:

```bash
tools/in-container.sh make -C spikes/twocalls
```

It builds `spikes/lengths` first, and what that depends on. `make full`
builds each spike once: there this one takes about eleven minutes.

The twelve wrong versions of the state and the contract:

```bash
tools/in-container.sh make -C spikes/twocalls wrong-piece
```
