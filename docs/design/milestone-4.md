# Milestone 4: the streaming model

**A draft, not fixed.** Drafted by the assistant on 2026-12-25, reviewed
the same day by the owner's collaborator, and revised as the review
asked. The owner approved the milestone "following revision" and adopted
the review's recommendations on its ten decisions: they are under
[Decisions made](#decisions-made). This file is that revision. The owner
has not read it, and it is not fixed until the owner says so.

- [The review](../reviews/milestone-4-plan-review.md).
- [The record, day by day](../history/milestone-4.md).

## The rule it is written under

The owner's rule of 2026-12-19: find the least clear and riskiest steps,
and do them first. So the least clear question was tried against zlib
before the plan was written, and the plan is built on what that found.

## The question the milestone answers

**What does `inflate` do when it is called piece by piece?** Said as a
specification that a caller can read, that zlib 1.4 meets on test call
by call, and that the C proofs after it can be stated against.

Milestone 2 said what a whole stream decodes to. It did not say what one
call does with part of a stream and part of the room, or what is kept
between two calls.

## What bound the plan before it was written

The owner's decisions, found in the record before drafting.

- **Order (2026-12-19).** Foundations, then the streaming model, then
  the parts of the decoder: the tables, the window and its allocation,
  the fast loop.
- **The window (2026-12-25).** The first claim about `inflate` is for
  the window of 32K only. The model keeps apart the window the header
  names, the window the caller asked for, the history kept, and the
  output of the present call. That the result does not depend on where
  the caller pauses is claimed only with a condition that enough
  history is kept.
- **A second relation for `uncompress` (2026-12-25):** both lengths
  bounded, and equal to what was used and written once the stream is
  set up; "buffer error" only with a full destination and input left;
  the bad header and the dictionary each with its own result; and
  "memory error" only where an allocation failed.
- **Four guarantees told apart (2026-12-25):** safety, termination,
  functional correctness, resource correctness.
- **Left for this milestone by Milestone 2:** preset dictionaries.
  Left for later: windows smaller than 32K as a claim, gzip, the rest
  of the API.
- **A recorded risk (design of Milestone 3):** the model is specified
  before any proof has needed the state between two calls of
  `inflate`, so it may have to be reopened.

## What was tried before it was written

Trials on 2026-12-25 against pristine zlib 1.4, as the fixed tests build
it. The programs are the assistant's and are not in the repository. The
test of step 5 takes their place.

**How.** For each input, zlib itself is the reference: the input given
one byte at a time, with all the room it could want. That way of
calling never takes the fast loop. Every other way of calling is
compared with it:

- one call with each prefix;
- 16 random ways of cutting the input and the room, with pieces of 0,
  1, 2, 3, 5 to 8, 257 to 259, 300 and random sizes;
- `Z_FINISH` with room exact, short by one, and ample;
- after the review, six caller's loops for each input, of the kind
  [obligation 14](#the-callers-loop) describes.

**On what.** The fixed inputs of the differential test: 1,129 zlib
streams and 1,859 raw Deflate streams. About 5.3 and 5.6 million checks.

### 1. With the 32K window, no way of calling changed the end

**No law broke,** for zlib streams and for raw ones, once one mistake in
the assistant's laws was mended (finding 3). Each law was tried between
378 and 2.1 million times.

- **Input runs out first:** all of it is used, and the output is all
  that the reference has for the input so far. The return value is
  `Z_OK`.
- **Room runs out first:** the output is a prefix of the reference's.
  How much input was used depended only on how much output there was.
- **`Z_OK` means progress,** and leaves no input or no room. With
  `Z_NO_FLUSH`, `Z_BUF_ERROR` means nothing was used and nothing
  written, and comes only with no input or no room.
- **After the end, an error, or "needs a dictionary",** a further call
  gives the same answer and does nothing.
- **The fast loop changes nothing a caller can see.** One call with a
  prefix gives the same output, input used, return value, message,
  `adler` and `data_type` as the byte-at-a-time reference.
- **For a zlib stream, `adler` is the Adler-32 of the output so far**
  at every return but "needs a dictionary".
- **`Z_SYNC_FLUSH` is as `Z_NO_FLUSH`.**
- **`Z_FINISH`:** the end of the stream gives `Z_STREAM_END`. Anything
  short of it gives `Z_BUF_ERROR`, even when progress was made, and the
  caller can go on with `Z_NO_FLUSH` to the same end.

**What this shows and what it does not.** The review asked that two
propositions be told apart.

- **Different ways of calling come to the same end:** the same data,
  the same input used, the same return value. The trials show this on
  the fixed set. The milestone requires it.
- **Two runs that reach the same place behave the same from then on,
  however they are called.** This is stronger. The trials compare how
  much input was used at equal amounts of output, under some ways of
  stopping, and no more. It is a hypothesis. Whether the milestone
  needs it is looked into in step 5, before anything is spent on
  proving it.

### 2. Smaller windows break this, on exactly the streams expected

Asked for the header's own window or for 256 bytes, the laws broke on
two inputs and no others: the two whose distance is greater than the
window their header names. That is finding F1 of the review of the
Milestone 2 specification, again.

**The fixed set is thin here.** Of its zlib streams with a good header,
1,063 name the 32K window, 4 name 256 bytes, and none names a size
between. Asked for 512 bytes to 16K, zlib refuses nearly all of them at
the header.

### 3. A distance too far back is reported only when there is room

`inflate` checks that a distance is not too far back at the moment it is
about to write the first byte of the copy. If the room is full, it stops
for room first and reports nothing.

- **With `Z_FINISH` and room for exactly the output before the bad
  distance,** zlib answers `Z_BUF_ERROR`, not `Z_DATA_ERROR`: 33 times
  on zlib streams and 68 on raw ones.
- **In pieces,** a call stopped for room with `Z_OK` before reporting
  it: 16 times each.
- Every other error in the fixed set was reported the same with room
  exact, ample, or in pieces.

So whether an error is reported at a call can depend on the room.

### 4. When an error is reported, against the Milestone 2 decoder

Every prefix of each fixed input of up to 400 bytes was given to zlib
and to the extracted decoder of zlib's reading: 15,007 prefixes of zlib
streams and 36,863 of raw ones. They answered the same (decoded, with
the same data and input used; invalid; incomplete; needs a dictionary)
on all but 68.

- **66 where zlib is the earlier:** a code with no end-of-block symbol.
  zlib refuses it when the code lengths are read. The decoder says
  "incomplete" until the input ends.
- **2 where the decoder is the earlier:** a repeat of the previous
  length where there is none. zlib reads the two bits that follow
  before it refuses.

### 5. Allocation depends on how the calls are cut

zlib asks for its window at the end of a call, and whether it asks
depends on the kind of stream, the flush value, and whether the call
reached the end. Runs by the collaborator, run again by the assistant
with the same results. In each the second allocation is made to fail.

| Stream | Call | Result | Allocations asked |
|---|---|---|---|
| zlib stream of `aa`, 10 bytes | all ten, `Z_NO_FLUSH` | `Z_STREAM_END` | 1 |
| the same | first nine, `Z_NO_FLUSH` | `Z_MEM_ERROR` | 2 |
| the same | first nine, `Z_FINISH` | `Z_BUF_ERROR` | 1 |

And with every allocation succeeding:

| Stream | Call | Result | Allocations asked |
|---|---|---|---|
| raw stream `73 c4 06 00`, room for all 21 bytes | `Z_NO_FLUSH` | `Z_STREAM_END` | 2 |
| the same | `Z_FINISH` | `Z_STREAM_END` | 1 |

- **At the memory error, two bytes had been written** and the pointers
  had moved past them and past the nine bytes of input. `total_in`,
  `total_out` and `adler` were as before the call. In an earlier run
  of the assistant's, on another stream, the next call answered
  `Z_MEM_ERROR` too.
- **So a call that finishes a zlib stream asks for no window, and a
  call that finishes a raw stream with `Z_NO_FLUSH` does.** The rule is
  not simpler than zlib's code, and the function of step 4 has to
  follow it.

### Limits of these trials

- **The reference is zlib itself.** Trials 1 to 3 and 5 show that zlib
  is consistent with itself, not that it is right. Only trial 4
  compares it with the specification's decoder.
- **The inputs are the fixed set.** They are short: the medians are 79
  and 99 bytes, and the longest is 33K. Sixteen random cuttings of each
  is few.
- **Not tried:** gzip, a dictionary that is set, `Z_BLOCK`, `Z_TREES`,
  `inflateReset`, and every other function.
- **One reading is supported and not proven.** Stopped for room on a
  zlib stream, zlib had used the input up to the item whose output is
  pending 19,946 times, and one byte less 7,279 times. The second is
  taken to be a byte of a stored block, which zlib does not take until
  it can write it. In every one of the 7,279, and of the 6,642 on raw
  streams, the next byte of input was the next byte of output, as it
  is in a stored block.
- **The allocation trials are two streams.**
- **One build:** the system compiler with the address checker on the
  trial programs, on x86-64. Not CompCert's build.

## What the review found

[The review](../reviews/milestone-4-plan-review.md) approved the
direction and asked for revisions. The assistant ran its runs again and
each came out as it states.

- **Three of the first draft's five rules for the relation were false
  or too loose.** They are under
  [Rules that were wrong](#rules-that-were-wrong-and-the-runs-that-show-it).
- **Progress did not follow from those rules,** and was in no step and
  no exit criterion, though it is an objective of the project.
- **Allocation has to be an input of the model.**
- **The first trial's conclusion was stated more strongly than it
  shows.**
- **The second relation for `uncompress` should be written early,** as
  a client the model is judged against.

## The obligations

This section takes the place of the first draft's five rules. It is in
plain words. The Rocq text is step 2. It is trusted text, and goes to
the owner before anything is proven against it.

**The setting.** One stream, from `inflateInit2` to `inflateEnd`. It is
a zlib stream or a raw one, with a window asked for. Each call of
`inflate` is given input, room, a flush value, and an answer for each
allocation it asks for. It returns a value, uses some of the input, and
writes into some of the room.

**Two histories, kept apart from zlib's counters.** `I` is all the bytes
used so far, in order. `O` is all the bytes written so far. The fields
`total_in`, `total_out` and `adler` are what zlib reports, and
obligation 10 says when they agree with the histories.

"A stream" below is one in zlib's reading, of the kind the stream was
set up for. Obligations 2, 5, 12 and 13 are for the window of 32K.

### What is never done

1. **Bounds.** A call uses no more input than it was given, and what it
   uses is the beginning of what it was given. It writes no more than
   the room.
2. **Nothing wrong is written.** If a stream begins with `I`, then `O`
   begins that stream's data. What this says of a stream that turns out
   bad is [open](#open-for-the-owner).
3. **The end.** `Z_STREAM_END` is returned only when `I` is exactly one
   whole stream and `O` is all of its data. For a zlib stream that
   includes the checksum.
4. **Never past the end.** `I` never goes beyond a whole stream. Bytes
   after a stream are left to the caller.
5. **An error is an error.** `Z_DATA_ERROR` is returned only when no
   stream begins with `I`.
6. **A dictionary.** `Z_NEED_DICT` is returned only when `I` is a
   header that names a dictionary, and `adler` then holds its
   identifier.
7. **Memory.** `Z_MEM_ERROR` is returned only at a call where an
   allocation was asked for and refused. `inflate` asks for at most one
   allocation in the life of a stream, for the window.
8. **What is final stays final.** After the end, a data error or a
   memory error, every later call returns the same and does nothing.
9. **Return values, by flush value.** With `Z_NO_FLUSH` and
   `Z_SYNC_FLUSH`, `Z_OK` means input was used or output written, and
   `Z_BUF_ERROR` means neither. With `Z_FINISH`, `Z_OK` is never
   returned, and `Z_BUF_ERROR` means only that the end was not reached.
10. **The counters.** While there has been no memory error, the
    pointers have moved by what each call used and wrote, and
    `total_in` and `total_out` are the lengths of `I` and `O`. For a
    zlib stream `adler` is the Adler-32 of `O`, but for obligation 6.
    For a raw stream nothing is said of `adler`. At a memory error the
    pointers have moved and the totals and `adler` have not.
11. **No more than 1,032 bytes written for each byte used.** This is
    what bounds the output of an input that is no stream. It held on
    the fixed set, which has nothing near the limit. The number is
    zlib's own for the format, and is to be established.

### What is always done

With the window of 32K, every allocation succeeding, and `Z_NO_FLUSH` or
`Z_SYNC_FLUSH`:

12. **No refusal with something to work on.** Before the end or an
    error, a call given input and room does not return `Z_BUF_ERROR`.
13. **Draining.** If `I` is a whole stream and the call is given room,
    it returns `Z_STREAM_END` or writes something. The first draft
    lacked this. Without it a decoder could hold output back for ever.

And with `Z_FINISH`: a call given a whole stream and room for all of its
data returns `Z_STREAM_END`.

### The caller's loop

14. **A theorem to prove, about a loop that is written down.** The loop
    keeps the input a call did not use and gives it again first. It
    gives room for at least one byte at every call. When the input is
    spent it goes on calling. It stops at `Z_STREAM_END`, at an error,
    and at a `Z_BUF_ERROR` that comes with no input left.

    - **For input that begins with a stream of `N` bytes with `M` bytes
      of data:** the loop stops within `N + M + 1` calls, with
      `Z_STREAM_END` and exactly the data.
    - **For any other finite input:** the loop stops, within the bytes
      used plus the bytes written plus one calls, and by obligation 11
      that is bounded by the length of the input.

    The bound is the collaborator's. On the fixed set it held in every
    one of 17,928 loops, and was met exactly in some.

### The same end however it is cut

With the window of 32K and every allocation succeeding, two loops of
that kind over the same input come to the same data, the same extent of
the stream, the same checksum and the same return value. What they
asked of the allocator may differ.

### Rules that were wrong, and the runs that show it

Each is a run against pristine zlib 1.4. They are to be fixed tests in
step 5.

| The first draft's rule | The run | What zlib does |
|---|---|---|
| `Z_STREAM_END` exactly when `I` is a whole stream | Raw stream `73 c4 06 00`, 21 bytes of `A`. Four bytes of input, room for one | Uses all four, writes one, returns `Z_OK`. The next call, with no input, writes 20 and returns `Z_STREAM_END`. The same happened 89 times in the random cuttings of the raw fixed inputs, and never on a zlib stream |
| `Z_BUF_ERROR` means nothing used and nothing written | The same stream and room, with `Z_FINISH` | Uses four, writes one, returns `Z_BUF_ERROR` |
| `adler` is the checksum of `O` | A raw stream; a header that names a dictionary; the memory error of trial 5 | No checksum; the identifier; the value before the call |
| Progress follows from the other rules | Not a run. A decoder that returns `Z_BUF_ERROR` at every call with no input meets them | Step 2 writes that decoder down, and it must fail obligation 13 |
| An error is reported whatever the room | A distance too far back, with room for exactly the output before it | `Z_BUF_ERROR`, or `Z_OK`, and the error only when room is given |

## The second relation for `uncompress`

**Written in step 2, beside the obligations, and proven later.** The
owner's decision of 2026-12-25 gives its requirements, and they do not
depend on the streaming model. Written first, it is a client that the
model is judged against: `uncompress2` is `inflate` called in the
pattern of `uncompr.c`, and step 6 proves that this meets the relation.

What the trials add to its requirements: a distance too far back, with a
destination exactly as large as the output before it, gives "buffer
error" and not "data error" (trial 3).

## The function

**What one call does, exactly.** A function of a state, the input, the
room, the flush value and the answers of the allocator. It gives the new
state, the input used, the output written, the return value, and what
was asked of the allocator and what was freed. It is not trusted. It is
tested against zlib call by call, and the theorems of step 6 tie it to
the obligations.

**The state it keeps,** as the trials suggest it:

- where it is: before the header, in a block of a kind, at the check,
  ended, failed, wanting a dictionary, out of memory;
- the bits taken from the input and not yet decoded;
- an item decoded and not yet fully written, with the distance of a
  copy not yet checked (trial 3);
- the four windows, apart: the one the header names, the one asked for,
  the history kept, and what the present call has written;
- whether the window has been allocated;
- the two histories, and the counters apart from them.

## The steps, least clear first

Times are the assistant's estimates. They have been wrong in both
directions in this project, so each step has a point at which the work
stops and is reported.

**1. Does the way of calling change the end?** Tried, above. On test it
does not, with the 32K window. That the place alone decides what
follows is a hypothesis.

**2. The obligations, as text to be agreed.** This is the next thing
delivered.

- The obligations above in Rocq, about 150 lines of trusted text, with
  reading notes for the manual's text for `inflateInit`, `inflateInit2`,
  `inflate` and `inflateEnd`.
- The second relation for `uncompress`.
- Decoders that are wrong on purpose, each of which must fail an
  obligation: one that holds output back, one that reads past the end,
  one that reports the end early.
- The runs of the table above, as cases.
- The owner reads it, and the collaborator checks it against the Rocq.

Estimate: two to three days, then the owner's time.

**3. Can the state between two calls be tied to zlib's C state?** No
proof has yet gone through a call that leaves mid-stream and a second
call that takes it up. It is the risk the design of Milestone 3
recorded.

- **What exists.** `spikes/needbits` proves one call that reads a byte
  and returns for lack of input. `spikes/initclient` and
  `spikes/storedblocks` prove one call over whole streams of stored
  blocks.
- **What is done.** One proof in scratch, of two calls of `inflate` on
  a stored block whose header is cut partway through its length or the
  length's complement.
- **What counts as success.** The postcondition of the first call gives
  the precondition of the second. The second call has buffers of its
  own. The state inside is carried and not rebuilt from the input. The
  counters are right after each call.
- **Why this slice.** The first call writes no output, so it does not
  reach the window or its allocation. Those are question 5 of the
  design of Milestone 3 and stay after the model.
- **An exception to the order of 2026-12-19,** which has no C proof
  before the model is fixed. The owner allowed it on 2026-12-25.
- **Three days.** If the mode and the held bits are not tied to the
  draft state by the end of the third, the work stops and what the
  state lacked is reported.

**4. The function, in Rocq.** Built from the readers of the Milestone 2
decoder, which answer "ok", "bad" or "short".

- **A risk of its own: taking up a short read.** Milestone 2 proves
  that "ok" and "bad" stay so when more bits come. Of "short" it says
  nothing. To go on from a short read is the new problem here.
- New as well: a reader of one item, the pending item, the windows, the
  allocator's answers.
- Estimate: five to seven days. The work stops and is reported if the
  function cannot be extracted and run on the fixed set within a
  minute.

**5. The test, call by call.** A new runner. It gives zlib and the
function the same calls and compares each: input used, output, return
value, counters, and what was asked of the allocator.

- **Configurations of `inflateInit2`:** zlib streams and raw ones, and
  every window from 256 bytes to 32K and the header's own.
- **Cases that must be in it:** the pending copy of the table above;
  the two streams of finding F1, paused where zlib's answer changes; a
  distance too far back with exact room; allocations made to fail at
  each call.
- **New inputs** with header windows between 512 bytes and 16K, which
  the fixed set lacks.
- **`data_type` and the text of `msg` are recorded** and compared
  between builds of zlib. The function does not say them.
- **The stronger hypothesis of trial 1 is tried directly:** two runs
  brought to the same place by different calls, then given the same
  calls.
- **Checks on itself,** as Milestone 2's test has: a planted difference
  must be caught.

Estimate: four days.

**6. The theorems.**

- The function meets obligations 1 to 13.
- The caller's loop, obligation 14, for a stream and for any other
  finite input.
- The same end however it is cut, with the 32K window and allocations
  succeeding; and with a smaller window, under a condition that enough
  history is kept.
- `uncompress2`, as the function run in the pattern of `uncompr.c`,
  meets the second relation.

Estimate: six to ten days. This is the largest step and the one whose
size is known least.

**7. Dictionaries.** `inflateSetDictionary`, as a stage of its own:
its obligations, its part of the function, its cases in the test, and
its theorems. Until it is done the model returns "needs a dictionary"
with the identifier and stops there. Estimate: three days.

**8. Traceability, review and close.** An entry for every sentence of
the manual's text for the functions covered. The collaborator checks the
trusted text against the Rocq. The retrospective.

## Exit criteria

1. The obligations and the second relation for `uncompress` are written
   in Rocq, the owner has read them, and each decoder that is wrong on
   purpose fails one.
2. The two-call proof of step 3 is done, or what stood in its way is
   recorded.
3. The function is written, extracted, and agrees with zlib on every
   call of the fixed set, in every configuration of step 5.
4. The test catches planted differences.
5. The function is proven to meet obligations 1 to 13.
6. **Streaming progress:** the caller's loop is proven to stop, with
   its bound, for a stream and for any other finite input.
7. The same end however it is cut is proven, for the 32K window.
8. `uncompress2` in the pattern of `uncompr.c` is proven to meet the
   second relation.
9. `inflateSetDictionary` has its obligations, its tests and its
   theorems.
10. Every sentence of the manual's text for the functions covered has
    an entry, and the axiom audit passes.

## What is not promised

- **Nothing about the C beyond step 3.** The proofs of `inflate`
  against the model are the milestones after.
- **No claim for windows smaller than 32K.** The model carries them and
  the test runs them. The claim is later.
- **Nothing about gzip, `Z_BLOCK`, `Z_TREES`, or any function but
  `inflateInit`, `inflateInit2`, `inflate`, `inflateEnd` and
  `inflateSetDictionary`.**
- **Nothing about the text of `msg`, or about `data_type`.** Both are
  recorded by the test.
- **That the place alone decides what follows,** unless step 5 finds
  the milestone needs it.

## Decisions made

On 2026-12-25 the assistant put ten decisions to the owner with a
recommendation each. The collaborator's review gave its own
recommendation on each. Asked "Do you adopt the collaborator's
recommendations on the ten decisions as your decisions?", the owner
answered: "Yes, adopt them".

| | Decision | As adopted |
|---|---|---|
| 1 | A short trusted relation and an exact tested function | Approved |
| 2 | A two-call C proof before the model is fixed | Approved, with the limit of three days and the success criterion of step 3 |
| 3 | Which functions and streams | `inflateInit`, `inflate`, `inflateEnd`, and the configurations of `inflateInit2` that raw streams and other windows need |
| 4 | Which flush values | `Z_NO_FLUSH`, `Z_SYNC_FLUSH` and `Z_FINISH` |
| 5 | `data_type` and the text of `msg` | Not specified exactly now. Recorded in the differential test |
| 6 | Dictionaries | In stages. `inflateSetDictionary` has its own steps and exit criteria within this milestone |
| 7 | When an error is reported | The obligations say an error is never reported of the beginning of a stream. The function says exactly when. Both are for the chosen reading of zlib and the window |
| 8 | Memory | An explicit model of what is asked of the allocator, what it answers and what is freed |
| 9 | The second relation for `uncompress` | Written early, proven later. The assistant had recommended writing it after the function, and changed its recommendation on the review |
| 10 | Whether this is Milestone 4 | Approved, following revision. This file is the revision |

## Open, for the owner

1. **What is promised of output already written when a stream turns out
   bad.** Obligation 2 says nothing once no stream begins with `I`: for
   example when the checksum at the end is wrong, after all the data
   has been written. The review asked that this be decided. The
   assistant recommends two things. First, state obligation 2 of the
   Deflate data inside the stream, so that a wrong checksum or a bad
   byte after the data does not empty it: what was written is still
   the beginning of that data. Second, for Deflate data that is itself
   bad, promise in the obligations only the bounds, and let the
   function say exactly what was written, so that it depends on the
   input alone.
2. **Whether this revision is fixed** as the design of the milestone.
3. **The reading of the obligations in Rocq,** when step 2 has written
   them.
