# Milestone 4: the streaming model

**A draft, not fixed.** Drafted by the assistant on 2026-12-25, reviewed
the same day by the owner's collaborator, and revised as the review
asked. The owner approved the milestone "following revision" and adopted
the review's recommendations on its ten decisions: they are under
[Decisions made](#decisions-made). This file is that revision. The owner
has not read it, and it is not fixed until the owner says so.

**Brought into step with step 2 later the same day.** The obligations
were written in Rocq, the collaborator reviewed that text and proved it
let wrong decoders through, and the text was revised. The owner took the
review's seven decisions as the owner's own. The sections on the
obligations, the caller's loop, the second relation, steps 2 and 6, the
exit criteria and the open points below say what stands after that.

**Step 3 was done on 2026-12-26,** while the owner was away. What step 3
says below of what is done, exit criterion 2 and the open points say
so. The owner has not seen it.

**The risk that step 4 names was explored the same night.** Step 4
below says what was found. Step 4 is not begun: no function is written
that the milestone's theorems are to be about.

**The collaborator reviewed that night's work on 2026-12-26,** and the
three spikes were changed on the review. **The owner took the review's
recommendations as the owner's own the same day.** There are two new
obligations, 20 and 21. One narrower gap in the obligations is known and
left open. Steps 2, 3 and 4, the obligations, exit criteria 1, 2 and 5,
the decisions and the open points below say what stands after that.

- [The review of the plan](../reviews/milestone-4-plan-review.md).
- [The review of the first text of the obligations](../reviews/milestone-4-obligations-review.md).
- [The review of the branch](../reviews/milestone-4-branch-review.md), and [what was done with it](../reviews/milestone-4-branch-review-response.md).
- [The review of the branch with step 4](../reviews/milestone-4-step-4-review.md), and [what was done with it](../reviews/milestone-4-step-4-review-response.md).
- [The obligations in Rocq, as a spike](../../spikes/streamobligations/README.md).
- [The proof of two calls, as a spike](../../spikes/twocalls/README.md).
- [Taking up a short read, as a spike](../../spikes/shortread/README.md).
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
plain words. The Rocq text is
[spikes/streamobligations](../../spikes/streamobligations/README.md),
revised on two reviews. It is a draft of trusted text, it is not
accepted, and it goes to the owner before anything is proven against it
in the tree.

**The setting.** One stream, from `inflateInit2` to `inflateEnd`. It is
a zlib stream or a raw one, with a window asked for. Each call of
`inflate` is given input, room, a flush value, and an answer for the
allocation it may ask for. It returns a value, uses some of the input,
and writes into some of the room.

**Two histories, kept apart from zlib's counters.** `I` is all the bytes
used so far, in order. `O` is all the bytes written so far. The fields
`total_in`, `total_out` and `adler` are what zlib reports, and
obligation 10 says when they agree with the histories.

"A stream" below is one in zlib's reading, of the kind the stream was
set up for. The text is for the window of 32K, and for no dictionary
set.

**The numbers are those of the Rocq text.** There is no 11, 12 or 14
among the obligations: 11 is kept apart as a bound to be established, 12
follows from 9 and 17, and 14 is the caller's loop, which is a theorem.

### What is never done

0. **The codes.** The return value is `Z_OK`, `Z_STREAM_END`,
   `Z_NEED_DICT`, `Z_DATA_ERROR`, `Z_MEM_ERROR` or `Z_BUF_ERROR`.
1. **Bounds.** A call uses no more input than it was given, and what it
   uses is the beginning of what it was given. It writes no more than
   the room, and what it writes is bytes.
2. **Nothing wrong is written.** If a stream begins with `I`, then `O`
   begins that stream's data. Once no stream begins with `I` this says
   nothing, and 15 speaks for a zlib stream.
3. **The end.** `Z_STREAM_END` is returned only when `I` is exactly one
   whole stream and `O` is all of its data. For a zlib stream that
   includes the checksum.
4. **Never past the end.** `I` never goes beyond a whole stream. Bytes
   after a stream are left to the caller.
5. **An error is an error.** `Z_DATA_ERROR` is returned only when no
   stream begins with `I`.
6. **A dictionary.** `Z_NEED_DICT` is returned only when `I` is the six
   bytes of a header that names a dictionary, and `adler` then holds
   its identifier.
7. **Memory.** `Z_MEM_ERROR` is returned at a call where an allocation
   was asked for and refused, and only there or after. A refused call
   returns it. `inflate` asks at most once in the life of a stream, for
   the window, and only in a call that has written something.
8. **What is final stays final.** After the end, a data error, a memory
   error or "needs a dictionary", every later call returns the same,
   uses nothing, writes nothing and asks for nothing.
9. **Return values, by flush value.** With `Z_NO_FLUSH` and
   `Z_SYNC_FLUSH`, `Z_OK` means input was used or output written, and
   `Z_BUF_ERROR` means neither. With `Z_FINISH`, `Z_OK` is never
   returned, and `Z_BUF_ERROR` means only that the end was not reached.
10. **The counters.** `total_in` and `total_out` are the lengths of
    what was used and written by the calls that did not return
    `Z_MEM_ERROR`. For a zlib stream `adler` is the Adler-32 of that
    output, but for obligation 6. For a raw stream nothing is said of
    `adler`. At a memory error the pointers have moved and the totals
    and `adler` have not.
15. **For a zlib stream, the data and the check.** If `I` begins a
    header and the Deflate data of a stream, `O` begins that data,
    whatever stands where the check goes. If all the Deflate data is in
    `I`, no byte of the check is used before all the data is written,
    and no more than the four bytes of the check are used. So a wrong
    check does not make what was written wrong, and a loop like that of
    `uncompress` may take "no progress, and no input left" to mean the
    stream is incomplete. It is not so of a raw stream.
17. **Where a call stops.** A call that returns `Z_OK` or `Z_BUF_ERROR`
    used all it was given or filled all the room.

### What is always done

Before the end, an error or "needs a dictionary":

18. **A header that names a dictionary.** For a zlib stream, when the
    six bytes of such a header are in hand, the call uses up to the
    sixth and no more, writes nothing, asks for no memory, and returns
    `Z_NEED_DICT` with the identifier. For every flush value and any
    room.
19. **Two bytes that are no header.** For a zlib stream, when they are
    in hand, the call uses up to the second and no more, writes
    nothing, asks for no memory, and returns `Z_DATA_ERROR`. For every
    flush value and any room.
20. **Part of a header.** For a zlib stream, when what is in hand is
    fewer than two bytes, or fewer than six that begin with a header
    that names a dictionary: the call uses all it was given, writes
    nothing, asks for no memory, and returns `Z_OK` or `Z_BUF_ERROR`.
    For every flush value and any room. **Added on 2026-12-26.** The
    second review showed that without it a decoder could refuse the
    first two bytes of a header that names a dictionary, for good, and
    meet every obligation: 18 asked nothing until six bytes were in
    hand. With it, the call that has the sixth byte returns
    `Z_NEED_DICT` however the header was cut, which is proven in the
    spike. It was tried against zlib on every pair of first bytes
    before it was written.

And by a call that was not refused memory:

16. **The end is reached when it can be.** A call that has the rest of a
    whole stream in hand, and room for the rest of its data, returns
    `Z_STREAM_END`. For every flush value.
21. **A wrong check is refused when it can be.** For a zlib stream: a
    call that has in hand the rest of the Deflate data, and of four
    bytes after it that are not the check of the data, and room for the
    rest of the data, returns `Z_DATA_ERROR`. By then all the data is
    written, and what has been used ends with the fourth of those
    bytes. For every flush value. **Added on 2026-12-26, by the owner's
    decision.** The second review showed that without it a decoder
    could write all the data, stop before a wrong check, and answer
    that it could do nothing, and the loop of `uncompr.c` would then
    answer "buffer error" where there was room for the data. It was
    tried against zlib before it was written: it held at each of the
    4,872 calls it speaks of, with room in pieces, room for exactly the
    data and a byte more, and the three flush values. It says nothing
    of a check that is cut short.
13. **Draining.** With `Z_NO_FLUSH` or `Z_SYNC_FLUSH`: if all the data
    was in what had been used before the call, some of it is not yet
    written, and the call is given room, it writes something. Without
    this a decoder could hold output back for ever.

### How much can be written

11. **No more than 1,032 bytes written for each byte used,** at every
    call. This is what bounds the output of an input that is no stream.
    The number is zlib's own for the format. **It is to be
    established,** and is kept apart from the obligations so that
    nothing else rests on it. The review's suggestion for the proof: a
    match of at most 258 bytes costs at least two bits, a literal at
    least one, a stored byte eight; and the count has to hold at every
    call, with a copy pending, at a refusal, and on input that is bad
    or cut short.

### The life of a stream

`inflateInit2` asks for memory once. Refused, it returns `Z_MEM_ERROR`,
and there is nothing to call and nothing to end. Granted, `inflateEnd`
returns `Z_OK` and gives back the state once, and the window once if a
call was granted it and not otherwise. The state and the window are told
apart. When memory is asked for is left to the function, and who owns
which bytes to Layer 3.

### The caller's loop

14. **A theorem, about a loop that is written down.** The loop keeps the
    input a call did not use and gives it again first. It gives some
    input while any is left, and room for at least one byte, at every
    call. It uses `Z_NO_FLUSH` or `Z_SYNC_FLUSH`. It stops at any return
    but `Z_OK`. A caller that waits for more input to arrive, or uses
    `Z_FINISH`, needs another rule.

    - **For input that begins with a stream of `N` bytes with `M` bytes
      of data:** the loop makes at most `N + M + 1` calls, and when it
      stops it is with `Z_STREAM_END` and exactly the data.
    - **For any input:** the calls are at most the bytes used plus the
      bytes written plus one. With obligation 11 that is bounded by the
      length of the input.

    The first two are proven from the obligations in the spike, with no
    decoder in hand. The bound is the collaborator's. On the fixed set
    it held in every one of 17,928 loops, and was met exactly in some.

    **What is proven bounds runs that have happened.** That the loop, as
    a program, can always take its next step, and so does reach a stop
    within the bound, needs the function. It is part of step 6.

### The same end however it is cut

With the window of 32K and every allocation succeeding, two loops of
that kind over the same input, where that input begins with a stream,
come to the same data, the same extent of the stream, the same checksum
and the same return value. What they asked of the allocator may differ.
This is proven from the obligations in the spike. **It says nothing of
input that is bad or cut short,** where how the calls are cut can change
what is written before the error. That is for the function to say.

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

**As written in the spike, it is two texts.** One says what holds of the
result and the two lengths, by what the allocator did. The other says
what the two lengths are: the bytes the calls of `inflate` used and
wrote. The review showed that the first alone lets the lengths be made
up. Proven there from the obligations: whatever the second says of a
stream whose life meets them meets the first, and whatever meets the
first meets the relation of Milestone 2.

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

**2. The obligations, as text to be agreed.** Written, reviewed and
revised on 2026-12-25. Reviewed again on 2026-12-26, and revised. Not
agreed.

- **What is there:**
  [spikes/streamobligations](../../spikes/streamobligations/README.md).
  The obligations and the life of a stream, 149 lines that are not
  comment; the second relation for `uncompress2`, in two files of 56
  and 36; the caller's loop and the loop of `uncompr.c`, proven from
  the obligations; seventeen runs of zlib proven to meet them; eighteen
  runs that are wrong on purpose proven to fail; and a trial of every
  rule against zlib.
- **The second review found two more gaps.** A header that names a
  dictionary, given in pieces, could be refused for good: closed by
  obligation 20. **A whole wrong check with room for exactly the data
  could be answered "buffer error",** where zlib answers "bad data":
  closed by obligation 21 and a new clause of the second relation, on
  the owner's decision of 2026-12-26. The review's two runs now fail,
  and the loop of `uncompr.c` is proven to give the new clause.
- **One narrower gap is known and kept.** The same run with the check
  cut short, and room for exactly the data, still meets the text, where
  zlib uses all the input and answers "bad data". The review said to
  treat it apart. It is the first open point below.
- **The review settled one open point.** With less room than the data,
  what `uncompress2` answers follows from the text. The collaborator
  proved it, and the proof is kept in the spike.
- **Each review has found a wrong decoder that met every obligation.**
  Obligations 20 and 21 have not been reviewed.
- **What the first review found:** five kinds of wrong decoder that the
  first text let through. Each is now a run that fails.
- **What is left of the step:** the collaborator looks at the revised
  text, it is revised again if need be, and the owner reads it. Then
  the definitions that are agreed, and the lemmas a client can use, go
  to `spec/api`.
- **Not done:** reading notes for the manual's entries for
  `inflateInit`, `inflateInit2`, `inflate` and `inflateEnd`. The source
  of each obligation is said beside it, and that is a start.
- **By the owner's decision the two-call proof of step 3 does not wait
  for this.**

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
- **Done on 2026-12-26, in one night:**
  [spikes/twocalls](../../spikes/twocalls/README.md).
  - **Wider than the slice above in two ways.** The header byte is in
    it as well, so the five bytes may be cut anywhere. And there is one
    contract for every call, with a caller that makes any number of
    calls, a byte to each, beside the caller that makes two.
  - **Three of the four things counted as success held as written.
    The second, that the second call has buffers of its own, held of
    the input only:** both calls had the same room for output. The
    review of 2026-12-26 found it. The caller now gives the second
    call a second room for output, and is proven so. With no byte
    written in this slice, that shows that the state keeps nothing of
    the first room, and no more.
  - **The review accepted the result for input:** the first input
    buffer may be written over before the second call.
  - **The state is a predicate of the bytes read so far,** and of
    nothing else. That is what the function of step 4 is to be tied
    to. It is not yet tied to anything: there is no function.
  - **A spike in the tree, not a proof in scratch.** The assistant did
    that without asking, so that the full check builds it.
  - **Read by the collaborator, not by the owner.** The predicate and
    the contract are the assistant's.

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
- **Explored on 2026-12-26:**
  [spikes/shortread](../../spikes/shortread/README.md). Raw streams,
  the 32K window and `Z_NO_FLUSH` only.
  - **The risk is answered for input in pieces.** A reader that was
    short is run again from the start of its item, on the bits it had
    and the new ones. That needs only what Milestone 2 proved of "ok"
    and "bad". The end is proven the same however the input is cut,
    and the same as the Milestone 2 decoder's.
  - **A shape for the state:** a place, the bits not used, and for
    room the data read and not yet written.
  - **What zlib was found to do call by call, on test,** beyond the
    readers: four timings of a refusal, three in the head of a dynamic
    block and one where a distance is read and no distance has a code.
    Two reviews found the third and the fourth, each on an input the
    trial did not have;
    output that is pending is written before anything is read; with no
    room a call reads on while nothing has to be written, but takes no
    byte of a stored block; and a copy from too far back is refused
    only when there is room. The last the trials above had found.
  - **zlib's bit buffer need not be in the model,** on this evidence,
    for a call that does not refuse: the bytes such a call uses follow
    from the bits read. What a refusing call uses was not compared
    then. It is now, for the function in the decided shape, below.
  - **The shape has a fault that the function of step 4 must not
    copy.** Its state keeps whole bytes that a call was given and did
    not take. zlib leaves those with the caller, who may change them.
    The review's proposal: the state keeps only bits of bytes already
    taken, a call answers how many bytes it took, and the caller keeps
    the rest. The owner decided on 2026-12-26 that the function of step
    4 takes that shape.
  - **That shape is built, over the function with room,** the same
    day: `Call.v` and `CallEnd.v` of the spike.
    - **How many bytes a call takes:** all of them when it wants input;
      those of which some bit was used when it stops for want of room
      or at the end; and when it refuses, the fewest bytes on which the
      item is refused. The last is the rule that zlib reads a byte only
      when it needs one. After a refusal every call refuses and takes
      nothing.
    - **On test it is what zlib does, at every call:** 1,536,316 calls
      on the inputs of the trial, 12,228 of them refusing, in pieces
      and with room, and no difference in the answer, the bytes
      written or the bytes taken. A version whose refusing call takes
      too little is told apart.
    - **On an input the trial did not have it was not what zlib does.**
      The review of the branch with step 4 gave twelve bytes: a block
      in which no distance has a code, ending in a length to copy. zlib
      waits for one bit of the distance and then refuses. The function
      refused at once, a byte and a call sooner. It is the fourth
      timing, and it is put in. **For the function of step 4:** every
      place where `inflate.c` reads is listed in the spike against the
      reader, by reading, and two fuzzes in scratch found no fifth.
      That is not proof, and the tie to zlib's C is where it is to be
      settled.
    - **Proven:** where a call does not refuse, the bits it keeps, with
      the bits of the bytes it left, are the bits the function with
      room kept. So a caller who gives the bytes left again goes on as
      that function goes on, and what is proven of it holds of calls in
      this shape. What a refusing call takes is on test only.
    - **Not done of the owner's decision:** enough is not yet kept to
      tie the state to the bits zlib's C holds. After a call that wants
      input in the head of a dynamic block, this function keeps every
      bit of the head and reads it again; zlib keeps the code lengths
      read and a few bits. The bytes taken are the same.
  - **The zlib stream is put around it, in the same shape,** the same
    day: `ZCall.v` and `ZCallOne.v` of the spike. The header, a
    dictionary's identifier, the data and the check value. A call takes
    the bytes of a header or of a check value as it gets them.
    - **On test it is what zlib does, at every call:** 1,766,482 calls.
      On the 1,127 inputs of the differential test for a zlib stream,
      as given and spoiled in five ways, in pieces and with room; at
      the check value where zlib ends a stream; and on every header of
      two bytes, with a body and bare. No difference in the answer,
      the bytes taken or the data.
    - **What this said before was more than was tried.** The 1,127
      were called zlib streams, and zlib ends 202 of them. A changed
      last byte was called a wrong check value, and is one on at most
      112. Each build tried one header in eight, and none of the 32
      that zlib takes. The review of the branch with step 4 found all
      three. Now the check value is changed where zlib finds the end,
      on every such input in every build, and every header is tried in
      every build.
    - **Proven, for a stream given whole:** if the first call says the
      stream has ended, the bytes it took and the data written are in
      `zlib_1_4_stream` of the trusted text. That is how `uncompress`
      gives a stream.
    - **For a stream in pieces the same is proven,** whatever bytes
      and room the caller gives at each call: `Needs.v` and
      `CallTook.v` of the spike. It took one fact that Milestone 2
      does not state, and that is proven there: a reader that says
      "short", and reads an item when more bits come, needs more bits
      than it was given. It is what makes the
      bytes taken exact from call to call. **That fact belongs with
      the Milestone 2 facts when step 4 is built in the main line.**
    - **A refusal is proven sound,** for any calls: when a call
      refuses, no zlib stream starts with the bytes taken in all.
      `CallRefuse.v` of the spike. It is of the header, the check
      value and the Deflate data, a copy from too far back among them.
    - **A request for a dictionary names one,** proven: the bytes
      taken and the identifier asked for are in `names_dictionary` of
      the trusted text. Setting a dictionary is still not in the
      function.
    - **A zlib stream comes to its end within `N + M + 1` calls,**
      proven: `CallEnds.v` and `CallGives.v` of the spike. The caller
      keeps the bytes a call did not take and gives of them first, and
      at every call gives at least one byte and room for at least one.
      For a stream of `N` bytes with `M` bytes of data, with any bytes
      after it, a call says the stream has ended within that many
      calls, with exactly the data, and the bytes after the stream are
      left with the caller. **This is the first half of
      [obligation 14](#the-callers-loop), of a function, with the
      obligation's bound.** It is of the loop written down as a
      function over the function of step 4, with one window and
      `Z_NO_FLUSH`. No byte past the end of the stream is taken.
    - **For any input the calls are bounded,** proven: `CallAny.v`
      of the spike. A call that stops for want of room, given room,
      has written a byte, and a call that wants input has taken every
      byte it was given. So the calls of a loop that is written down
      are at most the bytes taken, and the bytes written, and one.
      **That is the obligation's second half, of a function,** for the
      obligation's caller written down: it goes on after a call that
      goes on and has taken a byte or written one, which is `Z_OK` by
      [obligation 9](#the-obligations). Given a byte and room for a
      byte, no call that goes on does nothing: so that caller stops
      for nothing done only when it has nothing left to give.
    - **Both halves are of that one caller,** since the review of the
      branch with step 4: the collaborator's proof of the first half
      for it is in the spike, `OneCaller.v`. **And a call always
      answers,** `TotalCalls.v`: the count the function runs down does
      not run out at any state the calls reach.
    - **A bound on calls is not that a loop ends.** The caller is a
      function over a list of what is given at each call. A list that
      ran out and a caller that stopped give the same answer, and a
      run that shows it is kept. **For step 6:** the function for the
      caller's loop is to tell apart a real stop, a list that ran out
      and a failure inside.
    - **When the calls refuse is not proven:** that input which is no
      stream is refused, or at which call.
  - **Three callers are in this work, and they differ:** the loop that
    is proven about, the caller the trial runs, and the caller of
    obligation 14. The spike names them and keeps a run that tells two
    apart.
  - **The limit of a minute is not met by that decoder as written:**
    over six minutes on the fixed inputs given whole, nearly all on the
    four longest. Two things make it slow. The Milestone 2 reader of a
    number measures all the bits left each time it reads, and the data
    is a list with its newest byte last.
  - **It is met by a variant with both changed:** six seconds, with
    zlib's answer on every input, and proven to compute exactly what
    the other computes. So the function of step 4 is not to be built on
    the Milestone 2 readers as they are, but on readers proven equal to
    them that look only at the bits they need. The function with room
    is made fast the same way, and is as fast for input given whole.
  - **Of the function with room four things are proven:** when it
    says a stream has ended, the data written is the stream's; whatever
    it has written of a stream is the start of that stream's data; a
    caller's loop that is written down as a function brings a stream,
    whole or in pieces, to its end, within as many calls as there are
    pieces and bytes of data; and no call refuses the start of a
    stream. The third is like the first half of obligation 14, **for a
    loop that is not obligation 14's caller,** and its bound counts the
    pieces given where the obligation's counts the bytes of the stream.
    So obligation 14 is not proven of that function. Its second half,
    for input that is no stream, that such input is refused, and what
    a call uses, are not proven of it. **Of the function in the decided
    shape more is proven:** see the entries on that shape above.
  - **The reader with zlib's timing is proven to keep its answers**
    when more whole bytes come, and to read every stream that the
    Milestone 2 readers read to its end. Where it refuses or waits on
    input that is no stream is still on test only.
  - **Not done:** setting a dictionary, smaller windows, the flush
    values, allocation, and the tie to zlib's C. The zlib wrapper is
    done in a first form, as said above.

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

- The function meets every obligation of the text as agreed: now 0 to
  10, 13, and 15 to 21.
- The lives of the function's streams meet the obligations on the life
  of a stream: what is asked for, and which pieces are given back.
- Obligation 11, the bound of 1,032, for every call of the function.
- The caller's loop, as a program over the function: it can take its
  next step after each `Z_OK`, and so reaches a stop within the bound,
  for a stream and for any other finite input.
- The same end however it is cut, with the 32K window and allocations
  succeeding; and with a smaller window, under a condition that enough
  history is kept.
- `uncompress2`, as the function run in the pattern of `uncompr.c`,
  with its lengths those of the calls, meets the second relation.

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

1. The obligations, the life of a stream and the second relation for
   `uncompress` are written in Rocq, the collaborator has found no
   wrong decoder that meets them, the owner has read them, and each
   decoder that is wrong on purpose fails one.
2. The two-call proof of step 3 is done, or what stood in its way is
   recorded. **Done on 2026-12-26 for the slice of step 3,** and after
   the review with a second room for output as well as a second input
   buffer. **Met, by the owner's decision of 2026-12-26:** the review
   accepted the result as one about input, and saw no reason to hold
   the model for a larger slice.
3. The function is written, extracted, and agrees with zlib on every
   call of the fixed set, in every configuration of step 5.
4. The test catches planted differences.
5. The function is proven to meet every obligation of the agreed
   text, 0 to 10, 13 and 15 to 21 as it now stands, and those on the
   life of a stream.
6. **Streaming progress:** the caller's loop, as a program over the
   function, is proven to reach a stop, with its bound, for a stream
   and for any other finite input. Obligation 11 is proven, or the
   bound for other input is stated without it.
7. The same end however it is cut is proven, for the 32K window.
8. `uncompress2` in the pattern of `uncompr.c` is proven to meet the
   second relation, with the two lengths those of the calls.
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

**On the first text of the obligations.** Later on 2026-12-25 the
assistant put seven questions to the owner with the first text. The
collaborator's review answered each. The owner's word: "You can take
their decisions as my own."

| | Question | As decided |
|---|---|---|
| 1 | Output written before a stream turns out bad | For a zlib stream whose Deflate data is good and whose check is bad, what is written is that data, apart from the check, and all of it when the bad check is reported. For Deflate data that is itself bad, the earlier promises and the bounds. The function says the rest |
| 2 | Obligations 15 and 16 | Both stay. 15 for zlib streams only. 16 for all three flush values |
| 3 | The life of a stream | It stays in this text: what a caller can see of the memory, with the state and the window told apart. When memory is asked for is the function's, and ownership is Layer 3's |
| 4 | The second relation | The two headers' results and the result of a refused `inflateInit2` are accepted. The lengths and the allocator's part have to be tied to the calls before the owner's decision of 2026-12-25 counts as met |
| 5 | The bound of 1,032 | Kept, as a separate thing to prove and a named hypothesis of the bound for any input. The other obligations do not rest on it |
| 6 | The loop's stopping rule | It stops at any return but `Z_OK`, for the loop as written above |
| 7 | Where the files go | A spike, `spikes/streamobligations`, now. `spec/api` after review. Generators, trials and wrong runs kept so that each can be run alone |

The review also recommended going on to the two-call proof of step 3
without waiting for the text to be agreed, and the owner took that as
well.

On 2026-12-26 the collaborator reviewed the branch with steps 2 and 3
and the exploration for step 4:
[the review](../reviews/milestone-4-branch-review.md). The assistant
checked each finding, changed the spikes, and asked: "Do you adopt the
collaborator's recommendations in the branch review as your decisions?"
The owner answered: "Yes, adopt them".

| | Question | As decided |
|---|---|---|
| 1 | The branch | Changes first, then the three spikes are kept as spikes |
| 2 | A header that names a dictionary, in pieces | The check of part of a header goes into the obligations: 20 |
| 3 | A whole wrong check, with room for the data | The text requires what zlib does: `Z_DATA_ERROR`, all the data written, and the input used to the fourth byte of the check and no further. It is 21, and a clause of the second relation. A check that is cut short is treated apart, and is not decided |
| 4 | Less room than the data | The review's theorem is kept. The point is closed |
| 5 | The state of the function of step 4 | It keeps only bits of bytes already taken. A call answers how many bytes it took, and the caller keeps the rest. Enough is kept to tie it to the bits zlib's C holds |
| 6 | Step 3 | Accepted as a result about input. Exit criterion 2 is met |
| 7 | Step 4 | It goes on, with exit criterion 1 open |

What was done with the review's smaller points is in
[the response](../reviews/milestone-4-branch-review-response.md).

## Open, for the owner

1. **What is promised for a check that is cut short, when the room is
   exactly the data.** The point here before was a whole wrong check.
   The review of 2026-12-26 changed it, and the owner's decision of
   that day settled most of it.
   - **With less room than the data it is settled by the text:** no
     byte after the Deflate data is used, and the answer is "buffer
     error" while any of the source is left. Proven by the
     collaborator, and kept in the spike.
   - **A whole wrong check with room for the data is bad data,** by
     obligation 21.
   - **With more room than the data, a check that is cut short is bad
     data too:** "buffer error" needs a full destination.
   - **With room for exactly the data, a check that is cut short is
     not settled.** zlib uses all the input, and `uncompress2` answers
     "bad data". The text also allows a decoder that stops before the
     bytes of the check and answers "buffer error". A run that shows it
     is kept in the spike. The assistant recommends requiring what zlib
     does there as well: a call that has the rest of the data in hand,
     and room for it, writes all the data and uses whatever bytes of
     the check it is given.
   - **That rule was tried on 2026-12-26, and holds of zlib.** Each
     stream of the trial that ends is given a wrong check, or its check
     cut short at none to three bytes, and cut 12 times, with room in
     pieces, room for exactly the data and a byte more, over the three
     flush values. At each of the 24,208 calls that had the rest of
     the data in hand and room for it, zlib wrote all the data and
     used every byte of the check it was given. It is a law of the
     trial, marked as tried only. It is not in the text, which is the
     owner's to decide.
   - **The review of the branch with step 4 recommends the rule with
     a return value as well,** and the assistant agrees: a call that
     has the rest of the data in hand and room for it, with fewer than
     four bytes of the check given so far, uses all it was given,
     writes all the data, and returns `Z_OK` or `Z_BUF_ERROR` as
     obligation 9 chooses. Without the return value a decoder could
     answer "bad data" on a check that is cut short and already wrong,
     where zlib waits. **Tried against zlib on 2026-12-26, in a scratch
     copy of the trial, and it holds:** 19,336 calls, over the three
     flush values, and a version that asks for `Z_OK` always breaks.
     It is not in the tree's trial or in the text. The review's proof
     of what follows for `uncompress2`, under the rule as an added
     premise, is not brought in either.
2. **Whether this revision is fixed** as the design of the milestone.
3. **The reading of the obligations in Rocq,** after the collaborator
   has looked at the revised text.
4. **The reading of step 3:** the state between calls, the contract of
   `inflate` for a piece, the two callers and their contracts. The
   spike's README says where they are, under "For the owner to read".
5. **The reading of obligation 21 and of the new clause of the second
   relation,** with the rest of the obligations. Neither has been
   reviewed.
