# Milestone 4: the streaming model

**Fixed by the owner on 2026-12-26.** Drafted by the assistant on
2026-12-25, reviewed the same day by the owner's collaborator, and
revised as the review asked. The owner approved the milestone
"following revision" and adopted the review's recommendations on its
ten decisions: they are under [Decisions made](#decisions-made). After
two more reviews the owner decided that the design is fixed after a
short revision of five edits. The collaborator read the edits and found
all five present, and the owner took that answer as the owner's own.
**That the design is fixed does not fix the obligations.** They are a
draft in a spike, and may change.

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
below says what was found. At that time step 4 was not begun.

**The collaborator reviewed that night's work on 2026-12-26,** and the
three spikes were changed on the review. **The owner took the review's
recommendations as the owner's own the same day.** There are two new
obligations, 20 and 21. One narrower gap in the obligations is known and
left open. Steps 2, 3 and 4, the obligations, exit criteria 1, 2 and 5,
the decisions and the open points below say what stands after that.

**The collaborator answered the four points then open, later on
2026-12-26,** and the owner took the answers as the owner's own. There
are two more obligations, 22 and 23, and the gap that was left open is
closed. The review asked for five edits to this file before it is
fixed: the loop's assumptions, exit criteria that can be checked,
evidence that a loop ends, the scope of windows and dictionaries, and
history kept apart from what now stands. **This text has those
edits,** and the fourth review found all five present.

**The collaborator answered the four points open after that, in the
night of 2026-12-26,** and the owner took the answers as the owner's
own. The design is fixed. There is one more obligation, 24, which is
in the spike to be tried, and the second relation has a clause for a
short source. Step 5 says more exactly what "the same place" is. The
obligations, the second relation, steps 2, 5 and 6, exit criteria 1
and 5, the decisions and the open points below say what stands after
that.

**Where the steps stand, on 2026-12-26.** Step 1 was tried before the
plan. Step 2 is written and reviewed four times, and the owner has not
read it. Step 3 is done for its slice, and exit criterion 2 is met.
Step 4 has a function that runs and agrees with zlib call by call, for
raw streams and zlib streams with the 32K window and `Z_NO_FLUSH`: it
is not yet the function of the milestone. Steps 5 to 8 are not begun.

**Step 5 was done in the night of 2026-12-27,** while the owner was
away, on the branch `milestone-4-step-5`. Step 5 below, exit criteria
3 and 4 and the open points say what was found. No review has seen it.
Steps 4, 6 and 7 are explored in spikes, as each says below; the
"where the steps stand" above is of 2026-12-26.

**The collaborator reviewed the branch `milestone-4-delivers` on
2026-12-29,** and the owner took its recommendations as the owner's
own. 25 and 26 are joined to the obligations and to the two drafts for
a dictionary. There is one more obligation, 27, of a first block of the
type the format keeps back. The bound after a dictionary has no 1,031
in it. The obligations, step 7, exit criteria 1, 9 and 10, the
decisions and the open points below say what stands after that.

- [The review of the plan](../reviews/milestone-4-plan-review.md).
- [The review of the first text of the obligations](../reviews/milestone-4-obligations-review.md).
- [The review of the branch](../reviews/milestone-4-branch-review.md), and [what was done with it](../reviews/milestone-4-branch-review-response.md).
- [The review of the branch with step 4](../reviews/milestone-4-step-4-review.md), and [what was done with it](../reviews/milestone-4-step-4-review-response.md).
- [The review of the open questions](../reviews/milestone-4-open-questions-review.md), and [what was done with it](../reviews/milestone-4-open-questions-review-response.md).
- [The review of the owner's decisions](../reviews/milestone-4-decisions-review.md), and [what was done with it](../reviews/milestone-4-decisions-review-response.md).
- [The review of the four branches of 2026-12-27](../reviews/milestone-4-night-branches-review.md).
- [The obligations in Rocq, as a spike](../../spikes/streamobligations/README.md).
- [The proof of two calls, as a spike](../../spikes/twocalls/README.md).
- [Taking up a short read, as a spike](../../spikes/shortread/README.md).
- [The review of steps 5 and 7](../reviews/milestone-4-steps-5-7-review.md), and [what was done with it](../reviews/milestone-4-steps-5-7-review-response.md).
- [The review of the branch with rules 25 and 26 proven](../reviews/milestone-4-delivers-review.md), and [what was done with it](../reviews/milestone-4-delivers-review-response.md).
- [The review of `main` and the two branches of 2026-12-30](../reviews/milestone-4-branches-review.md), and [what was done with it](../reviews/milestone-4-branches-review-response.md).
- [The function with a smaller window, as a spike](../../spikes/windows/README.md).
- [The whole call, as a spike](../../spikes/wholecall/README.md).
- [A dictionary, as a spike](../../spikes/dictionary/README.md).
- [The test of step 5, as a spike](../../spikes/callbycall/README.md).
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
  caller can go on with `Z_NO_FLUSH` to the same end. **That is of the
  streams this trial ran.** A call with `Z_FINISH` can also return an
  error, "needs a dictionary" or "no memory": the obligations say
  when.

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
  proving it. **Looked into, and decided by the owner on 2026-12-28:
  the milestone asks for no theorem of it.** It is kept as a trial of
  zlib in step 5's spike.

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
revised on four reviews. It is a draft of trusted text, it is not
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
24. **What a call that stops with input left has settled.** A call
    that returns `Z_OK` or `Z_BUF_ERROR` and did not use all it was
    given has settled the next byte of the data. Either one byte is
    the next byte of the data of every stream that begins with `I`. Or
    in every such stream a byte follows `I`, and that byte is the next
    byte of the data. Where no stream begins with `I` this says
    nothing. **Added on 2026-12-26, to be tried in the spike, by the
    owner's decision,** as the fourth review worded it.
    - **Why.** 17 lets a call stop when its room is full, and room for
      nothing is full at once. Without 24 a decoder with no room could
      stop before bytes that zlib reads: after a header with a byte of
      a block unread, at the header of a whole stream, or in the middle
      of the lengths of a stored block. Then `uncompress2` could answer
      "buffer error" where zlib answers "bad data", or say fewer bytes
      were used.
    - **The first case** is a literal or a copy that waits for room.
      **The second** is a stored block, whose bytes stay in the input
      until they can be copied. The rule names neither: it says only
      what the bytes used settle.
    - **It is of the bytes used and not of the bytes offered.** The
      caller may change the bytes a call did not use. The rule the
      assistant had tried judged a call by all it was offered, and the
      fourth review showed two wrong runs that met it.
    - **It does not say at which byte a call stops.** A decoder that
      reads further than zlib meets it. Exact timing stays with the
      function and the test call by call.
    - **What a client uses** is a simpler fact that follows: such a
      call has not written all the data of any stream that begins with
      `I`. So when `uncompress2` answers "buffer error", every stream
      that begins with the bytes used has more data than the room.
    - **On test by a stand-in.** The rule speaks of every stream that
      begins with `I`, so it cannot be run as it is written. What was
      run asks zlib, at each call that goes on with input left, whether
      it has a byte in hand or will write the next byte of input as it
      is. See the spike.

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
23. **A header is taken when it is in hand.** For a zlib stream, when
    two bytes or more are in hand, the first two have been used when
    the call returns. For every flush value, any room, and whatever
    the allocator answers. **Added on 2026-12-26, by the owner's
    decision.** The third review showed that without it a decoder with
    no room could leave a plain header unread, and the loop of
    `uncompr.c` would then answer "buffer error" with nothing used,
    where zlib answers "bad data" with two used. It asks for the pair
    and no more. It was tried against zlib before it was written: it
    held at each of the 40,848 calls it was tried at, and on each of the
    32 plain headers given alone.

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
    data and a byte more, and the three flush values. A check that is
    cut short is 22's.
22. **A check that is cut short is waited for.** For a zlib stream:
    when all that is in hand is a plain header, the whole Deflate data
    and fewer than four bytes after it, and there is room for the rest
    of the data, the call uses all it was given, all the data is then
    written, and it returns `Z_OK` or `Z_BUF_ERROR`, as obligation 9
    chooses. For the three flush values. **Added on 2026-12-26, by the
    owner's decision,** as the third review worded it. Without it a
    decoder could stop before the bytes of the check and answer that
    it could do nothing; and without its return value a decoder could
    answer "bad data" before the fourth byte, where zlib waits. It was
    tried against zlib before it was written: it held at each of the
    19,336 calls it speaks of. **Its scope is narrow on purpose:** the
    32K window, a plain header, and not `Z_BLOCK` or `Z_TREES`. The
    review ran zlib outside each, and there zlib does otherwise.
13. **Draining.** If all the data
    was in what had been used before the call, some of it is not yet
    written, and the call is given room, it writes something. Without
    this a decoder could hold output back for ever. **With every flush
    value, `Z_FINISH` too, since 2026-12-28,** by the owner's decision
    on the sixth review. Before that it was of `Z_NO_FLUSH` and
    `Z_SYNC_FLUSH`. zlib does it with `Z_FINISH`, on test, and the
    function is proven to meet it so.

**25 and 26, of data that must have been written, are part of this
text since 2026-12-29.** The sixth review found that nothing above
makes a call write the data of blocks it has used, with room for it,
and gave the two rules. The owner decided that they become
obligations. They were drafts beside the text from 2026-12-28, and
were joined to it by the owner's decision on the seventh review. They
are of a call that goes on, with any flush value.

- **25. Whole blocks.** If the bytes used begin with whole blocks,
  the data of those blocks is written, as far as there is room. The
  stream's last block may be among them: a call that has used it and
  goes on is waiting for the check.
- **26. A stored block so far.** If after whole blocks the bytes used
  hold the head of a stored block and some of its bytes, those bytes
  are data and are written, as far as there is room.
- **They are `delivers` of the Rocq text, and the obligations whole
  are `obliged`:** 0 to 10, 13 and 15 to 24, which is `meets`; 25
  and 26; and 27.
  They say what the format's blocks are with `block_body` of the
  trusted text, and add nothing to that text.
- **The function is proven to meet them, since the night of
  2026-12-28:** `run_delivers` of `spikes/wholecall/WholeDelivers.v`,
  for a zlib stream and a raw one, and `spikes/dictionary/DDelivers.v`
  with a dictionary. Done while the owner was away, on the branch
  `milestone-4-delivers`. **The seventh review read the proofs** and
  found no premise in them that assumes what is to be shown.
- **The proof found 25 false of zlib as the assistant first wrote
  it, and it is corrected.** It took every byte after the first two
  of a zlib stream for Deflate data. After a header that names a
  dictionary the next four bytes are the identifier, and three of
  them can be, read as Deflate, a whole block of one byte. zlib
  writes nothing there, and is right to. **The Deflate bytes of a
  zlib stream are now those after a header that names no
  dictionary.** After one that does, the rules say nothing until the
  dictionary is given, and from there they are said in the two
  drafts for a dictionary, `DObligations.v` and `DRawObligations.v`
  of `spikes/dictionary`. A run of zlib that shows the fault is kept
  in `spikes/streamobligations`, proven refused by the first wording
  and let by the corrected one. **The owner took the correction on
  2026-12-29,** on the seventh review.
- **As in `meets`, they are said of calls that were given bytes.**
- **What they do not say:** when data is written inside a block with
  codes that is not whole; and anything of a raw stream given a
  dictionary at another time than its start.

**27, of a first block of the type the format keeps back, since
2026-12-29.** At the start of a raw stream, or after the two bytes of
a zlib header that asks for no dictionary: when the first byte of the
Deflate data is in hand and its block type is the one the format keeps
back, the call uses up to that byte and no more, writes nothing, asks
for no memory, and returns `Z_DATA_ERROR`. For every flush value and
any room. The header may have been used by calls before.

- **Why.** Without it a decoder may never report such a block, or may
  write bytes of its own after it, or may report it rightly and write
  bytes of its own in the same call, and meet 1 to 26: three runs,
  proven in `BadData.v` of the spike. The third is the seventh
  review's. 27 refuses all three, and zlib's own run keeps it.
- **It is narrow on purpose,** as 19 is for two bytes that are no
  header. Of other bad Deflate data the text still does not say when
  it is reported or what may be written before it is: when an error
  is reported is the function's to say. A rule that forbids all
  output at an error would be false of zlib, which rightly writes the
  data that came before.
- **Tried against zlib before it was written,** at every window the
  numbered set uses and not at 32K alone: 135,936 schedules, on both
  builds of zlib, and the function answers the same. Three wrong
  rules and five wrong answers each break the check.
- **The function is proven to keep it:** `run_refuses_reserved` of
  `spikes/wholecall/Reserved.v`. And every run of the function is
  `obliged`: `run_obliged` of `WholeObliged.v` there.
- **zlib's 30 kept runs are checked against the obligations whole.**
  Each is a run of the function, call for call, by computation, and
  so is `obliged`. Before, each was proven to meet `meets` only, by
  hand.

### How much can be written

11. **No more than 1,032 bytes written for each byte used,** at every
    call. This is what bounds the output of an input that is no stream.
    The number is zlib's own for the format. It is kept apart from the
    obligations so that nothing else rests on it. The review's
    suggestion for the proof: a match of at most 258 bytes costs at
    least two bits, a literal at least one, a stored byte eight; and
    the count has to hold at every call, with a copy pending, at a
    refusal, and on input that is bad or cut short.
    - **Proven of the function, for every input:** `run_expands` and
      `raw_run_expands` of `spikes/wholecall`, and with a dictionary
      `DExpands.v` of `spikes/dictionary`. **Not proven of zlib's C:**
      that is still to be established.
    - **It does not follow from the obligations.** The eighth review,
      of 2026-12-30, made calls that are `obliged` and write 4,129
      bytes for four bytes used: `Expansion.v` of
      `spikes/streamobligations`. The four bytes begin no stream, the
      call refuses them, and the text says nothing of what is written
      with such a refusal but for a first block of the reserved type.
      It is an example made by hand, of the text; it is not what zlib
      or the function does. **So a caller that relies on the bound is
      to be given it beside `obliged`,** as the proof that a loop ends
      on any input is. The owner's decision to state the bound apart
      is kept.

### The life of a stream

`inflateInit2` asks for memory once. Refused, it returns `Z_MEM_ERROR`,
and there is nothing to call and nothing to end. Granted, `inflateEnd`
returns `Z_OK` and gives back the state once, and the window once if a
call was granted it and not otherwise. The state and the window are told
apart. When memory is asked for is left to the function, and who owns
which bytes to Layer 3.

**`lives` says `meets` of the calls, and `lives_obliged` says every
obligation.** `lives` was written when `meets` was the whole of the
obligations. The eighth review, of 2026-12-30, showed a life that
`lives` takes and whose one call breaks obligation 27. `lives` is kept
for the proofs that stand on it. A client is to be given
`lives_obliged`: `lives`, and `obliged` of the calls. The function is
proven to have it, with the bound beside: `life_lives_obliged` of
`spikes/wholecall/WholeLife.v`. With a dictionary the same is
`dlives_obliged` and `rlives_obliged` of `spikes/dictionary/DLife.v`,
proven of the function in `DLifeObliged.v` there. By the owner's
decision of 2026-12-30, on that review.

### The caller's loop

14. **A theorem, about a loop that is written down.** The loop keeps the
    input a call did not use and gives it again first. It gives some
    input while any is left, and room for at least one byte, at every
    call. It uses `Z_NO_FLUSH` or `Z_SYNC_FLUSH`. It stops at any return
    but `Z_OK`. A caller that waits for more input to arrive, or uses
    `Z_FINISH`, needs another rule.

    **Every request for memory is granted.** The Rocq assumes it, and
    an earlier text here did not say so. With a stream of ten bytes,
    nine of them given first and the window refused, the loop stops at
    `Z_MEM_ERROR`.

    - **For input that begins with a stream of `N` bytes with `M` bytes
      of data:** the loop makes at most `N + M + 1` calls, and when it
      stops it is with `Z_STREAM_END` and exactly the data. For a zlib
      stream `adler` is then the Adler-32 of the data. Of a raw
      stream's `adler` nothing is said.
    - **For any input:** the calls are at most the bytes used plus the
      bytes written plus one. With obligation 11 that is at most
      `1033 × n + 1` calls for an input of `n` bytes. **Obligation 11
      is asked of the two histories at every call:** all the bytes
      written so far against all the bytes used so far. It cannot be
      asked of one call alone, which may write output that was pending
      and use nothing.

    The first two are proven from the obligations in the spike, with no
    decoder in hand. The bound is the collaborator's. On the fixed set
    it held in every one of 17,928 loops, and was met exactly in some.

    **What is proven bounds runs that have happened.** That the loop, as
    a program, can always take its next step, and so does reach a stop
    within the bound, needs the function. It is part of step 6.

### The same end however it is cut

With the window of 32K and every allocation succeeding, two loops of
that kind over the same input, where that input begins with a stream,
come to the same data, the same extent of the stream, the same return
value and, for a zlib stream, the same checksum. What they asked of the allocator may differ.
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

**Since the third review it has a clause for a check that is cut
short,** with obligation 22: with room for the data the answer is "bad
data", with all the data written and all the source used.

**Since the fourth review it has a clause for a short source.** A
source of two bytes or fewer, or of fewer than six that begin with a
header that names a dictionary, is "bad data", with all of it used and
nothing written, whatever the room. The collaborator proved that the
loop of `uncompr.c` gives it, from the obligations as they stood before
24. So the relation, taken apart from the calls, no longer takes
"buffer error" with nothing used of a plain header alone.

**Since the fifth review it says when "buffer error" may be said.**
Every zlib stream that begins with the bytes used has more data than
the room. The words are the review's, of 2026-12-27, and the owner
took its decisions. It is proven for the loop of `uncompr.c` from
obligation 24 at the last call, and a stand-in for it held of zlib at
8,593 calls of `uncompress2` on sources cut short. So the
relation, taken apart from the calls, no longer takes "buffer error"
with two bytes used of `78 9c 03` and a destination of no bytes.

**One thing the draft still lets by,** which the same review found:
all of a body taken by a call with no room. `uncompress2` then answers
"bad data" with six bytes used, where zlib answers "buffer error" with
four. The run is kept in the spike and is to be in the tests of step
5. How far a call may read ahead with no room is an open point below.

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
revised on 2026-12-25. Reviewed again on 2026-12-26, and revised.
Reviewed a third time that day, on the open questions, and two rules
added on the owner's decision. Reviewed a fourth time that night, on
the owner's decisions: a rule added to be tried, and a clause of the
second relation. Not read by the owner.

- **What is there:**
  [spikes/streamobligations](../../spikes/streamobligations/README.md).
  The obligations and the life of a stream, 164 lines that are not
  comment; the second relation for `uncompress2`, in two files of 67
  and 36; the caller's loop and the loop of `uncompr.c`, proven from
  the obligations; twenty-six runs of zlib proven to meet them; twenty-three
  runs that are wrong on purpose proven to fail; and a trial of every
  rule against zlib.
- **The second review found two more gaps.** A header that names a
  dictionary, given in pieces, could be refused for good: closed by
  obligation 20. **A whole wrong check with room for exactly the data
  could be answered "buffer error",** where zlib answers "bad data":
  closed by obligation 21 and a new clause of the second relation, on
  the owner's decision of 2026-12-26. The review's two runs now fail,
  and the loop of `uncompr.c` is proven to give the new clause.
- **The third review closed the narrower gap that was kept, and found
  one more.** A check that is cut short, with room for the data, is
  waited for: obligation 22, with a clause of the second relation. A
  plain header is taken even when there is no room: obligation 23.
  Both are on the owner's decision of 2026-12-26, and both were tried
  against zlib first.
- **The fourth review found that the wider rule the assistant had
  tried let two more wrong runs by,** both with room for nothing, and
  gave a stronger one. It is obligation 24, in the text to be tried,
  on the owner's decision of 2026-12-26. The three runs now fail, and
  four runs of zlib that leave input unread are proven to meet the
  text. **The second relation has a clause for a short source,** on
  the same decision, with the collaborator's proof that the loop of
  `uncompr.c` gives it.
- **Two limits are kept, and one thing is open.** A decoder may ask
  for a window at a wrong check and be refused, which the third review
  said to keep, since when memory is asked for is the function's. 24
  does not say at which byte a call stops, which the fourth review
  said to leave to the function. Each has a run or a note in the
  spike. The second relation, apart from the calls, took a wrong
  answer of a byte of a block with no room: it has a clause against
  that since the fifth review. And a call may still take all of a
  body with no room: an open point below.
- **The review settled one open point.** With less room than the data,
  what `uncompress2` answers follows from the text. The collaborator
  proved it, and the proof is kept in the spike.
- **Each of four reviews has found a wrong decoder that met every
  obligation,** and the assistant found one more after the third. The
  fourth review read 20 to 23 as Rocq and found no change needed, and
  the owner took them as written. 24 and the clause for a short source
  are the fourth review's rules. The fifth review, of 2026-12-27, read
  both as they stand in the text and kept them. It found a wrong
  result of `uncompress2` that still meets the draft, and gave the
  clause that "buffer error" needs more room, which no review has seen
  as it stands in the text.
- **What the first review found:** five kinds of wrong decoder that the
  first text let through. Each is now a run that fails.
- **What is left of the step:** the owner reads the text. Then the
  definitions that are agreed, and the lemmas a client can use, go to
  `spec/api`. By the owner's decision of 2026-12-26 the Rocq stays a
  draft until then, and step 4 goes on meanwhile.
- **Not done:** reading notes for the manual's entries for
  `inflateInit`, `inflateInit2`, `inflate` and `inflateEnd`. The source
  of each obligation is said beside it, and that is a start.
- **By the owner's decision the two-call proof of step 3 does not wait
  for this.**

**3. Can the state between two calls be tied to zlib's C state?**
**Yes, for one slice. Done on 2026-12-26,** as a spike in the tree:
[spikes/twocalls](../../spikes/twocalls/README.md). When the step was
planned, no proof had gone through a call that leaves mid-stream and a
second call that takes it up. It was the risk the design of Milestone 3
recorded. The plan as it was comes first below, and then what was done.

- **What existed.** `spikes/needbits` proves one call that reads a byte
  and returns for lack of input. `spikes/initclient` and
  `spikes/storedblocks` prove one call over whole streams of stored
  blocks.
- **What was planned.** One proof in scratch, of two calls of `inflate` on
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
    contract for every call, with a caller that makes a call for each
    byte, beside the caller that makes two. **That is at most five
    calls:** no call may be given a byte past the five.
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
  - **The third review accepted the contract for this slice,** and the
    owner took that on 2026-12-26: exit criterion 2 stays met. It
    asked for three things to be said wherever the result is quoted,
    and the spike's README now says them.
    - **Which fields are tied to the bytes read.** Those the predicate
      names, for a fixed stream, state, allocator and `wrap`. That the
      window's size is nought does not say its pointer is null.
    - **What comes back of the room for output.** The room, with
      nothing promised of its bytes. The counters are machine numbers,
      taken not to wrap.
    - **What kind of proof it is.** Of functions, with their jumps
      removed and their copies split, for a block that starts on a
      byte with no bits held and no window. The callers use
      `Z_NO_FLUSH`. There is no whole program, and nothing about a
      loop ending.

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
  - **Three callers are in this work, and they differ:** the loop the
    first proofs were about, the caller the trial runs, and the caller
    of obligation 14. The spike names them and keeps a run that tells
    two apart. **Both halves of obligation 14 are now proven of its own
    caller,** for the function in the decided shape: `OneCaller.v`.
    The caller the trial runs is still another. It calls again with
    what is left of a piece.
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
  - **Not done:** setting a dictionary, and the tie to zlib's C. The
    flush values and the window's allocation are explored on a
    branch, as said below. The zlib wrapper is done in a first form,
    as said above.
- **Smaller windows, explored in the night of 2026-12-26,** on the
  branch `milestone-4-windows`:
  [spikes/windows](../../spikes/windows/README.md). The collaborator
  reviewed it on 2026-12-27 and took it as an exploration; its trial
  and its account of the first switch were corrected on that review.
  - **What zlib does with a copy,** from its source and on test.
    With room, a copy may reach back over all that the present call
    has written, and then into the window, which holds the last
    bytes written before the call. With no room left the copy is not
    looked at: the next call looks. A copy that the room cut is
    looked at again by the next call that has room, against the
    window alone.
  - **So "the same end however it is cut" is false of zlib at a
    window smaller than a distance in the stream.** Given room for
    everything the stream comes to its end; with the room cut before
    the copy, or in it, the next call refuses. This is the condition
    step 6 names for smaller windows, that enough history is kept,
    seen from the caller's side.
  - **The state carries the four windows apart,** as asked above: the
    one asked for is an argument; the header's is read by the
    wrapper; the history is the data written before the call; and
    what the present call has written is counted from there. Two
    numbers are kept more than the function with room keeps.
  - **On test it is what zlib does, at each of 324,464 calls,** at
    every window from 256 bytes to 32K and the header's own, raw
    streams and zlib streams, on inputs made for it. With 32K it is
    proven to be the function above. With any window, what it has
    written is proven to be the start of the stream's data.
  - **Not done of windows:** a dictionary, which fills the window
    before any data; `Z_FINISH`; the window's allocation; and inputs
    kept as files, which step 5 asks for. The spike makes its inputs
    at each build, the same each time.
- **The whole call, explored on 2026-12-27,** on the branch
  `milestone-4-whole-call`:
  [spikes/wholecall](../../spikes/wholecall/README.md). The
  collaborator reviewed it on 2026-12-27 and held it for the order in
  which memory is given back, which is corrected. The owner has not
  read the function.
  - **What is added to the function:** the return value by flush
    value; whether the window is asked for, and that every call
    after a refusal returns `Z_MEM_ERROR`; the two counters; and
    `adler`. Each rule is zlib's code as read. It answers in the
    record of the obligations.
  - **What is kept between calls more than before:** whether the
    window is not yet asked for, made, or refused; and the two
    counters, which stay behind what was used when a call is
    refused memory.
  - **On test it is what zlib does, at each of 3,567,808 calls,**
    with `Z_NO_FLUSH`, `Z_SYNC_FLUSH`, `Z_FINISH` and a mix, with the
    window granted and refused, raw streams and zlib streams.
  - **Not done of the whole call:** `Z_BLOCK` and `Z_TREES`; smaller
    windows, which are on another branch; a dictionary set; and what
    `inflateInit2` and `inflateEnd` ask and free.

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
- **The set is fixed and numbered,** and kept in the repository: the
  inputs, the ways each is cut, the fields compared, the windows, the
  allocator's answers call by call, and the differences planted. A
  change to any of them is a new number. Exit criteria 3 and 4 are of
  a set by its number.
- **Also in the set:** calls with room for nothing; calls made after an
  end, an error or "needs a dictionary"; and a caller that changes the
  bytes a call did not use before it gives them again.
- **Which window a zlib stream has.** The one asked for; or, with
  nought asked for, the one its header names. Of a header that names a
  larger window than was asked for, the manual says only that
  `inflate` "may return with a Z_DATA_ERROR": what zlib does there is
  for this test to find and for the function to say. A raw stream has
  only the window asked for.
- **"The same place",** for the hypothesis above, is: the same kind
  of stream and the same window asked for; the same dictionary set, or
  none, at the same place; and the same bytes used and the same bytes
  written since `inflateInit2`.
  - **Worded anew on 2026-12-28, by the owner's decision on the sixth
    review, for what was tried:** the 32K window, no dictionary given,
    every request granted, the same bytes used and written, both runs
    live or both refused, and the same later calls. **It is a trial of
    zlib, and the milestone asks for no theorem of it.** `data_type`,
    what is asked of the allocator and what `inflateEnd` gives back
    are not compared.
  - **What is compared from there is what the calls do with the
    stream:** what each returns, uses and writes, and the counters.
  - **What is asked of the allocator, and what is given back, is not
    compared between the two runs.** Each run is checked against its
    own history: the window is given back if that run was granted it,
    and not otherwise. The other way would be to compare only runs
    that hold the same pieces.
  - **A pair that shows why,** kept as two runs in the spike: nine of
    the ten bytes of the stream of `aa`, room for the two letters,
    every request granted. With `Z_NO_FLUSH` zlib asks for the window,
    and with `Z_FINISH` it does not. Both runs have then used the same
    nine bytes and written the same two, and both end at the same last
    byte. `inflateEnd` gives back two pieces in the first and one in
    the second. So the same bytes used and written do not make the
    same cleanup. The same end however it is cut is not touched by
    this: it says what the allocator was asked may differ.
  - **Clarified on 2026-12-26,** on the fourth review. An earlier text
    here asked that every request so far be granted in both runs, and
    said nothing of the kind of stream or of a dictionary.
- **The limit of a minute** is of the extracted function given each of
  the fixed inputs whole, in one call with room for all its data, on
  the machine the checks run on. The spike of step 4 times that in
  every build. **The fixed inputs are the 2,988 of the differential
  test,** both of no bytes among them, by the owner's decision of
  2026-12-28. The inputs made for the numbered set are not among
  them. A timing is one run.

Estimate: four days.

**Done in the night of 2026-12-27, on the branch
`milestone-4-step-5`:**
[spikes/callbycall](../../spikes/callbycall/README.md). The owner was
away. No review has seen it, and the owner has not read it.

- **The function is one function.** Before this the whole call, with
  the flush value, the memory and the counters, was of the 32K window;
  and the function with a smaller window had neither. The spike puts
  the first around the second and changes neither. **Asked for 32K it
  is proven to be the whole call of `spikes/wholecall`, call for
  call,** on no axiom. So the theorems of step 6 are about the
  function the test runs. At a smaller window nothing ties the two.
- **The set is numbered: set 1.** 4,209 inputs,
  327,566 cases, 2,784,461 calls. The spike keeps the number,
  what makes the inputs, the ways of cutting, the fields, the windows,
  the allocator's answers, the kept runs and what is planted, with a
  SHA-256 of the inputs and of the cases. The test makes the set at
  each run and fails unless it is the set of that number. **The cases
  themselves are not kept as a file:** they are about 1.3 GB of
  text.
- **On every case of the set the function gives what zlib gives,** at
  each call: the return value, the bytes used and written, the bytes
  asked of the allocator, `total_in`, `total_out` and `adler`; and for
  each case the data and what `inflateEnd` gives back. zlib is built
  with the checkers, and again plainly.
- **Each case that the list above names is in it,** as a kept run with
  zlib's answers written out: the pending copy; the two streams of F1
  paused a byte either side of where zlib's answer changes; a distance
  too far back with exact room; the runs of `aa` of the fifth trial,
  where what is asked of the allocator depends on how the calls are
  cut; and the run of open point 3. **The allocator's answer is drawn
  for each call of each case:** every request granted, every one
  refused, or a mix.
- **Since 2026-12-29 each case of set 1 whose answers were drawn as
  granted or as a mix is also run again with every request refused,** by a target of the
  spike's own, as the sixth review asked: 245,608 cases
  and 2,087,555 calls, none different.
  160,182 of them come to a request, at calls from
  the 1st to the 41st; none comes to a second, and each call after
  the refusal returns `Z_MEM_ERROR` and does nothing. **It is beside
  the set and not part of it:** the set keeps its number, and exit
  criteria 3 and 4 are not of this run. **The seventh review kept it
  so,** and asked for more, which is done: the 16 kept runs are run
  with it as they are, and 16 copies of them with every request
  refused, since 8 of the 10 that are granted a window had no case
  like them among the refused; each copy is refused the window by
  the call that was granted it. What is run is kept as a count and a
  digest, `REFUSED.json`, and the run fails if a case is lost, is
  still granted, or if the cases never show a thing its list names.
  The digest is the one the review made for itself.
- **Since 2026-12-29 each row is also checked by the case alone,**
  zlib's and the function's apart: each request is for the window's
  size, no second window is made, and a window is given back exactly
  when one was granted. The review asked for it, since the function's
  driver makes the size and the names. It holds of every row of set
  1. And zlib alone is asked which window settings it takes: -15 to
  -8, 0, and 8 to 15, which are the ones the cases ask for. **The
  seventh review found the check read the header as the case first
  gave it,** and a caller may change bytes that no call has used: a
  row of zlib's that asked rightly for 1,024 bytes was refused by
  the check. It now reads the header as the caller gave it at each
  call. It also follows each stream as not yet asked, granted or
  refused, for any mix of the allocator's answers: a first
  `Z_MEM_ERROR` has to come with a request, a call that asks has
  written something, and none asks twice. No saved row of either
  whole run is refused by it.
- **Inputs with header windows from 256 bytes to 32K** are made for
  it, by zlib's own deflate and by hand.
- **`data_type` and `msg` are recorded,** and are the same in the two
  builds of zlib.
- **Planted differences are caught:** one in each of the nine fields
  compared, each reported by its case, call and field, and nothing
  else. 13 wrong versions of the function are each told
  from zlib.
- **Which window a zlib stream has, found:** the one asked for; with
  nought asked for, the header's. **A header that names a larger
  window than was asked for is refused at the header,** with
  `Z_DATA_ERROR` and the two bytes used. The function says so.
- **The limit of a minute:** 10.7 seconds for all
  2,988 fixed inputs, each whole in one call, timed once.
  **Corrected on 2026-12-28:** this said 10.5 seconds for 2,986 fixed
  inputs "of at most 3,000 bytes". The 2,986 were every fixed input
  but the two of no bytes, with the five of more than 3,000 bytes
  among them. The sixth review found it.
- **"The same place" was tried directly, against zlib, and as worded
  above it does not decide what follows.** At 594 of
  93,736 places with two runs or more, the later calls
  differ. All are of one kind: one run was refused with
  `Z_DATA_ERROR`; the other read the same bytes with no room and
  passed over a copy from too far back. To a call with no room the
  first answers `Z_DATA_ERROR` and the second `Z_BUF_ERROR`. **With a
  refused run taken as a place of its own, no place differs,** of
  95,624. This is at 32K, with no dictionary and every
  request granted, and nothing is proven. **The words above have a
  word about a refusal since 2026-12-28,** and the hypothesis is no
  longer asked for as a theorem. The 93,736 are groups: a place with
  one list of later calls. There are 22,222 places.
- **Not in it:** a dictionary set, which is step 7's; and
  `inflateInit2` refused its state, which the trial of `uncompress2`
  in `spikes/wholecall` has.

**6. The theorems.**

- The function meets every obligation of the text as agreed: now 0 to
  10, 13, and 15 to 24. **25 and 26, decided on 2026-12-28, are drafts
  beside the text, and are proven of it since the night of
  2026-12-28:** see step 2. **24 is new. A proof that the function
  meets it at every call is**
  in `spikes/shortread/CallSettles.v`, written in the night of
  2026-12-26. Before that this item said that
  how hard it would be was not known, and that the work was expected
  where bytes taken and bits read are not the same thing. A call of
  the function stops with input left in three places: data that waits
  for room, a copy from too far back that was passed over, and a
  stored block with no room. Each is shown to settle the next byte,
  for every stream that begins with the bytes taken. What the function
  was already proven to write of such a stream did most of it. The one
  new fact is that the bits left of a stored block are whole bytes.
- **The function with the whole call's answer meets every one of
  these obligations, for a zlib stream and for a raw Deflate stream.
  That is proven** in
  `spikes/wholecall`, written on 2026-12-27. The review of that day
  rebuilt it and found that the proof reaches the obligations as
  they stand.
  `every_run_meets` and `every_raw_run_meets_and_expands`: whatever
  calls are made, the function answers each, and the run is such as
  the obligations' own `meets` asks: 0 to 10, 15, 17 and 24 of "what
  is never done", and 13, 16 and 18 to 23 of "what is always
  done".
  - **Most of it follows from the theorems of step 4** and one
    invariant over the calls. 13, 16, 21 and 22 needed one new
    lemma: a call with the rest of the data in hand, and room for
    it, finishes the data from wherever the calls before left the
    stream. 4 and 15 needed a statement of what holds after a
    refusal.
  - **For a raw stream** the clauses of a header, a check value
    and a dictionary say nothing, and the rest follow from step 4's
    lemmas about the function for the data. One fact was new: after
    the end of a stream, a call given bytes ends it again and takes
    and writes nothing.
  - **If a clause of the text changes, its proof there is done
    again.** The text is a draft.
- **The other items of this step each have a proof on that branch,**
  in the same spike and seen by no review. Each is of a zlib stream
  and of a raw Deflate stream alike, but `uncompress2`, which is of
  a zlib stream as zlib's is.
  - **The life of a stream:** `life_lives`. `inflateEnd` is a
    function of what the function keeps: it gives back the state,
    and the window if it was made.
  - **Obligation 11:** `run_expands`, and `raw_run_expands` for a
    raw stream. An item adds at most 129
    bytes for each bit it uses, a pair of 258 bytes using two bits
    at least. So this item's other ways round are not needed.
  - **The caller's loop, as a program:** `caller` in
    `WholeLoop.v`. Its answer is that it stopped, that its count of
    calls ran out, or that a call answered nothing. The last never
    happens; it stops within `1033 × n + 1` calls on any input of
    `n` bytes; and on input that begins with a stream it stops with
    `Z_STREAM_END`, the data and the stream.
  - **The same end however it is cut:** `same_end_however_cut`,
    of two such callers.
  - **`uncompress2`:** `uncompress2_fn_meets`. The function run in
    the pattern of `uncompr.c` returns, whatever the source, the
    room and the allocator; and meets `uncompress2_calls`, the
    second relation, and Milestone 2's relation. On test it gives
    what zlib's `uncompress2` gives.
  - **What these are not:** proofs about zlib's C; or proofs
    against texts the owner has read.
- The lives of the function's streams meet the obligations on the life
  of a stream: what is asked for, and which pieces are given back.
- Obligation 11, the bound of 1,032, for every call of the function.
  **If it stays open, another argument that the loop ends on any finite
  input will do:** a measure that goes down at every call, or a finite
  bound proven apart from 1,032. A bound in terms of what has already
  been written does not by itself show that a loop stops.
- The caller's loop, as a program over the function: it can take its
  next step after each `Z_OK`, and so reaches a stop within the bound,
  for a stream and for any other finite input. **Its answer tells
  apart a real stop, a list of calls that ran out, and a failure
  inside.**
- The same end however it is cut, with the 32K window and allocations
  succeeding. **For a smaller window it is not asked.** The function
  carries smaller windows and the test runs them. A theorem for them,
  under a condition that enough history is kept, is done only if there
  is time.
- `uncompress2`, as the function run in the pattern of `uncompr.c`,
  with its lengths those of the calls, meets the second relation.
  **For lengths that fit an `unsigned`,** as the text of the calls has
  it. Larger ones, which the C gives in parts, are not in this
  milestone.

Estimate: six to ten days. This is the largest step and the one whose
size is known least.

**7. Dictionaries.** `inflateSetDictionary`, as a stage of its own:
its obligations, its part of the function, its cases in the test, and
its theorems. Until it is done the model returns "needs a dictionary"
with the identifier and stops there. Estimate: three days.

What the stage has to say, and this text does not yet. Each is to be
tried against zlib before it is written, as every rule is.

- **When "needs a dictionary" stops being final.** Obligation 8 makes
  it final for calls of `inflate`. After a dictionary is taken, the
  next call goes on.
- **A dictionary that is taken:** against which identifier it is
  checked, and how its bytes stand as history for what is decoded
  next.
- **A dictionary that is refused:** what is returned, and what the
  stream is good for afterwards.
- **Memory refused** while the dictionary is taken in.
- **Going on:** what the check at the end of the stream is a check of.
- **Examples of its own that must pass,** as each stage before it has:
  a stream with a dictionary decoded whole and in pieces, a wrong
  dictionary, and memory refused.

**Explored on 2026-12-27, on the branch `milestone-4-dictionary`:**
[spikes/dictionary](../../spikes/dictionary/README.md). The
collaborator reviewed it on 2026-12-27 and held it for corrections,
which are made. The owner has not read it. Nothing of it is an
obligation yet.

- **Each point above was tried against zlib as a rule,** and each
  rule held: 5,132 scripts of calls, 3,125,566 calls. A dictionary is
  taken only at a request, and only if its Adler-32 is the
  identifier. A refused one changes nothing, and the right one can
  follow. Memory refused then kills the stream. The check at the end
  is of the data alone.
- **Its part of the function is written,** beside the whole call, and
  on test gives zlib's answer at each of 428,397 calls compared. With no
  dictionary set it is the whole call: proven.
- **Two theorems about the end of a stream.** The bytes the
  function for the data took are a series of blocks with the
  dictionary before them, by the trusted relation, giving the data.
  And the bytes the whole call's answers say were used are a whole
  stream with its dictionary, by a draft of what that is, with the
  data what the calls after the dictionary wrote. Every request
  for memory is granted there. Neither is of a refusal, the
  counters or the obligations.
- **Found, and for the owner:** a dictionary can be given twice, and
  both are then history; for a raw stream a dictionary can be given
  at any time, and where a live stream has data waiting what follows
  is not in the function;
  and what the trusted text for a stream with a dictionary is. The
  spike's README lists them.

**Added in the night to 2026-12-28, on the branch
`milestone-4-step-7`,** while the owner was away. No review has seen
it.

- **A dictionary is stored blocks, to the function: proven.** Blocks
  that hold the dictionary, read from the start of a raw stream, leave
  the function where `inflateSetDictionary` does. So the invariant
  that steps 4 and 6 stand on holds after a dictionary, of any length.
- **Three of the four promises the owner asked to be obligations of
  their own are proven of the whole call's answers,** on no axiom, for
  a zlib stream after its dictionary and for a raw stream given one
  first: what is written begins the data; a refusal is only of bytes
  that begin no stream with that dictionary; and a whole stream, given
  with room for its data, comes to `Z_STREAM_END`. Progress is proven
  only as "every call answers".
- **A first draft of the obligations,** for a zlib stream:
  `spikes/dictionary/DObligations.v`. Where a stream stands is said
  outright: open, asked, going or dead. It has D0 to D5, D7 by how a
  refused call moves nothing, and the three promises above with "an
  end is an end". Eight runs that break a rule are each proven
  refused.
- **The function is proven to meet the draft,** later the same night:
  `spikes/dictionary/DMeets.v`, on no axiom. Whatever is done to a
  zlib stream, calls of `inflate` and of `inflateSetDictionary` in any
  order, what the function answers is a run the draft permits; and the
  function always answers. The draft was not changed for it. What had
  to be proven besides: that the function comes to a request only by a
  call that returns "needs a dictionary"; that the window is not made
  at a request; and the bounds of a call after a dictionary.
- **The draft was then made stronger,** the same night. The
  assistant read it for a wrong decoder that meets it, as each review
  has read the obligations without a dictionary, and found five kinds:
  - after `Z_STREAM_END`, or after `Z_DATA_ERROR`, a call goes on;
  - a whole right stream with a byte after it is refused, with that
    byte used;
  - the check is wrong, and other data is written in the call that
    refuses;
  - `Z_OK` with `Z_FINISH`, or with nothing done;
  - a call stops with input and room left.

  Each is refused by obligations 4, 8, 9, 12, 15 or 17 of
  `spikes/streamobligations`, which the draft had not said again after
  a dictionary. It now has a fifth phase, *over*, and those rules.
  Each was tried against zlib first, as step 7 asks:
  `spikes/dictionary/after.py`, 13,314 scripts and 401,829 calls, each
  rule held, and three rules made wrong each break the check. The
  function is proven to meet the stronger draft, on no axiom, with
  what that needed in `spikes/dictionary/DExact.v`. Eleven more runs
  are proven refused.
- **A draft for a raw stream,** after that:
  `spikes/dictionary/DRawObligations.v`. By the owner's decision of
  2026-12-27 its promise about the data is of one dictionary, given
  before the first call of `inflate`. A dictionary given at any other
  time leaves the stream where the text promises nothing more. The
  rules for a call after the dictionary are those of the stronger
  draft for a zlib stream, without the check. Each was tried against
  zlib first: 27,756 scripts of a raw stream, 759,915 calls, each rule
  held, and three rules made wrong each break the check. The function
  is proven to meet it, on no axiom: `DRawMeets.v`. Thirteen runs are
  proven refused. Nothing new had to be proven of the function for the
  data.
- **The counters, and three rules of what is always done,** later
  the same night. The counters are in both drafts as obligation 10
  has them. A reader that the assistant started, with no part in the
  drafts, then found wrong decoders that met them: the drafts had not
  said again obligations 13, 21 and 22. They now do. Each rule was
  tried against zlib first: 50,350 scripts of both kinds of
  stream and 1,374,401 calls, each rule held, and 13 rules
  made wrong each break the check. The function is proven to meet both
  drafts as they stand, on no axiom.
- **The life of a stream with a dictionary,** before morning:
  `spikes/dictionary/DLife.v`. The reader's last finding was that
  nothing says `inflateEnd` gives back the window that
  `inflateSetDictionary` asked for. The draft says of both kinds of
  stream what `lives` says without a dictionary, counting a window
  granted to either function. Tried against zlib first, in 164,228
  scripts ended wherever a stream stands, with requests refused: it
  held, and three rules made wrong each break the check. The function
  is proven to meet it, on no axiom, and with no dictionary given it
  is proven to say what `lives` says.
- **What a call leaves unread, obligation 24,** before morning, in
  both drafts: the clause of `InflateStream.v` said of the streams
  after the dictionary. Tried against zlib first, by a decoder that is
  not zlib's C: it held at every call that went on with input unread,
  71,000 and 43,480 times of a zlib stream by its two ways
  and 113,978 and 44,070 of a raw one, and two rules made
  wrong each break the check. The function is proven to meet both
  drafts with it, on no axiom, from what `spikes/shortread` proves of
  obligation 24 with no dictionary.
- **Data kept back in the middle of a stream: found, and not
  closed.** A second reader that the assistant started found that a
  decoder may use all of a stream up to a sync flush, write none of
  its data with room for all of it, and then do nothing. Both drafts
  are proven to let it by: `DKeptBack.v` and `DKeptBackRaw.v`. **And
  so are the obligations of step 2, with no dictionary:**
  `KeptBackPlain.v`. Obligation 13 is of a stream all of whose data
  has been used, 17 is met by using all that was given, and 24 is of
  a call that leaves input unread. A rule that would refuse it, that
  the data of the blocks used up to a flush is written when there is
  room, held of zlib 214,065 times on test, with a dictionary and
  without. It is in no text.
- **Not done then:** the drafts have no bound on a caller's loop, and
  the gap above was open. The two readings by another hand were by
  readers that the assistant started.

**Reviewed by the collaborator on 2026-12-28,**
[the sixth review](../reviews/milestone-4-steps-5-7-review.md), which
said to correct the tests and bound the window before merging. The
owner took its recommendations as the owner's own.
[What was done](../reviews/milestone-4-steps-5-7-review-response.md)
is with it.

- **Data kept back is closed as a decision, and open as a proof.**
  Rules 25 and 26 of step 2 refuse it. They are said after a
  dictionary too: in the two drafts themselves since 2026-12-29, and
  before that in `KeptBackRules.v`. The run that both
  drafts let by is proven refused by them, for a zlib stream with a
  dictionary, a raw one, and a stream with none. Tried against zlib
  first: 841,669 checks of 25 and 705,212 of 26, none broken.
  The function was not proven to meet them then. **It is, since the
  night of 2026-12-28,** with a dictionary and without:
  `the_function_delivers` and `the_function_delivers_raw` of
  `spikes/dictionary/DDelivers.v`. The seventh review read it. The
  two
  drafts after a dictionary now say, as `dmeets` and `rmeets` do,
  that the stream was given bytes.
- **The review found a second such decoder:** given two of the four
  bytes of a stored block, with room, it writes nothing. Rule 25
  alone lets it by, and the result of `uncompress2` shows it. Rule 26
  is the review's, for that.
- **13 is of every flush value,** in both drafts as in the text.
- **The window is granted once at most:** a rule of the life of a
  stream with a dictionary. The review proved that the draft let a
  raw stream be granted two. A request that was refused may be
  followed by one that is granted.
- **A raw stream given a dictionary at another time than the start
  keeps its bounds, its counters and its memory.** Nothing is promised
  of its data. A stream refused memory stays refused: a dictionary
  that is then granted returns `Z_OK`, and every later call of
  `inflate` returns `Z_MEM_ERROR` and moves nothing. Tried against
  zlib first, in 2,880 scripts. The function is proven to
  meet the draft with it.
- **A dictionary given leaves the counters and `adler` as they
  were.** Proven of the function, and checked of zlib's C at every
  call of the trials, with guards around the buffers. **The drafts
  cannot say it:** a dictionary given records no counters. It is owed
  to the contract of the C.
- **The trials took wrong answers, and no longer do.** The review
  gave six changed answers that passed. Each is now refused, with
  five more, at every build.
- **Still not said by the drafts:** a bound on a caller's loop; that a
  raw stream which is over stays over after a dictionary; and the
  data of a raw stream given a dictionary at another time than the
  start.
- **A caller's loop with a dictionary ends: proven in the early hours
  of 2026-12-29,** on the branch `milestone-4-delivers`, while the
  owner was away. The seventh review read it, and kept the caller.
  - **The drafts do not say it, and need not.** For input that
    begins with a stream it follows from each draft as it stands:
    the request within six calls, the dictionary taken, then
    `Z_STREAM_END` with exactly the data and exactly the stream, in
    `N + M + 1` calls of `inflate` at most. `DLoop.v`, with no
    decoder in it. What a loop needs of a draft is ten clauses, set
    out there once for both.
  - **Of the function, as a program:** `dcaller` and `rcaller` of
    `DCaller.v` never meet a call that answers nothing, stop on any
    finite input, and on a stream end with the data. Two callers
    that cut differently end the same, which is exit criterion 7
    said with a dictionary.
  - **The bound for other input is the one without a dictionary.**
    After a dictionary the function is proven to write no more than
    1,032 bytes for each byte used since: `DExpands.v`. So each loop
    is allowed `1033 * n` calls of `inflate`; the calls of
    `inflateSetDictionary` are not counted. Until 2026-12-29 the
    bound had 1,031 more in it, which was the proof's: the seventh
    review proved it away, by carrying the dictionary's length apart.
    It is a bound that is enough, of the function: it is not said to
    be the least, and it says nothing of the C.
  - **On zlib** the loop held in 564 loops, 164,386 calls, cut
    five ways: `loop.py`.
  - **Not in it:** a caller that is refused the window, gives a
    wrong dictionary or gives one at another time; `Z_FINISH`; and
    a caller that waits for input.

**Decided by the owner on 2026-12-27, for the obligations of this
step,** taking the decisions of
[the review of that day](../reviews/milestone-4-night-branches-review.md).
The obligations are not written yet; these say what they are to hold.

- **A zlib stream, rules D0 to D5 and D7 of the spike: adopt, with
  the phases of a stream said outright and which rule comes first.**
  - The repeated request of obligation 8 lasts until a dictionary is
    taken or memory is refused for good.
  - A call that is refused, by D1 or D2, changes nothing, a dictionary
    already taken included.
  - D5, memory refused, comes before the rule for success.
  - The request for memory that `inflateSetDictionary` makes is part
    of the life of a stream.
- **A dictionary given again.** For the pinned release it is
  permitted, with success, until the next call of `inflate` leaves the
  request. Each is checked against the identifier by itself. Each is
  put after the last, and the window keeps the end. The theorem about
  the format, of one dictionary, stays apart.
- **D6, the size of the window.** For this build, without
  `INFLATE_STRICT`: the size asked for if one was asked, and the
  header's otherwise. A header that names a larger window than was
  asked for is refused. The text is to say when a copy is tested:
  when there is room, with what the present call has written counted.
  It is not to promise a refusal as soon as a distance is greater
  than the window kept.
- **A raw stream.** The promise about the data starts with one
  dictionary, given before the first call of `inflate`. What a
  dictionary does after a failure is recorded apart: it may ask for
  memory and succeed while the next call of `inflate` still reports
  the old error. **D8, a dictionary given in the middle of a copy, is
  put off** until what is kept holds the rest of the copy's length and
  its distance and can settle a copy that was passed over against the
  new history. Both tests of it are kept.
- **The two draft relations stay in the spike.** Their shape is
  kept. Before either is trusted text: the dictionary is to be bytes
  at the trusted edge, and the data proven to be bytes; and the
  history is to be shown the same when cut to its last 32,768 bytes,
  with the identifier still of the whole dictionary. Two dictionaries
  with the same end can have different identifiers.
- **The theorems about the end are sound only where the end is
  reached.** Progress, completeness on a valid stream, refusal only
  of a wrong one, and that the bytes used begin the stream, are to be
  obligations of their own.
- **General obligations stay at 32K through step 6.** A theorem for
  smaller windows that does not depend on how the input is cut would
  need an accepted header, the usual conditions on the caller and on
  memory, and every distance within the window in force.

**8. Traceability, review and close.** An entry for every sentence of
the manual's text for the functions covered. The collaborator checks the
trusted text against the Rocq. The retrospective.

- **The entries are written, as pending:** `trace/inflate.toml`, by
  the assistant in the night of 2026-12-28, while the owner was away.
  See exit criterion 10. This is the reading that step 2 recorded as
  not done.
- **What the reading found.**
  - **Two runs of bad Deflate data that the drafts let by:** open
    point 10.
  - **Sentences that the drafts leave to the function, on purpose:**
    how much is written inside a block with codes; when the window is
    asked for, and that `Z_FINISH` avoids it when the stream ends.
  - **Sentences about a call made wrongly,** which the drafts do not
    describe: `Z_STREAM_ERROR` and `Z_VERSION_ERROR`. They wait for
    contracts for the C, with the sentences about the fields as C
    values. Five entries wait for that work, which is listed in
    `trace/waits.toml` as later.
  - **Five places where the manual says less, or other, than zlib
    does.** In each the drafts say what zlib does, or leave it to the
    function.
    - The window is said to be put off "to the first call of
      inflate". zlib asks in no call that has written nothing: in
      the run `aa_header_split` the first call is given one byte and
      asks for nothing.
    - With `Z_FINISH`, if the stream does not end, "a sliding window
      will be allocated". zlib asks for none when all that is missing
      is part of the check: the run `aa_nine_no_window`.
    - `Z_BUF_ERROR` with `Z_FINISH` is said to be for want of room.
      zlib returns it for want of input too.
    - `inflateSetDictionary` is not said to return `Z_MEM_ERROR`.
      zlib returns it when the window is refused.
    - `adler` is said to be the Adler-32 "of all output produced so
      far". At a memory error zlib has written bytes that neither
      `total_out` nor `adler` counts, which obligation 10 has said
      since the first review.
  - **None of the five is a fault in zlib's code.** Whether any is
    worth a note to zlib's maintainers is for the owner.

## Exit criteria

1. The obligations, the life of a stream and the second relation for
   `uncompress` are written in Rocq, and the owner has read them.
   **Each way a decoder is known to break a promise the text is meant
   to make has a run that the text refuses,** proven in the spike.
   **What the text lets by on purpose is listed apart,** each with a
   run and the reason it is kept. The collaborator's last review of
   the text has found no wrong decoder that meets it and is not on
   that list. **Open.** The fourth review found two more such
   decoders, and obligation 24 refuses them: the fifth review kept
   it, and the function is proven to meet it. **The sixth review, of
   2026-12-28, found two more:** one that keeps back the data of whole
   blocks, and one that keeps back the bytes of a stored block.
   Rules 25 and 26 refuse them. **The function is proven to meet
   both, since the night of 2026-12-28,** and that proof found 25
   false of zlib as first written; it is corrected. **The seventh
   review, of 2026-12-29, read them and the correction, and the owner
   joined them to the text:** the obligations whole are `obliged`.
   **That review found one decoder more,** which reports a first
   block of the kept-back type rightly and writes bytes of its own in
   the same call; with two runs of bad Deflate data that the
   assistant had written out, that made three that 1 to 26 let by.
   **Obligation 27 refuses all three,** was tried against zlib at
   every window first, and the function is proven to keep it. **What
   is still let by on purpose:** other bad Deflate data, of which the
   text says neither when it is reported nor what may be written
   before it is; that follows from decisions 1 and 7 below. The
   owner has not read the text: open point 1.
2. The two-call proof of step 3 is done, or what stood in its way is
   recorded. **Done on 2026-12-26 for the slice of step 3,** and after
   the review with a second room for output as well as a second input
   buffer. **Met, by the owner's decision of 2026-12-26:** the review
   accepted the result as one about input, and saw no reason to hold
   the model for a larger slice.
3. The function is written, extracted, and agrees with zlib on every
   call of the numbered set of step 5: its inputs, its cuttings, its
   fields, its windows and its allocator's answers. Given each fixed
   input whole, the extracted function takes less than a minute for
   all of them. **Of set 1, in the night of 2026-12-27, in
   `spikes/callbycall`:** 327,566 cases,
   2,784,461 calls, none different; and 10.7
   seconds for the 2,988 fixed inputs. **Met for set 1, by the
   owner's decision of 2026-12-28,** on the sixth review. A set with
   more cases has a new number, and this is then to be met of it.
4. The test catches each difference planted in that set, and reports
   what was planted and nothing else. **Of set 1:** nine are
   planted, one in each field compared, and the test reports those
   nine and nothing else. **Met for set 1, by the owner's decision
   of 2026-12-28.**
5. The function is proven to meet every obligation of the agreed
   text, 0 to 10, 13 and 15 to 24 as it now stands, and those on the
   life of a stream. **25, 26 and 27 are among them since
   2026-12-29,** when the owner joined them to the text: the function
   is proven to meet the obligations whole, `run_obliged` of
   `spikes/wholecall/WholeObliged.v`.
6. **Streaming progress:** the caller's loop, as a program over the
   function, is proven to reach a stop, with its bound, for a stream
   and for any other finite input. Its answer tells a real stop from
   a list of calls that ran out and from a failure inside. **For
   other input the proof rests on obligation 11, proven; or on
   another measure that goes down at every call; or on a finite bound
   proven apart from 1,032.** A bound in terms of what was written,
   with 1,032 left open, does not meet this. **With a dictionary
   too, since the early hours of 2026-12-29:** the caller that gives
   a dictionary when asked, or at the start of a raw stream, is a
   program over the function in `spikes/dictionary/DCaller.v`, with
   the same three answers. It is proven to stop for a stream and
   for any other finite input. After a dictionary that rests on a
   bound proven of the function, 1,032 for each byte used since.
   The seventh review read it, and proved away the 1,031 more that
   the bound first had.
7. The same end however it is cut is proven, for the 32K window.
   Smaller windows are in the function and in the test. A theorem for
   them is not asked.
8. `uncompress2` in the pattern of `uncompr.c` is proven to meet the
   second relation, with the two lengths those of the calls, for
   lengths that fit an `unsigned`.
9. `inflateSetDictionary` has its obligations, its tests and its
   theorems, and the examples that step 7 names pass. **Open.** The
   tests and the examples are in `spikes/dictionary`. A first draft of
   the obligations for a zlib stream is there since 2026-12-28, with
   theorems for what is written, a refusal and the end. The function
   is proven to meet the draft, as made stronger the same night. A
   draft for a raw stream given one dictionary before the first call
   is there too, and the function is proven to meet it. Both have
   the counters since, and obligations 13, 21, 22 and 24. A draft for
   the life of such a stream is there, and the function is proven to
   meet it. **The collaborator reviewed them on 2026-12-28,** and the
   owner took its recommendations: the shape of the drafts is kept;
   the window is granted once at most; a raw stream given a
   dictionary at another time keeps its bounds, its counters and its
   memory; 13 is of every flush value; and 25 and 26 are to be said
   after a dictionary too. Those are done. The last is a draft, and
   the function is proven to meet it since the night of 2026-12-28.
   **A caller's loop with a dictionary is
   proven to end, since the early hours of 2026-12-29:** for a
   stream from the drafts alone, and of the function for any input,
   with a trial of the loop on zlib. **The seventh review, of
   2026-12-29, read all of it,** and the owner took its
   recommendations: 25 and 26 are joined to both drafts, as
   `dobliged` and `robliged`, and the function is proven to meet
   each whole; the caller's loop is kept, with its bound made the
   one without a dictionary; and the trial of the loop now fails
   when the function's answers are missing, too many or out of
   order, which before it did not. **Obligation 27 is said after a
   dictionary too, since 2026-12-30,** as a third part of `dobliged`
   and `robliged`, tried against zlib and proven of the function; the
   eighth review, of that day, kept it, and the owner took its
   recommendation. The lives with every rule, `dlives_obliged` and
   `rlives_obliged`, are from that review. The owner has not read
   the drafts.
10. Every sentence of the manual's text for the functions covered has
    an entry, and the axiom audit passes. **Begun in the night of
    2026-12-28:** each of the 97 sentences for the five functions has
    an entry, in `trace/inflate.toml`, and the check that the entries
    reproduce the text passes. **None is covered yet.** 62 are
    pending, each with the draft obligation that speaks to it, and 35
    are not covered, each with the reason. The entries are the
    assistant's reading. **The seventh review read them,** found no
    passage missing and no sentence split wrongly, and found three
    notes that said too much: of `Z_FINISH` twice, and of the
    counters at `inflateInit`. They are corrected. They are to be
    given the names that cover them when the drafts become trusted
    text.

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

Later on 2026-12-26 the assistant put the four points then open to the
collaborator in a short guide:
[the review](../reviews/milestone-4-open-questions-review.md). The
assistant ran its proofs and its runs of zlib, which came out as it
says, and asked: "Do you adopt the collaborator's four recommendations
as your decisions?" The owner answered: "Yes. Adopt the collaborator's
opinions as my own."

| | Question | As decided |
|---|---|---|
| 1 | A check that is cut short | The rule goes into the obligations with its return value: 22. What follows for `uncompress2` goes into the second relation. For zlib streams, the 32K window and the three flush values |
| 2 | Obligations 20 and 21 | Both stand as written. A rule is added that a header in hand is taken: 23 |
| 3 | The two-call contract | Accepted for its slice. Exit criterion 2 stays met. Three things are said wherever the result is quoted |
| 4 | Fixing the design | After a short revision of five edits: the loop's assumptions, exit criteria that can be checked, evidence that a loop ends, the scope of windows and dictionaries, and history kept apart from what stands. Steps 4, 5 and 6 keep their order, and step 4 goes on meanwhile |
| | When memory is asked for | It stays with the function. That a decoder may ask for a window at a wrong check, and be refused, is a limit kept on purpose |

What was done with the review's smaller points is in
[the response](../reviews/milestone-4-open-questions-review-response.md).

In the night of 2026-12-26 the collaborator answered the four points
that were then open for the owner:
[the review](../reviews/milestone-4-decisions-review.md). The assistant
ran its proofs and its runs of zlib, which came out as it says, and
asked: "Do you adopt the collaborator's four recommendations as your
decisions?" The owner answered: "Yes, adopt them".

| | Question | As decided |
|---|---|---|
| 1 | Whether the revision is the one asked for | It is. The design is fixed, and step 4 goes on. "The same place" of step 5 is said more exactly |
| 2 | Whether a wider rule goes into the obligations | A stronger rule than the assistant's, tried in the spike first: 24, beside 17. The simpler rule is kept as a lemma for clients. The three early stops are runs that fail, and zlib's own runs are kept as runs that pass. Exact timing stays with the function and the test. 21 to 23 stay |
| 3 | Whether the second relation speaks of a header alone | Yes, and of more: a clause for every source of two bytes or fewer, and for part of a dictionary's identifier |
| 4 | The Rocq of 20 to 23 | Accepted as written, within its stated scope. The text as a whole stays a draft |
| | Exit criteria | 1 stays open, until the new cases, a proof that the function meets 24, and the owner's reading. 2 stays met |

What was done with the review's smaller points is in
[the response](../reviews/milestone-4-decisions-review-response.md).

On 2026-12-29 the collaborator reviewed the branch
`milestone-4-delivers`:
[the review](../reviews/milestone-4-delivers-review.md). The owner gave
it with the words "Incorporate the following review notes, and take the
recommendations as my own decisions unless you find significant issues
with them:". The assistant found none: what it could run of the review
came out as the review says.

| | Question | As decided |
|---|---|---|
| 1 | The correction to rule 25, and whether 25 and 26 are joined to the text | The correction stands. They are joined to the obligations and to both drafts for a dictionary, and the kept runs are checked against the whole |
| 2 | Bad Deflate data | Being late is kept apart from writing what no stream holds. One narrow obligation is added, 27, for a first block of the kept-back type. When other bad data is reported stays the function's to say |
| 3 | The caller's loop with a dictionary, and its bound | Kept. The bound is made the one without a dictionary: no 1,031. Only calls of `inflate` are counted |
| 4 | Refusals of memory | Tested beside set 1, and not as a new numbered set. The decisions on exit criteria 3 and 4 stand |
| 5 | The tables of codes, which are scratch | To become a spike of their own, after the streaming work. The room a table needs is to be proven first: 852 entries and 592 |
| 6 | The four entries of the fixed table that the scratch work could not account for | Accounted for: zlib's own generator puts them there on purpose. Nothing to report |
| 7 | What is sent to zlib's maintainers | Nothing now |
| | Before the branch is merged | Three faults in the tests are corrected: a trial that passed with no answers from the function, eight kept runs with no refusal like them, and a window check that read a header the caller had since changed |
| | Exit criteria | 1 stays open for the owner's reading. 9 stays open. The five readings stay open |

What was done with each point is in
[the response](../reviews/milestone-4-delivers-review-response.md).

On 2026-12-30 the collaborator reviewed local `main` and the two
branches off it, the tables of codes and obligation 27 after a
dictionary:
[the review](../reviews/milestone-4-branches-review.md). The owner gave
it with the words "Here is a review from our collaborator. Take the
recommendations and decisions as my own, unless you have a strong
objection." The assistant had none.

| | Question | As decided |
|---|---|---|
| 1 | The six commits on local `main` | Pushed |
| 2 | Obligation 27 after a dictionary | Kept, as the third part of each draft. Its trial is corrected before the merge |
| 3 | The tables of codes | Kept as a spike, in the list of spikes. Its test is corrected before the merge. The proof of the C is separate work |
| 4 | The life of a stream | `lives`, `dlives` and `rlives` are kept for the proofs that stand on them. A client is given the life with every obligation: `lives_obliged`, `dlives_obliged`, `rlives_obliged` |
| 5 | The bound of 1,032 | Kept apart and explicit. It does not follow from the obligations, and the example is kept. A caller that relies on it is given it |
| 6 | The five readings | The review recommends keeping each design. The readings stay the owner's |
| | Exit criteria | 1 and 9 stay open |

What was done with each point is in
[the response](../reviews/milestone-4-branches-review-response.md).

## Open, for the owner

1. **The reading of the obligations in Rocq.** The fourth review read
   20 to 23 as Rocq, and the owner took them as written. 24 and the
   clause for a short source were put into the text by the assistant.
   The review of 2026-12-27 read both as they stand and kept them.
   **The proof that the function meets 24** is
   `spikes/shortread/CallSettles.v`, and that review accepted it. Of
   the three things exit criterion 1 waits for, the new cases are in,
   the proof is done and reviewed, and the owner's reading is not
   done.
2. **The reading of step 3:** the state between calls, the contract of
   `inflate` for a piece, the two callers and their contracts. The
   spike's README says where they are, under "For the owner to read".
   The third review accepted the contract for its slice.
3. **How far a call may read ahead when it has no room.** The fifth
   review found a run that meets every obligation and the second
   relation, and that zlib does not make: all of a body taken with no
   room, so that `uncompress2` answers "bad data" with six bytes used
   where zlib answers "buffer error" with four. The review said to
   keep it as an example and in the tests of step 5, and that a rule
   that "buffer error" is never said of an input all used would be
   wrong. Whether the text is to say more is open. **Closed by that
   review:** the clause that "buffer error" needs more room, which
   was point 3 here, is in the second relation. **Decided on
   2026-12-28, on the sixth review:** it stays for now as a limit that
   is said outright, with its run kept as a test.

4. **Whether exit criteria 3 and 4 are met by set 1** of
   `spikes/callbycall`. **Decided on 2026-12-28: they are,** for the
   fixed inputs as the limit of a minute has them.
5. **How the numbered set is kept.** Step 5 says "kept in the
   repository". The spike keeps what makes the cases and a SHA-256 of
   them, and makes them at each run: as a file they are
   about 1.3 GB. **Decided on 2026-12-28: kept so.**
6. **The words for "the same place".** **Decided on 2026-12-28:**
   worded for what was tried, with a refused run a place of its own,
   and asked for as no theorem. As it was put: as step 5 has them, zlib does
   not keep the hypothesis: a run that was refused and a run that
   passed over the same copy for want of room stand at the same bytes
   used and written, and answer a call with no room differently.
   Either the place includes whether a call has refused, or the
   hypothesis is of streams that are not refused. And whether the
   milestone needs the hypothesis: the assistant's reading is that it
   does not, since the same end however it is cut is proven without
   it.
7. **The reading of `spikes/callbycall/AnyWindow.v`,** if the function
   is to be kept as the whole call around the function with a window.
8. **The draft of the obligations for a dictionary.** **Decided on
   2026-12-28, on the sixth review, each point of it:** the shape
   with phases is kept, and proving with a dictionary as stored
   blocks; a raw stream's data is promised for one dictionary before
   the first call, and its bounds, counters and memory after any;
   output that waits is written with `Z_FINISH` too; the life of a
   stream with a dictionary stays a relation of its own, with one
   window at most; and a call that has used whole blocks writes their
   data when there is room, which is rules 25 and 26. **Still open:**
   the owner's reading of the drafts. The proof that the function
   meets 25 and 26 was open too, and was done in the night of
   2026-12-28. As it was put:
   `spikes/dictionary/DObligations.v`: whether its shape is the one
   wanted, with where a stream stands said outright as five phases;
   and whether proving with a dictionary as stored blocks is
   acceptable. The stored blocks are a device of the proofs: no
   statement names them. The function is proven to meet the draft as
   it stands, so a change to the draft is a change to that proof. The
   draft now stands on a second draft relation, `data_after` of
   `DStream.v`: the Deflate data, then whatever bytes follow. That is
   for the owner's reading too. **And the draft for a raw stream,**
   `DRawObligations.v`: whether it is right that it promises nothing
   after a dictionary given at any time but the start. The owner's
   decision put off a dictionary given while a copy is cut; the draft
   puts off every dictionary in the middle, which is wider. **And two
   smaller points:** whether output that waits must be written with
   `Z_FINISH` too, which the text without a dictionary does not say
   and zlib and the function both do; and whether the life of a
   stream with a dictionary is to stay a relation of its own,
   `DLife.v`, or `lives` is to become it. Without the draft `lives`
   counts no window for a stream given a dictionary. **And one that
   reaches the obligations of step 2:** whether the text is to say
   that a call which has used whole blocks writes their data when
   there is room. Without it a decoder may keep back, for ever, data
   that a sync flush was meant to deliver; that is proven of the
   obligations as decided and of both drafts. A rule held of zlib on
   test. It needs a relation for blocks that are not the last, which
   the trusted text does not have, and two shorter wordings are false
   of zlib, each by a stream made by hand and run on it: see
   `spikes/dictionary/README.md`.
9. **The correction to rule 25, and when 25 and 26 go into the
   text.** **Decided on 2026-12-29, on the seventh review:** the
   correction stands, and 25 and 26 are joined to the obligations and
   to the two drafts for a dictionary. Done that day: the obligations
   whole are `obliged`, the drafts whole are `dobliged` and
   `robliged`, and the function is proven to meet each. zlib's kept
   runs are checked against `obliged` whole. As it was put: in the
   night of 2026-12-28 the assistant found its wording of 25 false of
   zlib after a header that asks for a dictionary, and corrected it;
   the correction changed a draft that the owner had decided is to
   become an obligation, and neither the owner nor a review had seen
   it.
10. **Runs of bad Deflate data that the text lets by.** **Decided on
    2026-12-29, on the seventh review:** being late to report bad
    data is kept apart from writing what no stream holds. A narrow
    obligation is added for a first block of the type the format
    keeps back, which is 27; when other bad Deflate data is reported
    stays the function's to say. As it was put: the assistant wrote
    two runs out in the night of 2026-12-28, in `BadData.v` of the
    obligations spike. The bytes are a plain header and a block of
    the type the format keeps back, which zlib refuses at once. One
    decoder uses them and answers `Z_OK`, then uses five bytes more
    and answers `Z_OK` again, then is given nothing and answers
    `Z_BUF_ERROR`: three calls, and no report of the bad data. The
    record said "for ever" of it until 2026-12-29; what is proven is
    those three calls, and the review asked that the record say so.
    The other decoder uses the bytes and writes two bytes of its own.
    Both met every obligation then written, 25 and 26, the bound and
    the life of a stream. **The review added a third:** a decoder
    that reports the error at once, as zlib does, and writes two
    bytes of its own in the same call. So a rule about the return
    value alone would not have been enough. **27 refuses all three.**
    **What stays let by, on purpose:** zlib is late with other bad
    data. A run of zlib is kept that returns `Z_OK` having used four
    bytes that no stream begins with, which is proven, and refuses
    six bytes later. So "a call that goes on has used the beginning
    of a stream" is false of zlib. And a rule for what may be written
    before an error needs a relation for the data of a stream that is
    not whole, which is what the function is.

**Closed since this section was last written,** by the owner's
decision in the night of 2026-12-26: whether the design is fixed, which
it is; whether a wider rule goes into the obligations, which is 24,
there to be tried; and what the second relation says of a header
alone, which is its clause for a short source. **And before that:**
what is promised for a check that is cut short. It is obligation 22,
and a clause of the second relation, by the owner's decision of
2026-12-26.
