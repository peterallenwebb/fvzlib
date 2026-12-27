# The review of the branch `milestone-4-step-4`: what stands, and what was done

Written 2026-12-26 by the assistant, for the owner.

The owner's collaborator, a language model, reviewed the branch
`milestone-4-step-4` at commit `766f394`: the function in the shape
decided for step 4, the zlib stream around it, and the proofs about
them, all in [spikes/shortread](../../spikes/shortread/README.md).
[The review](milestone-4-step-4-review.md) recommends changes before
the branch is merged.

The owner gave it with the words "Take a look at this review of the
milestone-4-step-4 and let me know what you think". The assistant ran
the review's scripts, said that every finding it could run came out as
the review says, and asked: "Shall I make the review's changes on the
branch milestone-4-step-4, without merging or pushing?" The owner
answered: "Yes, make them".

## In short

- **Every finding stands.** The review's five files of proofs compile
  here on no axiom. Its runs against zlib, built with the checkers,
  came out as it says.
- **No fault of zlib's is among them.** No crash, out-of-bounds access,
  hang or sanitizer report. The first finding is a place where the
  function did not do what zlib does.
- **The changes are made on the branch.** Nothing is merged or pushed.
- **One thing is the owner's and is not done:** the rule for a check
  value that is cut short. It was tried against zlib and holds.
- **No file of the specification changed,** and no proof outside the
  spike.

## 1. A distance with no code for any distance: the function refused early

**It stands.** The review's twelve bytes, a raw stream:
`0d c1 81 08 00 00 00 00 20 7f eb af`.

| Given | zlib | The function at `766f394` | The function now |
|---|---|---|---|
| The 12 bytes | Goes on, 12 taken | Refuses, 12 taken | Goes on, 12 taken |
| With `00` after, all 13 | Refuses, 13 taken | Refuses, 12 taken | Refuses, 13 taken |
| 12 and then 1 | Goes on, then refuses | Refuses at the first call | Goes on, then refuses |
| With `2f` for the last byte | Ends, 12 taken | Ends, 12 taken | Ends, 12 taken |

- **Why.** zlib makes a table for a distance code with no code in it,
  of two entries that are each an invalid code of one bit, and reads a
  distance through it. So it needs one bit. The reader of Milestone 2
  refuses with none.
- **What was done.** The review's own fix: `distance_z` in `Timing.v`.
  Where the reader of Milestone 2 refuses a distance's symbol with no
  bit given, it says "short", and every other answer is kept. The
  reader with zlib's timing and the fast reader both use it.
  - Six proofs after it were re-done: that the two readers decode the
    same streams, that the reader keeps its answers when more bytes
    come, that it is not short where the plain reader reads, that a
    copy from too far back is refused the same without the bytes after
    it, and that the fast reader computes the same.
  - Four runs are computed by Rocq's kernel: the reader on no bit and
    on either bit, the three raw runs of the table above, and the same
    behind a header.
  - The cases are kept in both trials, with what zlib answers written
    and required. The trial of the raw function requires that the
    plain reader differs on them, so they are known to tell.
  - A wrong version turns the timing off, and fails.
- **What the assistant added.** Each of the last two timings was found
  by a reviewer, on an input the trial lacked, and both came from a
  code with no code in it. So every place where `inflate.c` reads or
  refuses was gone through against the reader, once, by reading: a
  table in the spike's README. No other difference was seen. Two
  fuzzes were then run in scratch against the mended function:
  - 60,000 streams that zlib's `deflate` made, spoiled:
    4,205,365 calls of zlib, no difference.
  - 35,000 blocks written bit by bit, with codes of every
    shape: 6,618,576 calls of zlib, 90,320 of them refusing,
    no difference. On its first 20,000 ways the function as it stood
    differed on 128, so it does find this timing.
  - **That is reading and test. It does not show there is no fifth.**
    The fuzzes are not in the repository.

## 2. The trial of the wrapper changed something other than the check value

**It stands.**

- **Of the 1,127 inputs, zlib ends 202,** 90 of them with bytes after
  the stream. It is still reading 750, refuses 170 and asks for a
  dictionary on 5. So "its last byte changed, so that the check value
  is wrong" was true of at most 112, and "its last bytes left off, so
  that the check value is cut short" likewise.
- **Each build tried one header in eight,** and none of the 32 that
  zlib takes with no dictionary.
- **What was done,** in `ztrial.py`:
  - The two forms are named for what they are: the last byte changed,
    and the last bytes left off.
  - **A new part at the end that zlib finds.** For each input zlib
    ends, with the bytes it took and no more: the check value's last
    byte changed; its first changed, with two bytes after; none to
    three of its bytes; one to three bytes of a wrong one. Whole and
    cut where the check value begins, with room for exactly the data
    and a byte more. 6,868 ways and
    13,214 calls of zlib, on every input in every build.
  - **Every header of two bytes in every build,** with a body and
    bare, whole and cut in two: 262,144 ways. What zlib
    answers is counted, and the trial stops if it takes none or asks
    for no dictionary.
  - The identifier of a dictionary asked for is compared with zlib's.
  - The lines zlib's program prints are counted against the cases.
  - On every input: 1,766,482 calls, no difference.
- **More than was asked:** the review asked for the 66 headers that
  zlib does not refuse in every build. All 65,536 are run.

## 3. The check of a stream's end was quadratic when written out

**It stands,** and the review's change is made: `data_f` turns the data
round in one pass, and `data_f_same` is proven as the review proves it.

- **Measured here before the change,** with the review's script: the
  1,128 inputs whole took 9.4 seconds and then 3.7.
- **Now timed in every build:** every input whole, the longest too,
  with room for everything, held to the design's minute.
  3.7 seconds on every input.

## 4. Both halves of obligation 14, for one caller

**It stands.** The first half was proven of `zgives` and the second of
`zok`, which is the design's caller.

- **`OneCaller.v` is in the spike:** the collaborator's proof that
  `zok` ends a stream within the design's bound. Its head is rewritten.
- **`TotalCalls.v` is in the spike:** the collaborator's proof that a
  call always answers. The function counts down so that it is a
  function, and the count does not run out at any state the calls
  reach.
- **Both are audited,** and each has a wrong version that fails.
- **A bound is not that a loop ends.** The review's run is kept, in
  `CallAny.v`: two lists of calls on the same five bytes, one of a
  caller with nothing left and one that ran out with bytes to give,
  and `zok` answers the same. The spike's README and the design say
  so. **For step 6,** recorded in the design: the function for the
  caller's loop is to tell apart a real stop, a list that ran out and
  a failure inside.

## 5. A check value cut short: the owner's decision

**Not decided, and not put into the obligations.**

- **The rule the review recommends:** a call that has the rest of the
  data in hand and room for it, with fewer than four bytes of the
  check given so far, uses all it was given, writes all the data, and
  returns `Z_OK` or `Z_BUF_ERROR` as obligation 9 chooses.
- **Why the return value matters.** The rule tried before, law 48 of
  the trial of the obligations, was of lengths only. A decoder could
  meet it and still answer "bad data" on `78 9c 4b 04 00 00 63`, whose
  one byte of check is already wrong. zlib waits there.
- **Tried against zlib before it is proposed,** as the assistant's
  rule is for any rule: in a scratch copy of the trial of the
  obligations, beside law 48. **It holds at each of 19,336 calls,**
  over the three flush values. A version that asks for `Z_OK` always
  breaks, so the law can fail.
- **In this spike** the function is on test at those places: the new
  part of the trial, and the case of the seven bytes above, kept.
- **The assistant agrees with the rule.** It is not in the tree's
  trial, and `Trailer.v`, which proves what follows for `uncompress2`
  with the rule as an added premise, is not brought in. Both wait on
  the owner.

## The smaller corrections

| The review's point | What was done |
|---|---|
| A comment in `ZCall.v` said three conditions were not yet proven | Corrected: they are proven in `CallTook.v` |
| A list in the spike's README still named the wrapper and its check as not met | Corrected |
| Summaries of `Needs.v` dropped the premise that the reader reads an item when more bits come | The premise is in the spike's README, the main README and the design |
| Both programs of the trial would call for ever on a list of rooms that are all nought | Both refuse such a list |
| The run where a byte left with the caller is changed before it is given again | Kept, in `Call.v`: `a_byte_left_is_the_callers` |

## What the assistant had said that was not so

- **In `Call.v`,** that the bytes a refusing call takes are "what zlib
  does". It was so on the inputs of the trial.
- **In the spike's README and the design,** that the trial of the
  wrapper is on "the 1,127 zlib streams", with "the check value wrong"
  and "cut short". Most are not streams that zlib ends.
- **In summaries,** that a reader that says "short" needs more bits
  than it was given, without its premise.
- **In the spike's README,** that the wrapper and its check were not
  met, after they were built.

## Checks

- **The spike's own build** passes on the tree as changed: 51
  wrong versions fail, 239 results are audited and each rests on
  no axiom, and both trials pass. About 13 minutes.
- **The mainline check** passes on the same tree.
- **Both trials on every input** were run on the same files in a
  scratch copy: 1,536,316 calls of the raw function and
  1,766,482 of the wrapper, no difference.
- **The full check was not run.** No other spike reads this one.
- **The review's `Distance.v`, `ExamplesReview.v` and `Trailer.v` are
  not in the repository.** What the first two prove is in the spike
  under the spike's own names.
