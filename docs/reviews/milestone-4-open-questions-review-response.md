# The review of the open questions: what stands, and what was done

Written 2026-12-26 by the assistant, for the owner.

After the branch with step 4 was merged, four points of Milestone 4 were
open for the owner. The owner asked: "Write a quick guide so that I can
have our collaborator comment on the open questions you just
mentioned." The guide asked:

1. whether the rule for a check that is cut short goes into the
   obligations;
2. whether obligations 20 and 21 are ready for the owner's reading;
3. whether the two-call contract of step 3 is;
4. whether the design is fixed.

[The review](milestone-4-open-questions-review.md) answers each. The
owner gave it with the words "Here's the response. Let me know what you
think." The assistant ran the review's script, said that it agreed with
the four answers, and asked: "Do you adopt the collaborator's four
recommendations as your decisions?" The owner answered: "Yes. Adopt the
collaborator's opinions as my own."

## In short

- **Everything the assistant could run of the review stands.** Its six
  results in Rocq are closed here. Its runs against zlib, built with
  the checkers, came out as it says.
- **No fault of zlib's is among the findings.** No crash,
  out-of-bounds access, hang or sanitizer report. The new finding is a
  place where the draft text let a wrong decoder by.
- **There are two more obligations, 22 and 23,** and one more clause
  of the second relation. They are in the spike. No file of the
  specification changed.
- **The design has the five edits the review asked for.** The
  assistant does not call it fixed: the edits are the assistant's and
  nobody has read them.
- **The assistant found one more gap after the review, and it is
  kept.** A wider rule that would close it was tried in scratch only.

## 1. A check that is cut short

**Decided: the rule goes in, with its return value.** It is obligation
22 of `InflateStream.v`.

- **As the review worded it.** For a zlib stream, and a call that was
  not refused memory, before any final return. When all that is in
  hand is a plain header, the whole Deflate data and fewer than four
  bytes after it, and there is room for the rest of the data: the call
  uses all it was given, all the data is then written, and the return
  is `Z_OK` or `Z_BUF_ERROR`. Which of the two is obligation 9's.
- **"In hand" is what was used before and what this call is given.**
  The review said to count what was used, and not what was given
  before, which a caller gives again.
- **It is of all that is in hand.** 21 is of a part of what the call
  is given, so that bytes may follow the check. Here that would
  contradict 21 where the whole check has come.
- **The consequence for `uncompress2` is in the second relation,** as
  the last clause of `with_memory`: a plain header, a whole Deflate
  stream and fewer than four bytes after it and no more, with room for
  the data, give `Z_DATA_ERROR`, all the data, and all the source
  used. `run_short_check` and `run_with_memory` of
  `UncompressPattern.v` prove that the loop of `uncompr.c` gives it.
  The review's own proof of this assumed the rule. Here it is read
  from the text.
- **The run that was kept as let by now fails.** It was
  `cut_check_accepted`. It is `stops_at_cut_check` of
  `WrongDecoders.v`, and fails 22 at its first call, as the review
  proved it would.
- **Tried against zlib:** 19,336 calls, with the exact return value.
  zlib's own run, `aa_cut_check`, is proven to meet the text.
- **The scope is as the review found it.** The 32K window, a plain
  header, the three flush values. The review ran zlib with `Z_BLOCK`
  and `Z_TREES`, with smaller windows, and with the window refused,
  and each does otherwise. The limits of the spike say so.

## 2. Obligations 20 and 21, and a header that is in hand

**Decided: 20 and 21 stand as written, and a rule is added.** It is
obligation 23.

- **The review's run.** `78 9c`, room for nothing. A decoder that uses
  neither byte and answers `Z_BUF_ERROR` met every obligation, 22
  among them. The loop of `uncompr.c` then answers "buffer error" with
  nothing used. zlib uses both bytes, and `uncompress2` answers "bad
  data" with two used.
- **The rule, as the review worded it.** For a zlib stream, before any
  final return: when two bytes or more are in hand, the first two have
  been used when the call returns. Whatever the room, the flush value
  and the allocator's answer. It asks for the pair and no more.
- **The review's run now fails:** `idles_on_header` of
  `WrongDecoders.v`.
- **Its theorem is kept:** `plain_header_result` of `HeaderAlone.v`.
  For every plain header given alone, any room, and memory granted,
  the loop answers "bad data" with two used and none written. The
  review assumed the rule. Here it is read from the text.
- **Tried against zlib:** 40,848 calls that came to have two bytes in
  hand; and each of the 32 plain headers given alone, whole and a byte
  at a time, with room for nothing and for a byte, over the three
  flush values, and through `uncompress2`, 864 checks. zlib's own run,
  `header_no_room`, is proven to meet the text.
- **A limit kept on purpose,** as the review said. At a whole wrong
  check a decoder may ask for a window, be refused, and answer "no
  memory", where zlib does not ask. It is `asks_on_bad_accepted` of
  `StillAdmitted.v`. When memory is asked for stays with the function.

## 3. The two-call contract

**Decided: accepted for its slice. Exit criterion 2 stays met.**

The review asked for three things to be said wherever the result is
quoted. The limits of
[spikes/twocalls](../../spikes/twocalls/README.md) now say each, and
the design's step 3 says them in short.

| What the review asked | Where it is now said |
|---|---|
| The fields that are tracked depend on the bytes read, for a fixed stream, state, allocator, shares, `wrap` and total. `held.c` looks at some fields. A window of size nought is not a null pointer | The limits of the spike |
| The room comes back as room, with nothing promised of its bytes. The counters are machine numbers | The limits of the spike |
| "Any number of calls" is at most five. `flush` is any value but 4 and 6, and the callers use `Z_NO_FLUSH`. These are proofs of functions, with no whole program | The limits of the spike, and step 3 of the design |
| The head of the spike's `Makefile` says four wrong callers. There are five | Corrected |

## 4. Fixing the design

**Decided: fixed after a short revision.** The review named five
edits. Each is made in
[the design](../design/milestone-4.md).

| | The edit | Where |
|---|---|---|
| 1 | The loop's assumptions: every request granted; the check only for a zlib stream; the bound for any input as `1033 × n + 1`; obligation 11 asked of the two histories | "The caller's loop" and "The same end however it is cut" |
| 2 | Exit criteria that can be checked: a refusing run for each known way of breaking a promise, and a list apart of what is let by on purpose; a set of cases that is fixed and numbered; what the minute is of; which window a zlib stream has; room for nothing, calls after a final return, and unread bytes changed | Step 5, and exit criteria 1, 3 and 4 |
| 3 | Evidence that a loop ends: another measure or bound if 1,032 stays open; a loop that tells a real stop from a list that ran out and from a failure inside; lengths that fit an `unsigned` | Step 6, and exit criteria 6 and 8 |
| 4 | Windows and dictionaries: a theorem for smaller windows is not asked; what "the same place" means; what step 7 has to say, and examples of its own | Steps 5, 6 and 7, and exit criteria 7 and 9 |
| 5 | History apart from what stands: step 3 is done, in the tree; step 4 has a function that runs and is not yet the milestone's; the callers of step 4 after `OneCaller.v`; the early trial's sentence on `Z_FINISH`; the lists of obligations; the open points | The head, steps 2, 3 and 4, step 6, exit criterion 5, and "Open, for the owner" |

**What step 7 has to say is written as questions.** The assistant did
not write what zlib does with a dictionary, since no rule about it has
been tried against zlib.

**"The same place" is the assistant's wording:** the same bytes used
and written, the same window asked for, and every request so far
granted in both runs.

## The smaller points

| What the review said | What was done |
|---|---|
| The scratch law for a check cut short let `Z_OK` by where nothing was done. The exact return value holds on the same 19,336 calls | The trial in the tree uses the exact value: law 49 of `trials.c` |
| The head comment of `trials.c` still says the end of the Deflate data is found by a raw decoding | Corrected: it is four bytes before the end of the stream as zlib decoded it unspoiled |
| The sweep of headers only counts the 32 plain ones | Each is now run alone, with room for nothing among the rooms: law 51. The run the text refused is kept as `idles_on_header` |
| The timings of the short-read spike warrant a comparison that can be run beside each change of reader | Nothing changed. The spike keeps each timing's example and its trial |

## What the assistant found after the review

**With 22 and 23 a decoder may still take the header and stop at the
next byte, when there is no room.** `78 9c 03` and a destination of no
bytes: the run takes two bytes, then does nothing, and the loop of
`uncompr.c` answers "buffer error" with two used. zlib uses all three
and answers "bad data". It is `a_byte_of_a_block_accepted` of
`StillAdmitted.v`, with a proof that it meets the text. zlib's own run,
`block_byte_no_room`, is proven to meet the text as well.

**Each gap so far was closed by a rule for one place.** So the
assistant tried one rule for the places like these, in scratch: a call
that returns `Z_OK` or `Z_BUF_ERROR` with input left has not written
all the data of a stream that begins with what it has in hand.

- **It holds of zlib where it was tried:** 49,238 calls on zlib streams
  and 27,996 on raw ones, every call that stopped with input left, on the
  inputs that zlib decodes to an end, cut and refused as the trial
  does, and with the check spoiled or cut short.
- **It would refuse the three runs** that 22, 23 and this gap are
  about. It says nothing of a wrong check, which begins no stream.
- **It is not in the text or in the tree's trial.** No review has seen
  it, and it is stronger than anything a review has asked for.

**The second relation, taken apart from the calls, still takes "buffer
error" with nothing used** of a plain header alone and no room:
`header_alone_by_itself`. The calls of a stream that lives cannot give
it. The assistant did not add a clause to that draft of trusted text
without the owner's word.

## What the assistant had said that was not so

- **That the rule for a check cut short was tried "as obligation 9
  chooses".** The scratch test let `Z_OK` by where nothing was done.
- **That the end of the Deflate data in the trial is found by a raw
  decoding,** in the head comment of `trials.c`, after the README had
  been corrected.
- **That three laws of the trial were marked as zlib's and not in the
  text.** Two were.
- **That the two-call spike checks four wrong callers,** in the head
  of its `Makefile`.
- **That `Uncompress2.v` has 49 lines that are not comment,** in the
  spike's table. It had 56.
- **That no proof had gone through two calls, and that step 4 was not
  begun,** in passages of the design left from before.
- **That the remote check on the last push was running long.** It had
  ended and passed.

## Done without asking

- **A new file, `HeaderAlone.v`,** for the review's theorem.
- **Where 22 and 23 stand in the text:** 22 beside 21, and 23 beside
  20, inside the clauses that were there.
- **Three more runs of zlib and two more wrong runs.**
- **The wider rule, tried in scratch.**
- **The wording of the five edits to the design.**

## Not done

- **The wider rule is not in the text.**
- **No clause for a header alone in the second relation taken by
  itself.**
- **The twelve slow wrong versions of the two-call contract were not
  run.** The contract and the state did not change.
- **The full check was not run.** No other spike reads these two.
  The mainline check and the two spikes' own builds were.

## Checks

- **The obligations spike builds from nothing in under a minute:** 99 results
  audited, each on no axiom; twenty runs of zlib meet the text; twenty wrong
  runs fail it; 9,078,137 checks against zlib built with the checkers, none
  broken.
- **The two-call spike's own build passes,** in about 24 minutes. Only a comment
  of its `Makefile` changed.
- **The mainline check passes,** in about 15 minutes.
- **The tree was the same before and after the three.** The documents
  were written after, and the quick checks pass on the tree with them.

## For the owner

1. **Whether the revision of the design is the one meant,** so that
   the design is fixed.
2. **Whether the wider rule goes into the obligations.** The assistant
   recommends putting it to the collaborator first.
3. **Whether the second relation, taken by itself, gets a clause for a
   header alone.** The assistant recommends it.
4. **The reading of the text.** The review found 20 and 21 ready.
   22 and 23 have not been reviewed as Rocq.
