# What a caller of `inflate` may rely on, as a draft in Rocq

Step 2 of [Milestone 4](../../docs/design/milestone-4.md). Written by
the assistant on 2026-12-25, reviewed the same day by the owner's
collaborator, and revised on that review. It is kept here, as a spike,
by the owner's decision of that day. **The collaborator reviewed the
revised text on 2026-12-26 and found two more gaps.** Both are closed
here, by two new obligations: 20, and 21, which the owner decided on
that day. See [the second review](#the-second-review-of-2026-12-26).
**A third review, later that day, answered the questions left open and
found one more gap.** The owner took its answers as the owner's own.
There are two more obligations: 22, of a check that is cut short, and
23, of a header that is in hand. See
[the third review](#the-third-review-of-2026-12-26).
**A fourth review, that night, was of the owner's decisions.** It found
two more runs that the text took and zlib does not make, both with room
for nothing, and gave a rule for them. The owner took its
recommendations as the owner's own. There is one more obligation, 24,
of a call that stops with input left: it is here to be tried. And the
second relation has a clause for a source too short to hold a header
and more. See [the fourth review](#the-fourth-review-of-2026-12-26).
**A fifth review, on 2026-12-27, was of the branches made that night.**
It kept obligation 24 and the clause for a short source, and asked for
one more clause of the second relation: "buffer error" is said only
where more room is needed. The owner took its decisions as the owner's
own, and the clause is here. See
[the fifth review](#the-fifth-review-of-2026-12-27).
**A sixth review, on 2026-12-28, was of steps 5 and 7.** It found that
nothing here makes a call write the data of blocks it has used, with
room for it, and gave two rules; and it said that output that waits is
to be written with `Z_FINISH` too. The owner took its recommendations
as the owner's own. **Obligation 13 is changed: it is of every flush
value.** The two rules, 25 and 26, were then a draft in a file beside
the text. See [the sixth review](#the-sixth-review-of-2026-12-28).
**A seventh review, on 2026-12-29, was of the branch on which the
function was proven to meet 25 and 26.** The owner took its
recommendations as the owner's own. **25 and 26 are joined to the
text, and there is one more obligation, 27,** of a first block of the
type the format keeps back. What a run must meet is now `obliged`. See
[the seventh review](#the-seventh-review-of-2026-12-29).

**In the night of 2026-12-28 the function was proven to meet 25 and
26, and the proof found rule 25 false of zlib as first written.** The
rule is corrected, and a run of zlib that shows the fault is kept. It
was done on the branch `milestone-4-delivers`, while the owner was
away. The seventh review read it, and the owner took the correction.
See [the rule that was false of zlib](#the-rule-that-was-false-of-zlib).
**The same night two runs of bad Deflate data were written out that
the text then let by:** a decoder that never reports it, and one that
writes bytes of its own after it. The seventh review added a third.
**Obligation 27 refuses all three.** See
[runs that are wrong on purpose](#runs-that-are-wrong-on-purpose).

**Three files here are drafts of text to be trusted. None is accepted.**
The owner has not read them. The collaborator has reviewed the text
seven times. **The fourth review read 20 to 23 as Rocq and found no
change needed, and the owner took them as written, within their stated
scope.** **Obligation 24 and the clause for a short source are the
fourth review's, put into this text by the assistant. The fifth review
read them as they stand here and kept them. The clause that "buffer
error" needs more room is the fifth review's, in its own words, and
the collaborator has not seen it as it stands here.** The text goes to
`spec/api` only after the owner's reading.

- [The collaborator's review of the first text](../../docs/reviews/milestone-4-obligations-review.md).
- [The collaborator's review of the branch](../../docs/reviews/milestone-4-branch-review.md), which is the second review of this text, and [what was done with it](../../docs/reviews/milestone-4-branch-review-response.md).
- [The collaborator's review of the open questions](../../docs/reviews/milestone-4-open-questions-review.md), which is the third, and [what was done with it](../../docs/reviews/milestone-4-open-questions-review-response.md).
- [The collaborator's review of the owner's decisions](../../docs/reviews/milestone-4-decisions-review.md), which is the fourth, and [what was done with it](../../docs/reviews/milestone-4-decisions-review-response.md).
- [The collaborator's review of steps 5 and 7](../../docs/reviews/milestone-4-steps-5-7-review.md), which is the sixth, and [what was done with it](../../docs/reviews/milestone-4-steps-5-7-review-response.md).
- [The collaborator's review of the branch with 25 and 26 proven](../../docs/reviews/milestone-4-delivers-review.md), which is the seventh, and [what was done with it](../../docs/reviews/milestone-4-delivers-review-response.md).
- [The collaborator's review of `main` and the two branches of 2026-12-30](../../docs/reviews/milestone-4-branches-review.md), which is the eighth, and [what was done with it](../../docs/reviews/milestone-4-branches-review-response.md).
- [The record of the day](../../docs/history/milestone-4.md).

## What is here

| File | What it is | Size |
|---|---|---|
| `InflateStream.v` | **Draft, to be trusted.** What a caller of `inflate` may rely on, call by call, and over the life of a stream. With 25, 26 and 27 since 2026-12-29; the whole is `obliged` | definitions only |
| `Uncompress2.v` | **Draft, to be trusted.** The second, stronger relation for `uncompress2` | 71 lines that are not comment, definitions only |
| `Uncompress2Calls.v` | **Draft, to be trusted.** `uncompress2` as calls of `inflate`: what its two lengths are | 36 lines that are not comment, definitions only |
| `InflateLoop.v` | Proofs: a caller's loop ends, and ends right | 26 theorems and lemmas |
| `Headers.v` | Proof: a header that names a dictionary, given in any pieces, is answered `Z_NEED_DICT` at its sixth byte | 5 |
| `UncompressPattern.v` | Proofs: the loop of `uncompr.c` meets the second relation. With the collaborator's proof of what it answers of a short source, and that "buffer error" needs more room | 42 |
| `ShortRoom.v` | The collaborator's proof: what `uncompress2` answers with less room than the data | 3 |
| `NoExpansion.v` | The collaborator's proof: nothing is written from nothing, without the bound on what is written | 3 |
| `HeaderAlone.v` | The collaborator's proof, changed to read obligation 23 from the text: what `uncompress2` answers of a plain header and nothing more. It now follows from the proof for a short source as well, and is kept as it was | 1 |
| `Unread.v` | What follows from obligation 24: a call that goes on with input left has not written all the data of any stream that begins with the bytes used. It is read before the proofs about the loop, which use it | 2 |
| `StillAdmitted.v` | Two runs that the text still lets by, and zlib does not make: all of a body taken with no room, which the fifth review found; and a window asked for at a wrong check | 4 |
| `DeliveredRuns.v` | The sixth review's run of a stored block: it meets every obligation and rule 25, and rule 26 refuses it. And what it costs a caller of `uncompress2`. And a run of zlib that rule 25 as first written refuses, and as corrected does not | 14 |
| `BadData.v` | Three runs of bad Deflate data that obligations 1 to 26 let by, and zlib does not make: a decoder that never reports it, one that writes bytes of its own after it, and one that reports it rightly and writes bytes of its own, which is the seventh review's. Obligation 27 refuses each, and zlib's run of the same bytes keeps it. And a run of zlib that goes on having used four bytes that no stream begins with, which is proven from the format's text And the life of the third, which `lives` takes and `lives_obliged` does not: the eighth review's | 37 |
| `Expansion.v` | The eighth review's proof that the bound on what is written does not follow from the obligations: one call of a raw stream that is `obliged`, refuses four bytes that begin no stream, and writes 4,129 bytes. An example made by hand, of the text; it is not what zlib or the function does | 2 |
| `cases.c` | Runs pristine zlib and writes `CaseRuns.v`, which is not kept in the repository | 30 runs |
| `Cases.v`, `CaseFacts.v` | Twenty-six of those runs, and the lives of their streams, each proven to meet `meets`, obligations 0 to 10, 13 and 15 to 24. All thirty are checked against the obligations whole in `spikes/wholecall/WholeObliged.v`, as runs of the function. Two of them from a premise each, which `spikes/shortread/Settles.v` proves | 60 and 23 |
| `WrongDecoders.v` | Twenty-four runs that are wrong on purpose, each proven to fail | 37 |
| `trials.c` | Every rule that is not the manual's own words, run as a check against pristine zlib | 57 laws |
| `AxiomAudit.v` | The 178 results this file rests on, each printed with what it depends on | |

`make` builds all of it in about a minute. Nothing is admitted. The
178 results are each closed: they rest on no axiom. Nothing here uses
VST, and nothing here is about zlib's C.

**One other spike reads this one.** Two of the runs of zlib are proven
here from a premise each, a fact about every stream that begins with
given bytes. `spikes/shortread/Settles.v` proves the two facts, with
the function of step 4, and so states the two runs without a premise.

## The obligations as they now stand

One stream with the window of 32K, a zlib stream or a raw one; the flush
values `Z_NO_FLUSH`, `Z_SYNC_FLUSH` and `Z_FINISH`; no dictionary set.
`I` is all the bytes used so far and `O` all the bytes written, kept
apart from zlib's counters. "Manual" means the text of `zlib.h` says it.
"Code" means it is zlib's code as read, and held on test.

What is promised of a call is promised if that call and the calls before
it were given bytes.

**What is never done** (`never_done`):

| | In plain words | Source |
|---|---|---|
| 0 | The return value is one of six | Manual |
| 1 | No more is used than was given, and what is used is the beginning of it. No more is written than there was room for, and what is written is bytes | Manual |
| 2 | If any stream begins with `I`, `O` begins its data. Once no stream begins with `I` this says nothing; 15 then speaks for a zlib stream | Manual, read |
| 3 | `Z_STREAM_END` only when `I` is one whole stream and `O` all its data | Manual |
| 4 | `I` never goes past the end of a stream | Code |
| 5 | `Z_DATA_ERROR` only when no stream begins with `I` | Manual |
| 6 | `Z_NEED_DICT` only on a zlib stream, when `I` is exactly the six bytes of a header that names a dictionary, with its identifier in `adler` | Manual |
| 7 | `Z_MEM_ERROR` at a call that asked for memory and was refused, and only there or after. A refused call returns it. `inflate` asks at most once in the life of a stream, and only in a call that wrote something | Manual, and code |
| 8 | After `Z_STREAM_END`, `Z_DATA_ERROR`, `Z_MEM_ERROR` or `Z_NEED_DICT`, every call returns the same, uses nothing, writes nothing and asks for nothing. `Z_BUF_ERROR` is not among them | Code |
| 9 | `Z_NO_FLUSH`, `Z_SYNC_FLUSH`: `Z_OK` means something was used or written, `Z_BUF_ERROR` means nothing was. `Z_FINISH`: never `Z_OK`, and no more is said | Manual, and code |
| 10 | `total_in` and `total_out` are the lengths of what was used and written by the calls that did not return `Z_MEM_ERROR`. For a zlib stream `adler` is the Adler-32 of that output, but at `Z_NEED_DICT`. Of a raw stream's `adler` nothing is said | Manual, and code |
| 15 | For a zlib stream. If `I` begins a header and the Deflate data of a stream, `O` begins that data, whatever stands where the check goes. If all the Deflate data is in `I`: no byte of the check is used before all the data is written, and no more than the four bytes of the check are used | Code |
| 17 | A call that returns `Z_OK` or `Z_BUF_ERROR` used all it was given or filled all the room | Manual |
| 24 | A call that returns `Z_OK` or `Z_BUF_ERROR` with input left has the next byte of the data settled by what has been used (`next_settled`). Either one byte is the next byte of the data of every stream that begins with `I`; or in every such stream a byte follows `I`, and that byte is the next byte of the data. Where no stream begins with `I` this says nothing. **New on 2026-12-26, to be tried here, by the owner's decision. Not reviewed as it stands here** | Code |

**What is always done** (`always_done`), by a call made before the end,
an error or "needs a dictionary":

| | In plain words | Source |
|---|---|---|
| 18 | For a zlib stream, when the six bytes of a header that names a dictionary are in hand: the call uses up to the sixth and no more, writes nothing, asks for no memory, and returns `Z_NEED_DICT` with the identifier. Any flush value, any room | Manual, and code |
| 19 | For a zlib stream, when two bytes that are no header are in hand: the call uses up to the second and no more, writes nothing, asks for no memory, and returns `Z_DATA_ERROR`. Any flush value, any room | Code |
| 20 | For a zlib stream, when what is in hand is part of a header: fewer than two bytes, or fewer than six that begin with a header that names a dictionary. The call uses all it was given, writes nothing, asks for no memory, and returns `Z_OK` or `Z_BUF_ERROR`. Any flush value, any room. **New on 2026-12-26.** The third review found it ready for the owner's reading | Code |
| 23 | For a zlib stream, when two bytes or more are in hand: the first two have been used when the call returns. Any flush value, any room, and whatever the allocator answers. **New on 2026-12-26, by the owner's decision. Not reviewed as Rocq** | Code |
| 16 | A call that was not refused memory, and has the rest of a whole stream in hand and room for the rest of its data, returns `Z_STREAM_END`. Any flush value | Manual, and code |
| 21 | For a zlib stream, and a call that was not refused memory: when the call has in hand the rest of the Deflate data and of four bytes after it that are not the check of the data, and room for the rest of the data, it returns `Z_DATA_ERROR`. By then all the data is written, and what has been used ends with the fourth of those bytes. Any flush value. **New on 2026-12-26, by the owner's decision.** The third review found it ready for the owner's reading | Code |
| 22 | For a zlib stream, and a call that was not refused memory: when all that is in hand is a plain header, the whole Deflate data, and fewer than four bytes after it, and there is room for the rest of the data, the call uses all it was given, all the data is then written, and it returns `Z_OK` or `Z_BUF_ERROR`. Which of the two is 9's to say. Any of the three flush values. **New on 2026-12-26, by the owner's decision. Not reviewed as Rocq** | Code |
| 13 | Not refused memory: if all the data was in what had been used before the call, some of it is not yet written, and there is room, the call writes something. **Any flush value since 2026-12-28, by the owner's decision.** Before that, `Z_NO_FLUSH` and `Z_SYNC_FLUSH` | Code |

**Data that must have been written** (`delivers`): part of the text
since 2026-12-29, beside `meets` and with it in `obliged`. Of a call
that returns `Z_OK` or `Z_BUF_ERROR`, with any flush value. As in
`meets`, it is said of a call if that call and those before it were
given bytes.

**The Deflate bytes used** (`deflate_part`), since the night of
2026-12-28: for a raw stream, all the bytes used. For a zlib stream,
the bytes used after a header of two bytes that names no dictionary.
Where the header names a dictionary, or is not yet whole, or is no
header, the two rules say nothing.

| | In plain words | Source |
|---|---|---|
| 25 | For every run of whole blocks at the head of the Deflate bytes used so far, the stream's last block among them or not: their data and all that has been written begin alike, and either all that data is written or the call filled its room | Manual, and code |
| 26 | The same where the whole blocks are followed by the head of a stored block, with its two lengths agreeing, and some of its bytes: those bytes are data, and are written or the call filled its room | Code |

**A first block of no type** (`refuses_reserved`): part of the text
since 2026-12-29. It is asked of a call made before any end or error,
if it and the calls before it were given bytes.

| | In plain words | Source |
|---|---|---|
| 27 | At the start of a raw stream, or after the two bytes of a zlib header that zlib takes and that names no dictionary: when the first byte of the Deflate data is in hand and its block type is the one the format keeps back, the call uses up to that byte and no more, writes nothing, asks for no memory, and returns `Z_DATA_ERROR`. Any flush value, any room, and whatever the allocator would answer. The header may have been used by calls before | Code |

**The obligations, whole** (`obliged`): `meets`, which is 0 to 10, 13
and 15 to 24; `delivers`, which is 25 and 26; and `refuses_reserved`,
which is 27. There is no 11, 12 or 14 among them: 11 is the bound
below, 12 follows from 9 and 17, and 14 is the caller's loop, a
theorem.

**How much can be written** (`expands_within`): no more than 1,032 bytes
for each byte used, at every call. It is kept apart from the
obligations, so that nothing else rests on it.

- **Proven of the function of step 4, for every input,** in
  `spikes/wholecall` and, with a dictionary, in `spikes/dictionary`.
  **Not proven of zlib's C:** that is still to be established.
- **It does not follow from the obligations.** `Expansion.v`, from the
  eighth review of 2026-12-30: one call of a raw stream is given four
  bytes that begin no stream, uses them, returns `Z_DATA_ERROR` and
  writes 4,129 bytes, and is `obliged`. Obligation 2 is silent, since
  no stream begins with the four; 25 and 26 are of a call that goes
  on; 27 is of the reserved type only. It is an example made by hand.
  It is not what zlib does, or the function.
- **So a caller that relies on the bound has to be given it beside
  `obliged`.** The proof that a loop ends on any input is one.

**The life of a stream** (`lives`): `inflateInit2` asks for memory once.
Refused, it returns `Z_MEM_ERROR`, and there is nothing to call and
nothing to end. Granted, `inflateEnd` returns `Z_OK` and gives back the
state once, and the window once if a call was granted it and not
otherwise.

- **`lives` says `meets` of the calls, and no more.** It was written
  when `meets` was the whole of the obligations.
- **`lives_obliged` is `lives` and `obliged` of the calls,** from
  2026-12-30. The eighth review showed the difference by a life:
  `reports_and_invents_life` of `BadData.v` is one `lives` takes,
  whose one call refuses a first block of the reserved type and writes
  two bytes of its own. `a_life_that_lives_and_is_not_obliged` there.
- **`lives` is kept as it was,** for the proofs that stand on it. A
  client is to be given `lives_obliged`.

**Why 20.** Without it a decoder could refuse the first two bytes of
a header that names a dictionary, for good, and meet every obligation:
no stream that the text takes begins with those bytes, so 5 allows the
refusal, and 18 asks nothing until six bytes are in hand. The second
review gave that run. Which of `Z_OK` and `Z_BUF_ERROR` a call returns
is 9's to say: `Z_BUF_ERROR` when it was given nothing.

**Why 21.** Without it a decoder could write all the data, stop before
a wrong check, and answer that it could do nothing: 16 is of a stream
that is whole, and 17 lets a call stop when its room is full. The loop
of `uncompr.c` would then answer "buffer error" where there was room
for the data. The second review gave two such runs. The owner decided
on 2026-12-26 that the text requires what zlib does. A check that is
cut short is 22's.

**Why 22.** Without it a decoder could write all the data, stop before
the bytes of a check that is cut short, and answer that it could do
nothing. The loop of `uncompr.c` would then answer "buffer error" with
input left, where zlib uses all the input and answers "bad data". The
return value is part of the rule: without it a decoder could answer
"bad data" at once, of a check that is cut short and can no longer come
out right, where zlib waits for the fourth byte. **It is of all that is
in hand,** and not of a part of what the call is given, as 21 is: a call
given the whole check is 16's or 21's. The third review worded it, and
the owner decided it on 2026-12-26.

**Why 23.** Without it a decoder with no room could leave a plain
header unread. 20 stops speaking at two bytes, there is no data yet for
16, 21 or 22, and a room of no bytes is full, so 17 is met. The loop of
`uncompr.c`, given the header alone and a destination of no bytes,
would then answer "buffer error" with nothing used, where zlib answers
"bad data" with two used. The third review found the run and gave the
rule. **It asks for the pair and no more.** What is used after the pair
is for the other rules, and one gap there is known: see the limits.

**Why 24.** Without it a decoder with no room could stop before bytes
that zlib reads. 17 lets a call stop when its room is full, and room
for nothing is full at once. Three such runs are known: a stop after
the header with a byte of a block unread, a stop at the header of the
whole stream of `aa`, and a stop in the middle of the lengths of a
stored block. The fourth review gave the last two, and showed that the
wider rule the assistant had tried let them by. zlib reads on in each,
until a byte of data is in hand that it has no room for, or until the
next byte of input is itself data. **The rule says what the bytes used
settle, and names no place in zlib.** A literal or a copy that waits is
its first case, and a stored block is its second. Which case holds is
chosen once, for all the streams that begin with `I`. **It is of the
bytes used and not of the bytes offered,** since the caller may change
the bytes a call did not use. **It does not say at which byte a call
stops:** a decoder that reads further than zlib meets it, and exact
timing is the function's. What a client can use follows from it: such
a call has not written all the data of any stream that begins with the
bytes used, `not_all_written` of `Unread.v`.

There are no obligations 11, 12 or 14 in the text. 11 is
`expands_within`. 12, "no refusal with something to work on", now
follows from 9 and 17: `buf_error_nothing_to_do`. 14 in the design is
the caller's loop, which is a theorem.

## The second relation for `uncompress2`

`Uncompress2.v` says what holds of the result and the two lengths, by
what the allocator did: the state refused, the window refused, or every
request granted.

- Once the stream is set up: both lengths bounded; nothing after a
  stream used; what is written begins the data, **of a stream whose
  check is wrong or missing as well.**
- **The two headers with a result of their own hold whenever the stream
  is set up:** bad data, with six bytes used for a header that names a
  dictionary and two for bytes that are no header.
- **A short source has a result of its own, whenever the stream is set
  up:** a source of two bytes or fewer, or of fewer than six that begin
  with a header that names a dictionary, is bad data, with all of it
  used and nothing written, whatever the room. **New on 2026-12-26, by
  the owner's decision,** as the fourth review worded it. It needs no
  new obligation: `short_result` of `UncompressPattern.v`, which is
  the collaborator's proof.
- **"No memory" for the window only with something written.**
- With every request granted: `Z_OK` only for a stream with exactly its
  data; `Z_BUF_ERROR` only with a full destination and input left;
  `Z_DATA_ERROR` only where no stream begins.
- **A whole wrong check, with room for the data, is bad data.** With
  every request granted: if the source begins with a plain header, a
  whole Deflate stream and four bytes that are not the check of its
  data, and there is room for the data, the result is `Z_DATA_ERROR`,
  all the data is written, and the source is used to the end of those
  four bytes and no further. **New on 2026-12-26, with obligation 21.**
- **A check that is cut short, with room for the data, is bad data.**
  With every request granted: if the source is a plain header, a whole
  Deflate stream, and fewer than four bytes after it and no more, and
  there is room for the data, the result is `Z_DATA_ERROR`, all the
  data is written, and all the source is used. **New on 2026-12-26,
  with obligation 22.** The call waits; the loop, with no input left
  and nothing done, answers "bad data".
- **"Buffer error" is said only where more room is needed.** With
  every request granted: if the result is `Z_BUF_ERROR`, then every
  zlib stream that begins with the bytes used, whatever comes after
  them, has more data than there was room for. So it is never said of
  bytes that could yet be a stream that fits. **New on 2026-12-27, by
  the owner's decision,** in the fifth review's words. It needs no new
  obligation: `run_buf_more` of `UncompressPattern.v`, from 24 at the
  last call. It does not say the converse.

`Uncompress2Calls.v` says what that relation cannot: that the two
lengths are the number of bytes the calls used and the number they
wrote, the refused call among them. A claim about the C is to show this
relation, for the life of a stream that `lives`.

**The relation that stands alone now says what a header alone gives.**
The answer that showed the gap, "buffer error" with nothing used of
`78 9c` and no room, is refused: `header_alone_not_uncompress2` of
`WrongDecoders.v`. **It now says enough of a byte of a block with
no room.** Of `78 9c 03` and a destination of no bytes it took "buffer
error" with two used until 2026-12-27. The clause above refuses that:
`block_byte_not_uncompress2` of `WrongDecoders.v`.

## What the review found, and what was changed for it

The collaborator proved, in Rocq, that the first text let five kinds of
wrong decoder through. The assistant compiled those proofs against the
first text, and all ten were closed. No fault of zlib's is among them.

| What the first text allowed | What was changed | Now fails |
|---|---|---|
| Every request for a dictionary answered "bad data" | 18 is new, and 19 beside it | `masks_dictionary_fails` |
| `uncompress2` giving back lengths that are not those of the calls | `Uncompress2Calls.v` is new | `no_output_from_nothing`, with `expands_within` |
| Other bytes written where the check is wrong | 15 is said of the Deflate data inside the stream, and the second relation has the same | `wrong_bytes_fails`, `wrong_bytes_not_uncompress2` |
| A request for the window made up at a bad header | 7 asks that a call which asks has written. 18 and 19 are asked of a call whether or not it was refused. The two headers' results hold whenever the stream is set up | `invented_window_fails`, `invented_window_fails_19`, `invented_window_not_uncompress2` |
| A stop with input and room to spare | 17 is new | `idle_finish_fails`, `spare_both_fails` |

Other changes the review asked for:

- **`meets` guards each call by its own input and the input before it.**
  In the first text one later call given what is not bytes emptied every
  promise.
- **The loop asks only that a request, if made, be granted.**
- **The 1,032 bound is out of the obligations.** `loop_calls_work`
  bounds the calls by the bytes used and written and needs no such
  bound.
- **The life of a stream says which piece is given back,** and has no
  `inflateEnd` where the stream was not set up. Each run of zlib has
  its life proven: `*_lives`.
- **The wrong runs each fail one thing.** `holds_back` has room for one
  byte, so only 13 objects. `will_not_start` has too little room for
  the end.
- **The trial program fails when a law breaks,** when a cutting does
  not end, and when a law that applies was never tried. It sorts the
  pairs of first bytes by arithmetic of its own.

## The second review, of 2026-12-26

The collaborator reviewed the revised text with the rest of the branch,
again with proofs in Rocq. The assistant compiled them against the
text as it then stood: all were closed. No fault of zlib's is among
them.

| What the review found | What was done |
|---|---|
| **A header that names a dictionary, given in pieces, could be refused for good,** by a decoder that meets every obligation | Obligation 20. The review's run is `refuses_part_of_header`, which now fails, by 20. `dictionary_in_pieces` of `Headers.v` proves what the review asked for: however the six bytes are cut, with any room and any flush value, the call that has the sixth returns `Z_NEED_DICT` with the identifier. Three runs of zlib with the header in pieces are proven to meet the text |
| **With a wrong check and room for exactly the data, the text allowed "buffer error"** where zlib answers "bad data" having used the whole check | Obligation 21, and a new clause of the second relation, by the owner's decision of 2026-12-26. The review's two runs are `stalled` and `stops_at_check` of `WrongDecoders.v`: each now fails, by 21, and `uncompress2` may not answer "buffer error" of either source. `run_wrong_check` proves that the loop of `uncompr.c` gives the new clause, so `calls_strong` still holds. Three runs of zlib with a wrong check and exact room are proven to meet the text. The same run with the check cut short is still let by: `StillAdmitted.v` |
| **With less room than the data, the answer is settled by the text,** which the design had left open | The review's theorem is kept as `too_little_room` of `ShortRoom.v`. No byte after the Deflate data is used. The answer is "bad data" if all the source was used and "buffer error" otherwise. So with a byte or more where the check goes, right or wrong, it is "buffer error" |
| **The caveat about the bound on what is written said too much.** For calls that have used no byte, nothing can be written, without the bound | The review's proof is kept as `NoExpansion.v`. The caveat is corrected in the limits |
| **The trial of spoiled checks** took the end of the data from the stream's length less four, where this file said a raw decoding; and no spoiled input had a byte after the check | The description is corrected. Two bytes are now put after a whole wrong check, and zlib is required to leave them |
| **Two loops of the trial had no bound** | Bounded, and a run that does not end fails |
| **The trial was not of a zlib built with the checkers** | zlib is built here with the address and undefined-behaviour checkers, and the build stops if its code for `inflate` and `uncompress` does not hold both |

**What the assistant had not seen:** that obligation 18, being about
six bytes in hand, left the calls before the sixth with no rule. The
first review's check 3 asked exactly that of 18 and 19, "at a call that
follows calls which used part of the header", and the trial's law 43
already tested it. It was on test and not in the text.

## The third review, of 2026-12-26

The assistant put the four questions then open to the collaborator in a
short guide. [The review](../../docs/reviews/milestone-4-open-questions-review.md)
answers them, with proofs in Rocq and runs of zlib. The assistant ran
the review's script here: its six results are closed, and its runs of
zlib came out as it says. The owner took the answers as the owner's
own: "Yes. Adopt the collaborator's opinions as my own." No fault of
zlib's is among the findings.

| What the review said | What was done |
|---|---|
| **Adopt the rule for a check that is cut short, with its return value,** and what follows from it for `uncompress2` | Obligation 22, and the last clause of `with_memory`. `run_short_check` and `run_with_memory` of `UncompressPattern.v` prove that the loop of `uncompr.c` gives the clause. The run that was kept as let by, `cut_check_accepted`, is now `stops_at_cut_check` of `WrongDecoders.v`, and fails at its first call |
| **20 and 21 are ready for the owner's reading as written** | Neither is changed |
| **A plain header, with no room, could be left unread** by a decoder that meets every obligation, 22 among them. `uncompress2` would answer "buffer error" with nothing used, where zlib answers "bad data" with two used | Obligation 23, as the review worded it. The review's run is `idles_on_header`, which now fails. Its theorem is kept as `plain_header_result` of `HeaderAlone.v`, with 23 read from the text where the review assumed it |
| **A limit to keep on purpose.** At a whole wrong check a decoder may ask for a window, be refused, and answer "no memory", where zlib does not ask. When memory is asked for stays with the function | Kept as `asks_on_bad_accepted` of `StillAdmitted.v`, and in the limits |
| **The scratch trial of 22 let `Z_OK` by where nothing was done** | The trial here asks for the exact return value: `Z_BUF_ERROR` with `Z_FINISH` or when nothing was used or written, and `Z_OK` otherwise |
| **The head comment of `trials.c` still said the end of the data is found by a raw decoding** | Corrected. It is four bytes before the end of the stream as zlib decoded it unspoiled |
| **The sweep of headers only counted the 32 plain ones** | Each is now run alone: whole and a byte at a time, with room for nothing and for a byte, over the three flush values, and through `uncompress2` with three rooms |

**What the assistant found after it.** With 22 and 23 in the text a
decoder could still take the header and then stop at the next byte when
there was no room. Of `78 9c 03` and a destination of no bytes zlib
uses all three bytes, and `uncompress2` answers "bad data". The text
also took "buffer error" with two used. **Obligation 24 now refuses
that run:** `stalls_at_block_byte` of `WrongDecoders.v`.

## The fourth review, of 2026-12-26

After the third review the assistant put four things to the owner: the
design's revision, a wider rule that the assistant had tried in
scratch, a clause of the second relation for a header alone, and the
reading of the Rocq. The collaborator answered them:
[the review](../../docs/reviews/milestone-4-decisions-review.md), with
proofs in Rocq and runs of zlib. The assistant ran the review's script
here: its twelve results are closed, and its runs of zlib came out as
it says. The owner took the answers as the owner's own: "Yes, adopt
them". No fault of zlib's is among the findings.

| What the review said | What was done |
|---|---|
| **The assistant's wider rule let two more wrong runs by,** both with room for nothing: a stop at the header of the whole stream of `aa`, and a stop in the middle of the lengths of a stored block. That rule judged a call by all it was offered, and the caller may change what a call did not use | The assistant's rule is not in the text. The review's rule is: obligation 24. The two runs, and the one the assistant had found, are `stalls_at_header_of_aa`, `stalls_in_stored_length` and `stalls_at_block_byte`, and each fails 24 |
| **Try the stronger rule in the spike, beside 17,** and keep the simpler one as a lemma for clients | `next_settled`, and the last clause of `never_done`. `not_all_written` of `Unread.v` is the simpler rule. `calls_buffer_error_needs_more` is what it gives of `uncompress2` |
| **Keep the runs of zlib as examples that pass** | Four new runs of zlib, each proven to meet the text. Two rest on a fact about every stream that begins with given bytes, proven in `spikes/shortread/Settles.v` |
| **Check the rule on the runs already kept,** and with unread input replaced, with a copy that waits and nothing after the stream, and with a stored block | None of the runs kept before goes on with input left, so 24 says nothing of them, and each still meets the text. The new runs are those cases. The trial replaces the unread byte: see what was tried |
| **A clause for a short source in the relation that stands alone:** two bytes or fewer, and part of a dictionary's identifier | The third part of `own_results`. `short_result`, the review's proof, shows the loop of `uncompr.c` gives it, and `calls_strong` uses it |
| **20 to 23 are accepted as written,** within their stated scope | None is changed |
| **Two runs to keep, with the same bytes used and written and another cleanup:** nine bytes of the stream of `aa`, with `Z_NO_FLUSH` and with `Z_FINISH`, and then the last byte | `aa_nine_window` and `aa_nine_no_window`, each proven to meet the text and to live. `same_bytes_another_cleanup` says that `inflateEnd` gives back different pieces in the two |

**What is not done of it.** When the rule was put in, that every call
of the function of step 4 meets 24 was not proven, and the review and
the assistant both gave it to step 6. **A proof was written the same
night,** `spikes/shortread/CallSettles.v`, on the branch
`milestone-4-ob24-function`. No review has seen it.

## The fifth review, of 2026-12-27

[The review](../../docs/reviews/milestone-4-night-branches-review.md)
was of the branches made in the night of 2026-12-26. The owner took
its decisions as the owner's own. Of this spike it said:

| What the review said | What was done |
|---|---|
| **Keep obligation 24.** It makes one choice over every completion of the bytes used, which is what a caller can use | Kept as it stands |
| **Keep the clause for a short source** | Kept as it stands |
| **Add to the second relation that "buffer error" is said only where more room is needed,** in the words it gave. The proof for linked calls was here already; use the fact about the last call earlier in the chain | The last clause of `with_memory`. `Unread.v` now holds the fact about one call alone and is read before `UncompressPattern.v`, which proves the clause for the loop: `run_buf_more`. A law of the trial stands in for it |
| **A different result of `uncompress2` still meets the draft:** all of a body taken with no room. Keep it as an example, and in the tests of step 5. A rule that "buffer error" is never said of an input all used would be wrong | `reads_ahead_accepted` of `StillAdmitted.v`. Step 5's tests are not written yet |
| **The run of `78 9c 03` with two bytes used is then shut out** | `block_byte_not_uncompress2` of `WrongDecoders.v` |

## The sixth review, of 2026-12-28

[The review](../../docs/reviews/milestone-4-steps-5-7-review.md) was
of steps 5 and 7. The owner took its recommendations as the owner's
own. Of this spike it said:

| What the review said | What was done |
|---|---|
| **A call may use whole blocks, write none of their data with room for it, and meet every obligation.** Add a rule of whole blocks, by the format's own relation for a block: no flush value and no pattern of bytes says where a block ends | Rule 25, `delivered`, then in a file of its own, `Delivered.v`, and in `InflateStream.v` since 2026-12-29. It is made of `block_body` of the trusted text, and adds nothing to that text |
| **That rule lets a second decoder by:** given two of the four bytes of a stored block, with room, it writes nothing. Add a clause for the bytes of a stored block used so far | Rule 26, `stored_delivered`. The review's run is proven to meet the obligations and 25, and to be refused by 26: `DeliveredRuns.v` |
| **Try the rules in the spike before the trusted text changes. That the function meets them is open** | They are a relation beside `meets`, and no proof about the function is changed. Tried against zlib in `spikes/dictionary/held.py`, with and without a dictionary |
| **Keep what is promised at a call that returns a data error a separate decision** | 25 and 26 speak only of a call that goes on |
| **Extend 13 to `Z_FINISH`** | Done, in `InflateStream.v`. A law of the trial is added for it. The proofs that the function meets 13 are in `spikes/wholecall` and `spikes/dictionary` |
| **How far a call may read ahead with no room: keep it as a limit that is said, and as a test** | `reads_ahead_accepted` of `StillAdmitted.v` stays |

**Why 25 and 26.** After a compressor's sync flush the one who reads
may be waiting for the message before it sends the next. A decoder
that takes all the bytes and writes nothing, with room, defeats that,
and no later call puts it right. 13 is of data all of which has been
used; 17 is met by using all that was given; 24 is of a call that
leaves input unread. **25 says nothing of data inside a block with
codes** until the block is whole: a byte that only the bits to come
make certain may wait. zlib does write such data as it goes, and the
function is compared with it call by call.

## The seventh review, of 2026-12-29

[The review](../../docs/reviews/milestone-4-delivers-review.md) was of
the branch `milestone-4-delivers`. The owner took its recommendations
as the owner's own. Of this spike it said:

| What the review said | What was done |
|---|---|
| **Adopt the correction to rule 25, and join 25 and 26 to the text.** Recheck the witnesses against the combined statements. Keep the run of the identifier, the stored block that is not whole, and the three runs that keep data back | `Delivered.v` is gone: its text is in `InflateStream.v`, and `obliged` is the whole. The runs are kept, in `DeliveredRuns.v` and in `spikes/dictionary`. zlib's 30 kept runs are each checked against `obliged`, as runs of the function: `WholeObliged.v` of `spikes/wholecall` |
| **A decoder may report a block of the kept-back type at once, as zlib does, and write `hi` in the same call,** and meet the obligations, the life, the bound and both rules for data. A rule about the return value alone leaves it | `reports_and_invents_accepted` of `BadData.v`, which is the review's proof |
| **Add a narrow clause for a first block of the kept-back type,** like the one for two bytes that are no header. It is a candidate, with a proof still owing | Obligation 27. Tried against zlib first, at every window and not at 32K alone. It refuses the three runs, and zlib's own run keeps it: `BadData.v`. The function is proven to keep it: `Reserved.v` of `spikes/wholecall` |
| **Keep exact timing of other errors in the function.** A ban on all output at an error would lose data that rightly came before | Nothing is said of other bad Deflate data: see [limits](#limits) |
| **The record says a decoder answers `Z_OK` "for ever"; what is proven is two such answers and then `Z_BUF_ERROR`** | The record now says three calls |

**Why 27 is narrow.** zlib is late with other bad data: in the kept
run `codes_refused_late` it returns `Z_OK` having used four bytes that
no stream begins with, and refuses six bytes later. So no rule of the
shape "bad data is refused by the call that has it in hand" is true of
zlib in general. A block of the kept-back type is refused at its first
byte, by the two bits of its type, at every window and with every
flush value, with room or without.

**Tried against zlib before it was written,** by
`spikes/callbycall/reserved.py`: 135,936 schedules at 17 settings of
kind and window. Every first byte with the kept-back type; the header
and the byte cut every way; room for nothing, for one byte and for
64; the three flush values; the allocator granting and refusing; and
a call after the refusal. Both builds of zlib, and the function
answers the same. Three rules made wrong and five answers made wrong
each break the check.

### The rule that was false of zlib

**Found in the night of 2026-12-28, by the proof that the function
meets the two rules. The seventh review read it, and the owner took
the correction on 2026-12-29.**

- **As first written, rule 25 took every byte after the first two of
  a zlib stream for Deflate data.** After a header that names a
  dictionary the next four bytes are the dictionary's identifier.
- **Three bytes of an identifier can be a whole Deflate block.** The
  bytes `4b 04 00`, read as Deflate, are a last block with fixed
  codes that holds one byte, `a`. Rule 25 as first written says of
  `78 bb 4b 04 00` that a call which uses all five bytes and goes on
  has written that `a`, or filled its room.
- **zlib writes nothing there, and is right to.** Given those five
  bytes and room for 64, pristine zlib 1.4 uses all five, writes
  nothing and returns `Z_OK`. With `Z_FINISH` it returns
  `Z_BUF_ERROR`. On the sixth byte it returns `Z_NEED_DICT`.
- **The run is kept:** `identifier_block` of `cases.c`. In
  `DeliveredRuns.v` it is proven to meet every obligation
  (`identifier_block_meets`), to be refused by the rule as first
  written (`an_identifier_is_not_deflate`), and to be let by the rule
  as corrected (`zlib's_run_delivers`).
- **The correction** is `deflate_part` above. After a header that
  names a dictionary the rules now say nothing until the dictionary
  is given; from there they are said in the two drafts of
  `spikes/dictionary`, `DObligations.v` and `DRawObligations.v`.
- **The trial had not caught it.** `held.py` of `spikes/dictionary`
  checks the two rules against zlib and had passed. It checks them at
  the calls after the header and the dictionary, where the two
  wordings say the same; it was written from the rules in plain words
  and not from the Rocq. `wordings.py` there now makes this run of
  zlib at every build.
- **This is a fault of the draft, and of the assistant's wording of
  it. It is no fault of zlib,** which does what the manual says.

**The function is proven to meet both rules,** as corrected: for a
zlib stream and a raw one in `spikes/wholecall/WholeDelivers.v`,
`run_delivers`; and with a dictionary, as the two drafts there say
them, in `spikes/dictionary/DDelivers.v`.

## What is proven from the obligations, with no decoder in hand

**A header that names a dictionary, in pieces** (`Headers.v`).
`dictionary_in_pieces`: for any calls that meet the obligations, on a
zlib stream, if the bytes given up to some call begin with the six
bytes of a header that names a dictionary, and fewer than six had been
given before that call, then that call returns `Z_NEED_DICT` with the
identifier, the calls have used six bytes and written nothing, and it
asked for no memory. Nothing is assumed of how the bytes are cut, of
the room, or of the flush value.

**With less room than the data** (`ShortRoom.v`), and **nothing from
nothing** (`NoExpansion.v`): the collaborator's, as said above.

**A plain header and nothing more** (`HeaderAlone.v`).
`plain_header_result`: for any plain header, any room, and any stream
that `lives` with its memory granted, the loop of `uncompr.c` answers
"bad data" with two bytes used and none written. The collaborator's
proof, which assumed the rule that is now obligation 23.

**A caller's loop** (`InflateLoop.v`). The loop gives unused input again
first, gives some while any is left, gives room for at least a byte,
does not use `Z_FINISH`, and stops at any return but `Z_OK`.

- `loop_calls_stream`: for input that begins with a stream of `N` bytes
  with `M` bytes of data, at most `N + M + 1` calls.
- `loop_ends_stream`: when it stops, it is with `Z_STREAM_END`, exactly
  the data, and exactly the stream's bytes used.
- `same_end_however_cut`: two such loops over the same input that
  begins with a stream end the same.
- `end_check`: at the end of a zlib stream, `adler` is the Adler-32 of
  the data.
- `loop_calls_work`: for any input, the calls are at most the bytes
  used and the bytes written and one.
- `loop_calls_any`: for any input of `n` bytes, at most `1033 n + 1`
  calls, **if `expands_within` holds.**

**These bound runs that have happened.** `loop_ends_stream` is about a
run whose last call did not return `Z_OK`. That a loop as a program
takes its next step and so reaches a stop needs the function of step 4.

**The loop of `uncompr.c`** (`UncompressPattern.v`), for a zlib stream
and lengths that fit an `unsigned`.

- `pattern_calls`: at most one call for each byte of source and of
  room, and one.
- `pattern_own`: the two headers with a result of their own.
- `run_set_up`, `run_refused`, `run_refused_wrote`, `run_with_memory`:
  the parts of the second relation.
- `run_wrong_check` and `run_short_check`: a whole wrong check, by 21,
  and a check that is cut short, by 22. Each gives "bad data" with all
  the data.
- `short_result`: a short source gives "bad data", with all of it used
  and nothing written. The collaborator's proof. It uses the
  obligations as they were before 24.
- `calls_buffer_error_needs_more` of `UncompressPattern.v`: when the
  answer is "buffer error", every stream that begins with the bytes used has more
  data than the room. From 24, at the last call alone. The converse
  does not hold: a source that is cut short may be all used with data
  waiting.
- **`calls_strong`: whatever is `uncompress2_calls` of a stream that
  `lives` meets the second relation.**
- `strong_is_stronger`: whatever meets the second relation meets
  `uncompress2_spec` of Milestone 2.

## Runs of zlib that meet the obligations

`cases.c` runs pristine zlib 1.4 and writes each run out as Rocq, with
what `inflateInit2` returned and which pieces `inflateEnd` gave back.
The runs are not written by hand.

| Run | What it shows |
|---|---|
| `pending_copy`, `raw_sync` | Raw stream wholly used, one byte written, `Z_OK`; then 20 bytes with no input, and the end. With `Z_NO_FLUSH` and with `Z_SYNC_FLUSH` |
| `finish_no_room` | The same with `Z_FINISH`: `Z_BUF_ERROR` after progress |
| `raw_all_room`, `raw_all_room_finish` | The whole stream and room: the end. Only `Z_NO_FLUSH` asks for the window |
| `aa_whole` | A zlib stream in one call |
| `aa_no_memory` | The window refused: `Z_MEM_ERROR`, two bytes written, the counters as before; then the same again. `inflateEnd` gives back the state alone |
| `aa_finish_nine` | Nine of ten bytes with `Z_FINISH`: nothing asked, so nothing refused; the last byte ends it |
| `dictionary` | `Z_NEED_DICT` with the identifier; then the same again |
| `bad_check` | A wrong check after all the data: `Z_DATA_ERROR`, with the data written |
| `bad_check_exact`, `bad_check_exact_finish` | The same wrong check with room for exactly the two letters: `Z_DATA_ERROR`, both letters written, all ten bytes used. With `Z_NO_FLUSH` and with `Z_FINISH` |
| `bad_check_split` | The data first, with room for exactly the two letters: `Z_OK`. Then the wrong check, with room for nothing: `Z_DATA_ERROR`, four bytes used |
| `no_header` | Two bytes that are no header, given one at a time: `Z_DATA_ERROR` at the second |
| `dictionary_split` | A header that names a dictionary, given as two bytes and then four: `Z_OK`, then `Z_NEED_DICT` with the identifier |
| `dictionary_split_finish` | The same with `Z_FINISH`, given as one byte, nothing, and five: `Z_BUF_ERROR` twice, then `Z_NEED_DICT` |
| `aa_header_split` | A plain header given as one byte, then the rest of the stream: `Z_OK`, then the end |
| `header_no_room` | A plain header and room for nothing: `Z_OK` with both bytes used. Then a call given nothing: `Z_BUF_ERROR`. It is the third review's run, as zlib does it |
| `block_byte_no_room` | The same with one byte of a block after the header: `Z_OK` with all three used, and then `Z_BUF_ERROR` |
| `aa_cut_check` | The stream of `aa` less the last byte of its check, with room for exactly the two letters: `Z_OK` with all nine bytes used and both letters written. Then a call given nothing: `Z_BUF_ERROR` |
| `aa_no_room` | The whole stream of `aa` and room for nothing: `Z_OK` with four bytes used, the header and the two that hold the first letter. Then the other six again: `Z_BUF_ERROR`, nothing used. The first letter is in hand, which is 24's first case. **Proven from a premise:** that every stream that begins with those four bytes has `a` as its first byte of data. `spikes/shortread/Settles.v` proves it |
| `stored_length_no_room` | A header and the lengths of a stored block of four bytes, with no byte of the block, and room for nothing: `Z_OK` with all seven used, and then `Z_BUF_ERROR`. The fourth review's bytes, as zlib does them |
| `stored_no_room` | A stored block of one byte with more after it, and room for nothing: `Z_OK` with seven bytes used, to the end of the lengths. Then `Z_BUF_ERROR` with nothing used, and the byte of the block still the caller's. It is 24's second case: the next byte of input is the next byte of the data. **Proven from a premise** of the same kind, proven in the same place |
| `pending_copy_and_more` | The raw stream of 21 letters with a byte after it, and room for one: all four bytes of the stream used, one letter written, `Z_OK`, and the byte after the stream left. The next letter is settled, since the whole stream is in what was used. Then the other 20 letters and the end, with that byte still left |
| `aa_nine_window`, `aa_nine_no_window` | The fourth review's pair. Nine of the ten bytes of the stream of `aa`, room for the two letters, and every request granted, with `Z_NO_FLUSH` and with `Z_FINISH`; then the last byte. Both use the same bytes and write the same letters. `inflateEnd` gives back the window and the state in the first, and the state alone in the second: `same_bytes_another_cleanup` |
| `no_state` | `inflateInit2` refused: `Z_MEM_ERROR`, nothing to free |
| `identifier_block` | A header that names a dictionary and three bytes of its identifier: `Z_OK`, all five used, nothing written. Proven in `DeliveredRuns.v`, and not in `Cases.v` |
| `bad_block_type` | A plain header and a byte that begins a block of the type the format keeps back, `78 9c 07`: `Z_DATA_ERROR` with all three used and nothing written. Then five bytes more: `Z_DATA_ERROR` again, with nothing used. Proven in `BadData.v`, and not in `Cases.v` |
| `codes_refused_late` | A raw block with codes of its own, whose code for lengths has three lengths of 1 in its first four bytes: one too many. `Z_OK` with four bytes used, `Z_OK` with five more, and `Z_DATA_ERROR` at the tenth byte, where the lengths of that code end. **No stream begins with the first four bytes:** `four_begin_nothing`. Proven in `BadData.v`, and not in `Cases.v` |

**`aa_bytewise` is written out and not proven.** It is a zlib stream
given a byte at a time. It writes part of the data before the rest of
the input is seen, and to check that against obligation 2 needs a
decoder that says what part of a stream decodes to. That is the
function of step 4.

## Runs that are wrong on purpose

None was done by zlib. Each is proven not to meet the obligations.

| Run | Fails |
|---|---|
| `holds_back`: has output pending and room for a byte, writes nothing | 13. It is safe in every "never done" way: `holds_back_is_safe` |
| `reads_past`: uses a byte after the stream | 4, and 3 |
| `ends_early`: says the end with data missing | 3 |
| `writes_wrong`: writes a wrong byte | 2 |
| `refuses`: `Z_MEM_ERROR` having asked for nothing | 7 |
| `will_not_start`: `Z_BUF_ERROR` with input and room | 17 |
| `miscounts`: counters behind with no memory error | 10 |
| `reads_check_early`: uses the check while output waits | 15 |
| `stops_short`: has the stream and room, and does not say the end | 16 |
| `swallows_refusal`: refused memory, goes on | 7 |
| `masks_dictionary`: a dictionary header answered "bad data" | 18 |
| `wrong_bytes`: writes `bb` for `aa` where the check is wrong | 15 |
| `idle_finish`: `Z_FINISH`, input and room, nothing done | 17 |
| `spare_both`: uses one byte of nine with room to spare | 17 |
| `invented_window`: asks for the window at a bad header | 7, and 19 |
| `refuses_part_of_header`: refuses the first two bytes of a header that names a dictionary, and goes on refusing | 20. It is safe in every "never done" way: `refuses_part_of_header_is_safe` |
| `stalled`: a wrong check after no data, room for nothing, and the answer that nothing could be done | 21. And `uncompress2` may not answer "buffer error" of it: `stalled_not_uncompress2` |
| `stops_at_check`: writes both letters, stops before a wrong check, and then does nothing | 21, at its first call. And `stops_at_check_not_uncompress2` |
| `stops_at_cut_check`: writes both letters, stops before a check that is cut short, and then does nothing | 22, at its first call. And `stops_at_cut_check_not_uncompress2`. Before 22 this run met the text |
| `idles_on_header`: a plain header in hand, room for nothing, and neither byte used | 23 |
| `stalls_at_block_byte`: a plain header taken, a byte of a block left, room for nothing, and then nothing done | 24. The assistant found it after the third review, and it met the text then |
| `stalls_at_header_of_aa`: the whole stream of `aa` given, room for nothing, and the header alone taken | 24. The fourth review's run |
| `stalls_in_stored_length`: a stop in the middle of the lengths of a stored block, with room for nothing | 24. The fourth review's run |

**One answer of `uncompress2` is refused as well, with no run:**
"buffer error" with nothing used, of a plain header alone and a
destination of no bytes. The second relation took it before it had the
clause for a short source: `header_alone_not_uncompress2`.

**`block_byte_not_uncompress2`** is the twenty-fourth, and is of the
second relation by itself: `78 9c 03` and room for nothing, "buffer
error" with two bytes used. zlib uses all three and answers "bad
data". The second relation took it until it had the clause that
"buffer error" needs more room. The calls of a stream that `lives`
never gave it, by 24: `block_byte_calls`.

**Two runs are wrong and do not fail.** They are in `StillAdmitted.v`,
each with a proof that the text takes it.

- `reads_ahead_accepted`: `78 9c 4b 4c 04 00`, which is the stream of
  `aa` without its check, and room for nothing. zlib stops at the
  first byte that waits to be written, and `uncompress2` answers
  "buffer error" with four bytes used. The run takes all six bytes and
  writes nothing; the next call is given nothing and answers "buffer
  error", which the loop makes "bad data" with six used. Obligation 24
  is of a call that leaves input unread, and this one leaves none. The
  fifth review found it, and found no such difference between the
  step 4 function and zlib. **If a caller needs the exact result of a
  source cut short with too little room, the text has to say how far a
  call may read ahead.** A rule that "buffer error" is never said of
  an input all used would be wrong of zlib.
- `asks_on_bad_accepted`: the stream of `aa` with a wrong check and
  room for both letters. The run asks for a window, is refused, and
  answers "no memory". zlib asks for nothing there and answers "bad
  data". The third review said to keep this one on purpose.

**Three more are of Deflate data that is bad, and since 2026-12-29
obligation 27 refuses each.** They are in `BadData.v`. Two were
written by the assistant in the night of 2026-12-28, and the third is
the seventh review's. Each meets obligations 1 to 26, the bound of
1,032 and the life of a stream, and each is proven refused by 27:
`never_reports_refused`, `invents_refused` and
`reports_and_invents_refused`. zlib's own run keeps 27:
`zlib's_run_keeps_27`. The bytes are a
plain header and a byte that begins a block of the type the format
keeps back: `78 9c 07`. No stream begins with them. zlib uses all
three, writes nothing and answers "bad data": the run `bad_block_type`.

- `never_reports_accepted`: a decoder that uses the three bytes and
  answers `Z_OK`, uses five bytes more and answers `Z_OK`, and given
  nothing answers "buffer error". In those three calls it does not
  say the data is bad. It meets 1 to 26, the bound of 1,032 and the
  life of a stream. **Before 27 nothing in the text said that bad
  Deflate data must be reported.** Obligation 5 says when "bad data"
  may be answered. 19 and 21 say when it must be: for two bytes that
  are no header, and for a wrong check after good data.
- `invents_accepted`: a decoder that uses the three bytes, writes `hi`
  and answers `Z_OK`. It meets them all too. **Once no stream begins
  with the bytes used, nothing in 1 to 26 says what may be written.**
  Obligations 2 and 15 are of streams that begin with what was used.
- `reports_and_invents_accepted`: a decoder that uses the three
  bytes, writes `hi` and answers `Z_DATA_ERROR`, which is zlib's
  answer. It meets them all too. The seventh review's.

**The first two followed from two decisions of the owner,** of 2026-12-25. Of
the plan: "The obligations say an error is never reported of the
beginning of a stream. The function says exactly when." Of the first
text: "For Deflate data that is itself bad, the earlier promises and
the bounds. The function says the rest". The runs were not before the
owner then. **On 2026-12-29 the owner decided,** on the seventh
review: being late to report is kept apart from writing what no stream
holds, and a first block of the kept-back type is refused at once with
nothing written, which is 27. Of other bad Deflate data the decisions
of 2026-12-25 stand.

**Neither is the function's.** The function of step 4 is compared with
zlib call by call, and `spikes/shortread` proves that it writes only
what the items it has read stand for. **What either run would cost a
caller of `uncompress2` is not worked out.** With the first, the loop
of `uncompr.c` would be given "buffer error" with nothing left, which
it makes "bad data", as zlib answers; that is the assistant's reading
of the loop, and is not proven.

## What was tried against zlib

`trials.c`, on the inputs of the differential test as it gave them on
2026-12-25: 1,129 zlib streams and 1,859 raw streams, each cut at
random 16 times, refused the window 8 times, and run through the loop
of `uncompr.c` with six sizes of room. 8,830,947 checks on the zlib
streams and 862,128 on the raw ones. Nothing broke. The numbers are of
2026-12-28, with zlib itself built with the checkers.

- **Every rule new in this text was tried before it was written down,**
  by the owner's rule of that day.
- **16** held 3,248 times on zlib streams and 4,704 on raw ones, over
  the three flush values.
- **17** held at 1,857,404 calls on zlib streams and 213,859 on raw ones.
- **A call asked for memory only when it had written,** 30,186 and
  37,210 times, and never more than once in a call.
- **13** held 325 and 100 times with `Z_NO_FLUSH` or
  `Z_SYNC_FLUSH`, and 53 and 15 times with `Z_FINISH`.
- **21 held at each of the 4,872 calls it speaks of.** Each stream that
  ends is given a whole wrong check, in two ways, and cut 12 times: six
  with room in pieces, three with room for exactly what is left of the
  data at each call, and three with a byte more than that, over the
  three flush values. At each call that had the wrong check in hand and
  room for the rest of the data, zlib returned `Z_DATA_ERROR` with all
  the data written and the check used and no more. It was tried before
  it was written down.
- **22 held at each of the 19,336 calls it speaks of.** The same
  cuttings, with the check cut short at none to three bytes. At each
  call that had the rest of the data in hand, fewer than four bytes of
  the check given so far, and room for the rest of the data, zlib used
  all it was given, had then written all the data, and returned
  `Z_BUF_ERROR` with `Z_FINISH` or when the call had used and written
  nothing, and `Z_OK` otherwise. It was tried before it was written
  down, first without the return value and then with it. **21 and 22
  together** are a law of the trial as well, at 24,208 calls: with the
  rest of the data in hand and room for it, all the data is written and
  every byte of the check that was given is used.
- **23 held at each of the 40,848 calls it was tried at:** each call, of
  the cuttings of a zlib stream, of the refusals, of the spoiled checks
  and of a plain header alone, that began with fewer than two bytes
  used and had two or more in hand. Once the pair is used the rule
  holds of itself.
- **A plain header alone,** each of the 32: given whole or a byte at a
  time, with room for nothing or for a byte, over the three flush
  values, and then a call given nothing. Both bytes are used, nothing
  is written, and the call given nothing returns `Z_BUF_ERROR`.
  `uncompress2`, with room for nothing, a byte or 64, answers
  `Z_DATA_ERROR` with two used and none written. 864 checks.
- **15, with the check spoiled or cut short,** held on 118,012 calls.
  The end of the Deflate data is taken to be four bytes before the end
  of the stream, as zlib decoded the stream unspoiled. It is not found
  by a decoding apart from zlib, as an earlier text here said. After a
  whole wrong check two more bytes are given, and zlib leaves them.
- **18, 19 and 20, on every pair of first bytes:** 65,470 are no
  header, 34 name a dictionary and 32 are plain. A dictionary header in
  hand gave `Z_NEED_DICT` with six used 3,672 times. Two bytes that are
  no header gave `Z_DATA_ERROR` with two used 1,178,460 times. **Part
  of a header in hand was all used, with nothing written, 1,579,428
  times,** with `Z_OK`, or `Z_BUF_ERROR` where the call was given
  nothing or used `Z_FINISH`. The pieces are up to six ways of cutting,
  one with pieces of no bytes, three flush values, and room for a byte
  or for none.
- **The life of a stream** held in 47,808 lives, and in 23,904 with the
  window refused.
- **"Buffer error" needs more room, by a stand-in,** held at each of
  the 8,593 calls it was tried at. Each zlib stream of the inputs
  is cut short, at every place if it is short and at 22 places
  otherwise, and given to `uncompress2` with room around what the cut
  source gives and around the length of the stream's data:
  29,190 calls. The stream itself is one that begins with the
  bytes used, so at "buffer error" the room has to be less than its
  data. 1,904 of those calls had room one short of it. zlib
  also kept a stronger rule there, which the text does not ask: the
  room was less than what the cut source gives when it has room. It
  was tried before it was written down.
- **The loop of `uncompr.c`** as `Uncompress2Calls.v` has it gave the
  result and lengths of `uncompress2` itself in 6,439 calls.

**What zlib does with a spoiled check, and where the text now has it.**
A wrong check, all used, gives `Z_DATA_ERROR`: that follows from 15 and
21. The loop of `uncompr.c` on a whole wrong check with room gives
`Z_DATA_ERROR`, all the data, and the source used to the end of the
check: that is the new clause of the second relation. With too little
room it is `ShortRoom.v`. **With the check cut short and room for the
data,** zlib uses all the input and the loop answers `Z_DATA_ERROR`:
that was zlib's alone, and is now obligation 22 and the last clause of
the second relation.

**A short source,** as the new clause of the second relation has it.
Every source of none, one or two bytes; and each header that names a
dictionary with one, two or three bytes of its identifier, one of them
taking every value. Each through `uncompress2` with three rooms:
`Z_DATA_ERROR`, all of it used, nothing written. 275,715 checks.

**24 cannot be run against zlib as it is written,** since it speaks of
every stream that begins with the bytes used. **What was run stands in
for it.** At each call that went on with input left, in the cuttings,
the refusals and the spoiled checks, the trial asks what zlib holds:

- there was no room left, every time;
- a copy of the stream, made with `inflateCopy` and given room for a
  byte and no input, wrote a byte: 77,417 times on zlib streams and
  60,953 on raw ones. **Where the data to that place is known, the
  byte was the next byte of the data,** all 77,417 and 60,953
  times;
- or the copy said "bad data", so no stream begins with what was used:
  15 and 27 times;
- or else the next byte of input is itself to be written. Copies were
  given one byte of input in its place, of five values, and each wrote
  that byte as it was: 27,859 and 17,328 times.

105,291 such calls on zlib streams and 78,308 on raw ones. **This
shows what zlib holds, and not the rule.** That a byte in hand is the
next byte of every stream that begins with the bytes used rests on
obligation 2, for streams that were not tried. The stored case was
tried with five values of the byte and not all 256.

**Two wrong versions of that check were made, in scratch, and both
break:** one that compares the byte in hand with the byte after the
next, and one that expects the old byte of input when another is
given. So the check can fail, and the byte that comes out is the one
the caller gives.

**The wider rule the assistant tried before is not in the text.** The
fourth review showed that it let two wrong runs by.

**One guess of the assistant's was wrong.** It expected that loop to
answer `Z_BUF_ERROR` whenever the room was short. Where the check is cut
off, all the input is used with output pending, and the answer is
`Z_DATA_ERROR`. The guess was about zlib and was not a rule of the text.

The collaborator made checks of their own, which are not in the
repository: every exact-room completion on five small streams, 1,044 for
each flush value, and every pair of first bytes through `uncompress2`.

## Limits

- **Nothing here is about zlib's C.** The proofs are about any calls
  that meet the obligations. That zlib's calls do is on test, and is
  the work of steps 4 to 6.
- **Obligation 24 and the clause for a short source have not been
  reviewed as they stand here.** The collaborator worded both and
  proved what follows from them in files of their own. The text here
  is the assistant's. The fourth review read 20 to 23 as Rocq.
- **Each of the six reviews has found a wrong decoder that met every
  obligation,** and the assistant found another after the third. There
  is no reason to think the sixth review's two were the last.
- **25 and 26 are not part of `meets`.** The function is proven to
  meet them, in other spikes, since the night of 2026-12-28. No review
  has seen them as they stand here: the review gave them in a file of
  its own, and the assistant has since corrected what they say of a
  zlib stream.
- **25 and 26 say nothing between a header that asks for a dictionary
  and the dictionary.** Nothing is written there, by zlib or by the
  function, and obligation 18 says so of the call that asks.
- **25 and 26 are tried against zlib in another spike,**
  `spikes/dictionary/held.py`, and not by `trials.c`.
- **24 does not say where a call stops.** A decoder that reads further
  than zlib before it stops meets it. So does one that stops where no
  stream begins with what was used. By the owner's decision of
  2026-12-26 exact timing stays with the function of step 4 and the
  comparison call by call.
- **But for a first block of the kept-back type, which is 27,
  nothing says that bad Deflate data must be reported, or what may be
  written once no stream begins with the bytes used.** That follows
  from the owner's decisions of 2026-12-25, which the decision of
  2026-12-29 keeps for all other bad data. 27 is of one byte: bad
  data later in a first block, or in a later block, is not spoken of.
  **A rule that says "a call that goes on has used
  bytes that begin some stream" is false of zlib.** In the run
  `codes_refused_late` zlib returns `Z_OK` having used four bytes that
  hold three lengths no code can have, and no stream begins with
  those four: `zlib_goes_on_where_no_stream_begins`. It refuses at the
  tenth byte.
- **24 is on test by a stand-in only,** as said above. **That the
  function of step 4 meets it at every call is proven,** in
  `spikes/shortread/CallSettles.v`. That the function's stop is zlib's is
  still on test only.
- **Two runs of zlib rest on a premise here.** They are whole only
  with the short-read spike, which reads this one.
- **The text does not say how far a call may read ahead when there
  is no room.** `reads_ahead_accepted` is a run that takes all of a
  body with no room, where zlib stops at the first byte that waits.
  The result of `uncompress2` then differs: "bad data" with six used,
  where zlib says "buffer error" with four. Nobody has decided whether
  the text is to say it.
- **The clause that "buffer error" needs more room cannot be run
  against zlib as it is written,** since it is of every stream that
  begins with the bytes used. What is run is a stand-in: see the
  trial.
- **21 and 22 are asked only of a call that was not refused memory,
  and the text lets a decoder ask there.** zlib asks for no memory at a
  whole wrong check: the trial's law that a call which returns
  `Z_DATA_ERROR` asked for none held 30,186 times. A decoder that asks,
  is refused, and answers "no memory" meets the text:
  `asks_on_bad_accepted`. The third review said to keep this limit,
  since when memory is asked for is the function's to say. A promise
  that "bad data" comes first would need a rule that nothing is asked
  for there.
- **22 is for the 32K window, the three flush values and a plain
  header.** The third review ran zlib outside each. With `Z_BLOCK` or
  `Z_TREES` zlib stops after the header. With a smaller window the same
  bytes can give a distance error where the 32K window waits. After a
  dictionary is set the check is of another history, which is step 7's.
- **The first review's proofs are not in the repository.** They are
  about the first text, which was never committed, and do not compile
  against this one. What is kept is each of their runs, as a run that
  now fails. The second review's proofs are kept, in the three files
  named above, with their heads rewritten and their proofs as given.
- **`expands_within` is not among the obligations, and is not
  established of zlib's C.** It is proven of the function of step 4.
  `loop_calls_any` and `no_output_from_nothing` rest on it. Without it
  the obligations put no bound on what is written for the bytes used:
  `Expansion.v` has calls that are `obliged` and write 4,129 bytes for
  four used. **They do not allow a byte written with no byte used at
  all,** as an earlier text here said: `NoExpansion.v`.
- **What `uncompress2` returns for a wrong check with less room than
  the data is fixed by the text,** though an earlier text here said it
  was not: `ShortRoom.v`. It is of the run tied to the calls. The
  relation that stands alone says less.
- **20 and 23 are as zlib does for the 32K window and the headers this
  text takes.** It was tried on every pair of first bytes, and not with
  other windows.
- **The requests for memory are one answer for `inflateInit2` and one
  for each call.** That a call of the C asks no more than once is for
  Layer 3. The review suggested a list of requests, answers and frees;
  the frees are so listed, the requests are not.
- **The counters are numbers without bound.** That zlib's are of type
  `uLong` is a Layer 3 matter.
- **The loop of `uncompr.c` is for lengths that fit an `unsigned`.**
  For larger ones the C gives input and room in parts.
- **The runs proven are short,** and `aa_bytewise` is not proven.
- **The window is not in the text.** It is written for the window of
  32K and says so in words.
- **`Z_STREAM_ERROR`, `msg` and `data_type` are not covered.**
- **The trial's reference is zlib itself,** but where it says
  otherwise.

## For the owner to read

Not yet. The order the owner's decision of 2026-12-25 gives is: the
collaborator reviews this text, it is revised, and then the owner reads
`InflateStream.v`, `Uncompress2.v` and `Uncompress2Calls.v`, which are
267 lines that are not comment. **The fourth review read 20 to 23 as
Rocq and found no change needed,** and the owner took them as written
on 2026-12-26. By the owner's decisions of that day the Rocq stays a
draft until the owner has read it, and 24 is in it to be tried.

**The question that was here is answered.** What `uncompress2` promises
for a wrong check when the room is less than the data follows from the
text: `ShortRoom.v`.

**The second question that was here is decided.** What is promised for
a whole wrong check when there is room for the data: the owner decided
on 2026-12-26 that the text requires what zlib does. It is obligation
21 and the last clause of `with_memory`.

**The third question that was here is decided.** What is promised for
a check that is cut short: on 2026-12-26 the owner took the
collaborator's answer, the rule with its return value. It is obligation
22 and the last clause of `with_memory`. With it the owner took a rule
for a header that is in hand, which is 23.

**The two things that were here are decided.** On 2026-12-26 the owner
took the fourth review's answers. A rule stronger than the assistant's
goes into the text to be tried: it is obligation 24. And the relation
that stands alone has a clause for a short source.

One thing is for the owner whenever it is taken up. The second that
was here is decided.

1. **Whether the relation that stands alone is to refuse "buffer
   error" where a stream that begins with the bytes used could have no
   more data than the room.** The calls already refuse it, by 24. The
   assistant recommends the clause, once 24 has been reviewed as it
   stands here.
2. **Decided on 2026-12-29:** whether the runs of `BadData.v` are
   meant. A first block of the kept-back type is refused at once with
   nothing written: obligation 27. For other bad Deflate data the
   text stays as the decisions of 2026-12-25 have it.

## For the collaborator: what to check

1. Each row of the tables above against `never_done` and `always_done`.
2. A decoder that is wrong and meets every obligation. The
   twenty-three here are ten chosen by the author of the obligations,
   five found by the first review, three by the second, one by the
   third, one that was known after the second and is shut out by 22,
   two found by the fourth, and one the assistant found after the
   third. One more, the twenty-fourth, is of the second relation by
   itself and is shut out by the clause of 2026-12-27. One limit is
   kept on purpose and one is open: `StillAdmitted.v`. Three more runs,
   of bad Deflate data, are in `BadData.v`, and 27 refuses each.
3. 18 and 19: are they true of zlib for every flush value and any room,
   and at a call that follows calls which used part of the header?
4. 15: is "no more than four bytes after the Deflate data" true where
   the data ends inside a byte?
5. 17: is it true of zlib at every `Z_OK` and `Z_BUF_ERROR`, with
   `Z_FINISH` as well?
6. `Uncompress2Calls.v` against `upstream/zlib/uncompr.c`: the two
   lengths, and the call that was refused.
7. `lives`: does it say what the owner's decision asks, with the state
   and the window told apart?
8. 24, `next_settled`: is it the fourth review's rule as given? And is
   it true of zlib with `Z_FINISH`, after a window was refused, and
   where a copy waits whose distance is too far back?
