# What a caller of `inflate` may rely on, as a draft in Rocq

Step 2 of [Milestone 4](../../docs/design/milestone-4.md). Written by
the assistant on 2026-12-25, reviewed the same day by the owner's
collaborator, and revised on that review. It is kept here, as a spike,
by the owner's decision of that day. **The collaborator reviewed the
revised text on 2026-12-26 and found two more gaps.** Both are closed
here, by two new obligations: 20, and 21, which the owner decided on
that day. See [the second review](#the-second-review-of-2026-12-26).

**Three files here are drafts of text to be trusted. None is accepted.**
The owner has not read them. The collaborator has reviewed the text
twice, and has not seen obligations 20 and 21. They go to `spec/api` only after
another review and the owner's reading.

- [The collaborator's review of the first text](../../docs/reviews/milestone-4-obligations-review.md).
- [The collaborator's review of the branch](../../docs/reviews/milestone-4-branch-review.md), which is the second review of this text, and [what was done with it](../../docs/reviews/milestone-4-branch-review-response.md).
- [The record of the day](../../docs/history/milestone-4.md).

## What is here

| File | What it is | Size |
|---|---|---|
| `InflateStream.v` | **Draft, to be trusted.** What a caller of `inflate` may rely on, call by call, and over the life of a stream | 149 lines that are not comment, definitions only |
| `Uncompress2.v` | **Draft, to be trusted.** The second, stronger relation for `uncompress2` | 49 lines that are not comment, definitions only |
| `Uncompress2Calls.v` | **Draft, to be trusted.** `uncompress2` as calls of `inflate`: what its two lengths are | 36 lines that are not comment, definitions only |
| `InflateLoop.v` | Proofs: a caller's loop ends, and ends right | 26 theorems and lemmas |
| `Headers.v` | Proof: a header that names a dictionary, given in any pieces, is answered `Z_NEED_DICT` at its sixth byte | 5 |
| `UncompressPattern.v` | Proofs: the loop of `uncompr.c` meets the second relation | 36 |
| `ShortRoom.v` | The collaborator's proof: what `uncompress2` answers with less room than the data | 3 |
| `NoExpansion.v` | The collaborator's proof: nothing is written from nothing, without the bound on what is written | 3 |
| `StillAdmitted.v` | A run that the text still lets by, and zlib does not make: a check that is cut short, with room for exactly the data | 2 |
| `cases.c` | Runs pristine zlib and writes `CaseRuns.v`, which is not kept in the repository | 18 runs |
| `Cases.v`, `CaseFacts.v` | Seventeen of those runs, and the lives of their streams, each proven to meet the obligations | 40 and 22 |
| `WrongDecoders.v` | Eighteen runs that are wrong on purpose, each proven to fail | 28 |
| `trials.c` | Every rule that is not the manual's own words, run as a check against pristine zlib | 48 laws, one of them tried only and not in the text |
| `AxiomAudit.v` | The 86 results this file rests on, each printed with what it depends on | |

`make` builds all of it in under a minute. Nothing is admitted. The
86 results are each closed: they rest on no axiom. Nothing here uses
VST, and nothing here is about zlib's C.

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

**What is always done** (`always_done`), by a call made before the end,
an error or "needs a dictionary":

| | In plain words | Source |
|---|---|---|
| 18 | For a zlib stream, when the six bytes of a header that names a dictionary are in hand: the call uses up to the sixth and no more, writes nothing, asks for no memory, and returns `Z_NEED_DICT` with the identifier. Any flush value, any room | Manual, and code |
| 19 | For a zlib stream, when two bytes that are no header are in hand: the call uses up to the second and no more, writes nothing, asks for no memory, and returns `Z_DATA_ERROR`. Any flush value, any room | Code |
| 20 | For a zlib stream, when what is in hand is part of a header: fewer than two bytes, or fewer than six that begin with a header that names a dictionary. The call uses all it was given, writes nothing, asks for no memory, and returns `Z_OK` or `Z_BUF_ERROR`. Any flush value, any room. **New on 2026-12-26, and not reviewed** | Code |
| 16 | A call that was not refused memory, and has the rest of a whole stream in hand and room for the rest of its data, returns `Z_STREAM_END`. Any flush value | Manual, and code |
| 21 | For a zlib stream, and a call that was not refused memory: when the call has in hand the rest of the Deflate data and of four bytes after it that are not the check of the data, and room for the rest of the data, it returns `Z_DATA_ERROR`. By then all the data is written, and what has been used ends with the fourth of those bytes. Any flush value. **New on 2026-12-26, by the owner's decision, and not reviewed** | Code |
| 13 | `Z_NO_FLUSH`, `Z_SYNC_FLUSH`, and not refused memory: if all the data was in what had been used before the call, some of it is not yet written, and there is room, the call writes something | Code |

**How much can be written** (`expands_within`): no more than 1,032 bytes
for each byte used, at every call. **To be established.** It is kept
apart from the obligations, so that nothing else rests on it.

**The life of a stream** (`lives`): `inflateInit2` asks for memory once.
Refused, it returns `Z_MEM_ERROR`, and there is nothing to call and
nothing to end. Granted, `inflateEnd` returns `Z_OK` and gives back the
state once, and the window once if a call was granted it and not
otherwise.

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
on 2026-12-26 that the text requires what zlib does. 21 says nothing of
a check that is cut short: see the limits.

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

`Uncompress2Calls.v` says what that relation cannot: that the two
lengths are the number of bytes the calls used and the number they
wrote, the refused call among them. A claim about the C is to show this
relation, for the life of a stream that `lives`.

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
| `no_state` | `inflateInit2` refused: `Z_MEM_ERROR`, nothing to free |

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

**One run is wrong and does not fail.** `cut_check_accepted` of
`StillAdmitted.v`: the stream of `aa` less the last byte of its check,
with room for exactly the two letters. The run stops before the three
bytes of the check, and `uncompress2` answers "buffer error" with six
bytes used. zlib uses all nine and answers "bad data".

## What was tried against zlib

`trials.c`, on the inputs of the differential test as it gave them on
2026-12-25: 1,129 zlib streams and 1,859 raw streams, each cut at
random 16 times, refused the window 8 times, and run through the loop
of `uncompr.c` with six sizes of room. 8,292,125 checks on the zlib
streams and 722,852 on the raw ones. Nothing broke. The numbers are of
2026-12-26, with zlib itself built with the checkers.

- **Every rule new in this text was tried before it was written down,**
  by the owner's rule of that day.
- **16** held 3,248 times on zlib streams and 4,704 on raw ones, over
  the three flush values.
- **17** held at 1,856,444 calls on zlib streams and 213,859 on raw ones.
- **A call asked for memory only when it had written,** 30,186 and
  37,210 times, and never more than once in a call.
- **13** held 325 and 100 times.
- **21 held at each of the 4,872 calls it speaks of.** Each stream that
  ends is given a whole wrong check, in two ways, and cut 12 times: six
  with room in pieces, three with room for exactly what is left of the
  data at each call, and three with a byte more than that, over the
  three flush values. At each call that had the wrong check in hand and
  room for the rest of the data, zlib returned `Z_DATA_ERROR` with all
  the data written and the check used and no more. It was tried before
  it was written down.
- **A rule for a check that is cut short was tried, and is not in the
  text.** A call that has the rest of the data in hand, and room for
  it, writes all the data and uses every byte of the check it is
  given. The same cuttings, with the check wrong or cut short at none
  to three bytes. It held at each of the 24,208 calls it speaks of. It
  would shut out the run of `StillAdmitted.v`. Whether it goes into the
  text is the owner's to decide.
- **15, with the check spoiled or cut short,** held on 118,012 calls.
  The end of the Deflate data is taken to be four bytes before the end
  of the stream, as zlib decoded the stream unspoiled. It is not found
  by a decoding apart from zlib, as an earlier text here said. After a
  whole wrong check two more bytes are given, and zlib leaves them.
- **18, 19 and 20, on every pair of first bytes:** 65,470 are no
  header, 34 name a dictionary and 32 are plain. A dictionary header in
  hand gave `Z_NEED_DICT` with six used 3,672 times. Two bytes that are
  no header gave `Z_DATA_ERROR` with two used 1,178,460 times. **Part
  of a header in hand was all used, with nothing written, 1,579,236
  times,** with `Z_OK`, or `Z_BUF_ERROR` where the call was given
  nothing or used `Z_FINISH`. The pieces are up to six ways of cutting,
  one with pieces of no bytes, three flush values, and room for a byte
  or for none.
- **The life of a stream** held in 47,808 lives, and in 23,904 with the
  window refused.
- **The loop of `uncompr.c`** as `Uncompress2Calls.v` has it gave the
  result and lengths of `uncompress2` itself in 6,439 calls.

**What zlib does with a spoiled check, and where the text now has it.**
A wrong check, all used, gives `Z_DATA_ERROR`: that follows from 15 and
21. The loop of `uncompr.c` on a whole wrong check with room gives
`Z_DATA_ERROR`, all the data, and the source used to the end of the
check: that is the new clause of the second relation. With too little
room it is `ShortRoom.v`. **One thing is still zlib's alone:** with the
check cut short and room for exactly the data, zlib uses all the input
and the loop answers `Z_DATA_ERROR`. The trial records it, and
`StillAdmitted.v` shows the text does not require it.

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
- **Obligations 20 and 21 have not been reviewed.** Two reviews have each found
  a wrong decoder that met every obligation. There is no reason to
  think the second was the last.
- **A check that is cut short, with room for exactly the data, is not
  settled.** The text allows "buffer error" with input left there, and
  zlib uses all the input and answers "bad data": `StillAdmitted.v`.
  The review said to treat it apart from a whole wrong check. The data
  written is right either way, by 15.
- **Obligation 21 is asked only of a call that was not refused
  memory.** zlib asks for no memory at such a call: the trial's law
  that a call which returns `Z_DATA_ERROR` asked for none held 30,186
  times. The text does not say so.
- **The first review's proofs are not in the repository.** They are
  about the first text, which was never committed, and do not compile
  against this one. What is kept is each of their runs, as a run that
  now fails. The second review's proofs are kept, in the three files
  named above, with their heads rewritten and their proofs as given.
- **`expands_within` is not established.** `loop_calls_any` and
  `no_output_from_nothing` rest on it. Without it the obligations put
  no bound on what is written for the bytes used. **They do not allow
  a byte written with no byte used at all,** as an earlier text here
  said: `NoExpansion.v`.
- **What `uncompress2` returns for a wrong check with less room than
  the data is fixed by the text,** though an earlier text here said it
  was not: `ShortRoom.v`. It is of the run tied to the calls. The
  relation that stands alone says less.
- **20 is as zlib does for the 32K window and the headers this text
  takes.** It was tried on every pair of first bytes, and not with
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
241 lines that are not comment.

**The question that was here is answered.** What `uncompress2` promises
for a wrong check when the room is less than the data follows from the
text: `ShortRoom.v`.

**The second question that was here is decided.** What is promised for
a whole wrong check when there is room for the data: the owner decided
on 2026-12-26 that the text requires what zlib does. It is obligation
21 and the last clause of `with_memory`.

One thing is for the owner whenever it is taken up: **what is promised
for a check that is cut short when the room is exactly the data.** zlib
uses all the input, and `uncompress2` answers "bad data". The text lets
a decoder stop before the bytes of the check and answer "buffer error".
The assistant recommends a rule that the trial now tries, and that
holds of zlib at every call it speaks of: a call that has the rest of
the data in hand, and room for it, writes all the data and uses every
byte of the check it is given.

## For the collaborator: what to check

1. Each row of the tables above against `never_done` and `always_done`.
2. A decoder that is wrong and meets every obligation. The eighteen here
   are ten chosen by the author of the obligations, five found by the
   first review and three by the second. One more, after the second
   review's, is known and not shut out: `StillAdmitted.v`.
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
