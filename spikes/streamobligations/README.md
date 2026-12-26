# What a caller of `inflate` may rely on, as a draft in Rocq

Step 2 of [Milestone 4](../../docs/design/milestone-4.md). Written by
the assistant on 2026-12-25, reviewed the same day by the owner's
collaborator, and revised on that review. It is kept here, as a spike,
by the owner's decision of that day.

**Three files here are drafts of text to be trusted. None is accepted.**
The owner has not read them. The collaborator reviewed the first text
and has not seen this one. They go to `spec/api` only after another
review and the owner's reading.

- [The collaborator's review of the first text](../../docs/reviews/milestone-4-obligations-review.md).
- [The record of the day](../../docs/history/milestone-4.md).

## What is here

| File | What it is | Size |
|---|---|---|
| `InflateStream.v` | **Draft, to be trusted.** What a caller of `inflate` may rely on, call by call, and over the life of a stream | 134 lines that are not comment, definitions only |
| `Uncompress2.v` | **Draft, to be trusted.** The second, stronger relation for `uncompress2` | 49 lines that are not comment, definitions only |
| `Uncompress2Calls.v` | **Draft, to be trusted.** `uncompress2` as calls of `inflate`: what its two lengths are | 36 lines that are not comment, definitions only |
| `InflateLoop.v` | Proofs: a caller's loop ends, and ends right | 26 theorems and lemmas |
| `UncompressPattern.v` | Proofs: the loop of `uncompr.c` meets the second relation | 35 |
| `cases.c` | Runs pristine zlib and writes `CaseRuns.v`, which is not kept in the repository | 12 runs |
| `Cases.v`, `CaseFacts.v` | Eleven of those runs, and the lives of their streams, each proven to meet the obligations | 27 and 21 |
| `WrongDecoders.v` | Fifteen runs that are wrong on purpose, each proven to fail | 21 |
| `trials.c` | Every rule that is not the manual's own words, run as a check against pristine zlib | 46 laws |
| `AxiomAudit.v` | The 61 results this file rests on, each printed with what it depends on | |

`make` builds all of it in about half a minute. Nothing is admitted. The
61 results are each closed: they rest on no axiom. Nothing here uses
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
| 16 | A call that was not refused memory, and has the rest of a whole stream in hand and room for the rest of its data, returns `Z_STREAM_END`. Any flush value | Manual, and code |
| 13 | `Z_NO_FLUSH`, `Z_SYNC_FLUSH`, and not refused memory: if all the data was in what had been used before the call, some of it is not yet written, and there is room, the call writes something | Code |

**How much can be written** (`expands_within`): no more than 1,032 bytes
for each byte used, at every call. **To be established.** It is kept
apart from the obligations, so that nothing else rests on it.

**The life of a stream** (`lives`): `inflateInit2` asks for memory once.
Refused, it returns `Z_MEM_ERROR`, and there is nothing to call and
nothing to end. Granted, `inflateEnd` returns `Z_OK` and gives back the
state once, and the window once if a call was granted it and not
otherwise.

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

## What is proven from the obligations, with no decoder in hand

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
| `no_header` | Two bytes that are no header, given one at a time: `Z_DATA_ERROR` at the second |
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

## What was tried against zlib

`trials.c`, on the inputs of the differential test as it gave them on
2026-12-25: 1,129 zlib streams and 1,859 raw streams, each cut at
random 16 times, refused the window 8 times, and run through the loop
of `uncompr.c` with six sizes of room. 3,764,837 checks on the zlib
streams and 722,852 on the raw ones. Nothing broke.

- **Every rule new in this text was tried before it was written down,**
  by the owner's rule of that day.
- **16** held 3,248 times on zlib streams and 4,704 on raw ones, over
  the three flush values.
- **17** held at 648,466 calls on zlib streams and 213,859 on raw ones.
- **A call asked for memory only when it had written,** 25,051 and
  37,210 times, and never more than once in a call.
- **13** held 443 and 100 times.
- **15, with the check spoiled or cut short,** held on 88,930 calls.
  The end of the Deflate data was found by a raw decoding, apart from
  the calls under test.
- **18 and 19, on every pair of first bytes:** 65,470 are no header, 34
  name a dictionary and 32 are plain. A dictionary header in hand gave
  `Z_NEED_DICT` with six used 3,060 times. Two bytes that are no header
  gave `Z_DATA_ERROR` with two used 785,640 times.
- **The life of a stream** held in 47,808 lives, and in 23,904 with the
  window refused.
- **The loop of `uncompr.c`** as `Uncompress2Calls.v` has it gave the
  result and lengths of `uncompress2` itself in 6,439 calls.

**Three things zlib does where the text says nothing** are recorded by
the trial, so that a change shows. A wrong check, all used, gives
`Z_DATA_ERROR`. The loop of `uncompr.c` on a spoiled check gives
`Z_DATA_ERROR` if there is room or no input is left, and `Z_BUF_ERROR`
otherwise. With room it writes all the data and uses all the source.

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
- **The revised text has not been reviewed.** The review was of the
  first text. A second look for a wrong decoder that meets every
  obligation is owed.
- **The review's proofs are not in the repository.** They are about the
  first text, which was never committed, and do not compile against
  this one. What is kept is each of their runs, as a run that now
  fails.
- **`expands_within` is not established.** `loop_calls_any` and
  `no_output_from_nothing` rest on it. Without it the obligations allow
  a byte written with no byte used.
- **What `uncompress2` returns for a wrong check with too little room is
  not fixed by the text.** zlib's answer is recorded by the trial.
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
219 lines that are not comment.

One thing is for the owner whenever it is taken up: **what `uncompress2`
is to promise for a wrong check when the room is too small.** The text
leaves it to the function.

## For the collaborator: what to check

1. Each row of the tables above against `never_done` and `always_done`.
2. A decoder that is wrong and meets every obligation. The fifteen here
   are ten chosen by the author of the obligations and five found by
   the first review.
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
