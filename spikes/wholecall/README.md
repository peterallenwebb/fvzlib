# The whole call

**An exploration for steps 4 and 6 of Milestone 4, made in the night of
2026-12-26 and on 2026-12-27 on a branch. No review has seen it and the
owner has not read it. Nothing here is trusted text, and nothing is
about zlib's C.**

**The collaborator reviewed the branch on 2026-12-27 and held it for
one correction: the function gave back the state before the window,
and zlib gives back the window first.** That is corrected here, with
the trial changed so that it tells the two apart. See
[what the review found](#what-the-review-of-2026-12-27-found).

**Added in the night of 2026-12-28, on the branch
`milestone-4-delivers`, while the owner was away: the function is
proven to keep back no data that rules 25 and 26 say it must write.**
The collaborator reviewed it on 2026-12-29. See
[data that may not be kept back](#data-that-may-not-be-kept-back).

**Added on 2026-12-29, on that review, which the owner took as the
owner's own decisions: the function is proven to keep obligation 27,
and so to meet the obligations whole; and zlib's 30 kept runs are
checked against the whole, as runs of the function.** See
[a first block of no type](#a-first-block-of-no-type-and-the-obligations-whole).

## The question

The function of step 4 ([`../shortread`](../shortread/)) says how a
call stops, what it takes and what it writes. A call of zlib's
`inflate` answers more than that:

- a return value, which depends on the flush value;
- whether it asked the allocator for the window, and what follows if
  the allocator refuses;
- the counters `total_in` and `total_out`, and `adler`.

The draft obligations ([`../streamobligations`](../streamobligations/))
are written of that whole answer. Step 6 of the design has to prove
that the function meets them, and more: the bound on how much is
written, that a caller's loop stops, the life of a stream, and
`uncompress2` as calls of the function. So these were open, and the
second was the riskiest:

1. Can the function give the whole answer, the same as zlib's at every
   call?
2. Do the obligations then follow from what step 4 has proven, or do
   they need new proof at every clause?
3. Does the rest of step 6 follow from there?

## The answer

With the 32K window and no dictionary set. For a zlib stream; and for
a raw Deflate stream where that is said. Each theorem is on no axiom.

- **The function gives zlib's answer at every call that was tried.**
  [`Whole.v`](Whole.v) adds the flush value, the window's memory and
  the counters to the function of step 4, and answers in the
  obligations' own record. Against the checker-built zlib:
  437,120 cases of calls on 2,989 inputs,
  3,567,808 calls, and no case differs.
- **Every run of the function meets the draft obligations.**
  `every_run_meets` in [`WholeMeets.v`](WholeMeets.v): whatever calls
  are made, the function answers each one, and the events are such as
  the obligations' own `meets` asks. That is all fourteen obligations
  of "what is never done" and all eight of "what is always done", of
  every call that was given bytes, as were the calls before it.
- **No more than 1,032 bytes are written for each byte used.**
  `run_expands`, from [`WholeExpands.v`](WholeExpands.v). This is
  obligation 11, which the draft keeps apart as `expands_within`.
  It is established here of the function, and not of zlib's C. It
  does not follow from the other obligations: `Expansion.v` of
  `spikes/streamobligations`.
- **A caller's loop over the function stops.**
  [`WholeLoop.v`](WholeLoop.v) writes the loop as a program whose
  answer is one of three: it stopped, its count of calls ran out, or a
  call answered nothing. The third never happens. For any input of `n`
  bytes it stops within `1033 × n + 1` calls. For input that begins
  with a stream it stops with `Z_STREAM_END`, the data and no more,
  and the stream used and no more: so two callers that cut the input
  differently end the same.
- **The life of a stream is one a caller may rely on, and
  `uncompress2` as a program over the function meets the second
  relation.** [`WholeUncompress.v`](WholeUncompress.v):
  `uncompress2_fn_meets`. With it comes Milestone 2's relation for
  `uncompress2`.
- **That program gives what zlib's `uncompress2` gives, in every case
  tried:** the result, both lengths, and every byte of the
  destination, in 217,388 cases on 2,988 inputs.
- **All of this but `uncompress2` holds of a raw Deflate stream as
  well.** `every_raw_run_meets_and_expands` in
  [`WholeRaw.v`](WholeRaw.v): whatever calls are made of a raw stream,
  the function answers each, the run meets the draft obligations, and
  no more than 1,032 bytes are written for each byte used. The
  theorems of the caller's loop and of the life of a stream are
  stated of either kind of stream. `uncompress2` is of a zlib stream,
  as zlib's is.
- **So the draft obligations can be met together, by a function that
  answered as zlib did at every call tried.** Before this, only single
  runs of zlib were proven to meet them. And what the obligations spike
  proved of a loop "if `expands_within` holds" now has a function of
  which it holds.
- **Most of it needed no new idea.** The clauses follow from the
  theorems of step 4 and one invariant over the calls, and the loop
  and `uncompress2` follow from the obligations spike's theorems once
  the function meets the obligations. What was new:
  - for 2, that reading on only adds to the data;
  - for 6, that a request for a dictionary comes when exactly six bytes
    are taken;
  - for 13, 16, 21 and 22, that one call with the rest of the Deflate
    data in hand, and room for the rest of the data, finishes the data,
    from wherever the calls before left the stream;
  - for 4 and 15, what holds after a refusal: the header was refused,
    or no Deflate stream begins with the bytes after it, or the data
    had ended and the four bytes of the check were wrong;
  - for the bytes of 1, that reading one item keeps the data bytes;
  - for the bound, that an item adds at most 129 bytes for each bit it
    uses;
  - for the life of a stream, that the calls were granted the window
    once if it is made and not at all otherwise;
  - for a raw stream, that after its end a call given bytes ends it
    again, and takes and writes nothing.

## The function, in plain words

**For the owner to read, if the function is to be kept this way.** It
is 194 lines, comments included, in [`Whole.v`](Whole.v).
Each rule is zlib's code as read, in `inflate.c` of the pinned release.

What is kept between calls:

- what the function of step 4 keeps, for a zlib stream or for a raw
  one;
- the window: not yet asked for, made, or refused;
- the two counters.

One call:

- **After the window was refused,** every call returns `Z_MEM_ERROR`,
  uses nothing and writes nothing.
- **Otherwise the function of step 4 is called.** It says how the call
  stopped, what it took and what it wrote.
- **The return value.** At the end, `Z_STREAM_END`. At a refusal,
  `Z_DATA_ERROR`. At a request for a dictionary, `Z_NEED_DICT`. A call
  that goes on returns `Z_BUF_ERROR` if the flush value is `Z_FINISH`
  or if it took nothing and wrote nothing, and `Z_OK` otherwise.
  `Z_SYNC_FLUSH` is as `Z_NO_FLUSH`.
- **Whether it asks for the window.** Only while the window is not yet
  asked for, and only a call that wrote something. **This is the first
  request alone.** Once the window is made, zlib's later calls update
  it and ask the allocator for nothing, and the function says nothing
  of the update.
  - A call that goes on asks, unless the flush value is `Z_FINISH` and
    the stream is at its check value.
  - The call that ends a zlib stream does not ask.
  - The call that ends a raw stream asks, unless the flush value is
    `Z_FINISH`.
  - A call that refuses, or that requests a dictionary, does not ask.
- **If the allocator refuses,** the call returns `Z_MEM_ERROR`. What it
  used and wrote is reported, since zlib's pointers have moved. The
  counters and `adler` stay as they were: zlib returns before it brings
  them up to date. So what the call reports as used and written can be
  more than nothing while those fields stay behind.
- **The counters** otherwise grow by what was used and written.
- **`adler`.** For a zlib stream, the Adler-32 of the data the counters
  count, which is 1 before any data. At a request for a dictionary,
  the identifier. For a raw stream, nought: zlib leaves the field as
  the caller set it, and the trial's caller sets it to nought.

**What it is of, and no more:** a window of 32K, no dictionary set, the
three flush values `Z_NO_FLUSH`, `Z_SYNC_FLUSH` and `Z_FINISH`, and
lengths that fit the machine's `unsigned`. The trial shows agreement
with zlib for the fields and the cases it compares, and for nothing
else.

## The trial against zlib

[`calls.c`](calls.c) makes the calls of zlib and [`driver.ml`](driver.ml)
those of the function written out from Rocq, from the same lines.
Every call's answer must be the same: the return value, the bytes
used, the bytes written, whether memory was asked for, `total_in`,
`total_out`, `adler`; and the data.

- **zlib** is the pinned release, unchanged, built with the address and
  undefined-behaviour checkers. Its allocator counts what is asked and
  freed, and can refuse every request after the first. Input and
  output are in blocks of exactly their size. `inflateEnd` must return
  `Z_OK` and leave nothing allocated.
- **The inputs** are the differential test's raw Deflate inputs and
  zlib streams, none longer than 3,000 bytes, and seven inputs
  that every run has, so that a share of the inputs still has a
  dictionary request, and a copy from too far back that is read with
  no room.
- **The ways of calling** each input: whole with room to spare; room
  for exactly the data; one byte of room short, then one byte; no room,
  then room, then none; half the room, then all; all but the last few
  bytes, then the rest; a random schedule; a byte at a time; small
  random pieces. Each way has two more calls after it.
- **Each way** with `Z_NO_FLUSH`, with `Z_SYNC_FLUSH`, with `Z_FINISH`
  and with a mix, and with the window granted and refused.

On every input (`make trial-all`, 17 minutes here):

| | |
|---|---|
| inputs | 2,989: 1,857 raw, 1,132 zlib streams |
| cases of calls | 437,120 |
| calls of zlib | 3,567,808 |
| cases that differ | 0 |
| calls that asked for the window | 332,837 |
| of them with `Z_NO_FLUSH`, `Z_SYNC_FLUSH`, `Z_FINISH` | 115,303, 114,982, 102,552 |
| calls refused the window | 166,402 |
| calls after a refusal | 1,115,683 |
| calls that ended the stream and asked | 3,970 |
| `Z_BUF_ERROR` with something done | 469,773 |
| `Z_OK`, `Z_STREAM_END`, `Z_NEED_DICT` | 928,920, 164,122, 3,624 |
| `Z_DATA_ERROR`, `Z_MEM_ERROR`, `Z_BUF_ERROR` | 230,210, 1,282,085, 958,847 |

The build's own run (`make`) takes one input in 8:
55,840 cases, 456,528 calls, none different.

**The trial has to tell wrong functions from zlib.**
[`variants.py`](variants.py) builds 9 wrong versions of the
function, each one change to `Whole.v`. The trial runs each on a share
of the cases and fails unless it differs from zlib. On every input:

| wrong version | cases that differ |
|---|---|
| `finish-asks` | 119 of 6,000 |
| `raw-end-quiet` | 126 of 6,000 |
| `end-asks` | 101 of 6,000 |
| `refused-counts` | 2,285 of 6,000 |
| `finish-ok` | 1,444 of 6,000 |
| `sync-is-finish` | 1,507 of 6,000 |
| `refusal-forgotten` | 2,303 of 6,000 |
| `asks-twice` | 1,518 of 6,000 |
| `raw-adler-one` | 3,790 of 6,000 |

The trial also fails if its cases never show one of the six return
values, a request for the window under each flush value, a refusal, a
call after a refusal, a request by the call that ends a stream, or
`Z_BUF_ERROR` with something done.

**Three checks are new since the review of 2026-12-27.**

- **A copy from too far back, read with no room.** The seventh input
  is a raw stream of three stored bytes and then a copy from further
  back than the data goes. Given whole with room for exactly the three
  bytes, zlib returns `Z_OK` with ten bytes used, and refuses at the
  next call, which has room. The trial fails unless both sides give
  those two answers. This is the refusal that the proof of obligation
  24 has as put off.
- **Every line of output is for the case it was asked of.** The trial
  fails if a side's lines are not as many as the cases, or a line's
  name is not its case's.
- **Each wrong version is run on as many cases as it is counted
  over.**

## What is proven

243 results on no axiom, in 7,531 lines of Rocq, every file counted.

**The statement.** [`WholeMeets.v`](WholeMeets.v), `every_run_meets`:

```
Theorem every_run_meets cs :
  exists es, run (start S.Zlib_wrapped) cs = Some es /\
             S.meets S.Zlib_wrapped es.
```

- `cs` is any list of calls: what each is given, its room, its flush
  value, and whether the allocator would grant the window.
- `run` makes the calls one after another from the start of a zlib
  stream. It answers `Some` with each call's event, or nothing if a
  call answered nothing.
- `S.meets` is `meets` of
  [`../streamobligations/InflateStream.v`](../streamobligations/InflateStream.v),
  the draft obligations' own statement of a run, unchanged.

So the theorem says two things: every call answers, and the run meets
the obligations. The first is not idle: the function counts down as it
reads and answers nothing if the count runs out. `whole_call_answers`
shows it never does, from step 4's `reachable_calls_always_answer`.

**"What is never done"**, `whole_call_never_done`:

| Obligation | From |
|---|---|
| 0, the codes | the function's text |
| 1, no more used than given, no more written than room | step 4, and that a call only adds to the data |
| 1, what is written is bytes | new: [`WholeBytes.v`](WholeBytes.v) |
| 2, nothing wrong is written | new: [`WholeWritten.v`](WholeWritten.v) |
| 3, the end | step 4 |
| 4, never past the end | new: [`WholeExact.v`](WholeExact.v) |
| 5, an error is an error | step 4 |
| 6, a dictionary | step 4, and new: six bytes exactly |
| 7, memory | the invariant |
| 8, what is final stays final | the invariant |
| 9, the return value by flush value | the function's text |
| 10, the counters | the invariant |
| 15, the data and the check | new: `WholeExact.v` |
| 17, where a call stops | step 4 |
| 24, what a call leaves unread | step 4: `../shortread/CallSettles.v` |

**"What is always done"**, `whole_call_always_done`:

| Obligation | What is shown of the call | From |
|---|---|---|
| 18, a header that names a dictionary | It uses up to the sixth byte, writes nothing, asks for no memory, and returns `Z_NEED_DICT` with the identifier in `adler` | new: [`WholeHeader.v`](WholeHeader.v), `dictionary_asked` |
| 19, two bytes that are no header | It uses up to the second, writes nothing, asks for no memory, and returns `Z_DATA_ERROR` | `WholeHeader.v`, `no_header_refused` |
| 20, part of a header | It uses all it is given, writes nothing, asks for no memory, and returns `Z_OK` or `Z_BUF_ERROR` | `WholeHeader.v`, `part_waits` |
| 23, two bytes of a header | With two bytes in hand, two are used | `WholeHeader.v`, `two_taken` |
| 16, the rest of a whole stream in hand, and room | It returns `Z_STREAM_END` | new: [`WholeEnd.v`](WholeEnd.v), `check_in_hand` |
| 21, a wrong check in hand, and room | It returns `Z_DATA_ERROR` with all the data written and the four bytes used | `WholeEnd.v`, `check_in_hand` |
| 22, a check cut short, and room | It uses all it is given, writes all the data, and returns `Z_OK` or `Z_BUF_ERROR` | `WholeEnd.v`, `check_in_hand` |
| 13, data taken and not yet written, and room | It writes something. With every flush value since 2026-12-28, when the owner decided that 13 is of `Z_FINISH` too: the proof here and that of a raw stream were done again for it | `WholeEnd.v`, `drains` |

**How the statement is kept honest.** The proofs are of three copies
of the obligations' clauses: `proven_never`, `proven_exact` and
`proven_always`. `proven_is_never_done` and `proven_is_always_done`
show that the copies say exactly what `never_done` and `always_done`
say, so the theorem is stated with the obligations' own text.

**The invariant** is `tracks` in `WholeMeets.v`. It ties the events so
far to what the function keeps: the calls of step 4's function that
took the bytes used; the data written; the counters; whether the
window was asked for and refused; and that a final return value is the
one that goes with where the stream stands. `call_tracks_at` shows
that one more call keeps it.

**The files of that proof, each in a sentence.**

- **`WholeWritten.v`.** What a state of step 4's function has written
  begins the data of every Deflate stream that begins with the bytes
  taken.
- **`WholeHeader.v`.** What the bytes taken are at each place in the
  stream, and that one call keeps it. The cases of the header's two
  bytes are set out once, in `head_cases`.
- **`WholeEnd.v`.** `shaped_to_end`: one call of the data's function,
  given the rest of a Deflate stream and room for the rest of its
  data, finishes it. Step 4 proved this of a caller's loop from the
  start; here it is of one call from any state the calls can reach.
  `check_in_hand` then says what the call does with the check value:
  waits for it, ends the stream, or refuses.
- **`WholeExact.v`.** `bad_at`: what holds after a refusal.
  `place_begun`: at every place, what is written begins the Deflate
  data whatever stands where the check goes, and no more than four
  bytes follow the data in what was taken. It uses step 4's lemma that
  a state takes no byte past the end of a Deflate stream.
- **`WholeBytes.v`.** Reading one item keeps the data bytes, and so
  does a call. It needs nothing of what the calls are given.

## The bound of 1,032

[`WholeExpands.v`](WholeExpands.v), and `run_expands` in
`WholeMeets.v`:

```
Theorem run_expands cs es :
  run (start S.Zlib_wrapped) cs = Some es -> S.expands_within es.
```

`S.expands_within` is the draft's own text: after every call, all the
bytes written so far are no more than 1,032 times all the bytes used
so far.

**Why it holds.** Every item the function reads uses at least one bit
and adds at most one byte, but for a length and distance pair. A pair
uses at least two bits, one for each of its two codes, and adds at
most 258 bytes. So the data grows by at most 129 bytes for each bit
read, and a byte is eight bits.

- `item_expands`: one item. `rows_within` says that no row of the
  table of lengths gives more than 258, and `zlib_rows_within` shows
  it of zlib's table.
- `within` is what is kept from call to call: the data so far, and 129
  for each bit taken and not yet read, are within 1,032 for each byte
  taken. Since 2026-12-29 it is `within_from` with nothing there
  before: `within_from` carries apart the length of data that was
  there before any byte was taken, which is a dictionary's, so that
  `../dictionary` needs no allowance for it. The seventh review asked
  for that. `call_expands` shows that a call keeps it: whatever it is
  given, bytes or not, whatever the room, after a refusal, and after a
  copy from too far back was passed over.
- `written_within`: so what the calls have written is within the
  bound.

## A raw Deflate stream

[`WholeRaw.v`](WholeRaw.v), 932 lines. A raw stream has no header, no
check value and no dictionary. So the function under the whole call is
step 4's function for the data alone, and the proof is shorter than
the one for a zlib stream.

```coq
Theorem every_raw_run_meets_and_expands cs :
  exists es, run (start S.Raw) cs = Some es /\
             S.meets S.Raw es /\ S.expands_within es.
```

Whatever calls are made of a raw stream, the function answers each;
the run meets the draft obligations; and no more than 1,032 bytes are
written for each byte used. `every_run_of_either_kind` says the same of
both kinds of stream in one statement.

**What is kept from call to call.** After the calls so far there is a
state of the function for the data, and of it one of two things holds
(`at_raw`):

- its bytes are the bytes taken: `took2` of
  [`../shortread/CallRefuse.v`](../shortread/CallRefuse.v); or
- it has refused, and then no stream begins with the bytes taken.

`call_base` shows that a call keeps that, with the counters and the
window's memory, whatever the call is given, bytes or not. From it
come "every call answers" and the bound.

**Where each clause comes from.**

- **The clauses about a header, a dictionary, a check value and
  `adler`** say nothing of a raw stream.
- **What is written begins the data; the end; never past the end; an
  error is an error; a call with the rest of the stream in hand ends
  it; a call with room writes when data is left; the next byte is
  settled.** Each is one of step 4's lemmas about the function for the
  data: `took_begun`, `took2_end`, `took_no_more`, `took2_refused`,
  `shaped_to_end`, `shaped_on_way` and `raw_full_call_settles_next`.
- **Memory, the counters and the return value by flush value** are
  kept as for a zlib stream.
- **What is final stays final was new.** The function of a zlib stream
  keeps its place, and a place that is settled answers the same for
  good by the function's text. The function for the data keeps no such
  place. So `done_call` shows that at the end of a stream a call given
  bytes ends the stream again and takes and writes nothing; and a
  state that has refused refuses again (`failed_call`).
  - That is why this clause is shown of calls that were given bytes
    (`rfin`), as `meets` asks, where the rest (`rbase`) holds whatever
    the calls are given.

**The call that ends a raw stream may ask for the window.** If the
allocator refuses, that call returns `Z_MEM_ERROR` and not
`Z_STREAM_END`. The obligations say "a call with the rest of the stream
in hand ends it" only of a call whose request, if it makes one, is
granted, and the proof uses that.

**The loop and the life of a stream stand on four statements of
either kind,** at the end of `WholeRaw.v`: a call answers
(`any_call_answers`), its answer does nothing the obligations forbid
(`any_call_never_done`) and all they ask (`any_call_always_done`), and
the calls so far are within the bound (`any_ran_expands`). Each is the
zlib kind's theorem or the raw kind's.

## The caller's loop

[`WholeLoop.v`](WholeLoop.v). The design asks that the loop be "a
program over the function" whose answer "tells apart a real stop, a
list of calls that ran out, and a failure inside".

- **The program.** `loop next allowed` calls the function again and
  again, the call after the events so far being `next` of them, until
  a call returns other than `Z_OK` or `allowed` calls are made. Its
  answer is `Stopped`, `Ran_out` or `Failed`.
- **The caller** is that loop, on a stream of the kind it is told,
  with the calls of the obligations spike's `follows`: at each call it gives input while any is left, at
  least a byte, and room for at least a byte; `Z_NO_FLUSH` or
  `Z_SYNC_FLUSH`; every request for memory granted. How much it gives,
  how much room and which flush value is any function of the number
  of the call.

Each theorem is of a zlib stream and of a raw Deflate stream alike.

| Theorem | In plain words |
|---|---|
| `caller_never_fails` | No call answers nothing |
| `caller_stops` | For any input of `n` bytes, allowed more than `1033 × n + 1` calls, the answer is `Stopped` |
| `caller_stopped` | When it stops, its calls meet the obligations and the bound, are those of the loop, and the last returned other than `Z_OK` |
| `caller_of_stream` | For input that begins with a stream of `N` bytes with `M` of data, allowed more than `N + M + 1` calls: it stops with `Z_STREAM_END`, has written exactly the data, and has used exactly the stream |
| `same_end_however_cut` | Two callers of that input, cut differently, stop with the same return value, the same data and the same bytes used |

The bounds are the obligations spike's, `loop_calls_any` and
`loop_calls_stream`. What is added here is the program, that it can
always take its next step, and the bound of 1,032 that `loop_calls_any`
asks for.

Seven runs are computed and kept as examples. Five are on a zlib
stream: a byte at a time to the end in ten calls; the stream with two
bytes after it in one call, the two bytes not used; a count of five
calls that runs out; a stop at `Z_DATA_ERROR`; and input that ends
early, where the loop stops at `Z_BUF_ERROR` when it has nothing left
to give. Two are on a raw stream of four bytes that is the letter A
and a copy of twenty more:

- a byte at a time, with a byte of room, takes twenty-three calls. The
  four bytes are used in the first four, and the calls after them are
  given nothing and write what is still to be copied;
- much at once, with a byte after the stream, takes one call, and the
  byte after is not used.

## The life of a stream, and `uncompress2`

[`WholeUncompress.v`](WholeUncompress.v).

- **`inflateEnd`** is `end_of`, a function of what the function
  keeps: it returns `Z_OK` and gives back the window first, if the
  window was made, and then the state. That is zlib's order. **Until
  the review of 2026-12-27 it gave back the state first,** and the
  draft's `lives`, which asks only what is given back and not in what
  order, took either.
- **`life_lives`:** any calls of the function, ended that way, are a
  life the draft's `lives` accepts, of a zlib stream or of a raw one. It rests on `ran_granted`: the
  calls were granted the window once if it is made, and not at all
  otherwise.
- **`uncompress2_fn`** is the function run in the pattern of
  `uncompr.c`: every call is given what is left of the source and what
  is left of the room, with `Z_NO_FLUSH`, until a call returns other
  than `Z_OK`. The result and the two lengths are worked out as
  `uncompr.c` works them out. The allocator is two things: whether it
  grants the state, and whether it would grant the window at each
  call.
- **`uncompress2_fn_meets`:** whatever the source, if it is bytes,
  and whatever the room and the allocator:
  - the program returns: its loop stops within the calls it allows
    itself, and no call answers nothing;
  - the life of its stream `lives`;
  - the call is as the draft's `uncompress2_calls` has it;
  - so it meets the second relation, `uncompress2_strong`, by the
    obligations spike's `calls_strong`;
  - and so Milestone 2's `uncompress2_spec`, by `strong_is_stronger`.

Five runs are computed and kept as examples, on the ten bytes of a
stream whose data is `aa`:

| Source | Room | Allocator | Result | Written | Used |
|---|---|---|---|---|---|
| the stream | 2 | grants all | `Z_OK` | 2 | 10 |
| nine bytes of it | 2 | grants all | `Z_DATA_ERROR` | 2 | 9 |
| nine bytes of it | 2 | refuses the window | `Z_MEM_ERROR` | 2 | 9 |
| the stream | 2 | refuses the state | `Z_MEM_ERROR` | lengths as they were | |
| the two bytes of a header | 0 | grants all | `Z_DATA_ERROR` | 0 | 2 |

The third is run against zlib as well, since the review of
2026-12-27: the trial below refuses the window's request, and zlib's
`uncompress2` gives the same. It agrees with what a review of the
obligations found of `inflate` given the nine bytes with the window
refused. Each kept run says what is given back as well. For the nine
bytes with all granted, it is the window and then the state.

### The trial against zlib's `uncompress2`

`make trial` and `make trial-all` run it after the trial of the
function. [`utrial.py`](utrial.py) makes the cases, [`ucalls.c`](ucalls.c)
calls zlib's `uncompress2`, and [`driveru.ml`](driveru.ml) runs the
program, which Rocq writes out of `WholeUncompress.v`
([`ExtractU.v`](ExtractU.v)).

- **A case** is a source, a destination's room, and which request for
  memory is refused: none, the first, which is for the state, or the
  second, which is for the window. The destination's bytes are all
  `a5` before the call. Both sides give the result, the two lengths
  after, how many requests for memory were made, what was given back
  and in what order, and every byte of the destination after. All of
  it has to be the same.
- **zlib's allocator is watched from outside.** `uncompress2` uses the
  allocator of zlib's own `zcalloc` and `zcfree`. The linker is told
  to put the trial's functions in their place (`--wrap`), and in the
  place of `inflate`, so that the trial counts the requests, refuses
  the one it chooses, and sees what is given back. zlib's source and
  its built library are not changed. This is the review's way.
- **The sources** are made from the differential test's inputs: each
  whole; cut short by one, four and five bytes and somewhere else; its
  first two bytes and its first byte; nothing; with a byte after it;
  and with one byte changed. The raw streams among the inputs are no
  zlib streams, so those are sources `uncompress2` refuses.
- **The rooms** are none, one byte, two, and around the length of the
  data: a byte too few, just enough, a byte more and 64 more.
- **zlib** is built with the address and undefined-behaviour checkers,
  and each buffer is given at its exact size.

| | Every input | The spike's own build, one input in eight |
|---|---|---|
| Inputs | 2,988 | 379 |
| Cases | 217,388 | 27,632 |
| Cases different | 0 | 0 |
| Result `Z_OK` | 2,542 | 348 |
| Result `Z_DATA_ERROR` | 157,990 | 20,086 |
| Result `Z_BUF_ERROR` | 22,326 | 2,846 |
| A data error with data written | 15,919 | 1,957 |
| A buffer error with data written | 12,962 | 1,654 |
| `Z_OK` with the room just enough | 828 | 111 |
| `Z_OK` with source left | 1,806 | 201 |
| No room | 46,259 | 5,896 |
| Result `Z_MEM_ERROR` | 34,530 | 4,352 |
| Cases with the first request to be refused | 13,974 | 1,769 |
| Cases with the second request to be refused | 67,222 | 8,557 |
| Memory refused at the first request | 13,974 | 1,769 |
| Memory refused at the second request | 20,556 | 2,583 |
| One request for memory, and two | 169,213, 48,175 | 21,588, 6,044 |
| Given back: the state alone | 175,795 | 22,402 |
| Given back: the window, then the state | 27,619 | 3,461 |
| Given back: nothing | 13,974 | 1,769 |

**A refusal that is set is not always a refusal that happens.** A case
with the second request to be refused has memory refused only if the
call asks for the window. The table gives both counts, as the review
asked: the earlier text counted refusals from what was set.

**It has to tell wrong programs from zlib.** [`uvariants.py`](uvariants.py)
makes six, each one change to what Rocq wrote out: the whole source
given again at every call; the source's length after as all of it; the
last call's return value as the result; the destination after as only
what was written; `Z_FINISH` at every call in place of `Z_NO_FLUSH`;
and the state given back before the window. On every input:

| wrong version | cases that differ |
|---|---|
| `the-whole-source-again` | 43,748 of 217,388 |
| `all-the-source-used` | 119,870 of 217,388 |
| `the-last-return` | 63,663 of 217,388 |
| `only-what-was-written` | 131,852 of 217,388 |
| `finish-at-every-call` | 5,375 of 217,388 |
| `the-state-given-back-first` | 27,619 of 217,388 |

**`Z_FINISH` at every call is now told.** Before the review of
2026-12-27 it was not: with every request for memory granted it gives
the same result, lengths and bytes as zlib's `uncompress2`. It differs
in the requests for memory: with `Z_NO_FLUSH`, a source that is cut
short asks for the window, and with `Z_FINISH` at the check value it
does not. The review found this.

## Data that may not be kept back

**Added in the night of 2026-12-28, on the branch
`milestone-4-delivers`, while the owner was away. The collaborator
reviewed it on 2026-12-29,** and found no premise in the proofs that
assumes what is to be shown.

Rules 25 and 26 are obligations, in
[`../streamobligations/InflateStream.v`](../streamobligations/InflateStream.v)
since 2026-12-29: a call that goes on has written the data of the
whole blocks it has used, and of a stored block so far, or it has
filled its room. The sixth review gave them, and the owner decided on
2026-12-28 that they become obligations. They were a draft in a file
of their own until the owner joined them to the text, on the seventh
review. Until the night of 2026-12-28 the function was not proven to
meet them.

**The statement.** [`WholeDelivers.v`](WholeDelivers.v), `run_delivers`:

```
Theorem run_delivers k cs es :
  run (start k) cs = Some es -> D.delivers k es.
```

- `k` is a zlib stream or a raw one, and `cs` is any list of calls.
- `D.delivers` is `delivers` of `InflateStream.v`, as it stands there now.
- As in `meets`, what is said of a call is said if it and the calls
  before it were given bytes.

**The proof found the draft false of zlib, and the draft is
corrected.** As first written, rule 25 took every byte after the first
two of a zlib stream for Deflate data. After a header that names a
dictionary the next four bytes are the dictionary's identifier. zlib
uses them and writes nothing, and so does the function. Three bytes of
an identifier can be, read as Deflate, a whole block of one byte. The
correction and the run of zlib that shows it are in
[`../streamobligations`](../streamobligations/README.md).

**How it is proven.**

- **Two readings of the same bits are in a line**
  ([`DeliversItems.v`](DeliversItems.v), `reads_order`): one of them
  is the beginning of the other. So where the format's own relation
  says the bits used hold whole blocks, the function's reading of
  those bits has passed them, or stopped inside them.
- **What the function has read, said in full**
  ([`DeliversSeen.v`](DeliversSeen.v), `seen`). Step 4's invariant,
  `took2`, says nothing once a copy from too far back has been passed
  over for want of room. `seen` says it then too: the bits of the
  bytes taken have been read up to the place and the data that are
  kept. It holds at the start, and every call that is not refused
  keeps it.
- **One call of the function for the data**
  ([`DeliversData.v`](DeliversData.v), `data_delivers`). A call that
  stops for want of input has written all the data it has read, and
  the item where it stopped is not whole in the bits it has: so no
  reading of those bits reaches more data than is written. A call that
  stops for want of room has filled the room.
- **The wrapper of a zlib stream, place by place**
  ([`DeliversZlib.v`](DeliversZlib.v), `slow_delivers`): in the
  header nothing is promised; in the data it is the call above; at the
  check value all the data is written.
- **The whole call and a run** (`WholeDelivers.v`). A call that is
  refused memory does not go on, so the rules say nothing of it.

**What this does not show.**

- **Nothing of a stream with a dictionary:** that is
  [`../dictionary/DDelivers.v`](../dictionary/DDelivers.v), which
  stands on this.
- **Nothing of data inside a block with codes that is not whole.** The
  rules do not speak of it.
- **The owner has not read the rules as Rocq.** They are in the
  text since 2026-12-29, beside `meets` and with it in `obliged`.
- **That zlib does this is on test only:** `held.py` of
  `../dictionary`.

## A first block of no type, and the obligations whole

**Added on 2026-12-29, on the seventh review, which the owner took as
the owner's own decisions.**

Obligation 27 of `InflateStream.v`, `refuses_reserved`: at the start
of a raw stream, or after a zlib header that names no dictionary, a
call that has in hand a first byte whose block type is the one the
format keeps back uses up to that byte, writes nothing, asks for no
memory and returns `Z_DATA_ERROR`. The review gave it as a candidate,
"with a proof still owing".

**The statements.** [`Reserved.v`](Reserved.v), and
[`WholeObliged.v`](WholeObliged.v):

```
Theorem run_refuses_reserved k cs es :
  run (start k) cs = Some es -> S.refuses_reserved k es.

Theorem run_obliged k cs es :
  run (start k) cs = Some es -> S.obliged k es.
```

- `S.obliged` is the obligations whole: `meets`, which is 0 to 10,
  13 and 15 to 24; `delivers`, which is 25 and 26; and
  `refuses_reserved`, which is 27.
- `run_obliged` is the three theorems put together: `run_meets` and
  `raw_run_meets`, `run_delivers`, and `run_refuses_reserved`.

**How 27 is proven.**

- **From its start, the function for the data refuses a byte of that
  type,** having taken that byte and written nothing
  (`start_refuses`); and of any other first byte it takes one byte or
  more (`start_takes`).
- **What is kept from call to call** (`fresh_c`, and `fresh` for a
  zlib stream): the function has refused; or it has taken nothing
  past the header and is at its start; or the first byte it took was
  not of that type. Every call keeps it.
- **So the call that first has such a byte in hand is at its start,**
  and refuses there.

**zlib's kept runs are checked against the obligations whole.**
`../streamobligations/CaseRuns.v` holds 30 runs of pristine zlib,
written by `cases.c`. For each, `WholeObliged.v` says that the
function given the same calls gives the same answers, which is shown
by computation, and so that the run is `obliged`. Before, each was
proven to meet `meets` only, by hand. The lemmas are written by
[`obliged.py`](obliged.py) from `CaseRuns.v`, and the build fails if
the file is not what it writes. **A run of zlib that the function did
not make would stop this file:** none does.

**A life of the function, with every obligation.** Added 2026-12-30,
on the eighth review. [`WholeLife.v`](WholeLife.v):

```
Theorem life_lives_obliged k es st : ran k es st ->
  S.lives_obliged k (life_of es st) /\ S.expands_within es.
```

- **`life_lives` said `S.lives`,** which says `meets` of the calls and
  not 25, 26 or 27. The review showed a life that `S.lives` takes and
  whose call breaks 27. `S.lives_obliged` is `S.lives` and
  `S.obliged` of the calls.
- **The bound is beside it,** because it is not among the obligations
  and does not follow from them.
- **The proof is the review's:** calls made one after another are a
  run from the start (`replay`), and so are `obliged` by
  `run_obliged`.

**What this does not show.**

- **27 is of one byte.** Bad data later in a first block, or in a
  later block, is not spoken of. When it is reported is the
  function's to say.
- **That zlib keeps 27 is on test only:** `reserved.py` of
  `../callbycall`, at every window.
- **The owner has not read 27 as Rocq.**

## Wrong versions

`wrong.py` makes 42 wrong versions, each one change, and
each has to stop a named proof with a named error:

- seven changes to the function, each stopping a proof in
  `WholeMeets.v`: the return value with `Z_FINISH`; a refused call
  counted; a refusal forgotten; a request with nothing written; a
  request by the call that ends a zlib stream; a second request;
  `adler` at a dictionary request;
- six changes to the copied clauses, each stopping the lemma that
  shows the obligations' text gives the copy, or the proof of the
  clause;
- six changes to what a lemma says, each stopping that lemma: a
  dictionary's identifier of five bytes; the end with a byte of room
  missing; a check waited for with nothing used; draining with no
  room; three bytes of a check; a byte of three hundred;
- two to the bound: 1,031 for each byte, in what is kept from call
  to call, which since 2026-12-29 carries apart the length of the
  data that was there before; and a pair of 257 bytes at most;
- two to the caller's loop: a caller that may give nothing while
  input is left; and a call fewer allowed for each byte;
- four to `uncompress2`: a window given back that was not made; the
  state given back before the window; the whole source given at every
  call; and a call too few allowed;
- five to the proof for a raw stream: 1,031 for each byte; a byte
  taken after the end; the end after a refusal; a refusal of the
  data named "the stream has ended"; and, in the function, the end of
  a raw stream answered as a refusal. For that one the files between
  the function and the proof are each built again, so that a file
  built before the change cannot stand for a failure. The review gave
  this one;
- six to the proof that no data is kept back: a header that asks for
  a dictionary taken for a plain one; `Z_BUF_ERROR` taken for a call
  that does not go on; the identifier's bytes read as Deflate; more
  data written than was read; a refused call said to keep its place;
  and a stored block with a byte still to come said to be read;
- three for obligation 27 and the kept runs: the call that refuses
  said to take the byte after too; a block of fixed codes taken for
  the kept-back type; and a run of zlib on a raw stream said to be
  the function's on a zlib stream;
- one for a life with every obligation, of 2026-12-30: a raw
  stream's life said to be a life of any kind.

## Limits

- **`uncompress2` is of a zlib stream only,** as zlib's is.
- **One wrong version of the function stops the proof for a raw
  stream,** the review's. The other four for it change what a lemma
  says.
- **The draft's `lives` does not ask in what order memory is given
  back.** So the proof that the life of a stream `lives` took the
  wrong order, and takes the right one. The order is held by a kept
  run and by the trial against zlib, not by the draft.
- **The loop's theorems are of where the calls end.** They say nothing
  of what is kept between calls on the way, nor of the allocator.
- **The function is a function in Rocq. That it is zlib's is on test
  only.** The trial is of 2,989 inputs, none longer than
  3,000 bytes. Nothing here is about zlib's C.
- **The texts met are drafts.** The owner has not read the obligations
  in Rocq, nor the life of a stream, nor the second relation; and 22,
  23, 24 and the clause for a short source have had no review as Rocq.
  If a clause changes, its proof here has to be done again.
- **Meeting them does not show they are enough.** A function could
  meet every clause and still not be what a caller needs. The reviews
  of the obligations found such gaps before.
- **`uncompress2` here is a program in Rocq,** written from
  `uncompr.c` as read. That it gives what zlib's `uncompress2` gives
  is on test only, with every request for memory granted and with
  the first or the second refused, and nothing ties it to the C.
  Lengths are those that fit an `unsigned`, as the draft's are.
- **The caller's loop is one kind of caller:** the one of the
  obligations spike's `follows`. A caller that waits for input to
  arrive, or uses `Z_FINISH`, is another.
- **The loop's bound for any input is a count of calls, not of
  work.** The function is slow on long inputs, as step 4's is: it
  keeps all the data.
- **One window, 32K. No dictionary is set:** after `Z_NEED_DICT` the
  function answers the same for good, as the obligations ask.
  `Z_BLOCK` and `Z_TREES` are not carried.
- **A raw stream's `adler` is modelled as nought.** That is what zlib
  gives a caller who zeroed the stream, and the obligations say
  nothing of it.
- **The allocator is modelled as one answer for a call,** and one for
  the state. A call asks at most once. `inflateInit2` and `inflateEnd`
  are no more than what the draft's life of a stream says of them.
- **The owner has not read `Whole.v`.** The collaborator's review of
  2026-12-27 saw the branch as it was before these corrections, and
  has not seen the corrections.

## What the review of 2026-12-27 found

The collaborator reviewed the branch before any merge. The review is
[`docs/reviews/milestone-4-night-branches-review.md`](../../docs/reviews/milestone-4-night-branches-review.md).
The owner took its decisions as the owner's own. For this branch it
said: hold for a correction to the model.

| What the review found | What was done |
|---|---|
| **The function gives memory back in the wrong order.** zlib's `inflateEnd` gives back the window and then the state. The function gave the state first, and the proof that the life `lives` took either | `end_of` gives the window first. A kept run has the order. A wrong version with the state first stops the proof of that run |
| **The `uncompress2` trial could not see the allocator,** so the order, and the flush value, went untold | The trial watches zlib's allocator by the linker's `--wrap`, the review's way. It compares the requests and what is given back, refuses the first or the second request, and tells `Z_FINISH` at every call and the state given back first |
| **Refusals were counted from what was set,** not from what zlib did | Both are counted and shown |
| **A wrong version for the raw proof could pass on a file built before the change** | The review's wrong version is added, and the files between are built again |
| **A copy from too far back that is read with no room is not in the trial by name** | The seventh input, with a check of its two answers |
| **A side's output was not checked to be for the cases asked** | The names and the number of lines are checked, for zlib, for the function and for each wrong version |
| **The account of the function needs its limits said:** the first request and not the update of a window; counters behind at a refused request; a raw stream's `adler` from nought; 32K, no dictionary, the three flush values, lengths of the machine; the loop's theorems say nothing of states on the way or of the allocator | Said above, in the function's account and in the limits |

The review rebuilt the proofs and found the rules of `inflate` read
correctly within that configuration. It advised, for step 6, to keep
the shared statements, factor out the common lemmas on data, on what
is reached and on progress, keep separate proofs for a raw and a
wrapped call, and keep the tests from end to end. That is not done
here.

## What was said beforehand that was not so

- **The trial's first run on a share of the inputs failed its own
  check:** the share held no stream that asks for a dictionary. Six
  inputs were added that every run has.
- **The assistant expected obligation 2 to need the readers taken
  apart.** One lemma of the proof of 24 (`on_the_way`) and one of step
  4 (`reads_extends`) gave it.
- **The assistant wrote, in a first form of this file, that 13, 16,
  21, 22, 4 and 15 were "the harder ones" and that the spike did not
  show the function meets the obligations.** They followed from step
  4's lemmas in the same night: `call_on_way`, `to_end_within`,
  `room_call_full`, `took_end` and `took_within`.
- **The assistant proved again a lemma that step 4 already had,** that
  a state takes no byte past the end of a stream, before finding
  `took_within` in `../shortread/CallGives.v`. The copy was removed.
- **The assistant judged that the proof for a raw stream was a second
  proof of some 700 lines, not to be started that night, and wrote
  here that nothing is proven of a raw stream.** It was written the
  same night, in 932 lines, on step 4's lemmas. The loop and
  the life of a stream then needed no proof of their own for a raw
  stream: their proofs name a call's theorems, not the kind.
- **The trial on every input failed its own check once.** The wrong
  versions were run on every 72nd case. Most inputs have 144 cases, so
  the same two cases of each input were taken, neither with `Z_FINISH`
  at the check value, and one wrong version went untold. The function
  and zlib did not differ in any case. The sample is now taken by a
  fixed seed.

- **The assistant had `inflateEnd` give back the state and then the
  window.** zlib gives back the window first. The draft's `lives`
  takes either, so the proof did not show it, and the trial then did
  not watch the allocator. The review of 2026-12-27 found it.
- **The assistant wrote that the trial cannot make the allocator of
  `uncompress2` refuse.** It can, with the linker's `--wrap`, which
  changes nothing of zlib. The review showed how.
- **The assistant wrote that `Z_FINISH` at every call cannot be told
  from zlib's `uncompress2`.** It is told by the requests for memory.

## Files

| File | What it holds |
|---|---|
| [`Whole.v`](Whole.v) | The function: what is kept, the return value, the window, the counters, one call, a run of calls |
| [`WholeFacts.v`](WholeFacts.v) | Of step 4's function: a call only adds to the data, and how much; where a call leaves the stream; the bytes taken at each place in the header |
| [`WholeWritten.v`](WholeWritten.v) | What is written begins the data |
| [`WholeHeader.v`](WholeHeader.v) | What the bytes taken are at each place, and the four clauses about a header, of one call |
| [`WholeEnd.v`](WholeEnd.v) | A call with the rest of the data in hand and room for it: 13, 16, 21 and 22, of one call |
| [`WholeExact.v`](WholeExact.v) | No byte past the stream, and the data whatever the check: 4 and 15, at every place |
| [`WholeBytes.v`](WholeBytes.v) | What is written is bytes |
| [`WholeExpands.v`](WholeExpands.v) | The bound of 1,032, of step 4's function |
| [`WholeMeets.v`](WholeMeets.v) | The invariant, the clauses, and the theorems: every run meets the obligations and the bound |
| [`WholeLoop.v`](WholeLoop.v) | The caller's loop as a program, and that it stops |
| [`WholeUncompress.v`](WholeUncompress.v) | The life of a stream, and `uncompress2` as a program |
| [`WholeRaw.v`](WholeRaw.v) | A raw Deflate stream: every run meets the obligations and the bound |
| [`DeliversItems.v`](DeliversItems.v) | Two readings of the same bits are in a line; what the function's reading holds of whole blocks, and of a stored block so far |
| [`DeliversSeen.v`](DeliversSeen.v) | `seen`: what has been read of the bytes taken, also after a copy from too far back is passed over |
| [`DeliversData.v`](DeliversData.v) | One call for the data keeps back nothing that rules 25 and 26 name |
| [`DeliversZlib.v`](DeliversZlib.v) | The same of the wrapper of a zlib stream, place by place |
| [`WholeDelivers.v`](WholeDelivers.v) | The whole call and a run: `run_delivers`, for a zlib stream and a raw one |
| [`Reserved.v`](Reserved.v) | Obligation 27: every run refuses a first block of the kept-back type at once, with nothing written |
| [`WholeObliged.v`](WholeObliged.v) | Every run meets the obligations whole; and each of zlib's 30 kept runs is a run of the function, and so meets them |
| [`WholeLife.v`](WholeLife.v) | Any calls of the function, ended, are a life with every obligation, and the bound holds of them. Added 2026-12-30 |
| [`obliged.py`](obliged.py) | Writes the lemmas for the kept runs from `../streamobligations/CaseRuns.v`, or checks that they are up to date |
| [`Extract.v`](Extract.v), [`driver.ml`](driver.ml) | The function written out as a program for the trial |
| [`calls.c`](calls.c) | The same calls, of zlib |
| [`trial.py`](trial.py) | The trial |
| [`ExtractU.v`](ExtractU.v), [`driveru.ml`](driveru.ml) | `uncompress2` as a program, written out for its trial |
| [`ucalls.c`](ucalls.c) | The same cases, of zlib's `uncompress2` |
| [`utrial.py`](utrial.py) | The trial of `uncompress2` |
| [`uvariants.py`](uvariants.py) | Wrong versions of that program, for the trial to tell |
| [`variants.py`](variants.py) | Wrong versions of the function, for the trial to tell |
| [`wrong.py`](wrong.py) | Wrong versions that have to stop a proof |
| [`AxiomAudit.v`](AxiomAudit.v) | What the results rest on |

## Building

```
tools/in-container.sh make spike-wholecall
```

It builds `../streamobligations` and `../shortread` first, and takes
about 4 minutes after them. `make differential` at the top must
have run, for pristine zlib and the inputs. The whole trial:

```
tools/in-container.sh make -C spikes/wholecall trial-all DEPS_BUILT=1
```
