# A dictionary

**An exploration for step 7 of Milestone 4, made on 2026-12-27 on a
branch while the owner was away. No review has seen it and the owner has
not read it. Nothing here is trusted text, and nothing is about zlib's
C.**

**The collaborator reviewed the branch on 2026-12-27 and held it for
several corrections.** The two programs that compare with zlib took
wrong answers; the function left out more cases than this file said;
and the two drafts need more before they can be trusted text. The
corrections are made here, and the owner's decisions on the rules are
recorded. See
[what the review found](#what-the-review-of-2026-12-27-found).

**Four files were added on 2026-12-28, on the branch `milestone-4-step-7`, while the
owner was away: what steps 4 and 6 prove of a stream, carried to a
stream with a dictionary. No review has seen them.** See
[a dictionary as stored blocks](#a-dictionary-as-stored-blocks).

**A first draft of the obligations for a dictionary was added the same
night,** for a zlib stream, **and the function is proven to meet it.**
The assistant then read the draft for wrong decoders that meet it,
found five kinds, and made the draft stronger; the function is proven
to meet that too. No review has seen any of it, and the owner has not
read the draft. See
[a draft of the obligations](#a-draft-of-the-obligations).

**A draft for a raw stream followed,** for one dictionary given before
the first call of `inflate`, as the owner decided; **and the function
is proven to meet it.** No review has seen it either. See
[a draft for a raw stream](#a-draft-for-a-raw-stream).

**The counters were then added to both drafts. And a reader with no
part in the drafts found wrong decoders that met them:** three rules of
what is always done were missing. They are added, and the function is
proven to meet both drafts as they stand. The reader was started by
the assistant: it is not the collaborator's review. See
[the counters](#the-counters-in-both-drafts) and
[a read by another hand](#a-read-by-another-hand-and-what-is-always-done).

**And a draft for the life of a stream with a dictionary:** that
`inflateEnd` gives back the window that `inflateSetDictionary` asked
for, which nothing said. It held of zlib, and the function is proven
to meet it. See
[the life of a stream](#the-life-of-a-stream-with-a-dictionary).

**And what a call leaves unread, obligation 24, in both drafts:** the
last of the obligations without a dictionary that the drafts had left
out, but for a bound on a caller's loop. It held of zlib, and the
function is proven to meet both drafts with it. See
[what a call leaves unread](#what-a-call-leaves-unread).

**A second reader then found one thing more, and it is not closed.** A
decoder may use all of a stream up to a sync flush, write none of its
data with room for all of it, and then do nothing. Both drafts let it
by, and so do the obligations without a dictionary, which the owner
has decided: each is proven. A rule that would refuse it held of zlib
on test. It is in no text, and is the owner's to decide. See
[data kept back](#data-kept-back-in-the-middle-of-a-stream).

**The collaborator reviewed all of this on 2026-12-28,** and said to
correct the tests and bound the window before it is merged. The owner
took its recommendations as the owner's own. Data kept back is
decided: two rules refuse it, and are drafts here and in
`spikes/streamobligations`. The function was not proven to meet them
then. The tests are corrected, the window is granted once at most,
a raw stream keeps its bounds and counters after a later dictionary,
and output that waits is written with `Z_FINISH` too. See
[what the review of 2026-12-28 found](#what-the-review-of-2026-12-28-found).

**In the night of 2026-12-28 the function was proven to meet the two
rules,** for a zlib stream and a raw one, with a dictionary and
without: [`DDelivers.v`](DDelivers.v). It was done on the branch
`milestone-4-delivers`, while the owner was away. The proof found
the rule for a stream with no dictionary
false of zlib as first written, and it is corrected. See
[the function meets the two rules](#the-function-meets-the-two-rules).
**In the early hours of 2026-12-29 a caller's loop with a dictionary
was proven to end,** for a stream from the two drafts alone, and for
any input of the function: [`DLoop.v`](DLoop.v) and
[`DCaller.v`](DCaller.v). On the same branch, while the owner was
away. No clause had to be added to a draft. See
[a caller's loop with a dictionary](#a-callers-loop-with-a-dictionary).

**The collaborator reviewed that branch on 2026-12-29,** and the owner
took its recommendations as the owner's own. Of this spike: the trial
of the loop passed with no answers from the function, and is
corrected; rules 25 and 26 are joined to the two drafts; and the bound
on what is written after a dictionary has no 1,031 in it. See
[what the review of 2026-12-29 found](#what-the-review-of-2026-12-29-found).
**What is written below this line of a rule "in no text", of what "no
review has seen", and of what is "the owner's to decide", is as it
stood before that review,** but where a paragraph says otherwise.

**Obligation 27 after a dictionary was added on 2026-12-30, on the
branch `dictionary-reserved`:** a first block of the reserved type is
refused at once. It is tried against zlib and proven of the function,
and is a third part of each draft. **The collaborator's eighth review,
of that day, read it:** it kept the rule and the third part, and found
two faults in the trial, which are corrected. The owner took its
recommendations. See
[a first block of the reserved type, after a dictionary](#a-first-block-of-the-reserved-type-after-a-dictionary).

**A life with every rule of the drafts, from the same review:**
`dlives_obliged` and `rlives_obliged`. See
[the life of a stream](#a-life-with-every-rule).

## The question

Step 7 of the [design](../../docs/design/milestone-4.md) is
`inflateSetDictionary`: "its obligations, its part of the function, its
cases in the test, and its theorems". The design lists what the stage
has to say, and asks that each rule be tried against zlib before it is
written. Until now the function stopped at "needs a dictionary" for
good.

1. What are the rules, and does zlib keep them?
2. Can the function take a dictionary and still give zlib's answer at
   every call?
3. Does adding it change anything that was proven?

## The answer

The function and the theorems are for the 32K window. The rules were
tried at every window. Each theorem is on no axiom.

- **The rules were read from the manual and from `inflate.c`, and each
  held of zlib wherever it was tried:** 5,132 scripts of
  calls, 3,125,566 calls of zlib built with the checkers. They
  are in the table below.
- **The function takes a dictionary, and gives zlib's answer at every
  call that was tried.** [`DWhole.v`](DWhole.v) is the whole call of
  [`../wholecall`](../wholecall/) written again over a state that can
  hold a dictionary, with `inflateSetDictionary` beside `inflate`.
  7,639 scripts, 428,397 calls compared, and no
  script differs. 416 scripts of many calls on long data
  were not run on it. **124 of the scripts are compared only
  up to a call where the function answers nothing,** as the next point
  but one says.
- **Nothing that was proven changed.** With no dictionary set, the new
  function is the whole call, call for call: `dwhole_call_same` in
  [`DWholeSame.v`](DWholeSame.v). So every run of it with no dictionary
  set meets the draft obligations and the bound of 1,032, for a zlib
  stream and for a raw one: `no_dictionary_set_meets`.
- **The function answers nothing where a dictionary is given to a raw
  stream that is still live and has data waiting.** That is: a byte
  read and not yet written for want of room; the rest of a copy that
  the room cut; or a copy from too far back that waits to be refused.
  In each, what zlib does next depends on the new dictionary in a way
  the function's state does not hold. **This file said "two cases"
  before the review of 2026-12-27; a byte that waits is a third, and
  the review found it.** zlib's own state tells the same cases: at
  such a call, and at no other in the trial, zlib is in its mode `LIT`
  or `MATCH`. A raw stream that has failed, by bad data or by a
  refusal of memory, does take a dictionary, as zlib's does, and stays
  failed. The trial compares such a script up to that call and counts
  it apart: 124 of 7,639.
- **The data is what the trusted text gives with the dictionary
  before it, at the end of a stream.** The trusted relation for a
  series of blocks takes the data before them. When the function for
  the data, started with a dictionary before it, says the stream has
  ended, the bytes taken are such a series with the dictionary before
  it, and the data is what the relation gives after the dictionary:
  `the_data_with_a_dictionary` in [`DData.v`](DData.v). This is of the
  function for the data, for any calls.
- **A whole zlib stream with its dictionary is one, by a draft of what
  such a stream is. That is proven of the whole call's answers.**
  Calls of `inflate` are made on a new stream until one returns
  `Z_NEED_DICT`. `inflateSetDictionary` returns `Z_OK`. Calls of
  `inflate` are made until one returns `Z_STREAM_END`. Every request
  for memory is granted. Then the bytes the calls answer that they
  used are a header that names a dictionary, the identifier of that
  dictionary, the Deflate data with the dictionary before it, and the
  Adler-32 of the data alone; the data is what the calls after the
  dictionary answer that they wrote; and the calls before it wrote
  nothing: `a_run_with_its_dictionary` in [`DAnswers.v`](DAnswers.v).
- **The same for a raw stream given a dictionary before its first
  call.** The bytes used are a series of Deflate blocks that, with the
  dictionary before it, stands for the bytes written:
  `a_raw_run_with_its_dictionary`.
- **Added on 2026-12-28: what is written is right, a refusal is of a
  wrong stream, and a stream that is one comes to its end, with a
  dictionary.** Each is proven of the whole call's answers, for a zlib
  stream after its dictionary is taken and for a raw stream given one
  before its first call, in the words of the two drafts. See
  [a dictionary as stored blocks](#a-dictionary-as-stored-blocks).

## The rules

Read from the manual's text for `inflateSetDictionary` and from
`inflate.c` of the pinned release: `inflateSetDictionary`,
`updatewindow` and the case `DICT`. [`rules.py`](rules.py) follows each
script with them and checks every rule wherever it says something.

For a zlib stream:

| | Rule |
|---|---|
| D0 | Until a dictionary is taken, a call of `inflate` after "needs a dictionary" asks again, uses nothing, and `adler` stays the identifier |
| D1 | `inflateSetDictionary` when the last call of `inflate` did not ask for one returns `Z_STREAM_ERROR` and makes no request for memory: before any call, after the stream went on, after its end, and in a stream with no dictionary |
| D2 | At a request, a dictionary whose Adler-32 is not the identifier returns `Z_DATA_ERROR` and makes no request |
| D7 | A call that was refused, by D1 or D2, changes nothing: every call of `inflate` answers as it does without it |
| D3 | At a request, a dictionary whose Adler-32 is the identifier returns `Z_OK`. It asks for the window, once, if the window is not made. `adler` is still the identifier |
| D3 | It may be given again before `inflate` is called: `Z_OK` again, and both are kept, one after the other |
| D4 | After that, `inflate` goes on with the bytes after the six of the header. It never asks for memory. `adler` is the Adler-32 of the data written, the dictionary not in it; `total_out` counts the data; `total_in` the stream's bytes |
| D5 | If the window's memory is refused, `inflateSetDictionary` returns `Z_MEM_ERROR`. After it every call of `inflate` returns `Z_MEM_ERROR` and does nothing, and `inflateSetDictionary` returns `Z_STREAM_ERROR` |
| D6 | The data is what the Deflate stream gives with the dictionaries taken, in order, as the bytes before it: the last of them, as many as the window's size. The check at the end is of the data alone |
| D6 | If with that history the stream reaches back too far, `inflate` returns `Z_DATA_ERROR` |
| D6 | The window is the one `inflateInit2` was asked for, not the one the header names; or the header's, if it was asked for none |

For a raw stream:

| | Rule |
|---|---|
| D3 | `inflateSetDictionary` returns `Z_OK` at any time, whatever the bytes: before any call, between calls, after the end, after an error. It asks for the window if it is not made |
| D6 | Set before any call, the data is what the stream gives with it as history |
| D8 | Set after data was written, it is as if the dictionary had been written and not given to the caller: a later copy reaches it, and data before it at a greater distance. A copy that the room had cut goes on from the new end |
| D5 | Memory refused: `Z_MEM_ERROR`, and `inflate` returns `Z_MEM_ERROR` after. A later `inflateSetDictionary` that is granted returns `Z_OK`, and `inflate` still returns `Z_MEM_ERROR` |
| D3 | After `inflate` returned `Z_DATA_ERROR`, `inflateSetDictionary` still returns `Z_OK`, and `inflate` still returns `Z_DATA_ERROR` |

**Laws added after the review of 2026-12-27,** each tried on every
script: after `Z_DATA_ERROR`, and after `Z_STREAM_END`, every call of
`inflate` answers the same and does nothing; `Z_MEM_ERROR` comes only
at a request that was refused; every call has an answer, of its own
kind; and a call after a dictionary is taken does not return
`Z_NEED_DICT`, whether or not memory is asked for.

**What this answers of the design's list.**

- **When "needs a dictionary" stops being final:** when
  `inflateSetDictionary` returns `Z_OK`, and the next call of `inflate`
  goes on. Not when it returns `Z_DATA_ERROR`: the stream then stands
  where it stood.
- **A dictionary that is taken** is checked against the identifier in
  the header, by its Adler-32 over all its bytes. Its last bytes, as
  many as the window's size, stand as the data before the stream's
  data.
- **A dictionary that is refused:** `Z_DATA_ERROR`, and nothing is
  changed. The right one can be given after it.
- **Memory refused:** as a call of `inflate` that is refused the
  window. The stream is good for nothing afterwards.
- **Going on:** the check at the end is of the data alone.

## The function

[`DWhole.v`](DWhole.v). It is `Whole.v` of `../wholecall` again, with
three things more.

- **The function for the data carries a count:** how many bytes at
  the front of its data are a dictionary and not data. The zlib
  wrapper of [`../shortread`](../shortread/) is used as it is: it is
  written over any function for the data and any account of "the data
  it has written", and here that account leaves the dictionary out. So
  the check value and `adler` are of the data alone.
- **A dictionary is put after the data so far, as if it had been
  written** (`seed`). For a zlib stream that is at the start of the
  data; for a raw stream wherever it stands.
- **What is kept has two things in place of the window's one.**
  Whether the window is made, and whether a request for memory was
  refused. In `Whole.v` a refused stream's window is never made. With
  a dictionary it can be: a raw stream that was refused takes a later
  dictionary, the window is made, and the stream is still dead.

**`set_dictionary`** returns the return value, whether it asked for
memory, and what is kept:

- for a zlib stream at a request, with the right Adler-32: the window
  is made if it is not, and the dictionary is kept after any taken
  since the request. The next call of `inflate` enters the data with
  them before it (`enter`);
- for a zlib stream otherwise: `Z_STREAM_ERROR` or `Z_DATA_ERROR`, and
  nothing changes;
- for a raw stream with no data waiting: the window is made if it is
  not, and the dictionary stands after the data so far;
- for a raw stream that has failed, with data waiting: the window is
  made if it is not, and nothing else changes. The stream stays
  failed;
- for a raw stream that is live, with a byte or a copy waiting for
  room, or a copy from too far back waiting: it answers nothing.

All the bytes of a dictionary are kept, where zlib keeps the last
32,768. No copy reaches further back than that, so the two give the
same.

## What is proven

**With no dictionary set, it is the whole call.**
[`DWholeSame.v`](DWholeSame.v).

```coq
Theorem no_dictionary_set_meets k cs :
  exists es, drun (dstart k) cs = Some es /\
             InflateStream.meets k es /\ InflateStream.expands_within es.
```

`dwhole_call_same`: from a state of the whole call, kept as the new
function keeps it, one call of the new function gives the answer of
`whole_call` and the state it gives, kept the same way. It rests on
`dwrapped_same`: the zlib wrapper over the function for the data with a
count of nought is the wrapper over the function for the data. The
theorem above then follows from `every_run_of_either_kind` of
`../wholecall`.

**The rules, of the function.** [`DRules.v`](DRules.v). Most hold by
the function's text; the file is where they can be read one at a time.

| Theorem | In plain words | Rule |
|---|---|---|
| `asks_again` | After a request, with no dictionary taken, a call of `inflate` asks again: nothing used or written, no memory asked for, `adler` the identifier, and nothing changed | D0 |
| `not_at_a_request` | A zlib stream that is not at a request takes none: `Z_STREAM_ERROR`, no memory asked for, nothing changed | D1, D7 |
| `a_wrong_dictionary` | At a request, another Adler-32: `Z_DATA_ERROR`, no memory asked for, nothing changed | D2, D7 |
| `the_right_dictionary` | At a request, the identifier's Adler-32, with the window made or granted: `Z_OK`; the window asked for exactly if it is not made; kept after those taken since the request; `adler` still the identifier | D3 |
| `memory_refused_at_a_dictionary` | The window refused then: `Z_MEM_ERROR`, and the stream is dead | D5 |
| `dead_for_good`, `dead_takes_none` | A dead stream: every call of `inflate` returns `Z_MEM_ERROR` and does nothing; a zlib stream takes no dictionary | D5 |
| `goes_on`, `in_the_data_no_request` | After a dictionary is taken, the next call of `inflate` is a call in the data with the dictionaries before it. It asks for no dictionary and no memory | D4 |
| `seed_data` | A dictionary stands after the data so far | D8 |
| `no_data_yet` | When a zlib stream enters its data after its dictionaries, the data that the check value and `adler` are of is empty | D4 |
| `a_raw_stream_takes_one`, `a_raw_stream_refused_memory` | A raw stream takes a dictionary whatever the bytes, where no copy is cut or waiting; a dead one too, and stays dead | D3, D5 |
| `a_live_raw_stream_with_data_waiting` | A raw stream that has not failed, with data waiting, answers nothing to a dictionary. This is the whole of what the function leaves out | |
| `a_failed_raw_stream_takes_one` | A raw stream that has failed, with data waiting, takes a dictionary: `Z_OK`, the window asked for if it is not made, and nothing else changed | D3, D5 |

**The data, by the trusted text (D6).** [`DHistory.v`](DHistory.v) and
[`DData.v`](DData.v).

The trusted relation for a series of blocks,
`blocks r bits out out' rest` of
[`spec/format/Deflate.v`](../../spec/format/Deflate.v), takes the data
before the blocks, `out`: a copy in a block reaches back into it. The
trusted `deflate_as` is that relation with nothing before. A draft
beside it, with data before:

```coq
Definition deflate_after (before bytes data : list Z) : Prop :=
  all_bytes bytes /\
  exists rest,
    blocks rd (bits_of_bytes bytes) before (before ++ data) rest /\
    length rest < 8.
```

`deflate_after_nothing`: with nothing before, it is `deflate_as`, by
its text.

```coq
Theorem the_data_with_a_dictionary dict c T given room c' taken room' :
  dcalls (seed shaped_start_f dict, length dict) [] c T ->
  dcall c given room = Some (RDone, c', taken, room') ->
  all_bytes (T ++ firstn taken given) ->
  deflate_after zlib_1_4 dict (T ++ firstn taken given) (ddata c').
```

In plain words: start the function for the data with a dictionary
before it, as the whole call does for a zlib stream when it goes on
after its dictionaries. Give it what bytes one will at each call, with
what room one will. When a call says the stream has ended, the bytes
taken in all are a Deflate stream with the dictionary before it, by
zlib's reading, and it stands for the data the function counts as
written, the dictionary not in it. `a_raw_stream_with_a_dictionary` is
the same of a raw stream given its dictionary before the first call.

- **How it is proven.** The proofs of `../shortread` that carry "the
  bytes taken so far" across calls start from the empty data. Two of
  them are written again here with data before the stream, each the
  same proof with `before` for the empty data: `calls_read_from` and
  `took_after_kept`. The decoder of Milestone 2 and its proof of
  soundness already take the data before, so the end follows as it
  does without a dictionary. Then the fast function is the slow one,
  as `../shortread` proves.
- **What it does not say.** It speaks of the end only: not of the data
  written before the end, not of a stream that is refused, and not
  that a stream which is one is decoded. It is of a dictionary before
  the first byte of the data: not of a raw stream's dictionary given
  later. And it is of the function for the data: the header, the
  identifier and the check value of a zlib stream are in the theorem
  that follows.

**A whole zlib stream with its dictionary.** [`DStream.v`](DStream.v).
A draft of what such a stream is:

```coq
Definition body_after (dict bytes data : list Z) : Prop :=
  exists compressed trailer : list Z,
    bytes = compressed ++ trailer /\
    deflate_after zlib_1_4 dict compressed data /\
    all_bytes trailer /\
    length trailer = 4%nat /\
    msb_first trailer = adler32 data.

Definition zlib_stream_after (dict bytes data : list Z) : Prop :=
  exists (cmf flg : Z) (dictid rest : list Z),
    bytes = [cmf; flg] ++ dictid ++ rest /\
    zlib_header cmf flg true /\
    all_bytes dictid /\
    length dictid = 4%nat /\
    msb_first dictid = adler32 dict /\
    body_after dict rest data.
```

- **It is the trusted `zlib_stream_as` with two things changed.** The
  header names a dictionary, and four bytes after it are the
  identifier, as the trusted `names_dictionary` has it. And the data is
  `deflate_after` where that has `deflate_as`. The check value is of
  the data alone, as there.
- **`stream_after_names`:** such a stream names its dictionary, by the
  trusted `names_dictionary`, with the Adler-32 of the dictionary.

```coq
Theorem a_stream_with_its_dictionary dict id c T0 c' T :
  wcalls (ZHead [], (shaped_start_f, 0)) [] (ZAsked id, c) T0 ->
  update 1 dict = id ->
  wcalls (ZBody, (seed (fst c) dict, length dict)) [] (ZEnd, c') T ->
  all_bytes (T0 ++ T) ->
  zlib_stream_after dict (T0 ++ T) (ddata c').
```

In plain words. The wrapper is started on a zlib stream and called,
with what bytes and room one will, until it stands at a request for a
dictionary; `T0` is what it took. `dict` has the Adler-32 asked for,
which is what `set_dictionary` tests. The wrapper then stands in the
data with the dictionary before it, as the whole call puts it
(`enter`), and `T` is what the calls after it took. When they say the
stream has ended, `T0` and `T` together are a zlib stream that names
`dict`, and with it stands for the data written, the dictionary not in
it.

- **How it is proven.** What each place in the stream says of the
  bytes taken, kept from call to call: `hplace` for the six bytes of
  the header and `dplace` after them. The end of the data is
  `the_data_with_a_dictionary`, and the check value is the wrapper's
  own test.
- **What it does not say.** It is of the end only. It is of one
  dictionary, where zlib takes the same one twice. It is of the
  wrapper; the theorem that follows is of the whole call. And the
  history is the whole dictionary, which is zlib's only with the 32K
  window.

**By the whole call's answers.** [`DAnswers.v`](DAnswers.v).

```coq
Theorem a_run_with_its_dictionary s1 U1 W1 dict granted asked s2 s3 U2 W2 :
  ran (dstart InflateStream.Zlib_wrapped) s1 U1 W1
      (Some InflateStream.Z_NEED_DICT) ->
  set_dictionary s1 dict granted = Some (InflateStream.Z_OK, asked, s2) ->
  ran s2 s3 U2 W2 (Some InflateStream.Z_STREAM_END) ->
  all_bytes (U1 ++ U2) ->
  W1 = [] /\ zlib_stream_after dict (U1 ++ U2) W2.
```

- **`ran s s' U W r`:** calls of `inflate` from the state `s`, each
  of which had its memory, leave `s'`. A call had its memory if it
  asked for none, or was granted what it asked. **Before the review of
  2026-12-27 the premise was that every call was granted, asked or
  not;** the review showed that a call which asks for nothing needs no
  grant. `U` is the bytes the
  answers say were used, in order, and `W` the bytes they say were
  written. `r` is what the last call returned.
- **In plain words.** Calls of `inflate` on a new zlib stream, the last
  of which returns `Z_NEED_DICT`: they used `U1`. `inflateSetDictionary`
  given `dict` returns `Z_OK`. Then calls of `inflate`, the last of
  which returns `Z_STREAM_END`: they used `U2` and wrote `W2`. If the
  bytes used are bytes, the calls before the dictionary wrote nothing,
  and `U1` and `U2` together are a zlib stream that names `dict`, and
  with it stands for `W2`.
- **How it is proven.** A call that is granted its memory is a call of
  the wrapper, by the function's text (`granted_call`). A return of
  `Z_NEED_DICT` leaves the wrapper at a request, and `Z_STREAM_END` at
  the end (`dwrapped_leaves`). `inflateSetDictionary` returns `Z_OK`
  there only if the Adler-32 is the one asked for
  (`dictionary_taken`). The calls after it only add to the data, so
  what they wrote is the data (`dwrapped_extends`). Calls that end at
  a request have stayed in the header, and wrote nothing
  (`before_writes`). Then the theorem above.
- **A run it is of is computed and kept:** `a_stream_that_names_abcdef`.
  Thirteen bytes: a header that names a dictionary, the Adler-32 of
  `abcdef`, one copy of three bytes from three back, and the Adler-32
  of `def`. One call asks for the dictionary with six bytes used, the
  dictionary is taken, and one more call ends the stream with `def`
  written. So by the theorem those thirteen bytes are a zlib stream
  that names `abcdef` and with it stands for `def`: the draft relation
  holds of something, and the theorem's conditions can be met. The
  trial runs zlib on the same calls.
- **What it does not say.** Every request for memory that is made is
  granted. One dictionary. The end only: nothing of a run that is refused or cut
  short. `total_in`, `total_out` and `adler` are not in it. And
  nothing here says such a run meets obligations, since none is
  written for a dictionary.

**A raw stream given a dictionary first.** [`DAnswers.v`](DAnswers.v).

```coq
Theorem a_raw_run_with_its_dictionary dict granted asked s2 s3 U W :
  set_dictionary (dstart InflateStream.Raw) dict granted
  = Some (InflateStream.Z_OK, asked, s2) ->
  ran s2 s3 U W (Some InflateStream.Z_STREAM_END) ->
  all_bytes U ->
  deflate_after zlib_1_4 dict U W.
```

- **In plain words.** `inflateSetDictionary` given `dict` on a new raw
  stream returns `Z_OK`. Then calls of `inflate`, the last of which
  returns `Z_STREAM_END`: they used `U` and wrote `W`. If the bytes
  used are bytes, `U` is a series of Deflate blocks that, with `dict`
  before it, stands for `W`, with fewer than eight bits left over.
- **A run it is of is computed and kept:** `a_raw_stream_after_xyz`.
  `abc` in a stored block, then a copy of three bytes from six back.
  With `XYZ` given first, one call ends the stream with `abcXYZ`
  written. The trial runs zlib on the same calls.
- **What it does not say.** The dictionary is given once, before the
  first call. A raw stream takes one at any time, and a dictionary
  given later is not in this theorem. The end only, and every request
  for memory granted, as above.

**Twelve runs are computed and kept as examples.** The trial runs zlib
on each of them as well. The last four are the review's.

- A zlib stream that names the dictionary `abcdef`, whose data is one
  copy of three bytes from nine back, further than one dictionary
  reaches:
  - given once, the call after it returns `Z_DATA_ERROR`;
  - given twice, the stream ends with `def`;
  - given before the request, a wrong one at the request, the right
    one twice, and one more after the end: `Z_STREAM_ERROR`,
    `Z_DATA_ERROR`, `Z_OK` twice, and `Z_STREAM_ERROR`;
  - with the window refused: `Z_MEM_ERROR`, then `inflate` returns
    `Z_MEM_ERROR` and a dictionary is answered `Z_STREAM_ERROR`.
- A raw stream, `abc` in a stored block and then a copy of three bytes
  from six back:
  - alone, `Z_DATA_ERROR` with `abc` written;
  - with `XYZ` given first, it ends with `abcXYZ`;
  - with `XYZ` given after the stored block, it ends with `abcabc`:
    the dictionary stands after what was written;
  - with a copy cut by the room, the function answers nothing for a
    dictionary given then.
- The review's four, each a raw stream:
  - a byte read with no room, and a dictionary given then: the
    function answers nothing;
  - a copy from too far back read with no room, and a dictionary
    given then: the function answers nothing;
  - a dictionary given after `Z_DATA_ERROR`: `Z_OK`, and `inflate`
    returns `Z_DATA_ERROR` again;
  - the window refused while a copy is cut, and a dictionary given
    then: `Z_OK`, and `inflate` returns `Z_MEM_ERROR` again.

## A dictionary as stored blocks

**Added on 2026-12-28, on the branch `milestone-4-step-7`, while the owner was away.
No review has seen it.**

The review of 2026-12-27 asked, before the drafts can be trusted text,
for four things of a stream with a dictionary: progress, completeness
on a valid stream, a refusal only where the stream is wrong, and that
the bytes used are a beginning of the stream. This spike had one thing
only: at `Z_STREAM_END` the bytes used are a stream with its
dictionary. Steps 4 and 6 prove the four of a stream with no
dictionary, from the function's own account of the bytes it has taken
(`took2` of `../shortread`). The question was how to carry them over
without proving each again.

**The way: a dictionary is a stored block.**

- **The blocks.** `as_blocks d` in [`DStored.v`](DStored.v) is the
  bytes of stored blocks that hold `d`, none the last, of 255 bytes at
  most each. So `d` may be of any length.
- **Read from the start of a raw stream, they leave the function
  exactly where `inflateSetDictionary` leaves it:** at the start of a
  block, with `d` after the data so far. `reads_blocks`, and four runs
  computed of the function that runs: `abc_read`, `nothing_read`,
  `three_hundred_read` and `abc_a_byte_short`.
- **So the function's account of what it has taken holds after a
  dictionary,** of the bytes `as_blocks d`: `took_blocks`. It is the
  account that every theorem of steps 4 and 6 about the data starts
  from. What follows a dictionary is, to the function, what follows
  those blocks in a stream with no dictionary.
- **And the drafts say the same.** By the trusted relation for a
  series of blocks, a Deflate stream with `d` before it, with the
  blocks of `d` put in front, is a Deflate stream of `d` and then the
  data: `after_as_block` in [`DAsBlocks.v`](DAsBlocks.v). So each
  result is said in the words of `deflate_after` and of `body_after`,
  and the blocks are in the proofs only. No statement names them.

**What is proven,** each on no axiom, of a dictionary of bytes of any
length:

| Of | Result | What it says |
|---|---|---|
| The function for the data, started with a dictionary | `written_begins` | If a Deflate stream with the dictionary before it begins with the bytes taken, what is written begins its data |
| | `refusal_is_sound` | When a call refuses, no such stream begins with the bytes taken |
| | `comes_to_end`, `comes_to_end_more` | Given the rest of such a stream and room for the rest of its data, one call ends it with all the data written; bytes after the stream are left |
| | `taken_within` | It takes no byte past the end of such a stream |
| | `always_answers` | Every call answers |
| The whole call, a raw stream given its dictionary before the first call | `raw_written_is_right` | Whatever the calls returned, what they wrote begins the data of every such stream that begins with what they used |
| | `raw_refusal_is_sound` | When a call returns `Z_DATA_ERROR`, no such stream begins with the bytes used |
| | `raw_comes_to_end` | A call given the rest of such a stream, and room, returns `Z_STREAM_END` with all it was given used, the rest of the data written and no memory asked for |
| The whole call, a zlib stream after its dictionary is taken | `zlib_written_is_right` | Whatever the calls returned, what they wrote begins the data of every rest of a zlib stream with that dictionary that begins with what they used |
| | `zlib_refusal_is_sound` | When a call returns `Z_DATA_ERROR`, no rest of such a stream begins with the bytes used: whether the Deflate data was refused or the check value was wrong |
| | `zlib_comes_to_end` | A call given the rest of the stream, and room, returns `Z_STREAM_END` with all it was given used and the rest of the data written: from within the data, from within the check value, and at the end |
| The window | `dictionary_makes_window`, `window_stays` | When `inflateSetDictionary` returns `Z_OK` the window is made, and it stays made through calls of `inflate`. The two theorems of an end suppose it |

- **"The rest of a zlib stream"** is `body_after` of
  [`DStream.v`](DStream.v): the Deflate data with the dictionary before
  it, and the Adler-32 of the data alone. The six bytes before it, and
  the request, are `a_run_with_its_dictionary`'s.
- **Two streams with one dictionary, one at the start of the other's
  bytes, are the same stream:** `two_after` in
  [`DOfZlib.v`](DOfZlib.v). It is how a wrong check value is told from
  a stream that goes on.
- **A call that had its memory** is supposed by the two theorems of a
  refusal, as [`DAnswers.v`](DAnswers.v) supposes it.

**What this does not do.**

- **No obligation for a dictionary is written.** These are theorems
  about the function, in the drafts' words. They are what such
  obligations would ask of the data; the phases of a stream, D0 to D5
  and D7, are not in them.
- **Progress is only that a call answers.** Nothing here says that a
  call does something, or bounds the calls: the caller's loop is not
  carried over. Obligation 24 has been since: see
  [what a call leaves unread](#what-a-call-leaves-unread).
- **A zlib stream is taken from after its dictionary.** What is proven
  of the whole stream from its first byte is still only its end.
- **One dictionary,** and for a raw stream one given before the first
  call, as the owner decided on 2026-12-27.
- **The 32K window.** The counters and `adler` are in the two drafts
  since: see [the counters](#the-counters-in-both-drafts).
- **The drafts are still drafts that nobody has read.**

## A draft of the obligations

Added on 2026-12-28, while the owner was away. **A draft: no review
has seen it, and the owner has not read it.** Exit criterion 9 of the
design asks that `inflateSetDictionary` have its obligations. The owner
decided on 2026-12-27 what they are to hold; this is a first text of
that, for a zlib stream, in [`DObligations.v`](DObligations.v).

**What it says, in plain words.**

- **What is done to a stream** is a call of `inflate` with its answer,
  or a call of `inflateSetDictionary`: the dictionary, what the
  allocator answers, the value returned, and whether memory was asked
  for.
- **Where a stream stands is said outright,** as the owner decided. It
  is one of five:
  - *open*: no call of `inflate` has asked for a dictionary;
  - *asked*: the last call of `inflate` asked, with an identifier; and
    what has been taken since, each dictionary after the last;
  - *going*: `inflate` has gone on, with what was taken before the
    data;
  - *over*: a call of `inflate` after the dictionary returned
    `Z_STREAM_END` or `Z_DATA_ERROR`;
  - *dead*: memory was refused while a dictionary was taken.
- **What moves it.** A call of `inflateSetDictionary` moves the stream
  only at a request, and only with a dictionary whose Adler-32 is the
  identifier. So one that is refused changes nothing: that is D7. The
  first one taken asks for the window; refused, the stream is dead.
- **The rules, each where the stream stands:**

| Where | What is done | What is promised |
|---|---|---|
| Open, going, over or dead | `inflateSetDictionary` | `Z_STREAM_ERROR`, and no memory asked for (D1, D5) |
| Asked, none taken | `inflate` | "needs a dictionary" again, nothing used or written, no memory asked for, `adler` the identifier (D0) |
| Asked | `inflateSetDictionary`, another Adler-32 | `Z_DATA_ERROR`, and no memory asked for (D2) |
| Asked | `inflateSetDictionary`, the identifier's Adler-32 | Memory is asked for exactly if none was taken before. Refused: `Z_MEM_ERROR`. Otherwise `Z_OK` (D5 first, then D3) |
| Asked with one taken, or going | `inflate` | The data rules below (D4, D6) |
| Over | `inflate` | The same value again, nothing used or written, no memory asked for |
| Dead | `inflate` | `Z_MEM_ERROR`, nothing used or written, no memory asked for (D5) |

- **The data rules,** of a call of `inflate` after a dictionary is
  taken. `h` is what was taken, and "a stream after `h`" is the draft
  `body_after` of [`DStream.v`](DStream.v): a Deflate stream that with
  `h` before it stands for the data, then the check of the data.
  - It asks for no memory and for no dictionary.
  - Bounds: no more used than given, no more written than there was
    room for, and bytes.
  - **Nothing wrong is written:** if the bytes used since begin a
    stream after `h`, what was written begins its data.
  - **An end is an end:** at `Z_STREAM_END` the bytes used are a whole
    stream after `h`, and what was written is its data.
  - **A refusal is only of a wrong stream:** at `Z_DATA_ERROR` no
    stream after `h` begins with the bytes used.
  - **A whole stream comes to its end:** given the rest of it, with
    room for all its data, the call returns `Z_STREAM_END` with the
    stream's bytes used and the data written. Whatever bytes follow
    the stream in what is given, and none of those is used.
  - **Never past the end:** if what has been used begins with a whole
    stream after `h`, it is that stream and no more.
  - **The return value, by flush value:** with `Z_FINISH` never
    `Z_OK`. Otherwise `Z_OK` only with something used or written, and
    `Z_BUF_ERROR` only with nothing used and nothing written.
  - **The data, whatever the check:** what was written begins the
    data of the Deflate stream, whatever comes where the check goes.
    No byte of the check is used before all the data is written, and
    no more than its four bytes are used.
  - **Where a call stops:** one that returns `Z_OK` or `Z_BUF_ERROR`
    has used all it was given or filled all the room.

  The last five are obligations 12, 4, 9, 15 and 17 of
  `spikes/streamobligations`, said again with a dictionary. They were
  added later in the night: see
  [made stronger](#the-draft-made-stronger-the-same-night).
- **Before any dictionary is taken,** the calls of `inflate` are a run
  that meets the obligations of `spikes/streamobligations`, as if no
  call of `inflateSetDictionary` had been made.
- **As there, a promise holds** of a thing done if it and all before
  it were given bytes.

**Runs the text refuses,** each proven, in
[`DObligationsRuns.v`](DObligationsRuns.v): a dictionary taken before
any request; one with another Adler-32 taken; a call of `inflate` that
does not ask again; the right dictionary refused; one taken though
memory was refused; a call that goes on when the stream is dead; a
second request after one was taken; and one taken after the stream
went on. And a refused dictionary leaves the stream where it stood.
Eleven more for the rules added later, and nine since for the
counters and for what is always done: see below.
**They show the text says something, not that it says enough.**

**The function meets it.** Proven later the same night, on no axiom,
in [`DMeets.v`](DMeets.v): `the_function_meets_the_draft`. Whatever is
done to a zlib stream, calls of `inflate` and calls of
`inflateSetDictionary` in any order, with any bytes, any room, any
flush value and any answers of the allocator, what the function of
[`DWhole.v`](DWhole.v) answers is a run that the draft permits. No
review has seen the proof.

- **How.** `agrees` ties each of the draft's phases to the
  function's state. It holds at the start; each thing done keeps it
  (`step_agrees`); and where it holds, what is done next is as the
  rule for the phase says (`step_rule`). While no dictionary is taken,
  the calls of `inflate` are a run of the function with no dictionary,
  which `DWholeSame.v` proves to meet the obligations without one.
- **What had to be proven that was not stated before:**
  - the function comes to a request only by a call that returns
    "needs a dictionary" (`asked_stop`);
  - at a request the window is not made, the stream is not dead, and
    `adler` is the identifier (`open_call`);
  - **the bounds of a call after a dictionary,** in
    [`DBounds.v`](DBounds.v): no more taken than given, no more
    written than the room, and bytes if the dictionary is. They come
    from what `spikes/shortread` and `spikes/wholecall` prove of the
    slow function for the data;
  - after a dictionary no call asks for one again, and an end is the
    end of a stream after the dictionary, both of the whole call's
    answers (`data_rule`).
- **The draft was not changed** to make the proof go through. It was
  changed afterwards, to say more: see below.
- **The theorem is not empty.** `every_call_answers` and
  `every_dictionary_is_answered`: whatever was done to a zlib stream,
  with bytes, the function answers the next call of either kind.
- **So on the trial's scripts zlib's answers meet the draft too.** On
  each script of a zlib stream that the trial compares whole, zlib and
  the function answer alike in every field the draft speaks of. That
  is an inference from the theorem and the trial: no program checks
  the text against zlib's output.

### The draft made stronger, the same night

**The assistant read the draft as each review has read a text of
obligations: for a wrong decoder that meets it.** The draft as first
written, and as the function was first proven to meet it, let five
kinds by. Each is something the obligations without a dictionary
refuse, and the draft had not said again:

| A wrong decoder that met the first draft | What refuses it now |
|---|---|
| After `Z_STREAM_END`, a call uses a byte and writes one, and returns `Z_OK` | *Over* |
| After `Z_DATA_ERROR`, a call goes on | *Over* |
| A whole right stream is given with one byte after it; the call uses that byte too and returns `Z_DATA_ERROR` | A whole stream comes to its end whatever follows it; never past the end |
| The check is wrong, and other data is written in the call that refuses | The data, whatever the check |
| `Z_OK` with `Z_FINISH`; `Z_OK` with nothing done; a stop with input and room left | The return value by flush value; where a call stops |

Why the first draft let them by: its rule that nothing wrong is
written speaks only while some stream begins with the bytes used. Once
a byte past the end is used, or a wrong check, no stream does, and the
rule says nothing.

- **Each rule was tried against zlib before it went into the text:**
  [`after.py`](after.py), under [the trials](#the-trials). Every rule
  held, in 13,314 scripts and 401,829 calls.
- **The function is proven to meet the stronger draft,** on no axiom:
  the same theorem, `the_function_meets_the_draft`. What it took, in
  [`DExact.v`](DExact.v):
  - a fuller account of a refused stream, `bad_at`: either the
    Deflate data was refused, or the data ended and the four bytes of
    the check are not its Adler-32;
  - from it: no byte is used past the end (`zlib_never_past`); what
    is written begins the data whatever the check
    (`zlib_data_whatever_the_check`); and the check comes last
    (`zlib_check_comes_last`);
  - a whole stream comes to its end with other bytes after it
    (`zlib_comes_to_end_more`);
  - in `DBounds.v`: a call that stops for room has filled it, and one
    that stops for input has taken all it was given.
- **Eleven runs that the stronger rules refuse,** each proven, in
  `DObligationsRuns.v`: the five kinds of the table, as runs. Those
  about a stream use a small one, in [`DExample.v`](DExample.v): ten
  bytes after the dictionary `abcdef` that copy `defabc` from it. That
  they are a stream by the draft relation is had by running the
  function on them inside the proof.
- **Thirteen wrong versions:** nine changes to the stronger text that
  the function does not meet, each stopping the proof; and four
  changes to what `DExact.v` and `DBounds.v` say.

**What it does not do.**

- **It does not show that the draft says enough.** A decoder that is
  wrong in a way the draft does not speak of would meet it as well.
  The assistant looked once, and closed what it found. A reader that
  the assistant started then looked, found more, and that is closed
  too: see
  [a read by another hand](#a-read-by-another-hand-and-what-is-always-done).
  **The collaborator has not looked.**
- **Nothing here is of zlib's C.** The function is tested against
  zlib, script by script, and not proven of it.
- **The text itself has not been run against zlib,** beyond the
  inference above. The rules it states were, as
  [`rules.py`](rules.py) and [`after.py`](after.py) have them.
  Nothing checks that the Rocq says what those check.
- **Not in it:** that a caller's loop ends; a window smaller than 32K;
  and that all the
  bytes used, from the first of the header, are a zlib stream that
  names the dictionary. When two are taken `h` is both, and the
  theorem about the format is of one. A raw stream has a draft of its
  own, below.
- **It stands on drafts.** `body_after` and `data_after` are not
  trusted text.

## A draft for a raw stream

Added later in the night to 2026-12-28, while the owner was away.
**A draft: no review has seen it, and the owner has not read it.** It
is in [`DRawObligations.v`](DRawObligations.v).

**What the owner decided for a raw stream,** on 2026-12-27: "The
promise about the data starts with one dictionary, given before the
first call of `inflate`"; what a dictionary does after a failure is
recorded apart; and a dictionary given in the middle is put off.

**What it says, in plain words.**

- **Where a raw stream stands** is one of six:
  - *start*: nothing has been done;
  - *plain*: `inflate` was called first, and no dictionary is set;
  - *going*: a dictionary was taken at the start, with what the calls
    since have used and written;
  - *over*: a call after the dictionary returned `Z_STREAM_END` or
    `Z_DATA_ERROR`;
  - *dead*: memory was refused when the dictionary was given;
  - *free*: a dictionary was given at any other time than the start.
- **The rules:**

| Where | What is done | What is promised |
|---|---|---|
| Start | `inflateSetDictionary` | The window is asked for, once. Refused: `Z_MEM_ERROR`, and the stream is dead. Otherwise `Z_OK`, whatever the dictionary: a raw stream names none |
| Going | `inflate` | The data rules below |
| Over | `inflate` | The same value again, nothing used or written, no memory asked for |
| Dead | `inflate` | `Z_MEM_ERROR`, nothing used or written, no memory asked for |
| Start, plain | `inflate` | The calls so far are a run that meets the obligations of `spikes/streamobligations` for a raw stream |
| Anywhere but the start | `inflateSetDictionary` | Nothing, and nothing of what is done after it: the stream is free |

- **The data rules** are those of a zlib stream after its dictionary,
  without the check. "A stream after `h`" is the draft `deflate_after`
  of [`DHistory.v`](DHistory.v): a series of Deflate blocks that with
  `h` before them stand for the data. No memory is asked for; the
  bounds; nothing wrong is written; an end is an end; a refusal is
  only of a wrong stream; no byte is used past the end; the return
  value by flush value; where a call stops; and a whole stream comes
  to its end whatever follows it, with none of what follows used.

**The reading for wrong decoders came first this time.** The rules are
those that the stronger draft for a zlib stream ended with, so the
five kinds found there are refused here from the start.

**Each rule was tried against zlib first:** [`after.py`](after.py),
under [the trials](#the-trials). Every rule held, in 27,756 scripts of
a raw stream.

**Thirteen runs that the text refuses,** each proven, in
[`DRawRuns.v`](DRawRuns.v). The stream is one that
[`DAnswers.v`](DAnswers.v) computes: after the dictionary `XYZ`, a
stored block of `abc` and a copy of three bytes from six back, which
stand for `abcXYZ`.

- Of the dictionary at the start: taken with no memory asked for;
  refused though memory was granted; taken though memory was refused;
  and a call that goes on when the stream is dead.
- Of the data: the dictionary not used, so that the copy is refused;
  the copy taking `abc` again; a byte used past the end; a whole
  stream with a byte after it that does not end; `Z_OK` with
  `Z_FINISH`; a stop with input and room left; and memory asked for
  again.
- Of what is over: a call that goes on after the end, and after a
  refusal.

**The function meets it.** Proven on no axiom, in
[`DRawMeets.v`](DRawMeets.v): `the_function_meets_the_raw_draft`.
Whatever is done to a raw stream, calls of `inflate` and of
`inflateSetDictionary` in any order, what the function answers is a
run that the draft permits.

- **How.** After the dictionary the function stands where the function
  with no dictionary stands when it has taken the dictionary as stored
  blocks. What `spikes/shortread` and `spikes/wholecall` prove of a
  raw stream then gives each rule, with the theorems of
  [a dictionary as stored blocks](#a-dictionary-as-stored-blocks).
  Nothing new had to be proven of the function for the data.
- **The function answers:** the dictionary at the start
  (`the_first_dictionary_is_answered`), and the next call of
  `inflate` wherever the stream is not free
  (`every_raw_call_answers`).
- **Nine wrong versions** of the draft each stop the proof.

**What it does not do.**

- **Where the stream is free the theorem says nothing, and there the
  function can answer nothing at all:** a live raw stream given a
  dictionary while data waits is left out of it. The draft promises
  nothing there, so the theorem holds; it is not a claim about such
  runs.
- **It promises nothing of the data after a dictionary given at any
  time but the start.** That is wider than the owner's "while a copy
  is cut". zlib takes a dictionary between blocks and goes on rightly,
  and the trials show it; the text does not promise it. **Decided by
  the owner on 2026-12-28, on the review: the promise of the data
  stays so, and the bounds, the counters and the memory are promised
  after any dictionary.** See below.

**After a dictionary at another time than the start, since
2026-12-28.** The draft had dropped every rule there. It now says, of
a stream it calls *free*:

- **A call of `inflate`** asks for no memory, returns `Z_OK`,
  `Z_BUF_ERROR`, `Z_STREAM_END` or `Z_DATA_ERROR`, uses no more than
  it was given, writes no more than there was room for, and the
  counters grow by what it used and wrote.
- **A stream that was refused memory stays refused.** A dictionary
  that is then granted its window returns `Z_OK`; every later call of
  `inflate` returns `Z_MEM_ERROR`, uses nothing, writes nothing and
  counts nothing. zlib does this, and the manual does not say it.
- **A dictionary given** returns `Z_OK` and asks for no memory where
  the window is made; where memory was refused at the start it asks
  again, and returns `Z_MEM_ERROR` if it is refused again.
- **Tried against zlib first:** [`free.py`](free.py). See
  [the trials](#the-trials).
- **Proven:** the function meets the draft so, `every_raw_run_meets`
  as before, and a call of a free stream that was refused memory is
  answered. Eleven more runs are proven refused, in `DRawRuns.v`.
- **Not said there:** the data; which of the codes a call returns by
  its flush value; where a call stops; and that a stream which is
  over stays over. A live free stream with data waiting is still left
  out of the function.
- **It does not show that the draft says enough.** No review has
  looked.
- **What is written in the call that meets bytes that begin no
  stream** is not constrained, beyond the bounds. The obligations
  without a dictionary leave the same, on purpose.
- **Not in it:** `adler`, of which nothing is said for a raw stream;
  that a caller's loop ends; a window smaller than 32K. What a call
  leaves unread is in it since: see
  [what a call leaves unread](#what-a-call-leaves-unread). The
  counters are in it since: see
  [the counters](#the-counters-in-both-drafts). That `inflateEnd`
  gives back the window is in a draft of its own, for both kinds: see
  [the life of a stream](#the-life-of-a-stream-with-a-dictionary).
- **Nothing here is of zlib's C,** and `deflate_after` is a draft.

## The counters, in both drafts

Added in the night to 2026-12-28, while the owner was away. **No
review has seen it, and the owner has not read it.** Both drafts had
listed the counters as left out.

**What is said,** as obligation 10 of `spikes/streamobligations` says
it without a dictionary:

- **A zlib stream.** At a request, and while it stands, `total_in` is
  6 and `total_out` is 0. After the dictionary is taken `total_in` is
  6 and what the calls since have used; `total_out` is what they have
  written; and `adler` is the Adler-32 of what they have written. The
  dictionary is not output, and is not counted. After the end or a
  refusal the three stay as the call that ended the stream left them.
  A dead stream reports 6, 0 and the identifier.
- **A raw stream.** `total_in` is what the calls since the dictionary
  have used and `total_out` what they have written. After the end or a
  refusal they stay. A dead stream reports 0 and 0. Of `adler` nothing
  is said, as without a dictionary.

**What was done.**

- **Each was tried against zlib first:** [`after.py`](after.py), with
  more scripts for it: a call of `inflate` while the request stands,
  the dictionary given twice, and the window refused. See
  [the trials](#the-trials).
- **The function is proven to meet both drafts with them,** on no
  axiom: the same two theorems. What it took, in `DMeets.v`: an
  account of what the function has counted at each phase, `counts`,
  kept beside `agrees`.
- **Eight runs are proven refused for a counter alone,** five in
  `DObligationsRuns.v` and three in `DRawRuns.v`: the header not
  counted; the dictionary counted in `adler`; a counter that moves
  after the end; a request that counts; and a dead stream that counts.
  The runs written before report counters of nothing, and are refused
  for that too; each is still shown refused by the rule it is there
  for.
- **Eight wrong versions** each stop a proof.

**Limits.** `total_in` and `total_out` are numbers with no bound here,
as in the obligations without a dictionary: the 32 bits of the C are
not in them. `data_type` and `msg` are not said.

## A read by another hand, and what is always done

In the night to 2026-12-28 the assistant started a reader with no part
in the drafts to find wrong decoders that meet them. **It is not the
collaborator's review:** it is another run of the same kind of model,
started by the assistant, given the files and a list of what was
already known to be left out. The owner has not read what follows.

**What it found.** Six things, four against the zlib draft and two
against the raw one. Five are runs, each proven to meet the draft as
it stood. The assistant rebuilt the reader's proofs: each compiles,
and rests on no axiom. They are of one cause. The drafts said again
what the obligations without a dictionary say is *never done*, and
left out three of what is *always done*:

| A decoder that | Met the draft because it did not say |
|---|---|
| Writes none of a whole raw stream's data when the room is less than the data, and then answers `Z_BUF_ERROR` for ever | Output that waits is written: obligation 13 |
| Uses a wrong check, writes the data, and returns `Z_OK` | A wrong check is refused when it can be: obligation 21 |
| Uses all the Deflate data, writes nothing, and waits for a check that does not come | A check that is cut short is waited for, with all the data written: obligation 22 |
| Writes one byte, then answers `Z_BUF_ERROR` with room and with output waiting | Obligation 13 |
| Refuses a check at its first byte, which is wrong, where zlib waits for the four | Obligation 22 |

The sixth is not a run. Nothing in either draft says that `inflateEnd`
gives back the window that `inflateSetDictionary` asked for; and
`lives` of `spikes/streamobligations` counts the windows granted to
calls of `inflate`, of which there is none after a dictionary. **It
was closed before morning, by a draft of its own:** see
[the life of a stream](#the-life-of-a-stream-with-a-dictionary).

**What was done.**

- **The three rules are in the zlib draft, and the one that applies is
  in the raw draft,** worded as 13, 21 and 22 are without a
  dictionary. As there, 13 says nothing with `Z_FINISH`.
- **Each was tried against zlib first,** in [`after.py`](after.py),
  with scripts added that reach output waiting with no room: see
  [the trials](#the-trials).
- **The function is proven to meet both drafts with them,** on no
  axiom. What it took: that the function for the data, given a
  dictionary, writes when a stream's data waits and there is room,
  `writes_on` in `DAsBlocks.v`, from `shaped_on_way` of
  `spikes/shortread`; and three facts of the call for a zlib stream,
  in `DExact.v`.
- **Five runs are proven refused,** four in `DObligationsRuns.v` and
  one in `DRawRuns.v`: the kinds of the table, on the small streams of
  this spike.
- **Five wrong versions** each stop a proof.

**What it does not do.**

- **It does not show that the drafts now say enough.** The reader
  looked for twenty minutes. The collaborator has not looked.
- **With `Z_FINISH` a decoder may still keep output back.** The text
  without a dictionary says nothing there, and the drafts follow it.
  In a run outside the tree zlib wrote in each of 326 such calls, and
  the function is proven to write whatever the flush value. **Whether
  the rule should hold with `Z_FINISH` too is the owner's to say,**
  here and in the text without a dictionary.
- **Wrong Deflate data is as before.** In the call that meets it, and
  in the calls after, a decoder may write anything within the bounds
  and need never refuse. That is so without a dictionary too.
- **The reader's wording was not taken as given.** The rules are 13,
  21 and 22 of `InflateStream.v`, which the owner has decided; the
  reader's proposals agreed with them.

## The life of a stream with a dictionary

Added before morning on 2026-12-28, while the owner was away. **No
review has seen it, and the owner has not read it.** It closes the
sixth finding of [the read by another hand](#a-read-by-another-hand-and-what-is-always-done).

**The gap.** `lives` of `spikes/streamobligations` says that
`inflateEnd` gives back the state once, and the window once if a call
of `inflate` was granted it. With a dictionary the window is asked for
by `inflateSetDictionary`, and no call of `inflate` asks. So of such a
stream `lives` said nothing; read as it stands, it would have the
window kept.

**The draft,** [`DLife.v`](DLife.v), 40 lines of text. From
`inflateInit2` to `inflateEnd`, with calls of `inflate` and of
`inflateSetDictionary` between, in any order:

- if the request of `inflateInit2` is refused, nothing is done to the
  stream and there is nothing to end;
- if it is granted, what is done is as the draft for that kind of
  stream has it, and `inflateEnd` returns `Z_OK` and gives back the
  state once, and the window once for each time it was granted,
  whichever of the two functions asked.

One relation serves both kinds of stream: `dlives` for a zlib stream
and `rlives` for a raw one.

**Tried against zlib first:** [`life.py`](life.py). The driver's
allocator now keeps the blocks it has granted, and with `--end`
reports which of them `inflateEnd` gave back, in order, and how many
are left. The scripts are those of the two other checks and streams
with no dictionary; then each again ended early, so that streams are
ended wherever they stand; then each again with a request for the
window refused. See [the trials](#the-trials).

**Proven,** on no axiom, in [`DLifeMeets.v`](DLifeMeets.v):

- **The function's life is one the draft permits,** for both kinds:
  `the_function_lives` and `the_raw_function_lives`. Here `inflateEnd`
  is `gives_back`, a function of what the function keeps: the window
  and the state if the window is made, the state alone if not.
- **The window is granted once at most,** in whatever is done to a
  stream: `one_window_at_most`.

<a id="a-life-with-every-rule"></a>
**A life with every rule.** From 2026-12-30, on the eighth review.
`dlives` and `rlives` say `dmeets` and `rmeets` of what was done.
Those were the whole of the drafts when the relation was written, and
are not now: rules 25, 26 and 27 after a dictionary are not in them.
The review pointed it out, and the owner took its recommendation.

- **`dlives_obliged` and `rlives_obliged`** of [`DLife.v`](DLife.v)
  are the same relation with `dobliged` and `robliged`. They are what
  a client is to be given. `dlives` and `rlives` are kept for the
  proofs that stand on them.
- **The function has them:** `the_function_lives_obliged` and
  `the_raw_function_lives_obliged` of
  [`DLifeObliged.v`](DLifeObliged.v), the review's proofs. And a life
  with every rule is a life with the first rules: `obliged_lives`.
- **With no dictionary given, the draft says what `lives` says:**
  `with_no_dictionary_it_lives`. So it does not change what was
  decided of a stream that is given none.
- **Five runs are proven refused:** the window kept, which is the
  leak, for each kind of stream; the window given back twice; the
  state kept; and a stream that is not ended. And the right run is
  proven permitted, for each kind.
- **Five wrong versions** each stop a proof.

**Limits.**

- **The order is not said.** zlib gave back the window before the
  state every time on test. `lives` does not say an order either. The
  function gives back the window first.
- **`gives_back` is not compared with zlib directly.** It is not in
  the extracted function. What ties it to zlib is a chain: the trial
  compares each call's request for memory with zlib's; the window is
  proven made when it is granted and only then; and zlib gave back
  the window when it was granted and only then, on test.
- **"Once at most" was of the function, and of zlib on test, and not
  a rule of the draft.** **It is a rule of the draft since
  2026-12-28:** `lives_with` says that the window is granted once at
  most. The review proved that without it a raw stream given a second
  dictionary could claim a second window, and that the draft then
  asked for two to be given back. That run is proven refused:
  `a_second_window`. A request that was refused may still be followed
  by one that is granted. **It does not follow from the raw rules:**
  `the_rules_let_it_by` is a run that they take, memory refused at
  the start and then two dictionaries each granted a window, and
  `and_the_bound_refuses_it`.
- **Counts are promised, and not order,** by the owner's decision.
- **Only one direction is proven of "with no dictionary it says what
  `lives` says":** a life the draft permits, with no dictionary
  given, is one `lives` permits. The review asked for the other
  direction if the two are said to be the same. It is not proven, and
  they are not said to be.
- **A stream that is never ended is refused by the draft,** as by
  `lives`: it says what a whole life is, and not what a caller who
  stops early may rely on.
- **Whether `lives` itself should become this** is the owner's to
  say. The text without a dictionary is unchanged.

## What a call leaves unread

Added before morning on 2026-12-28, while the owner was away. **No
review has seen it, and the owner has not read it.**

**The gap.** Obligation 24 of `spikes/streamobligations` says that a
call which goes on and leaves input unread has read as far as a byte
that it must write. Both drafts for a dictionary listed it as left
out. So a decoder could meet them and stop short of zlib after a
dictionary: with no room, use nothing of what it was given, where zlib
reads on until it has a byte to write.

**The rule,** the same clause in both drafts. A call after the
dictionary that returns `Z_OK` or `Z_BUF_ERROR` and has not used all it
was given: the next byte of the data is settled by what has been used.
"Settled" is `next_settled_by` of [`DObligations.v`](DObligations.v),
which is `next_settled` of the text without a dictionary with the
streams after the dictionary for its streams: `body_after` for a zlib
stream, `raw_after_dict` for a raw one. Either the byte is the same in
every stream that begins with the bytes used; or in every such stream
a byte follows them and is itself the next byte of the data, which is
how a stream stands in a stored block.

**Tried against zlib first,** in [`after.py`](after.py), by a decoder
that is not zlib's C: Python's, given the dictionary and the bytes
used. See [the trials](#the-trials).

**Proven,** on no axiom:

- **The function meets both drafts with the rule:** `data_rule` of
  [`DMeets.v`](DMeets.v) and `raw_data_rule` of
  [`DRawMeets.v`](DRawMeets.v), and so the theorems that stand on
  them.
- **How.** A call of the function for the data that stops for want of
  room has settled the next byte, as the decoder of Milestone 2
  decodes the dictionary's stored blocks and then the bytes used:
  `settles_on` of [`DAsBlocks.v`](DAsBlocks.v), from what
  `spikes/shortread` proves of obligation 24 with no dictionary. The
  check value of a zlib stream never stops for want of room:
  `wrapped_settles` of [`DExact.v`](DExact.v). And what that decoder
  settles, the drafts' relations settle: `settled_body` and
  `settled_raw`.
- **A run is proven refused, for each kind of stream:** the rest of
  the stream given with no room, and nothing used. After the
  dictionary a stream may stand for the example's data or for none, so
  nothing is settled.
- **Five wrong versions** each stop a proof.

**Limits.**

- **It is one more rule of what is always done, and not a bound.**
  That a caller's loop ends is still not said after a dictionary.
- **The test is of the first byte only,** as the rule is: nothing is
  said of how far past it a call reads. That is open without a
  dictionary too.
- **The second way was met only in stored blocks,** on test. The rule
  does not name stored blocks.
- **Two of the five wrong versions fail for the proof's form** more
  than for its matter: the rule with the condition "has not used all"
  taken away is not proven, but the proof stops at its first step.

## Data kept back in the middle of a stream

Found before morning on 2026-12-28 by a second reader that the
assistant started, with no part in the drafts. The reader is not the
collaborator.

**Decided by the owner on 2026-12-28, on the collaborator's review: a
call that goes on has written the data of the whole blocks it has
used, as far as there was room.** That is rule 25. The review found a
second run that 25 lets by, a stored block with some of its bytes
come, and gave rule 26 for it. Both were drafts in files of their
own until 2026-12-29, when the owner joined them to the texts:
`../streamobligations/InflateStream.v` for a stream with no
dictionary, and the two drafts here for a stream with one,
[`DObligations.v`](DObligations.v) and
[`DRawObligations.v`](DRawObligations.v). The three runs they refuse
are in [`KeptBackRules.v`](KeptBackRules.v).

- **The run below is proven refused by 25,** on no axiom: with no
  dictionary, `the_plain_run_is_refused`; of a zlib stream with a
  dictionary, `the_zlib_run_is_refused`; of a raw one,
  `the_raw_run_is_refused`. And zlib's own answer to it is proven to
  write the block: `zlib's_answer_writes_the_block`.
- **Both rules held of zlib,** tried first: see
  [the trials](#the-trials).
- **The function is proven to meet 25 and 26,** since the night of
  2026-12-28: see
  [the function meets the two rules](#the-function-meets-the-two-rules).
  Before that it was only compared with zlib call by call.
- **Open: the rules are not yet clauses of `dmeets` or `rmeets`.**
  They stand beside them.
- **The plain proof below is of the first call and one empty call
  after it. The two with a dictionary are of any number of empty
  calls.** The review pointed out the difference. One bad first call
  is enough for the decision.

What follows is as it was written before the review.

**The run.** After the dictionary a call is given a stream up to a
sync flush: a block that is not the last, and the empty stored block
that the flush makes. There is room for all the data, and the flush
value is `Z_SYNC_FLUSH`. The decoder uses all the bytes, writes
nothing, and returns `Z_OK`. After that, every call given nothing
returns `Z_BUF_ERROR`, whatever the room and the flush value. zlib
writes the data in the first call.

**Proven,** on no axiom:

- **Both drafts are met by it:** `flushed_data_is_withheld` of
  [`DKeptBack.v`](DKeptBack.v) for a zlib stream, and
  `raw_flushed_data_is_withheld` of [`DKeptBackRaw.v`](DKeptBackRaw.v)
  for a raw one. The proofs are the reader's. The assistant built them
  again, and changed them for the rule on what a call leaves unread,
  which does not refuse the run: the call leaves nothing unread.
- **The function writes the data in that call:** `zlib_writes_it` and
  `raw_zlib_writes_it`.
- **The obligations without a dictionary are met by the same kind of
  run:** `kept_back_meets` of [`KeptBackPlain.v`](KeptBackPlain.v), of
  a zlib stream with no dictionary, the data `aaaaaa` and a sync
  flush. The reader argued this and did not prove it; the proof is the
  assistant's. **So the gap is in the text that the owner has decided,
  and not only in these drafts.** Nothing of `spikes/streamobligations`
  is changed.

**Why it gets by.** Output that waits, 13, is of a stream all of whose
data has been used. Where a call stops, 17, is met by a call that uses
all it was given. What a call leaves unread, 24, is of a call that
leaves input unread. Nothing says that a call which has used whole
blocks writes their data when there is room.

**How it differs from what is recorded.** `StillAdmitted.v` of
`spikes/streamobligations` keeps a run that takes all of a body with no
room, and the open point is how far a call may read ahead with no room.
Here there is room. The manual says that in this implementation
`inflate()` always flushes as much output as possible to the output
buffer.

**A rule that would refuse it, tried against zlib** then:
`held.py` as it was. When the bytes used reach the end of a block
that a flush has put on a byte, the data up to there is written, if
there is room. It held of zlib every time it was tried. **The review
found that trial wrong in two ways, and the rule the wrong shape:**
neither a flush value nor a pattern of bytes says where a block ends.
The rule decided is of whole blocks, and `held.py` is written anew
for it.

**What stands in the way of writing it,** as far as the assistant can
see:

- **The trusted text has no word for it.** It has whole streams, whose
  last block is marked as the last. A rule of blocks that are not the
  last needs a relation for them. `block_body` of
  [`spec/format/Deflate.v`](../../spec/format/Deflate.v) is what it
  would be made of.
- **Two shorter wordings are false of zlib.** Each is shown by a
  stream made by hand and run on zlib:
  [`KeptBackWordings.v`](KeptBackWordings.v) and
  [`wordings.py`](wordings.py).
  - *"The bytes used, with an empty last stored block after them, are
    a whole stream; so its data is written."* Twenty-three bytes stop
    at the head of a last block with codes of its own, and those codes
    read the five bytes of the empty block as 23 bytes of data and an
    end. The 28 bytes are proven a whole stream by the trusted text.
    zlib, having used the 23 with room, has written nothing, and
    rightly: none of the data is in them.
  - *"Whatever the bytes used settle is written."* Fourteen bytes stop
    after a length, where the distance code has one code. The bit that
    follows is forced, so the eighth byte of the data is settled. zlib,
    having used the 14 with room, has written seven: it waits for the
    bit. Of the 256 bytes that can follow, zlib refuses 128 at once and
    writes the settled byte after the other 128. That the byte is
    settled is on that test, and is not proven.
  - A rule of blocks that are whole is refused by neither.
- **The function was not proven to meet it,** when this was written.
  It was tested to: the trial compares what each call writes with
  zlib's.

### The function meets the two rules

**Added in the night of 2026-12-28, on the branch
`milestone-4-delivers`, while the owner was away. The collaborator
reviewed it on 2026-12-29,** and found no premise in it that assumes
what is to be shown.

**The statements.** [`DDelivers.v`](DDelivers.v):

```
Theorem the_function_delivers t s :
  druns (dstart S.Zlib_wrapped) t s -> ddelivers t.

Theorem the_function_delivers_raw t s :
  druns (dstart S.Raw) t s -> rdelivers t.

Theorem the_function_is_obliged t s :
  druns (dstart S.Zlib_wrapped) t s -> dobliged t.

Theorem the_raw_function_is_obliged t s :
  druns (dstart S.Raw) t s -> robliged t.
```

**The last two are of 2026-12-29.** `dobliged` is the draft for a zlib
stream whole: `dmeets` and `ddelivers`. `robliged` is the draft for a
raw stream whole: `rmeets` and `rdelivers`. The owner decided that
day, on the seventh review, that 25 and 26 are joined to both drafts.
**From 2026-12-30 each has a
third part,** `drefuses` and `rrefuses`, kept by the owner's decision
on the eighth review: see
[a first block of the reserved type, after a dictionary](#a-first-block-of-the-reserved-type-after-a-dictionary).

- `druns` is anything done to a stream from its start: calls of
  `inflate` and of `inflateSetDictionary`, in any order.
- `ddelivers` and `rdelivers` are the two rules as
  [`DObligations.v`](DObligations.v) and
  [`DRawObligations.v`](DRawObligations.v) say them where a stream
  with a dictionary stands. Until 2026-12-29 they were in
  `KeptBackRules.v`.
- Before a dictionary is taken, the calls are a run of the function
  with no dictionary, and the rules are those of
  `../streamobligations/InflateStream.v`. That part is
  `run_delivers` of [`../wholecall`](../wholecall/README.md).

**The drafts were changed for it, in one way.** `ddelivers` and
`rdelivers` now say what they say of a thing done if it and the
things done before it were given bytes. `dmeets` and `rmeets` have
said so from the start, and the two rules had left it out. Without
it the rules ask something of a decoder that was handed numbers that
are not bytes.

**How it is proven.** A dictionary is stored blocks, to the function:
[a dictionary as stored blocks](#a-dictionary-as-stored-blocks). So
after a dictionary the function stands where the function with no
dictionary stands after reading those blocks, and
`../wholecall`'s invariant, `seen`, holds there of the blocks and the
bytes used since (`seen_after`). The proof with no dictionary then
says: the function keeps back nothing of the whole blocks in *the
dictionary's blocks and the bytes used*. What is left is that whole
blocks in the bytes used are whole blocks after the dictionary's
(`through_front`, `stored_front`), and that the data of the
dictionary's blocks is the dictionary (`both_after`).

**What this does not show.**

- **Nothing of a raw stream given a dictionary at another time than
  its start.** The rules do not speak of it, by the owner's decision.
- **Nothing between a header that asks for a dictionary and the
  dictionary.** Nothing is written there.
- **The drafts are drafts.** The rules are beside `dmeets` and
  `rmeets`, and with them in `dobliged` and `robliged`. The owner has
  not read them.
- **That zlib does this is on test only:** `held.py`.

**A third wording that is false of zlib** was found by the proof with
no dictionary: that every byte after the first two of a zlib stream is
Deflate data. After a header that asks for a dictionary the next four
are the identifier, and three of those can be a whole block. It was
the wording of rule 25 as first written, in `Delivered.v` of
`../streamobligations`, which is now part of `InflateStream.v` there. `wordings.py` now makes
that run of zlib too, and
[`../streamobligations`](../streamobligations/README.md#the-rule-that-was-false-of-zlib)
has the account and the proofs.

**The reader believed two more things and did not prove them. The
review proved both,** and both are dealt with: the first by a proof
of the function and guards in the program that runs zlib, since the
drafts cannot say it; the second by the rule that the window is
granted once at most.

- **`Gave` records no output and no counters.** So no run can refuse
  an `inflateSetDictionary` that writes to the output or changes
  `adler`. The manual says that it does not perform any decompression.
- **After a dictionary in the middle of a raw stream,** where the raw
  draft promises nothing, the draft for the life of a stream can ask
  for the window to be given back more than once. That follows from
  "once at most" not being a rule of the drafts, which is recorded
  [above](#the-life-of-a-stream-with-a-dictionary).

**What the reader tried and did not break,** by reading, with no
proof compiled: each clause of the two drafts against the obligation
it says again; the phases, with a second dictionary, a dead stream and
a stream that is over; the calls handed to the text without a
dictionary; the counters; `DLife.v`; and the draft relations against
what zlib's window holds.

**No wrong version is made for these three files.** They prove that
runs are permitted, and the audit prints each result.

## A first block of the reserved type, after a dictionary

**Worked out in scratch in the night of 2026-12-29 to 2026-12-30,
while the owner was away, and put on the branch `dictionary-reserved`
on 2026-12-30. The collaborator's eighth review read it that day. The
owner took its recommendations, and has not read the two statements.**

**What the review found, and what was done.**

- **The rule is kept, as the third part of each draft.**
- **The trial's rule made wrong about memory could be met by no
  answer.** It asked for no request and for one request at once. So
  that it broke showed nothing. Now it asks for one request where the
  rule asks for none. An answer made wrong the same way is added: the
  rule refuses it in every script, and that wrong rule takes it in
  every script.
- **A row cut short was taken, and so was a row with a stray byte of
  data.** A call missing from the end of a row was passed over, and
  the data was not looked at. Now every row is first checked to be the
  trial's: one answer to each call, the data as long as the calls say
  they wrote, one dictionary and it taken, a zlib stream asking for it
  at its sixth byte, and the rule speaking exactly once. A row that is
  not is reported as such and stops the run, apart from a rule that
  fails. Every row is spoiled in four ways, and each is reported.
- **No script gave a call with no input between the dictionary and
  the data, and a zlib stream was given whole after its dictionary
  whatever the cut.** Now the data after the dictionary is given as
  the cut says, and each script is run a second time with two such
  calls. The review ran 768 scripts of its own with them, on zlib and
  on the function, and they agreed.
- **The function is now run on the trial's scripts too,** those with
  a window of 15 bits, the one window it has with a dictionary, and
  each of its rows has to be zlib's.

**Why.** Obligation 27 of
[`InflateStream.v`](../streamobligations/InflateStream.v) says that a
first block of the reserved type is refused at once. The owner took it
on 2026-12-29, on the seventh review, for a stream with no dictionary.
The record of that review listed the same rule after a dictionary as
not done. Without it, the two drafts allow a decoder that takes its
dictionary and then makes up output before it refuses such a block.

**The rule.** Of a stream that has taken its dictionary and has used
none of the Deflate data: the call of `inflate` that is given a first
byte of the reserved type returns `Z_DATA_ERROR`, has used that byte
and no more, has written nothing, and asks for no memory. And nothing
was written since the dictionary.

- **A zlib stream:** `drefuses` of [`DObligations.v`](DObligations.v).
  It is said of the first call after the dictionary is taken, and of
  each call after one that was given nothing.
- **A raw stream:** `rrefuses` of
  [`DRawObligations.v`](DRawObligations.v). It is said after the
  dictionary given at the start.
- **Before any dictionary is taken** both say obligation 27 itself of
  the calls, as the rest of each draft says the other obligations.
- **`dobliged` and `robliged` have it as a third part.** That was done
  without asking, as 27 was joined to `obliged`. **Kept, by the
  owner's decision of 2026-12-30 on the eighth review.**

**Tried against zlib first.** [`reserved.py`](reserved.py), on
`dictcalls` over pristine zlib 1.4 with the two checkers:

| What | Result |
|---|---|
| Scripts | 47,988: 23,994, and each again with two calls that give no input between the dictionary and the data |
| Kinds | A zlib stream with a header that names a dictionary; a raw stream with a dictionary before the first call |
| Each with | Every window from 8 to 15 bits; four dictionaries from 1 byte to 40,000; six reserved bytes; 0, 1 or 5 bytes after; the stream whole, a byte at a time, and cut in two at every place; three flush values; room 0, 1 and 64 |
| Every row | Is the trial's: one answer to each call, the data as long as was written, the dictionary taken, and for a zlib stream asked for at the sixth byte |
| The rule | Spoke once in each script, and held in each |
| The function | Answers each of the 5,580 scripts with a window of 15 bits as zlib does |
| Three rules made wrong | Each is broken: said before the dictionary is taken, in 27,036 scripts; one byte more, in all 47,988; one request for memory expected, in all 47,988 |
| Four answers of zlib's made wrong | Each is refused in all 47,988 scripts: `Z_OK` returned, a byte more used, a byte written, memory asked for. The last is taken by the rule made wrong about memory, in all |
| Four ways of spoiling a row | Each is reported in all 47,988: a call dropped from the end, a stray byte of data, the dictionary refused, an answer twice |

**Proven, on no axiom.** [`DReserved.v`](DReserved.v):

```
Theorem the_function_refuses t s :
  druns (dstart S.Zlib_wrapped) t s -> drefuses t.

Theorem the_function_refuses_raw t s :
  druns (dstart S.Raw) t s -> rrefuses t.
```

- **How.** The proof for a stream with no dictionary,
  [`Reserved.v`](../wholecall/Reserved.v), is about the function for
  the data at its start. Its four lemmas are said again with a
  dictionary before the data: given nothing the function waits there;
  given a byte of the reserved type it refuses, having taken that
  byte; given any other byte it takes it. So calls that took nothing
  left it at that start.
- **`the_function_is_obliged` and `the_raw_function_is_obliged`** of
  [`DDelivers.v`](DDelivers.v) now have the third part.

**Nine wrong versions stop a proof.** Seven change the rule: two bytes
used; `Z_OK` returned; memory asked for; the rule said of every call
in the data; said at the request, before the dictionary is taken; and
for a raw stream, said of every call in the data, and said where the
stream is free. Two change the proof's own lemmas.

- **[`wrong.py`](wrong.py) was changed for them.** A version may now
  name the files between the changed one and the proof. Each of those
  has to compile first. The seven changes to the rule need it: the
  rule is in one file and the proof three files later.

**Limits.**

- **Only the reserved type.** As obligation 27: a stored block with
  wrong lengths, or a table that is wrong, is not covered.
- **Only before any data is used.** A reserved block later in the data
  is refused by the function, and the drafts say only that a refusal
  is of a wrong stream.
- **A raw stream given a dictionary at another time than its start**
  is free, `RFree` in the draft. Of such a stream the draft says the
  bounds, the counters and the memory, and no more. Rule 27 is not
  said there.
- **The trial's streams are short.** The byte of the reserved type has
  at most five bytes after it.
- **Not proven of zlib's C.** As all of this spike: the function is
  the model, and zlib is tested against the rule.

## A caller's loop with a dictionary

**Added in the early hours of 2026-12-29, on the branch
`milestone-4-delivers`, while the owner was away. The collaborator
reviewed it that day, kept the caller, and tightened its bound.**

**The question.** Both drafts list "that a caller's loop ends" under
what they do not say, and the review of 2026-12-28 listed a bound on
a caller's loop after a dictionary as not done. Is what the drafts
say enough for it, as the text without a dictionary was shown to be
in `../streamobligations/InflateLoop.v`? And does the loop end as a
program over the function, as `../wholecall/WholeLoop.v` shows
without a dictionary?

**The answer: yes to both, and no clause had to be added to a
draft.** For a stream the drafts as they stand are enough. For other
input they give no bound, since they bound nothing that is written;
the function has one.

**The caller.** For a zlib stream it calls `inflate` until a call
returns other than `Z_OK`. If that call asked for a dictionary, it
gives the dictionary, and is granted the window. Then it calls
`inflate` on the rest of the input until a call returns other than
`Z_OK`. For a raw stream it gives the dictionary before the first
call. Each loop is that of `InflateLoop.follows`: input from where the
calls before left off, some while any is left, room for a byte, and
no `Z_FINISH`.

**From the drafts alone,** [`DLoop.v`](DLoop.v), with no decoder in
it. The input begins with a stream of `N` bytes, which with the
dictionary stands for `M` bytes of data, and anything may follow it:

- **The request,** `asks_at_the_sixth`. The first loop of a zlib
  stream stops within six calls, at a call that returns `Z_NEED_DICT`
  with the dictionary's identifier in `adler`, the six bytes of the
  header used, and nothing written. This is from the text without a
  dictionary, by `../streamobligations/Headers.v`.
- **A zlib stream,** `loop_with_dictionary`. The dictionary is taken
  with `Z_OK`, and the window is asked for. The second loop makes at
  most `N - 6 + M + 1` calls. When it stops it has returned
  `Z_STREAM_END`, written exactly the data, and used exactly the rest
  of the stream. So `N + M + 1` calls of `inflate` in all, as without
  a dictionary.
- **A raw stream,** `raw_loop_with_dictionary`. The same, in at most
  `N + M + 1` calls.

**One argument serves both drafts.** `common` is ten things that both
drafts say of a call after a dictionary: the return values; no more
used than given; what is written begins the data; the end is an end;
a refusal is only of a wrong stream; no byte is used past the end; a
call that goes on does something; where a call stops; a whole stream
comes to its end; and output that waits is written. `loop_calls` and
`loop_ends` are proven from those ten, of any relation for a stream
that allows one stream at most at the start of some bytes. **So what
a loop needs of a draft is on one page, and rules 25 and 26 are not
among it.**

**Of the function,** [`DCaller.v`](DCaller.v). The loop is a program,
`dcaller` for a zlib stream and `rcaller` for a raw one. Its answer
tells apart a stop, a count of calls that ran out, and a call that
answered nothing, as `caller` of `../wholecall/WholeLoop.v` does.

```
Theorem dcaller_never_fails cuts cuts2 inp dict allowed :
  all_bytes inp -> all_bytes dict ->
  dcaller cuts cuts2 inp dict allowed <> No_answer.

Theorem dcaller_stops cuts cuts2 inp dict allowed :
  all_bytes inp -> all_bytes dict ->
  1033 * length inp < allowed ->
  exists es1 g, dcaller cuts cuts2 inp dict allowed = Ended es1 g.
```

- **No call answers nothing,** whatever the input and the dictionary:
  `dcaller_never_fails`, `rcaller_never_fails`.
- **The caller stops on any finite input,** each loop allowed more
  than `1033 * n` calls of `inflate` for `n` bytes: `dcaller_stops`,
  `rcaller_stops`. For input that is no stream this is what the
  drafts cannot give. The calls of `inflateSetDictionary` are not
  counted: the count is of `inflate` alone, here and in `N + M + 1`
  below. Until 2026-12-29 the allowance was `1033 * n + 1031`.
- **On a stream it ends with the data:** allowed more than
  `N + M + 1` calls, the caller's answer is the request, the
  dictionary taken with `Z_OK`, and a loop that stops with
  `Z_STREAM_END`, exactly the data written and exactly the stream
  used, in at most `N + M + 1` calls of `inflate`:
  `dcaller_of_stream`, `rcaller_of_stream`.
- **The same end however it is cut:** two such callers of the same
  stream, cut differently, end with the same return values, the same
  data and the same bytes used: `same_end_with_dictionary`,
  `raw_same_end_with_dictionary`.

**What is written after a dictionary is bounded as without one,**
[`DExpands.v`](DExpands.v). Without a dictionary the function writes
no more than 1,032 bytes for each byte it uses. After one it is
proven to write no more than 1,032 for each byte used since.
**Until 2026-12-29 the bound had 1,031 more in it, which was the
proof's:** the count that `../wholecall/WholeExpands.v` kept started
at the dictionary's length made up to a multiple of 1,032. The
seventh review proved the bound without it, by carrying the
dictionary's length apart, and said to make that the shared
invariant: it is `within_from` of `WholeExpands.v`, with nothing
there before for a stream with no dictionary. The proofs here are the
review's. **A loop that uses up its allowance returned only `Z_OK`,**
so every call of it did something, and no call more need be allowed
for a last answer: `calls_that_went_on`, the review's too. **It is a
bound that is enough, of the function.** It is not said to be the
least, and it says nothing of the C.

**On zlib,** [`loop.py`](loop.py). The same loop is run on pristine
zlib, built with the checkers, and on the function written out from
Rocq. The streams are zlib streams and raw ones, with dictionaries of
1 byte to 40,000 and data of none to 6,000, stored and at two levels,
each alone and with three bytes after it. Each is cut five ways: all
at once, a byte at a time, room for one byte, a byte and room for
one, and pieces at random. The longest loops are left out, since the
function written out from Rocq takes long over thousands of calls: a
byte at a time where the stream is over 3,000 bytes, room for one
byte where the data is, and a byte and room for one where the two
together are over 4,000. Checked of every loop: the request; that
the dictionary is taken and the window asked for; that a call that
returned `Z_OK` used a byte or wrote one; that the loop stops with
`Z_STREAM_END`; the data; that the bytes used are the stream's and
none after it; the bound of `N + M + 1` calls; and that the function
answers every call as zlib does.

- **Every rule held:** in 564 loops of 120 streams, 164,386
  calls of `inflate`, on every stream; and in 356 loops of
  72 streams, 85,412 calls, at every build.
- **The function has to answer every script, once, in order.** Until
  2026-12-29 it did not: the trial passed with a function that read
  its input and printed nothing, having compared nothing. The seventh
  review found that. Now each batch must give one row for each
  script, in order and under its name, in the search for the call
  that asks as well as in the loop; and the count of comparisons has
  to be the count of scripts. **Five ways of spoiling the function's
  rows each fail the trial:** none at all, the last one missing, one
  too many, two exchanged, and one under another's name.
- **Five rules made wrong each break the check:** a call that goes on
  must use a byte; it must write one; the request comes after the two
  bytes of the header; the calls are no more than the stream's bytes;
  and the dictionary's bytes count as used.
- **Seven answers of zlib made wrong are each refused:** an idle call
  put in; the last call made `Z_BUF_ERROR`; a byte of the data
  changed; a byte more used at the end; the request a byte late; the
  dictionary refused; and calls put in until the bound is passed.
- **The scripts are static,** so a zlib stream is run twice: once to
  find the call that asks, and once with the dictionary given after
  it.

**Ten wrong versions of the three files each fail in a named
proof:** see [wrong versions](#wrong-versions).

**Limits.**

- **One caller.** It has the dictionary in hand, gives it when it is
  asked for or at the start of a raw stream, and is granted the
  window. A caller that is refused the window, gives a wrong
  dictionary, or gives one at another time is not here.
- **One loop.** It is the loop of `follows`: no `Z_FINISH`, room for a
  byte at every call, and all the input in hand. A caller that waits
  for input to arrive is not here.
- **For input that is no stream, the drafts give no bound.** The
  bound is of the function.
- **Nothing here is about zlib's C.** On zlib the loop is tested, on
  the streams listed.
- **The drafts are drafts.** The owner has not read them. The
  seventh review read these files, and kept the caller.

## The trials

**The rules for a call after a dictionary, against zlib.**
[`after.py`](after.py), added 2026-12-28 for the stronger draft, then
for the raw one, then for the counters and for what is always done. It
uses the scripts' form and the program of
`rules.py`. Of a zlib stream first:

- **The streams:** zlib streams with a dictionary from the compressor,
  at each window it makes, 512 bytes to 32K. Dictionaries of 3 and 300
  bytes and one longer than the window; data of 0, 1, 60 and 3,000
  bytes. Each as it is; with one byte after it; with fifty; with
  itself after it; and with its check wrong, in the last byte and in
  the first.
- **`inflateInit2` is given** the stream's window, 32K, and 0 for "the
  header's".
- **The ways of calling:** whole; with room for exactly the data, with
  `Z_NO_FLUSH`, `Z_SYNC_FLUSH` and `Z_FINISH`; `Z_FINISH` with a byte
  too little of room; a byte at a time; room for one byte; no room,
  then room; a byte of room and then none, again and again; room for
  three bytes; random pieces, rooms and flush values. Then, when the
  stream is over, a call of `inflate`, a dictionary, and two more
  calls.
- **Every rule held:** 18,994 scripts of a zlib stream, with those for
  the counters. Among the calls, 6,985 were given the rest of a
  stream with other bytes after it, and 287,011 were made after the
  stream was over.
- **What is always done:** a wrong check in hand with room for the
  data was refused, 4,926 times; a check cut short was waited for
  with all the data written, 3,202 times; and output that waited was
  written when there was room, 207 times, 70 of them with `Z_FINISH`.
- **The counters, at every call:** at a request, 23,216 times;
  after the dictionary, 451,129 times; of a dead stream, 4,222
  times.
- **Eight rules made wrong each break the check:** a call stops only
  when it has used all it was given, 71,000 times; the call
  that ends a stream uses what follows it,
  7,382 times; a stream with a wrong check
  ends, 4,926 times; the header is not counted,
  478,567 times; `adler` counts the dictionary,
  451,129 times; a check that is cut short is
  refused, 3,202 times; a wrong check is
  refused whatever the room, 11,465 times;
  and output is written with no room, 48 times.
- **Not here:** a window of 256 bytes, which the compressor does not
  make; and memory refused, beyond the counters of a dead stream.

Of a raw stream given one dictionary before the first call:

- **The streams:** raw streams from the compressor at the same
  windows, at three levels of compression, one of them stored blocks.
  Dictionaries of 0, 3 and 300 bytes and one longer than the window;
  data of 0, 1, 60 and 3,000 bytes. Each as it is; with one byte after
  it; with fifty; with itself after it; and cut short by a block of
  the kind that there is not.
- **`inflateInit2` is given** the stream's window, and 32K.
- **The ways of calling** are those above. Then three more calls when
  the stream is over. And once for each stream, the window refused
  when the dictionary is given.
- **Every rule held:** 31,356 scripts. Among the calls, 18,059
  were given the rest of a stream with other bytes
  after it; 6,204 streams were refused at the wrong block with all the
  data before it written; and 589,494 calls were made after the stream
  was over.
- **What is always done, and the counters:** output that waited was
  written when there was room, 364 times, 70 of them with `Z_FINISH`;
  the counters were right
  at 823,371 calls, and of a dead stream at 1,008.
- **Five rules made wrong each break the check:** a call stops only
  when it has used all it was given, 158,048 times; the
  call that ends a stream uses what follows it,
  18,608 times; the dictionary at the
  start asks for no memory, 31,020 times; the
  dictionary is counted, 615,450 times; and
  output is written with no room, 124 times.
- **In all,** 50,350 scripts of both kinds and 1,374,401 calls of
  zlib.
- **Corrected on 2026-12-28, after the review changed zlib's answers
  in ways that passed.**
  - Every thing done must have its answer, of its kind, and the data
    must be as long as the calls say they wrote.
  - What a dictionary given returns, and whether it asks for memory,
    is worked out from where the stream stands and what the allocator
    answers, before the answer is looked at: 37,988 times of a zlib
    stream.
  - A dictionary given leaves `adler` as it was: 37,988 times of a
    zlib stream, and 31,020 of a raw one, where it is nought.
  - The program that runs zlib fails if `inflateSetDictionary` moves
    either pointer, changes a count or `adler`, or writes into the
    guarded buffers it is given.
- **Not here:** a window of 256 bytes; and a dictionary given at any
  other time, of which the draft promises nothing. `rules.py` has
  those.

**What a call leaves unread,** obligation 24, in `after.py` since
2026-12-28.

- **How it is tried.** At each call after the dictionary that returns
  `Z_OK` or `Z_BUF_ERROR` with input unread, Python's decoder is given
  the dictionary and the bytes used so far. Either it writes at least
  a byte more than zlib has written, and that byte is the data's; or
  it writes just what zlib has, and whatever byte is put next, of
  all 256, it writes that byte next. **Until 2026-12-28 three bytes
  were tried, and a stream with a wrong check was counted as a pass
  without a look.** The data is now compared with what is known up to
  the changed check: 23,648 of the 71,000 below are in a stream that
  is refused later.
- **Streams of stored blocks were added for it,** for a zlib stream:
  3,024 scripts and 332,187 calls, counted apart. Every
  other rule of a zlib stream was run on them too, and held.
- **It held.** Of a zlib stream: the bytes used alone gave the next
  byte 71,000 times, and the stream stood in a stored block
  43,480 times. Of a raw stream: 113,978 and 44,070.
- **Two rules made wrong each break the check:** the byte is settled
  a byte of input earlier, 114,480 times; and nothing waits to be
  written, so every such call is in a stored block, 113,978 times.
- **Not here:** a stream that is wrong before the unread input, of
  which the rule says nothing. None was met.

**Rules 25 and 26, and 13 with every flush value:**
[`held.py`](held.py), written anew on 2026-12-28 for
[data kept back](#data-kept-back-in-the-middle-of-a-stream). The
trial it replaces was of a rule of flushes; the review found that it
began two bytes early on a zlib stream with no dictionary, at 1,890
of 15,120 boundaries, and that it took a stream that ended early.

- **The streams:** zlib streams and raw ones, with a dictionary and
  without, at three windows and three levels of compression, one of
  them stored blocks, with fixed codes and without. A compressor's
  flush ends a block: sync and full flushes on a byte, partial
  flushes and `Z_BLOCK` in the middle of one. Some end in a run, so
  that data waits when all the bytes are used. Some have a block that
  is no block after whole ones. Three are written by hand: the
  review's two, and a stream cut short.
- **Where the blocks end is worked out by a decoder written for the
  trial.** It is checked on every stream: its data has to be the data
  that was compressed, 33,449 times, or the data before the bad
  block, 3,360.
- **36,812 scripts and 2,541,487 calls of zlib** after the header and
  the dictionary.
- **25 held at each of 841,669 checks:** at a call that went on, the
  data of the whole blocks in the bytes used was written, or the call
  filled its room. The room was filled first 20,214 times. The last
  block ended inside the last byte used 29,260 times. One whole block
  was in hand 65,661 times, two 180,886, three or more 595,122.
- **26 held at each of 705,212 checks:** the bytes used of a stored
  block that is not whole were written, or the call filled its room.
- **13 held with each flush value:** 4,853 times with `Z_FINISH`,
  4,865 with `Z_NO_FLUSH` and 4,863 with `Z_SYNC_FLUSH`.
- **And more than those:** with room to spare, what was written was
  what one call of Python's decoder writes of the bytes used,
  1,145,409 times. That decoder is zlib's C called another way, so
  this says that what zlib writes does not depend on how the calls
  are cut, and not that it is right.
- **The shape of every answer is checked first:** each call has its
  answer, of its kind; the answers are the script's; what is written
  is what the calls say; and the last call, given everything, ends
  the stream or meets the bad block.
- **Four rules made wrong each break the check:** the blocks taken to
  go one further, 1,033,238 times; a byte more of a stored block,
  381,063 times; `Z_FINISH` taken to write all that waits,
  3,416 times; and the bytes taken a byte earlier, 8,489 times.
- **Not here:** a window other than 512 bytes, 4K and 32K; and the
  function, which is compared with zlib in the trial below.

**A raw stream after a dictionary at another time than the start:**
[`free.py`](free.py), added 2026-12-28.

- **The scripts:** raw streams given a dictionary after the first
  call, after the dictionary of the start, after the end, and after
  memory was refused at the start, with later requests granted or
  refused. 2,880 scripts and 34,872 calls of zlib.
- **Every rule held.** A call of a free stream asked for no memory,
  returned one of the four codes, kept its bounds, and counted what
  it used and wrote: 11,122 times each. After memory was refused,
  every call returned `Z_MEM_ERROR` and moved nothing: 5,561 times.
  A dictionary given to a free stream that was not refused memory
  asked for none and returned `Z_OK`: 4,020 times. After memory was
  refused at the start a dictionary asked again: 493 times. The
  window was granted once at most in each of the 2,880.
- **Four rules made wrong each break the check:** a dictionary brings
  a refused stream back, 5,009 times; the dictionary is counted,
  4,910 times; a second window, 2,841 times; and a free call asks for
  memory, 11,122 times.

**A first block of the reserved type after a dictionary:**
[`reserved.py`](reserved.py), since 2026-12-30, on zlib and on the
function. Its scripts and what it found are under
[that section](#a-first-block-of-the-reserved-type-after-a-dictionary).
It is run in twelve ways: as it is, with each of three rules made
wrong, with each of four answers made wrong, and with every row
spoiled in each of four ways.

**The trials tried on wrong answers:** [`probes.py`](probes.py),
added 2026-12-28. It takes zlib's own answers, changes one thing, and
requires the trial that reads them to refuse. Eleven: the review's
six, which passed before, and five more.

- `held.py`: `Z_STREAM_END` at the first flush; nothing written at
  the first flush, with room; a stored block half used and nothing
  written; data that waits not written, with `Z_FINISH` and room.
- `after.py`: `adler` changed by a dictionary that is taken; a byte
  of output more than the calls wrote; memory asked for after the
  window was refused; `Z_DATA_ERROR` where the refused window gives
  `Z_MEM_ERROR`.
- `life.py`: a call of `inflate` left out; a second window granted,
  to a second dictionary.
- `free.py`: a second window asked for, after output.

**What `inflateEnd` gives back:** [`life.py`](life.py), added
2026-12-28 for [`DLife.v`](DLife.v).

- **The scripts:** those of `rules.py` and `after.py`; streams with no
  dictionary, so that `inflate` asks for the window; each again cut off
  after some of its calls; each again with the second request for
  memory refused, and one in four with the third. 164,228 scripts and
  4,128,614 calls of zlib.
- **Every rule held.** `inflateEnd` returned `Z_OK`, asked for no
  memory, and gave back the state once and the window once if it was
  granted and not otherwise; nothing was given back before it, and
  nothing granted was left after it. The window was granted to
  `inflateSetDictionary` in 105,432 scripts and to `inflate` in
  384; a request for it was refused in 54,798.
- **Also so on test:** no call asked for memory more than once; the
  window was granted once at most in a life, which is a rule of the
  draft since 2026-12-28; and the window was given back before the
  state, 105,816 times of 105,816, which the draft does not say.
- **Since 2026-12-28 every thing done must have its answer, of its
  kind, before anything is counted.** The review left a call's answer
  out, and the trial had passed.
- **Three rules made wrong each break the check:** only a window
  granted to `inflate` is given back, which is `lives` read of these
  calls, 105,432 times; the window is kept, 105,816 times; the
  state is given back first, 105,816 times.
- **Not here:** `inflateInit2` refused, where there is no stream to
  end; and a stream ended twice.

**The rules against zlib.** [`rules.py`](rules.py) makes the scripts,
runs them on pristine zlib built with the address and
undefined-behaviour checkers ([`dictcalls.c`](dictcalls.c)), and checks
every rule. The allocator can refuse a chosen request.

- **The streams:** pairs of a dictionary and data, made with the zlib
  of the toolchain's Python as the compressor. Dictionaries of 1, 5,
  30, 300, 5,000, 32,768 and 40,000 bytes; data of 0, 1, 60, 3,000 and
  70,000 bytes, much of it pieces of the dictionary; two levels of
  compression. Each as a zlib stream and as a raw stream. Also streams
  whose identifier was changed to that of half the dictionary, an
  identifier of 1 with a dictionary of no bytes, and streams written by
  hand.
- **The ways of calling after the dictionary:** whole; a byte at a
  time; room for one byte; random pieces and rooms with `Z_NO_FLUSH`
  and `Z_SYNC_FLUSH`; `Z_FINISH`.
- **Every window.** Those are at 32K. More are at each window that
  `inflateInit2` takes, 256 bytes to 32K, as a raw stream and as a zlib
  stream; with the window taken from the header; and with 32K asked
  for and a smaller window named in the header. Dictionaries one byte
  shorter than the window, of its size, and longer. And by hand at each
  window: a copy from exactly the window's size back reaches the
  dictionary, and from one byte further is refused.
- **The data a stream should give is Python's zlib's,** given the
  history the rules say. For the streams written by hand it is written
  in the script.
- **On every script:** 5,132 scripts, 3,125,566
  calls of zlib, every rule held. In the spike's own build, without
  the longest data and dictionaries: 3,028 scripts,
  135,665 calls.
- **The check can fail.** Four rules are made wrong, one at a time,
  and each has to break it: the dictionary counted in `adler`
  (362,241 times); only the last
  dictionary kept (12 times); a
  wrong dictionary taken as final
  (639,920 times); and the window taken to
  be the header's when a wider one was asked for
  (7 times).

| Rule, as the check names it | Checked at |
|---|---|
| D0 zlib: a request comes with six bytes used in all, by the calls and by total_in, and adler the identifier | 3,220 |
| D0 zlib: without a dictionary taken, inflate asks again and does nothing | 560 |
| D1 zlib: not at a request: Z_STREAM_ERROR, no request for memory | 1,740 |
| D2 zlib: a dictionary with another Adler-32: Z_DATA_ERROR, no request | 1,260 |
| D3 raw: it asks for the window if it is not made, and only then | 1,411 |
| D3 raw: the dictionary is taken: Z_OK | 1,411 |
| D3 zlib: adler is still the identifier after it is taken | 3,322 |
| D3 zlib: it asks for the window if it is not made, and only then | 3,322 |
| D3 zlib: the dictionary is taken: Z_OK | 3,322 |
| D4 zlib: adler is the Adler-32 of the data written, the dictionary not in it | 362,599 |
| D4 zlib: after the dictionary is taken, inflate goes on: it does not return Z_NEED_DICT | 362,599 |
| D4 zlib: and makes no request for memory | 362,599 |
| D4 zlib: total_in counts the stream's bytes | 362,599 |
| D4 zlib: total_out counts the data and not the dictionary | 362,599 |
| D5 after memory was refused there, every call of inflate returns Z_MEM_ERROR and does nothing | 1,530 |
| D5 memory refused while the dictionary is taken: Z_MEM_ERROR, one request | 410 |
| D6 raw: by hand, a copy from further back than the window's size is refused: Z_DATA_ERROR, nothing written | 14 |
| D6 raw: by hand, a copy from within the window's size reaches the dictionary, and the stream ends | 16 |
| D6 raw: the data is what the stream gives with the dictionaries taken as history, and the stream ends | 1,032 |
| D6 raw: with that history Python refuses the stream, and zlib returns Z_DATA_ERROR | 72 |
| D6 zlib: by hand, a copy from further back than the window's size is refused: Z_DATA_ERROR, nothing written | 28 |
| D6 zlib: by hand, a copy from within the window's size reaches the dictionary, and the stream ends | 39 |
| D6 zlib: the check at the end is of the data alone | 2,825 |
| D6 zlib: the data is what the stream gives with the dictionaries taken as history, and the stream ends | 2,825 |
| D6 zlib: with that history Python refuses the stream, and zlib returns Z_DATA_ERROR | 58 |
| D7 zlib: a call of inflateSetDictionary that is refused changes nothing: every call of inflate answers as without it | 1,330 |
| D8 raw: a dictionary set after data was written: the data is as if the dictionary had been written and not given | 8 |
| after Z_DATA_ERROR, every call of inflate returns Z_DATA_ERROR and does nothing, a dictionary taken or not | 227,997 |
| after Z_STREAM_END, every call of inflate returns Z_STREAM_END and does nothing | 2,307,951 |
| every call has its answer, of its own kind | 5,132 |

**The function against zlib.** [`dtrial.py`](dtrial.py) runs each
script on zlib and on the function written out from Rocq
([`ExtractD.v`](ExtractD.v), [`driverd.ml`](driverd.ml)), and compares
what every call gives: the return value, the bytes used and written,
whether memory was asked for, the two counters and `adler`; and the
data.

- **The scripts** are those of `rules.py`, and 4,000 made here in
  which dictionaries are given at any time, right ones and others,
  between calls cut at random, to raw streams and zlib streams, some
  with a bit of the stream changed, some with a request for memory
  refused. Nothing is expected of those but that zlib and the function
  answer alike. And scripts written by hand: copies from further back
  than there is data, with and without room; streams that decode only
  if the dictionary is given twice; the twelve runs kept in
  `DRules.v`; and the zlib stream kept in `DAnswers.v`.
- **On every script but the heaviest:** 7,639 scripts,
  428,397 calls compared, none different. In the spike's own
  build, on one script in eight of those made and every one written by
  hand: 846 scripts, 30,697 calls.
- **What "the same" is, since the review of 2026-12-27.** Each side's
  output is checked to be whole and for the script asked. Every answer
  is compared up to the end, or up to the first call where zlib's
  state says data waits at a raw stream's dictionary. The function
  must answer nothing there and nowhere else, and must have no answer
  after it. The data written before that call is compared as well.
  Before the review a script was passed if the function stopped
  anywhere, and the data of a script that stopped was not compared.
- **The comparison is tried on itself.** It is given zlib's own output
  with one thing changed, 10 ways, and has to refuse each.
  The check of the rules is tried the same way, 8 ways.
- **zlib's state is read by the trial's own program,** which includes
  zlib's private headers to see whether the mode is `LIT` or `MATCH`
  before a raw stream's dictionary. zlib is not changed.
- **416 scripts are left out of the function's run,** of
  8,055: those with many calls on long data. The function as
  written out from Rocq works out the Adler-32 of all the data again at
  each call, and those scripts would take hours. The long data and the
  long dictionaries are run where the calls are few. zlib is run on
  every script, in the check of the rules.

| | On every script |
|---|---|
| Scripts made, in all | 8,055 |
| Left out of the function's run, above the limit of weight | 416 |
| Compared whole | 7,515 |
| Compared up to a call where the function answers nothing | 124 |
| of those, with data written before it, which is compared | 122 |
| Calls compared | 428,397 |
| Calls not compared, at and after such a call | 2,197 |
| Bytes of data compared before such a call | 27,309 |
| Scripts of a zlib stream | 4,098 |
| Scripts of a raw stream | 3,541 |
| Scripts where a refusal of memory was set | 1,593 |
| Scripts where zlib returned `Z_MEM_ERROR` | 874 |
| Calls of `inflate` compared | 413,765 |
| Calls of `inflateSetDictionary` compared | 14,632 |
| `inflateSetDictionary` returned `Z_OK` | 8,716 |
| `inflateSetDictionary` returned `Z_STREAM_ERROR` | 2,492 |
| `inflateSetDictionary` returned `Z_DATA_ERROR` | 2,726 |
| `inflateSetDictionary` returned `Z_MEM_ERROR` | 698 |
| `inflateSetDictionary` asked for memory | 5,921 |
| `inflate` returned `Z_NEED_DICT` | 26,957 |
| `inflate` returned `Z_STREAM_END` | 124,576 |
| `inflate` returned `Z_DATA_ERROR` | 212,968 |
| `inflate` returned `Z_MEM_ERROR` | 16,259 |

**A refusal that is set is not always one that happens:** the request
it names may never be made. Both are counted, as the review asked.

**It has to tell wrong functions from zlib.**
[`dvariants.py`](dvariants.py) makes thirteen, each one change to
`DWhole.v`. Each is run on a sample of the scripts, taken by a fixed
seed, and on every script written by hand.

| Wrong version | Scripts that differ from zlib |
|---|---|
| `the-dictionary-in-the-check` | 203 of 560 |
| `only-the-last-dictionary` | 6 of 560 |
| `any-dictionary-taken` | 115 of 560 |
| `a-wrong-dictionary-is-final` | 115 of 560 |
| `the-window-not-asked-for` | 383 of 560 |
| `the-dictionary-backwards` | 151 of 560 |
| `a-refusal-forgotten` | 46 of 560 |
| `a-zlib-stream-takes-one-at-any-time` | 103 of 560 |
| `a-raw-dictionary-not-kept` | 55 of 560 |
| `the-request-stays` | 211 of 560 |
| `a-dead-stream-takes-one` | 19 of 560 |
| `a-failed-raw-stream-answers-nothing` | 15 of 560 |
| `data-that-waits-is-not-looked-at` | 18 of 560 |

- `the-dictionary-in-the-check`: the check value and `adler` are of
  the dictionary and the data.
- `only-the-last-dictionary`: given twice, only the last is kept.
- `any-dictionary-taken`: whatever its Adler-32.
- `a-wrong-dictionary-is-final`: a wrong dictionary kills the stream.
- `the-window-not-asked-for`: taking a dictionary makes the window
  without asking.
- `the-dictionary-backwards`: the dictionary stands before the data
  with its bytes in the wrong order.
- `a-refusal-forgotten`: a refusal when a dictionary is given does not
  kill the stream.
- `a-zlib-stream-takes-one-at-any-time`.
- `a-raw-dictionary-not-kept`: a raw stream's dictionary is answered
  `Z_OK` and not kept.
- `the-request-stays`: after a dictionary is taken, a call still
  answers "needs a dictionary".
- `a-dead-stream-takes-one`: a dead zlib stream takes a dictionary.
- `a-failed-raw-stream-answers-nothing`: a raw stream that has failed,
  with data waiting, answers nothing to a dictionary.
- `data-that-waits-is-not-looked-at`: a live raw stream with a byte
  waiting takes a dictionary.

## What was decided, and what is left

**The owner's decisions of 2026-12-27,** taken from the collaborator's
review. They are for the obligations of step 7. When they were made no
text of the obligations was written; a first draft for a zlib stream
was added on 2026-12-28: see
[a draft of the obligations](#a-draft-of-the-obligations).

For a zlib stream:

| Rule | Decision |
|---|---|
| D0 to D5, and D7 | Adopt, with the phases of a stream said outright, and which rule comes first where two apply |
| A dictionary given again | Permitted until the next call of `inflate` leaves the request. Each is checked against the identifier, and each is put after the last |
| D6, the window | The size asked for, if one was asked; the header's if none. A header that names a larger window than was asked for is refused. The text has to say when a copy is tested: only when there is room to write |

For a raw stream:

| Rule | Decision |
|---|---|
| D3, D6 | The promise about the data starts with one dictionary, given before the first call of `inflate` |
| D3, D5 after a failure | What a dictionary does after a failure is recorded apart, and is not part of that promise |
| D8, a dictionary given in the middle | Put off: no promise about a dictionary given while a copy is cut. Both tests of it are kept |

**The two drafts stay in this spike.** `deflate_after` and
`zlib_stream_after` are not to go to `spec/` yet. Before they can, the
review asks for three things. Two are proven here, in
[`DBytes.v`](DBytes.v), after the review; the drafts themselves are
not changed.

- **Bytes.** The drafts take any numbers as a dictionary, and then
  give data that is not bytes: the review proved examples.
  `blocks_bytes`: if the data before a series of blocks is bytes, all
  the data after them is. So with a dictionary of bytes the drafts
  give bytes: `deflate_after_bytes` and `stream_after_bytes`. A
  trusted text is to ask that the dictionary is bytes.
- **The history cut at 32,768.** `history_last`: the blocks stand for
  the same data after the last 32,768 bytes of a history as after all
  of it, since no distance is greater. So the drafts give the same for
  a dictionary and for its last 32,768 bytes as history:
  `deflate_after_last` and `body_after_last`. The identifier is still
  the Adler-32 of the whole dictionary.
- **Obligations of their own, which are not written:** progress,
  completeness, a refusal only where the stream is wrong, and that the
  bytes used are a beginning of the stream. **Three of the four are
  proven of the function since 2026-12-28,** as theorems and not as
  obligations: see
  [a dictionary as stored blocks](#a-dictionary-as-stored-blocks).
  Progress is proven only as "every call answers". **The draft of
  2026-12-28 states three:** what is written is right, a refusal only
  of a wrong stream, and a whole stream comes to its end. Progress is
  not in it. **The function is proven to meet the draft,** in
  `DMeets.v`.

**Still open:** which of these become obligations in Rocq, and their
wording. That is step 7's work, and the owner's reading.

## Wrong versions

`wrong.py` makes 120 wrong versions, each one change, and
each has to stop a named proof with a named error:

- seven changes to the function, each stopping a proof in `DRules.v`
  or `DWholeSame.v`: the window made from the start; the dictionary
  counted in the data that the check is of; the dictionary put before
  the data so far; a wrong dictionary that kills the stream; the window
  made without asking; a refusal forgotten; and the request left
  standing after a dictionary is taken;
- one change to what a lemma says: given twice, only the last is kept;
- three changes about the data: the draft relation given nothing
  before the blocks; the dictionary said to be among the data written;
  and more bits than a byte's said to be left after the stream;
- three changes about a whole stream: the check value said to be of
  the dictionary and the data; the identifier said to be the Adler-32
  of the data; and the request said to come after five bytes;
- three changes about the whole call's answers: the dictionary said
  to be among what the calls wrote; the calls before the dictionary
  said to end with `Z_OK`; and a raw stream said to stand for what was
  written with no dictionary before it;
- one change to how a state of the whole call is kept: a refused
  window said to be made;
- three made after the review of 2026-12-27: a live raw stream with
  data waiting said to take a dictionary; a failed raw stream said to
  take none; and a call that was refused its memory counted among
  those that had it;
- two for `DBytes.v`: no distance said to be greater than 32,767; and
  data after any numbers at all said to be bytes;
- twelve for the four files of 2026-12-28: the stored block's second
  length not complemented; a block said to be read a byte short; the
  blocks of any numbers said to make a stream; an end whatever the
  room; a stop for input said to show a wrong stream; the function
  said always to stop short of the end; what is written said to be all
  the data; an end of a raw stream and of a zlib stream with no window
  made; two streams said to be one with any numbers before them;
  "buffer error" said to show a wrong stream; and the last call said
  to use a byte more than it was given;
- eleven for the proof that the function meets the draft. Ten are
  changes to the draft's text that the function does not meet, and
  each stops a proof in `DMeets.v`: a request said to use a byte; a
  dictionary with another Adler-32 said to be a stream error, and said
  to leave the stream dead; a call said to leave some of its room;
  each dictionary taken said to ask for memory; a dead stream said to
  refuse the data; a dictionary said to be taken before any request;
  an end promised with a byte too little of room; `Z_OK` said to be an
  end; and memory said to be asked for after a dictionary. One is a
  change to `DBounds.v`: a call said to write less than its room;
- thirteen for the stronger draft. Nine are changes to its text that
  the function does not meet, each stopping a proof in `DMeets.v`:
  after the end a call said to use a byte, and a dictionary said to be
  taken; with `Z_FINISH`, `Z_BUF_ERROR` said never to be returned;
  `Z_OK` said to come only with input used; what has been used said
  never to be a whole stream; three bytes of the check said to be
  used; all the data said to be written at once whatever the check; a
  call said to stop only when it has used all it was given; and the
  call that ends a stream said to use what follows it. Four are
  changes to what `DExact.v` and `DBounds.v` say: the function said to
  stop short of the check's fourth byte; the end said to take what
  follows; a check said to be refused at three bytes; and a call that
  stops for room said to leave some;
- nine for the raw draft, each a change to its text that the function
  does not meet, stopping a proof in `DRawMeets.v`: the dictionary at
  the start said to ask for no memory; after the end a call said to
  use a byte; a dead stream said to go on; a dictionary in the middle
  said to leave the promise standing; what has been used said never to
  be a whole stream; with `Z_FINISH`, `Z_BUF_ERROR` said never to be
  returned; a call said to stop only when it has used all it was
  given; the call that ends a stream said to use what follows it; and
  an end said to be of the data twice over;
- eight for the counters, each a change to a draft that the function
  does not meet: the header said not to be counted in `total_in`;
  `adler` said to be of what was written before the call; a byte said
  to be counted after the end; a request said to count nothing; a dead
  stream said to have counted nothing; and of a raw stream, a header
  said to be counted, a byte counted after the end, and a dead stream
  that counts;
- five for what is always done: a wrong check said to be refused
  whatever the room; a check that is cut short said to end the stream;
  output said to be written with no room, for each kind of stream; and
  the function for the data said to write with no room;
- five for the life of a stream: a window granted to
  `inflateSetDictionary` said not to count; the window said to be
  kept; the state said to be given back twice; the function said to
  give back the state alone; and no window said ever to be granted;
- five for what a call leaves unread: the next byte said to be
  settled whatever was used, for each kind of stream; the next byte
  said to be one byte always, with no stored block; and a call that
  wants input said to settle it, in the wrapper and in the function
  for the data;
- five made after the review of 2026-12-28. Four are changes to the
  raw draft that the function does not meet: a dictionary said to
  bring a refused stream back; a call of a free stream said to ask
  for memory; such a call said to count the dictionary; and a
  dictionary given to a free stream said to ask for a window. One is
  a change to the life of a stream: no window said to be allowed.
  **Three older ones were pointed at the text as it now stands:** the
  two for output with no room, and a dictionary in the middle said to
  leave the promise standing;
- four for the proof that no data is kept back, of the night of
  2026-12-28: the dictionary not put before the data; a call that
  fills its room said to write a byte more than the room; a stream
  that was refused said to keep what was read; and a stored block of
  the dictionary let be longer than a stored block can be;
- nine for a caller's loop, of the early hours of 2026-12-29: the
  loop said to need one call fewer; a call that does nothing let
  return `Z_OK`; output that waits not asked for; a call let stop
  with input and room both left; the request said to come within
  five calls; 1,031 bytes for each byte after a dictionary; the
  dictionary's own length left out of what was there before; the
  caller of a raw stream allowed one call fewer; a caller said to
  stop allowed 1,032 calls for each byte; and a caller that is
  refused the window and goes on;
- nine for a first block of the reserved type after a dictionary, of
  2026-12-30: seven changes to the rule and two to the proof's own
  lemmas. See that section;
- one for a life with every rule, of 2026-12-30: a raw stream's life
  said to be a zlib stream's.

## Limits

- **The function is a function in Rocq. That it is zlib's is on test
  only,** on the scripts described. Nothing here is about zlib's C.
- **The function is not run on 416 of the scripts:** many
  calls on data of 70,000 bytes, or with dictionaries of 32,768 bytes
  and more.
- **The obligations for a dictionary are drafts,** one for a zlib
  stream and one for a raw stream. The function is proven to meet
  both. "The function meets the obligations for a dictionary" waits
  for texts that the owner has read.
- **The drafts were found wanting four times:** by the one who wrote
  them, by two readers that the assistant started, and by the
  collaborator's review of 2026-12-28. What else they let by is not
  known. See
  [made stronger](#the-draft-made-stronger-the-same-night) and
  [a read by another hand](#a-read-by-another-hand-and-what-is-always-done).
- **With a dictionary set, what is proven is of a stream that was
  given one dictionary.** Until 2026-12-28 it was of the end only, with
  every request for memory granted. Since then also of a run that is
  refused or cut short: see
  [a dictionary as stored blocks](#a-dictionary-as-stored-blocks). The
  counters and `adler` since, in the two drafts. The caller's loop
  since 2026-12-29, with a bound on what is written that has 1,031
  more than 1,032 for each byte: see
  [a caller's loop with a dictionary](#a-callers-loop-with-a-dictionary).
- **`deflate_after` and `zlib_stream_after` are drafts that nobody has
  read.** A theorem against a relation that is wrong shows nothing.
  What speaks for them: `deflate_after` is the trusted `deflate_as`
  with one argument changed, and with nothing before it is
  `deflate_as`; `zlib_stream_after` is the trusted `zlib_stream_as`
  with the identifier that the trusted `names_dictionary` has.
- **Rules 25 and 26, of data that must have been written, are drafts
  beside the two texts.** The function is proven to meet them. They
  say nothing of a raw stream given a dictionary at another time than
  its start.
- **No draft says what `inflateSetDictionary` leaves of the stream's
  fields.** What is recorded of such a call is its result and whether
  it asked for memory. That it leaves the counters and `adler` is
  proven of the function, `setter_keeps_what_is_seen`, and that a
  refused one leaves everything, `a_refused_dictionary_changes_nothing`.
  Of zlib's C it is on test, with guards. It is owed to the contract
  of the C.
- **Neither draft says that a caller's loop ends.** For a stream it
  follows from each: see
  [a caller's loop with a dictionary](#a-callers-loop-with-a-dictionary).
  For input that is no stream they give no bound, and the
  function's is of one caller, with 1,031 in it that may not be
  zlib's.
- **A live raw stream with data waiting is left out of the function,**
  as said: 124 scripts of the trial are compared only up to
  such a call, and 2,197
  calls at and after it are not compared.
- **The two drafts take output that is not bytes, when the dictionary
  is not bytes,** by the review's examples. They are not fit to be
  trusted text as they stand: `DBytes.v` shows what a premise that the
  dictionary is bytes would give, and the premise is not in them.
- **`DBytes.v` was written after the review, and no review has seen
  it.** It is of the trusted relation for blocks at any reading, and
  of the 32K window only: a smaller window keeps less.
- **The expected data of `rules.py` is Python's zlib's,** given the
  same history. So D6 says that pristine zlib 1.4 and the zlib in the
  toolchain agree, given the history the rules say. The streams
  written by hand are checked against data worked out by hand.
- **The function is of one window, 32K.** The rules were tried at
  every window; the function with a smaller window and a dictionary
  was not written.
- **`inflateGetDictionary`, `inflateReset` and `inflateCopy` are not
  tried.**
- **The function is written beside `Whole.v`, not in place of it.**
  What `../wholecall` proves of the loop, the life of a stream and
  `uncompress2` is of `Whole.v`. For runs with no dictionary set it
  carries over by `dwhole_call_same`; the theorems here state only the
  obligations and the bound.
- **The owner has not read `DWhole.v`.** The collaborator's review of
  2026-12-27 saw the branch as it was before these corrections, and
  has not seen the corrections.

## What the review of 2026-12-27 found

The review is
[`docs/reviews/milestone-4-night-branches-review.md`](../../docs/reviews/milestone-4-night-branches-review.md).
The owner took its decisions as the owner's own. For this branch it
said: hold for several corrections.

| What the review found | What was done |
|---|---|
| **The two programs that compare with zlib took wrong answers.** The review changed output bytes, and repeated a request for a dictionary after one was taken, and each passed | The comparison checks that each side's output is whole and for its script, compares the data before a stop, and lets the function stop only where zlib's state says data waits. The rules check each call's answer by its kind, and the phases after an error and after the end. Each is tried on changed answers and has to refuse them |
| **The function leaves out more than this file said.** Of 151 scripts not compared to the end, 68 were of a byte waiting or of a stream that had failed, outside the two cases named | A failed raw stream now takes a dictionary, as zlib's does. What is left out is said exactly, proven as `a_live_raw_stream_with_data_waiting`, and tied to zlib's own mode at every such call of the trial |
| **The premise "every call was granted" was stronger than needed** | It is now "had its memory": asked for none, or was granted |
| **Refusals were counted from what was set** | What was set and what zlib returned are both counted |
| **The two drafts take output that is not bytes, and take the whole dictionary as history** | The drafts are not changed. Both points are proven as theorems beside them, in `DBytes.v`: with a dictionary of bytes the data is bytes, and the last 32,768 bytes of a dictionary give the same data as all of it |
| **The draft obligations still permit a wrong result of `uncompress2`** for a body with no check and no room | That is of the obligations spike. The run is kept there, in `StillAdmitted.v` |

The review's four probes are kept runs in `DRules.v` and scripts of
the trial.

## What the review of 2026-12-28 found

The review is
[`docs/reviews/milestone-4-steps-5-7-review.md`](../../docs/reviews/milestone-4-steps-5-7-review.md),
and [what was done with it](../../docs/reviews/milestone-4-steps-5-7-review-response.md)
is beside it. The owner took its recommendations as the owner's own.
For this spike it said: correct the tests and add the bound of one
window before merging; keep the phases and the proofs by stored
blocks; keep the relations in the spike.

| What the review found | What was done |
|---|---|
| **Data kept back is a promise broken at the first return,** and warrants a rule of the text with no dictionary too. The rule is of whole blocks, by the format's relation for a block | Rule 25, as a draft: `../streamobligations/Delivered.v`, and [`KeptBackRules.v`](KeptBackRules.v) after a dictionary. Each run that was let by is proven refused |
| **That rule lets a second decoder by:** a stored block with some of its bytes come, and nothing written | Rule 26, the review's, as a draft in the same files. Its run is proven refused in `../streamobligations/DeliveredRuns.v` |
| **That the function meets the rules is open** | It is. Nothing is proven of the function for them |
| **The trial of the flush rule began two bytes early at 1,890 boundaries, and took a stream that ended early** | `held.py` is written anew, for 25, 26 and 13, with the shape of every answer checked first |
| **The life of a stream lets a raw stream be granted two windows** | `lives_with` says once at most. The review's run is proven refused |
| **A dictionary given cannot be seen to change `adler`, move a pointer or write a byte** | Proven of the function that it does not. The program that runs zlib fails if zlib's does. The drafts still cannot say it |
| **Keep a fact of the function that a refused dictionary changes nothing** | `a_refused_dictionary_changes_nothing` of `DMeets.v` |
| **After a later dictionary the raw draft dropped every rule.** Keep the bounds, the counters and what a refusal leaves | The draft says them of a free stream. `free.py` tried them against zlib first, and the function is proven to meet the draft |
| **Output that waits is to be written with `Z_FINISH` too,** in all four settings | In both drafts and in the text with no dictionary. Proven of the function in each |
| **`after.py` took a wrong `adler`, a byte too many, a changed result of a dictionary and a request after a refusal; tried three next bytes; and passed a wrong check without a look** | Each corrected: see [the trials](#the-trials) |
| **`life.py` took a missing answer** | Each thing done must have its answer |
| **Add runs that are wrong** | [`probes.py`](probes.py), eleven |
| **The plain proof of data kept back is of one empty call after; the two with a dictionary are of any number** | Said under [data kept back](#data-kept-back-in-the-middle-of-a-stream) |
| **The proofs that the function meets the drafts are of runs that happen; for a raw stream the function is shown to answer only at the first dictionary and before a stream is free.** A bound on a caller's loop is open | A free stream that was refused memory is now shown to answer. The rest stands as a limit |

**Not done:** the proof that the function meets 25 and 26, which was
done in the night after; the two
rules as clauses of `dmeets` and `rmeets`; a bound on a caller's
loop, which was done for a stream in the early hours of 2026-12-29;
that a raw stream which is over stays over after a later
dictionary; the other direction of "with no dictionary the life is
what `lives` says"; and the data of a raw stream after a later
dictionary, which the owner's decision puts off.

## What the review of 2026-12-29 found

[The review](../../docs/reviews/milestone-4-delivers-review.md) was of
the branch `milestone-4-delivers`. The owner took its recommendations
as the owner's own. For this spike it said:

| What the review found | What was done |
|---|---|
| **The trial of the loop passes with no answers from the function.** A function that read its input and printed nothing passed, with 356 loops and 85,412 calls reported and nothing compared. Rows too many were dropped as well | One row for each script, in order and under its name, in every batch and in the search for the call that asks. The count of comparisons has to be the count of scripts. Five ways of spoiling the rows each fail the trial, at every build |
| **Join 25 and 26 to the drafts,** and keep the three runs that keep data back | `ddelivers` is in `DObligations.v` and `rdelivers` in `DRawObligations.v`. The drafts whole are `dobliged` and `robliged`, and the function is proven to meet each: `the_function_is_obliged`, `the_raw_function_is_obliged`. The three runs stay in `KeptBackRules.v`, each proven refused |
| **Keep the caller, and tighten the bound.** The 1,031 comes from making the dictionary's length up to a multiple; carry the length apart. A loop that uses up its allowance returned only `Z_OK`. Count only calls of `inflate` | `DExpands.v` and `DCaller.v`, on the shared invariant of `../wholecall/WholeExpands.v`. Each loop is allowed more than `1033 * n` calls |

**And of the assistant's own accord:** the runner of `life.py` held the
rows to their count and not to their names. It now holds them to both.

**Not done:** the owner's reading of the drafts.

## What was said beforehand that was not so

- **The assistant set the trial to run every script on the function,
  and it did not end in forty minutes.** The function as written out
  works the check value out again at each call. The heaviest scripts
  are now left out of its run, and counted.
- **The scripts first made could not tell "only the last dictionary
  kept" from zlib,** as a wrong function or, without the longest
  dictionaries, as a wrong rule. A zlib stream's dictionary given twice
  is the same bytes twice, and a compressor does not reach into the
  first copy for what the second holds. Streams written by hand were
  added, whose one copy reaches further back than one dictionary.
- **The assistant first wrote here that the rule for the data could
  not be proven without doing the proofs of `../shortread` again.** It
  took two of them, written again with data before the stream, and no
  new idea.
- **The assistant then wrote here that a relation for a whole zlib
  stream with a dictionary was not drafted, and that the theorem was
  not carried past the function for the data.** Both were done the
  same morning, in `DStream.v`, and the theorem was carried to the
  whole call's answers in `DAnswers.v`.
- **The assistant wrote two of the kept runs wrong before computing
  them:** that the raw stream alone is refused with eleven bytes used,
  and that with `XYZ` given first it writes `XYZ`. The function uses
  ten, and writes `abcXYZ`. zlib gives the same as the function on
  both.

- **The assistant wrote that two cases of a raw stream are left out.**
  A byte that waits for room was a third, and a failed stream was
  refused a dictionary that zlib takes. The review of 2026-12-27 found
  both.
- **The assistant's two programs that compare with zlib passed wrong
  answers:** a script was passed if the function stopped at any call,
  the data of such a script was not compared, and the rules did not
  check a call after the end or after an error. The review showed
  each.
- **The assistant counted refusals of memory from what the scripts
  set,** not from what zlib returned.
- **The assistant wrote that the function was not proven to meet the
  draft, and that the proof was not begun.** It was done the same
  night.
- **The first draft was written, and the function proven to meet it,
  before the assistant read it for wrong decoders.** Five kinds met
  it. The order was wrong: the reading costs an hour and should come
  before the proof.
- **The assistant wrote the raw runs with the stream as ten bytes.**
  It is eleven. The proofs of the runs did not compile until that was
  put right.
- **The assistant wrote that the drafts say of a call after a
  dictionary what the obligations without one say of any call.** They
  did not: obligations 13, 21 and 22, of what is always done, were
  missing. A reader with no part in the drafts found it in twenty
  minutes. The assistant had read for wrong answers, and not for
  answers kept back.
- **The assistant wrote that a rule of flushes "held of zlib 214,065
  times".** The trial began two bytes early at 1,890 boundaries and
  took a stream that ended early, and the rule was the wrong shape.
  The review found all three.
- **The assistant wrote that all the drafts still left out was a
  bound on a caller's loop.** A second reader then found data kept
  back, and the review found a second window and that a raw stream
  lost every rule after a later dictionary.
- **The assistant wrote that each trial "has to tell" wrong answers,**
  having tried only rules made wrong. Six answers made wrong passed.
  A rule made wrong tests that the rule is checked; an answer made
  wrong tests that the answer is read.
- **The assistant wrote rule 25 for a zlib stream so that it was
  false of zlib,** and `held.py` did not catch it. The rule took every
  byte after the first two for Deflate data. The trial checks at the
  calls after the header and the dictionary, where that is so. The
  proof that the function meets the rule found it, in the night of
  2026-12-28.

## Files

| File | What it holds |
|---|---|
| [`DWhole.v`](DWhole.v) | The function: the whole call over a state that can hold a dictionary, and `set_dictionary` |
| [`DWholeSame.v`](DWholeSame.v) | With no dictionary set it is the whole call, and so meets the obligations and the bound |
| [`DRules.v`](DRules.v) | The rules, of the function, and twelve runs |
| [`DHistory.v`](DHistory.v) | The slow function for the data, started with data before it: the end is what the trusted relation gives |
| [`DData.v`](DData.v) | The same of the function that runs, started with a dictionary |
| [`DStream.v`](DStream.v) | A whole zlib stream with its dictionary: a draft of what it is, and that the wrapper's calls take one |
| [`DAnswers.v`](DAnswers.v) | The same of the whole call's answers: what the calls used and wrote. And a raw stream given a dictionary first |
| [`DBytes.v`](DBytes.v) | With a dictionary of bytes the data is bytes; and the last 32,768 bytes of a dictionary are all that counts as history. Asked for by the review of 2026-12-27 |
| [`DStored.v`](DStored.v) | A dictionary as stored blocks: read from the start, they leave the function where `inflateSetDictionary` does. Added 2026-12-28 |
| [`DAsBlocks.v`](DAsBlocks.v) | So what steps 4 and 6 prove of the function for the data holds after a dictionary, in the drafts' words. Added 2026-12-28 |
| [`DOfRuns.v`](DOfRuns.v) | The same of the whole call's answers: what is written is right; and of a raw stream, a refusal and the end. Added 2026-12-28 |
| [`DOfZlib.v`](DOfZlib.v) | Of a zlib stream after its dictionary: a refusal, and the end. Added 2026-12-28 |
| [`rules.py`](rules.py) | The scripts, and the rules checked against zlib |
| [`dictcalls.c`](dictcalls.c) | A script of calls, run on zlib. With `--end`, what `inflateEnd` gave back. It fails if `inflateSetDictionary` moves a pointer, changes a count or `adler`, or writes into its guarded buffers |
| [`ExtractD.v`](ExtractD.v), [`driverd.ml`](driverd.ml) | The function written out as a program that runs a script |
| [`dtrial.py`](dtrial.py) | The trial of the function against zlib |
| [`dvariants.py`](dvariants.py) | Wrong versions of the function, for the trial to tell |
| [`wrong.py`](wrong.py) | Wrong versions that have to stop a proof |
| [`DObligations.v`](DObligations.v) | A draft of the obligations for a dictionary, for a zlib stream. Added 2026-12-28 |
| [`DObligationsRuns.v`](DObligationsRuns.v) | Twenty-nine runs that the draft refuses, each proven. Added 2026-12-28 |
| [`DBounds.v`](DBounds.v) | The bounds of a call after a dictionary, and where it stops. Added 2026-12-28 |
| [`DExact.v`](DExact.v) | After a dictionary: no byte past the end, the data whatever the check, and a stream with bytes after it. Added 2026-12-28 |
| [`DExample.v`](DExample.v) | A small stream after a dictionary, for the runs. Added 2026-12-28 |
| [`DMeets.v`](DMeets.v) | The function meets the draft, and always answers. Added 2026-12-28 |
| [`after.py`](after.py) | The rules for a call after a dictionary, checked against zlib, for a zlib stream and for a raw one. Added 2026-12-28 |
| [`DRawObligations.v`](DRawObligations.v) | A draft of the obligations for a dictionary, for a raw stream given one before the first call. Added 2026-12-28 |
| [`DRawMeets.v`](DRawMeets.v) | The function meets that draft, and answers. Added 2026-12-28 |
| [`DRawRuns.v`](DRawRuns.v) | Twenty-nine runs that the raw draft refuses, each proven. Added 2026-12-28 |
| [`AxiomAudit.v`](AxiomAudit.v) | What the results rest on: 462 results, each closed |
| [`DKeptBack.v`](DKeptBack.v) | A run that the draft still lets by: data kept back in the middle of a zlib stream, with room. Added 2026-12-28 |
| [`DKeptBackRaw.v`](DKeptBackRaw.v) | The same of a raw stream and the raw draft. Added 2026-12-28 |
| [`KeptBackPlain.v`](KeptBackPlain.v) | The same with no dictionary: the obligations of `spikes/streamobligations` let it by. Added 2026-12-28 |
| [`KeptBackRules.v`](KeptBackRules.v) | Each of those runs proven refused by rule 25. Added 2026-12-28, after the review. The two rules said after a dictionary were here until 2026-12-29, and are now in the two drafts |
| [`DDelivers.v`](DDelivers.v) | The function meets those rules, whatever is done to a zlib stream or a raw one. Added in the night of 2026-12-28. And so it meets each draft whole, since 2026-12-29 |
| [`DLoop.v`](DLoop.v) | A caller's loop with a dictionary ends on a stream, from the two drafts alone. Added 2026-12-29 |
| [`DExpands.v`](DExpands.v) | After a dictionary the function writes no more than 1,032 bytes for each byte used since. Added 2026-12-29, with 1,031 more, which the seventh review proved away the same day |
| [`DCaller.v`](DCaller.v) | That loop as a program over the function: it never answers nothing, stops on any input, and ends a stream with its data. Added 2026-12-29 |
| [`loop.py`](loop.py) | That loop run on pristine zlib and on the function. Added 2026-12-29 |
| [`DReserved.v`](DReserved.v) | After a dictionary the function refuses a first block of the reserved type at once, for a zlib stream and a raw one. Added 2026-12-30 |
| [`reserved.py`](reserved.py) | That rule checked against zlib. Added 2026-12-30 |
| [`held.py`](held.py) | Rules 25 and 26, and 13 with every flush value, checked against zlib. Written anew 2026-12-28, after the review |
| [`free.py`](free.py) | The rules for a raw stream after a dictionary at another time than the start, checked against zlib. Added 2026-12-28, after the review |
| [`probes.py`](probes.py) | zlib's answers changed in eleven ways, each of which a trial has to refuse. Added 2026-12-28, after the review |
| [`KeptBackWordings.v`](KeptBackWordings.v) | Two wordings of such a rule that are false of zlib: the two streams. Added 2026-12-28 |
| [`wordings.py`](wordings.py) | Those two streams, made and run on zlib; and a third run, for a wording of rule 25 of `../streamobligations` that was false. Added 2026-12-28 |
| [`DLife.v`](DLife.v) | A DRAFT of the life of a stream that may be given a dictionary. Added 2026-12-28. With every rule of the drafts since 2026-12-30: `dlives_obliged`, `rlives_obliged` |
| [`DLifeObliged.v`](DLifeObliged.v) | The function's life is one with every rule of the drafts, for a zlib stream and a raw one. The collaborator's proofs. Added 2026-12-30 |
| [`DLifeMeets.v`](DLifeMeets.v) | The function's life is one the draft permits; the window is granted once at most; seven runs refused, and one that the raw rules take. Added 2026-12-28 |
| [`life.py`](life.py) | What `inflateEnd` gives back, checked against zlib. Added 2026-12-28 |

## Building

```
tools/in-container.sh make spike-dictionary
```

It builds `../streamobligations`, `../shortread` and `../wholecall`
first, and takes about 11 minutes after them, measured once on
2026-12-29: 661 seconds. `make differential` at
the top must have run, for pristine zlib. The trials on every script
took about 21 minutes on 2026-12-29, measured once: 1,279 seconds.
Both were measured with another long run on the machine, so they
are longer than the spike takes alone.
With `reserved.py` and the nine wrong versions of 2026-12-30,
`tools/build_spike.py dictionary` took 1,039 seconds, measured once.
With the trial as corrected on the eighth review, the spike took
1,252 seconds in the full check of 2026-12-30.

```
tools/in-container.sh make -C spikes/dictionary trial-all DEPS_BUILT=1
```
