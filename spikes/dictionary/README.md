# A dictionary

**An exploration for step 7 of Milestone 4, made on 2026-12-27 on a
branch while the owner was away. No review has seen it and the owner has
not read it. Nothing here is trusted text, and nothing is about zlib's
C.**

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
  7,633 scripts, 427,857 calls compared, and no
  script differs. 416 scripts of many calls on long data
  were not run on it.
- **Nothing that was proven changed.** With no dictionary set, the new
  function is the whole call, call for call: `dwhole_call_same` in
  [`DWholeSame.v`](DWholeSame.v). So every run of it with no dictionary
  set meets the draft obligations and the bound of 1,032, for a zlib
  stream and for a raw one: `no_dictionary_set_meets`.
- **Two cases of a raw stream are left out of the function.** A
  dictionary given while a copy is cut by the room, or while a copy
  from too far back waits to be refused. In both, what zlib does next
  depends on the new dictionary in a way the function's state does not
  hold. The function answers nothing there, and the trial counts those
  scripts apart: 151 of 7,633.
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
- for a raw stream: the window is made if it is not, and the
  dictionary stands after the data so far. Where a copy is cut or a
  copy from too far back waits, it answers nothing.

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
  granted its memory if it asks, leave `s'`. `U` is the bytes the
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
- **What it does not say.** Every request for memory is granted. One
  dictionary. The end only: nothing of a run that is refused or cut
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

**Eight runs are computed and kept as examples.** The trial runs zlib
on each of them as well.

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

## The trials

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
  (1,811,896 times); only the last
  dictionary kept (12 times); a
  wrong dictionary taken as final
  (560 times); and the window taken to
  be the header's when a wider one was asked for
  (7 times).

| Rule, as the check names it | Checked at |
|---|---|
| D0 zlib: a request comes with six bytes used in all and adler the identifier | 3,220 |
| D0 zlib: without a dictionary taken, inflate asks again and does nothing | 560 |
| D1 zlib: not at a request: Z_STREAM_ERROR, no request for memory | 1,740 |
| D2 zlib: a dictionary with another Adler-32: Z_DATA_ERROR, no request | 1,260 |
| D3 raw: it asks for the window if it is not made, and only then | 1,411 |
| D3 raw: the dictionary is taken: Z_OK | 1,411 |
| D3 zlib: adler is still the identifier after it is taken | 3,322 |
| D3 zlib: it asks for the window if it is not made, and only then | 3,322 |
| D3 zlib: the dictionary is taken: Z_OK | 3,322 |
| D4 zlib: adler is the Adler-32 of the data written, the dictionary not in it | 1,812,337 |
| D4 zlib: after the dictionary is taken, inflate goes on: it does not return Z_NEED_DICT | 1,932,292 |
| D4 zlib: and makes no request for memory | 1,932,292 |
| D4 zlib: total_in counts the stream's bytes | 1,812,337 |
| D4 zlib: total_out counts the data and not the dictionary | 1,812,337 |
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
  if the dictionary is given twice; the eight runs kept in
  `DRules.v`; and the zlib stream kept in `DAnswers.v`.
- **On every script but the heaviest:** 7,633 scripts,
  427,857 calls compared, none different. In the spike's own
  build, on one script in eight of those made and every one written by
  hand: 840 scripts, 30,649 calls.
- **416 scripts are left out of the function's run,** of
  8,049: those with many calls on long data. The function as
  written out from Rocq works out the Adler-32 of all the data again at
  each call, and those scripts would take hours. The long data and the
  long dictionaries are run where the calls are few. zlib is run on
  every script, in the check of the rules.

| | On every script |
|---|---|
| Scripts of a zlib stream | 4,098 |
| Scripts of a raw stream | 3,535 |
| Scripts with a request for memory refused | 1,591 |
| Calls of `inflate` | 415,749 |
| Calls of `inflateSetDictionary` | 14,825 |
| `inflateSetDictionary` returned `Z_OK` | 8,668 |
| `inflateSetDictionary` returned `Z_STREAM_ERROR` | 2,492 |
| `inflateSetDictionary` returned `Z_DATA_ERROR` | 2,726 |
| `inflateSetDictionary` returned `Z_MEM_ERROR` | 696 |
| `inflateSetDictionary` asked for memory | 5,902 |
| `inflate` returned `Z_NEED_DICT` | 26,957 |
| `inflate` returned `Z_STREAM_END` | 124,576 |
| `inflate` returned `Z_DATA_ERROR` | 212,751 |
| `inflate` returned `Z_MEM_ERROR` | 15,991 |
| Scripts where the function answers nothing | 151 |

**It has to tell wrong functions from zlib.**
[`dvariants.py`](dvariants.py) makes eleven, each one change to
`DWhole.v`. Each is run on a sample of the scripts, taken by a fixed
seed, and on every script written by hand.

| Wrong version | Scripts that differ from zlib |
|---|---|
| `the-dictionary-in-the-check` | 203 of 554 |
| `only-the-last-dictionary` | 6 of 554 |
| `any-dictionary-taken` | 115 of 554 |
| `a-wrong-dictionary-is-final` | 115 of 554 |
| `the-window-not-asked-for` | 380 of 554 |
| `the-dictionary-backwards` | 149 of 554 |
| `a-refusal-forgotten` | 46 of 554 |
| `a-zlib-stream-takes-one-at-any-time` | 103 of 554 |
| `a-raw-dictionary-not-kept` | 52 of 554 |
| `the-request-stays` | 211 of 554 |
| `a-dead-stream-takes-one` | 19 of 554 |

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

## What may want a decision

1. **A dictionary can be given twice, and then both are history.** The
   manual does not say so. A stream written by hand here decodes only
   if its dictionary is given twice.
2. **For a raw stream, a dictionary given in the middle of a copy
   changes what the rest of the copy gives.** The manual says "at any
   time". The obligations could leave a raw stream's dictionary out;
   or ask that it be given before the first call; or between calls
   that left no copy cut, which is what the function carries.
3. **For a raw stream, a copy from too far back that has not yet been
   refused is not refused if a dictionary is then given that it
   reaches.** zlib reports such a copy only when there is room to
   write. The function leaves this case out as well.
4. **For a raw stream, after memory is refused, giving a dictionary
   can succeed and the stream is still dead.**
5. **The identifier is checked against the whole dictionary,** and
   only its last bytes are kept, as many as the window's size. So two
   dictionaries with the same end and different Adler-32 are not the
   same to zlib.
6. **What "the data with a dictionary before it" is, in the trusted
   text.** Milestone 2 left preset dictionaries out. The trusted
   relation for a series of blocks already takes the data before
   them, and `deflate_as` is that with nothing before. The draft
   `deflate_after` here is that with the dictionary before. It is in
   this spike and not in `spec/`: whether it becomes trusted text, and
   where, is the owner's. The draft `zlib_stream_after` is the same
   for a whole zlib stream: the trusted `zlib_stream_as` with the
   identifier after the header and `deflate_after` for `deflate_as`.
   It takes the whole dictionary as the data before, which is what
   zlib does only with the 32K window; and it is of one dictionary.
7. **The obligations for a dictionary are not written.** The rules
   above are checks in Python and lemmas about the function. Which of
   them become obligations, and whether a raw stream's dictionary is in
   them, is open.

## Wrong versions

`wrong.py` makes 18 wrong versions, each one change, and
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
  window said to be made.

## Limits

- **The function is a function in Rocq. That it is zlib's is on test
  only,** on the scripts described. Nothing here is about zlib's C.
- **The function is not run on 416 of the scripts:** many
  calls on data of 70,000 bytes, or with dictionaries of 32,768 bytes
  and more.
- **No obligation for a dictionary is written,** so nothing here is
  "the function meets the obligations for a dictionary".
- **With a dictionary set, what is proven is of the end of a stream
  that was given one dictionary, with every request for memory
  granted.** Not a run that is refused or cut short. Not the counters
  or `adler`. Not the 1,032 bound or the caller's loop.
- **`deflate_after` and `zlib_stream_after` are drafts that nobody has
  read.** A theorem against a relation that is wrong shows nothing.
  What speaks for them: `deflate_after` is the trusted `deflate_as`
  with one argument changed, and with nothing before it is
  `deflate_as`; `zlib_stream_after` is the trusted `zlib_stream_as`
  with the identifier that the trusted `names_dictionary` has.
- **Two cases of a raw stream are left out of the function,** as
  said: 151 scripts of the trial stop there.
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
- **The owner has not read `DWhole.v`,** and no review has seen any of
  this.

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

## Files

| File | What it holds |
|---|---|
| [`DWhole.v`](DWhole.v) | The function: the whole call over a state that can hold a dictionary, and `set_dictionary` |
| [`DWholeSame.v`](DWholeSame.v) | With no dictionary set it is the whole call, and so meets the obligations and the bound |
| [`DRules.v`](DRules.v) | The rules, of the function, and eight runs |
| [`DHistory.v`](DHistory.v) | The slow function for the data, started with data before it: the end is what the trusted relation gives |
| [`DData.v`](DData.v) | The same of the function that runs, started with a dictionary |
| [`DStream.v`](DStream.v) | A whole zlib stream with its dictionary: a draft of what it is, and that the wrapper's calls take one |
| [`DAnswers.v`](DAnswers.v) | The same of the whole call's answers: what the calls used and wrote. And a raw stream given a dictionary first |
| [`rules.py`](rules.py) | The scripts, and the rules checked against zlib |
| [`dictcalls.c`](dictcalls.c) | A script of calls, run on zlib |
| [`ExtractD.v`](ExtractD.v), [`driverd.ml`](driverd.ml) | The function written out as a program that runs a script |
| [`dtrial.py`](dtrial.py) | The trial of the function against zlib |
| [`dvariants.py`](dvariants.py) | Wrong versions of the function, for the trial to tell |
| [`wrong.py`](wrong.py) | Wrong versions that have to stop a proof |
| [`AxiomAudit.v`](AxiomAudit.v) | What the results rest on: 97 results, each closed |

## Building

```
tools/in-container.sh make spike-dictionary
```

It builds `../streamobligations`, `../shortread` and `../wholecall`
first, and takes about 2 minutes after them. `make differential` at
the top must have run, for pristine zlib. The two trials on every
script, about 11 minutes:

```
tools/in-container.sh make -C spikes/dictionary trial-all DEPS_BUILT=1
```
