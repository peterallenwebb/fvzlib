# Spike: the test of step 5, call by call

Run on 2026-12-28 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0. Exploratory. Not part of
`make check`. It is run by `make full`.

Step 5 of [the design of Milestone 4](../../docs/design/milestone-4.md),
done while the owner was away, on the branch `milestone-4-step-5`.
**Nothing here is text to be trusted, and nothing is about zlib's C.**
It uses no VST. **The collaborator reviewed it on 2026-12-28 and said
to merge it as an exploration; the owner took the review's
recommendations as the owner's own, and it is merged. The owner has
read none of it.** See
[what the review said](#the-review-of-2026-12-28). It is built over the functions of
[spikes/wholecall](../wholecall/README.md) and
[spikes/windows](../windows/README.md), and changes no file of theirs.

## The question

The design asks of step 5 a new runner that gives zlib and the function
the same calls and compares each: input used, output, return value,
counters, and what was asked of the allocator. And of the function,
that it is one function: zlib streams and raw ones, every window from
256 bytes to 32K and the header's own, the three flush values, and an
allocator that can refuse.

Before this spike the function was in two pieces. The whole call of
`spikes/wholecall` has the flush value, the window's memory and the
counters, at 32K only, and is the one the theorems of step 6 are about.
The function of `spikes/windows` has smaller windows, with `Z_NO_FLUSH`
and no word of memory. Nothing said that the two go together, or that
together they are still the function that was proven.

## The answer

**They go together, the result agrees with zlib at every call of a
fixed set, and asked for 32K it is proven to be the function the
theorems are about.**

1. **One function,** [`AnyWindow.v`](AnyWindow.v): the whole call of
   `Whole.v` put around the function with a window. It is
   183 lines, comments included, and changes neither. See "The
   function, in plain words".
2. **Asked for 15 it is the whole call of `spikes/wholecall`, call for
   call: proven,** in [`AnyWindow15.v`](AnyWindow15.v), on no axiom.
   `run_any_15_from_start`: whatever the calls, of a zlib stream or of
   a raw one, the two give the same answers. So every theorem about
   `Whole.run` is a theorem about the function this test runs: the
   obligations, the bound of 1,032, the caller's loop and the same end
   however it is cut.
3. **On test it gives what zlib gives at every call of set 1:**
   327,566 cases, 2,784,461 calls, of 4,209 inputs at
   11,511 pairs of an input and a window. Compared field by field: the
   return value, the bytes used, the bytes written, the bytes asked of
   the allocator, `total_in`, `total_out` and `adler`, at each call;
   and the data and what `inflateEnd` gives back, in order, for each
   case. No case differs.
4. **The test tells wrong functions and wrong answers.** Each of
   13 wrong versions of the function differs from zlib. A
   difference planted in each of the nine fields compared is reported,
   and nothing else is.
5. **Given each fixed input whole, with room for all its data, the
   function takes 10.7 seconds for all 2,988,** timed once.
   The design's limit is a minute. See
   "What the minute is of".
6. **"The same place", as the design words it, does not decide what
   follows.** With a run that was refused taken as a place of its own,
   it did at every place tried. See "The same place".

**Exit criteria 3 and 4 of the design are of this set by its number.
They are met for set 1, by the owner's decision of 2026-12-28,** on
the review's recommendation. Adding cases makes a set with a new
number, and the criteria are then to be met again of that set.

## The function, in plain words

**For the owner to read, if the function is to be kept this way.**

It is `Whole.v`'s whole call, with these differences and no others:

- **What is kept** has one thing more: the window asked for, `bits`.
  It is 8 to 15, the logarithm of the size; or, for a zlib stream, 0
  for the window the header names.
- **The function under it** is the one of `spikes/windows`, given the
  size of the window:
  - a raw stream's window is 2 to the power `bits`;
  - a zlib stream's is chosen when the header is read, by
    `WindowZ.window_of`: the one asked for; or, with nought asked for,
    the header's. A header that names a larger window than was asked
    for is refused, with the two bytes used.
- **`window_bytes`: what the allocator is asked for** when the window
  is asked for. It is that size, in bytes.
- **`window_made`: whether `inflateEnd` has the window to give back.**

**Everything else is `Whole.v`'s text again,** with the names of the
function under it changed: the return value, when the window is asked
for, what a refusal of memory does, the counters and `adler`.
`ret_of`, `is_finish` and `nothing` are `Whole.v`'s own, used from
there.

**What it is of, and no more:** no dictionary is set, the three flush
values `Z_NO_FLUSH`, `Z_SYNC_FLUSH` and `Z_FINISH`, and lengths that fit
the machine's `unsigned`.

## What is proven

26 results, each closed under the global context: no axiom.

- **`any_call_15`.** Two states are tied when what the two functions
  keep under them are the fast forms of one state of `Window.v` in
  which no distance is more than 32,768, the window asked for is 15,
  and the window's memory and the counters are the same. From tied
  states, one call gives the same answer in both, and the states stay
  tied.
- **`run_any_15` and `run_any_15_from_start`.** So any list of calls
  gives the same list of answers, from tied states and from the start.
- **How.** Three theorems of the spikes it reads, put end to end:
  `call_wf_same` (the fast function with a window is the slow one),
  `call_w_32k` (at 32K the slow one is `Call.v`'s) and
  `call_fast_same` (`Call.v`'s fast function is its slow one). And
  `wrapped_call_w_15`, for the header. `wrapped_alike` is new: two
  functions for the data that answer alike, from states tied by a
  relation, give the same zlib stream's call. `ZCallOne.same_wrapped`
  says that of a function between the states, which is not enough
  here: the tie holds only of states that are fine.
- **Kept runs, computed of the function,** in
  [`AnyWindowRuns.v`](AnyWindowRuns.v): a header that names a larger
  window is refused at the header; asked for nought, the window is the
  header's, and 256 bytes are asked of the allocator; and one of the
  two streams of finding F1, paused a byte either side of where zlib's
  answer changes. The test holds zlib to the same answers.

- **The settings that are taken, as a predicate,** in
  [`Taken.v`](Taken.v), from 2026-12-30. `taken` says which numbers
  `inflateInit2` takes: 8 to 15 for a raw stream, and 0 or 8 to 15 for
  a zlib stream, where 0 takes the window from the header. With a
  setting that is taken, the window of every state a run comes to is
  one zlib makes, a power of two from 256 bytes to 32,768
  (`the_window_is_one_zlib_makes`); and with a size asked for the
  window is of that size, of a raw stream always and of a zlib stream
  once its header is read and not refused
  (`the_window_is_the_one_asked_for`). Whatever the calls, if what
  they are given is bytes. The sixth and seventh reviews asked for the
  predicate, and the eighth asked that further theorems of windows
  carry it. That zlib takes these settings and no others is on test,
  by `edge.c`.

**Nothing is proven of what a smaller window does to the data here.**
What is proven of one is in `spikes/windows`: that what is written is
the start of the stream's data.

11 wrong versions of these files fail, each in the proof
named: see "Wrong versions".

## The set

**Set 1.** [`SET.json`](SET.json) holds the number, and with it:

| | |
|---|---|
| inputs | 4,209, by the SHA-256 of their names and bytes |
| cases | 327,566, of 2,784,461 calls, by the SHA-256 of the cases as text |
| compared at each call | the return value, the bytes used, the bytes written, the bytes asked of the allocator, `total_in`, `total_out`, `adler` |
| compared for each case | the data; what `inflateEnd` gives back, in order |
| recorded, and compared between two builds of zlib | `data_type`, and the text of `msg` |
| windows | raw: 8 to 15. zlib streams: 0, and 8 to 15 |
| flush values | `Z_NO_FLUSH`, `Z_SYNC_FLUSH`, `Z_FINISH` |
| the allocator's answer at each call | grants, or refuses |
| kept runs | 16, by name |
| differences planted | 9, each by its case, its call and its field |
| wrong versions of the function | 13, by name |

**The test makes the set at each run and fails unless it is the set of
that number.** A change to an input, to a way of cutting, to a field,
to a kept run, to what is planted or to the wrong versions changes what
is made, and the test then says which part differs. `make new-set`
writes `SET.json` anew under the next number.

**The cases themselves are not kept as a file.** As text they are
about 1.3 GB: each case holds its input's bytes. What is kept is what
makes them, and their SHA-256. The inputs come from four places, each
the same at every build:

| Inputs | How many | What they are |
|---|---|---|
| given | 1,854 raw, 1,127 zlib streams | The differential test's inputs of at most 3,000 bytes |
| crafted | 507 raw, 507 zlib streams | `../windows/craft.py`: one copy each, at a distance a byte under a window's size, the size, and a byte over. As zlib streams their headers name that window: 256 bytes to 32K |
| made | 72 raw, 132 zlib streams | `../windows/made.c`: zlib's own deflate, with copies from about a chosen distance back. As zlib streams their headers name windows from 512 bytes to 32K |
| by hand | 3 raw, 7 zlib streams | In `test.py`: a copy from too far back; a pending copy; a stored block; a header that names a dictionary; a header that names 256 bytes; a wrong check value; no header |

- **The windows.** A given input is run at 15 and at one of 8 to 14,
  drawn. A crafted one at its own window and the one either side. A
  made one at five. One by hand at every window. A zlib stream also at
  0.
- **The ways of cutting,** for each input at each window: whole with
  room to spare; room for exactly the data; a byte of room short, then
  a byte; no room, then room, then none; half the room, then all; a
  window's worth of room, twice; a drawn room; all but the last few
  bytes; a drawn schedule; a byte at a time; small drawn pieces; and
  two in which the caller changes a byte that the first call did not
  use. For a crafted input, seven more: room that ends just before the
  copy, just after its first byte, and a window's worth before it.
  Each way has two more calls after it.
- **The flush values and the allocator's answers** of each case are
  drawn: one flush value throughout, or a mix; every request granted,
  every one refused, or a mix. Two cases of each way, and one for an
  input longer than 3,000 bytes.
- **A draw is by a seed made of the input's name, kind and window,** so
  a case does not depend on which others are in the set.

## The test's results

On every case (`make test-all`, 42 minutes here):

| | |
|---|---|
| inputs | 4,209 |
| inputs each at a window | 11,511 |
| cases | 327,566 |
| calls of zlib | 2,784,461 |
| cases that differ | 0 |
| calls that asked for the window | 213,690 |
| of them with `Z_NO_FLUSH`, `Z_SYNC_FLUSH`, `Z_FINISH` | 73,827, 73,990, 65,873 |
| asked for 256, 512, 1K, 2K bytes | 17,155, 21,892, 22,380, 19,861 |
| asked for 4K, 8K, 16K, 32K bytes | 16,339, 13,509, 12,966, 89,588 |
| calls refused the window | 80,138 |
| calls after the window was refused | 571,640 |
| calls that ended the stream and asked | 6,693 |
| calls with no room | 316,260 |
| calls after the end, after a refusal of the stream, after a request for a dictionary | 173,287, 490,228, 1,150 |
| calls before which the caller changed a byte no call had used | 36,348 |
| headers refused for their window | 423,206 |
| inputs at a window that zlib ends in one way and refuses in another | 2,929 |
| `Z_BUF_ERROR` with something done | 334,395 |
| `Z_OK`, `Z_STREAM_END`, `Z_NEED_DICT` | 663,303, 248,651, 1,476 |
| `Z_DATA_ERROR`, `Z_MEM_ERROR`, `Z_BUF_ERROR` | 584,584, 651,778, 634,669 |
| `inflateEnd` gave back the state alone; the window and then the state | 194,014; 133,552 |

The cases by kind and window:

| | 0 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|
| raw | | 14,176 | 17,026 | 16,908 | 14,990 | 13,716 | 11,762 | 11,416 | 55,670 |
| zlib | 50,367 | 13,423 | 14,614 | 15,072 | 12,798 | 11,152 | 9,532 | 8,402 | 36,542 |

The build's own run (`make`) takes one case in 16 by a fixed draw, and
always the kept runs and the cases with a planted difference:
20,708 cases, 174,933 calls, none different.

- **zlib** is the pinned release, unchanged, built twice: with the
  address and undefined-behaviour checkers, and plainly with `-O2`.
  Its allocator records what is asked and freed, and answers as the
  case says. Input and output are in blocks of exactly their size.
  `inflateEnd` must return `Z_OK` and leave nothing allocated.
- **The two builds must give the same rows,** and the same `data_type`
  and `msg` after each call. They do.
- **The test fails if its cases never show** one of the six return
  values; a request for the window under each flush value and of each
  size from 256 bytes to 32K; a refusal of it, and a call after; a
  request by the call that ends a stream; a call with no room; a call
  after the end, after a refusal and after a request for a dictionary;
  a changed byte; a header refused for its window; an input that zlib
  both ends and refuses; or a case of each kind at each window.
- **Every row is for the case it was asked of.** The test fails if a
  program's rows are not as many as the cases, or a row's name is not
  its case's.

### `data_type` and `msg`

The function says neither, by the owner's decision of 2026-12-25. The
test records both after every call and requires the two builds of zlib
to agree.

- **`msg`** was one of 15 texts, or none: "incorrect data check" in 23,899 calls, "incorrect header check" in 3,766 calls, "invalid bit length repeat" in 9,099 calls, "invalid block type" in 4,351 calls, "invalid code -- missing end-of-block" in 4,594 calls, "invalid code lengths set" in 9,040 calls, "invalid distance code" in 4,783 calls, "invalid distance too far back" in 67,236 calls, "invalid distances set" in 7,096 calls, "invalid literal/length code" in 3,822 calls, "invalid literal/lengths set" in 6,653 calls, "invalid stored block lengths" in 5,545 calls, "invalid window size" in 423,206 calls, "too many length or distance symbols" in 9,316 calls, "unknown compression method" in 2,178 calls; none in 2,199,877.
- **`data_type`** took 38 values. It is the bits left unused in
  the last byte, with 64 added while a block's last byte is not
  reached, 128 after the end of a block's header, and 256 within a
  table: as the manual says.

### The kept runs

Runs that the design or a review names. Each is a case of the set, and
zlib's answers are written in `test.py`: the test fails if zlib gives
others. Each answer is the return value, the bytes used, the bytes
written, and the bytes asked of the allocator.

| Run | Calls | zlib's answers | Given back |
|---|---|---|---|
| `pending_copy`, raw, 15 | `4:1:n:g`, `0:63:n:g` | `0:4:1:32768`, `1:0:20:0` | the window, then the state |
| `far_copy_exact_room`, raw, 15 | `11:3:n:g`, `11:303:n:g` | `0:10:3:32768`, `-3:0:0:0` | the window, then the state |
| `far_copy_exact_room_finish`, raw, 15 | `11:3:f:g`, `11:303:f:g` | `-5:10:3:32768`, `-3:0:0:0` | the window, then the state |
| `aa_all_ten`, zlib, 15 | `10:2:n:r` | `1:10:2:0` | the state |
| `aa_nine_refused`, zlib, 15 | `9:2:n:r`, `10:2:n:g` | `-4:9:2:32768`, `-4:0:0:0` | the state |
| `aa_nine_finish`, zlib, 15 | `9:2:f:r`, `10:2:n:g` | `-5:9:2:0`, `1:1:0:0` | the state |
| `raw_end_asks`, raw, 15 | `4:21:n:g` | `1:4:21:32768` | the window, then the state |
| `raw_end_finish`, raw, 15 | `4:21:f:g` | `1:4:21:0` | the state |
| `no_read_ahead`, zlib, 15 | `6:0:n:g`, `0:0:n:g` | `0:4:0:0`, `-5:0:0:0` | the state |
| `header_larger`, zlib, 8 | `10:2:n:g`, `10:2:n:g` | `-3:2:0:0`, `-3:0:0:0` | the state |
| `header_own`, zlib, 0 | `9:2:n:g`, `10:2:n:g` | `0:9:2:256`, `1:1:0:0` | the window, then the state |
| `changed_unused`, raw, 15 | `8:1:n:g`, `8:9:n:g:0.7a` | `0:6:1:32768`, `0:2:2:0` | the window, then the state |
| `f1_beyond_256`, zlib, 0 | `315:256:n:g`, `315:1000:n:g` | `0:263:256:256`, `1:52:47:0` | the window, then the state |
| `f1_beyond_257`, zlib, 0 | `315:257:n:g`, `315:1000:n:g` | `0:264:257:256`, `-3:46:43:0` | the window, then the state |
| `f1_review_256`, zlib, 0 | `14:256:n:g`, `14:1000:n:g` | `0:7:256:256`, `1:7:4:0` | the window, then the state |
| `f1_review_257`, zlib, 0 | `14:257:n:g`, `14:1000:n:g` | `0:9:257:256`, `-3:0:0:0` | the window, then the state |

- **The pending copy** is the design's: data that waits for room is
  written by a call that is given nothing.
- **A distance too far back, with exact room:** the call that reads it
  has no room and reports nothing, and the next refuses.
- **The five of `aa` and of the raw stream** are the table of the
  design's fifth trial: what is asked of the allocator depends on how
  the calls are cut.
- **`no_read_ahead`** is the run the review of 2026-12-27 asked step 5
  to keep: offered six bytes with no room, zlib takes four.
- **`header_larger` and `header_own`** are what the design left for
  this test to find: which window a zlib stream has.
- **The four of F1** are the two streams whose distance is greater
  than the window their header names, each paused a byte either side
  of where zlib's answer changes: with 256 bytes written the stream
  comes to its end, and with 257 it is refused.

### Differences planted

- **In the answers.** One field of the function's answer is changed
  in each of nine cases, one for each field compared, at a case and a
  call drawn by a fixed seed. The comparison must report those nine,
  each by its case, its call and its field, and nothing else. It does.
  A row lost and a row under another name are each reported too.
- **In the function.** [`variants.py`](variants.py) builds
  13 wrong versions, each one change to `AnyWindow.v`. Each
  is run on 2,000 cases drawn by a fixed seed, and the test
  fails unless it differs from zlib. On those cases:

| Wrong version | What it changes | Cases that differ | Fields that differ |
|---|---|---|---|
| `finish-asks` | With Z_FINISH, a call that goes on at the check value asks for the window. | 11 | adler, asked, given back, ret, total in, total out, used |
| `raw-end-quiet` | The call that ends a raw stream never asks for the window. | 67 | asked, given back, ret, total in, total out |
| `end-asks` | The call that ends a zlib stream asks for the window. | 93 | adler, asked, given back, ret, total in, total out |
| `refused-counts` | A call that was refused the window is counted by total_in. | 492 | total in |
| `refusal-forgotten` | After the window is refused, the calls go on. | 495 | adler, asked, data, given back, ret, total in, total out, used, written |
| `asks-twice` | The window is asked for again by a later call. | 841 | adler, asked, data, given back, ret, total in, total out, used, written |
| `raw-adler-one` | A raw stream's adler is one, as a zlib stream's is at the start. | 957 | adler |
| `waiting-off` | Data that waits for room is not looked at against the window. | 17 | adler, data, ret, total in, total out, used, written |
| `both-off` | Nor is a copy that was read with no room looked at by the next call. | 31 | adler, data, ret, total in, total out, used, written |
| `raw-window-doubled` | A raw stream's window is twice what was asked for. | 23 | data, ret, total in, total out, used, written |
| `asked-for-ignored` | A zlib stream is read as if 15 had been asked for: no header is refused for its window, and the window is 32K. | 556 | adler, asked, data, given back, ret, total in, total out, used, written |
| `asks-for-32k` | A zlib stream's window is asked of the allocator as 32K, whatever its size. | 246 | asked |
| `window-kept` | inflateEnd is said not to give the window back. | 841 | given back |

## Each case again, with every request refused

**Added on 2026-12-29, while the owner was away, on the branch
`milestone-4-delivers`. The collaborator reviewed it that day, and it
is changed on the review:** see
[the review of 2026-12-29](#the-review-of-2026-12-29). The sixth
review said what the set shows of failures: a refusal is drawn for each case, so a
request is refused where the draw falls. For every place a request can
be refused, it said, each run is to be made again with its first
request refused.

**`make test-refused` does that** (22 minutes here). What it
runs is not the set, and the set and its number are as they were. It
is each case of set 1 whose answers were drawn as granted or as a
mix, again, with every request for memory refused. So the first
request such a case comes to is refused, wherever it is. Nothing is
drawn for it. 4,370 of the cases are a mix that had come out with
every answer a refusal: they are run again as they are.

**The 16 kept runs go with it twice: as they are, and again with
every request refused.** The second is new since the seventh review.
Ten of the kept runs are granted a window, and the review found that
eight of those had no case like them among the refused: `pending_copy`,
`raw_end_asks`, `far_copy_exact_room_finish`, `changed_unused`,
`header_own`, `f1_beyond_256`, `f1_beyond_257` and `f1_review_257`.
The copies are named `kept/NAME/refused`. The run fails unless each
kept run that was granted a window is, in its copy, refused it by the
same call, and each other copy answers as the kept run did.

**What is run is kept, as a count and a digest:**
[`REFUSED.json`](REFUSED.json). 245,608 cases made from set 1, their
2,087,555 calls, and the SHA-256 of those cases in order; and the 16
kept runs, twice. The run fails if the cases it makes are not those:
if one is lost, or is still granted a request. The digest is the one
the review made for itself from the set. `make new-refused` writes
the file anew. **And the run now fails if its cases never show a
thing its list names** (`NEED_REFUSED` in `test.py`): a refusal, a
call after one, a request at each window of each kind and with each
flush value, and a byte changed that no call had used. Before, that
check was skipped for this run.

| | |
|---|---|
| cases of set 1 run again | 245,608 of 327,550 |
| their calls | 2,087,555 |
| cases in which zlib and the function differ | 0 |
| cases that come to a request for the window, which is refused | 160,182 |
| cases that come to no request | 85,426 |
| calls after the refusal | 1,145,640 |
| the call at which the request falls | from the 1st to the 41st, at 41 different calls |
| the request refused: 256 bytes, 512, 1K, 2K, 4K, 8K, 16K, 32K | 12,855, 16,484, 16,774, 14,888, 12,264, 10,067, 9,678, 67,172 |
| the request refused at flush `n`, `s`, `f` | 55,271, 55,373, 49,538 |
| the function took | 985 seconds on 16 processors |

- **In zlib a refused request is not made again.** No case comes to a
  second request, and each call after the refusal returns
  `Z_MEM_ERROR` having used, written and asked nothing. The test now
  checks this of zlib's rows, and fails otherwise: in this run, and
  in the set's own cases with every request refused. **Since the
  seventh review the first `Z_MEM_ERROR` has to come with a request:**
  the check took a row that answered "no memory" having asked for
  none. The check is itself tried at each run on two rows made right
  and six made wrong.
- **A difference planted in each of the nine fields is reported, and
  nothing else,** at a case and a call drawn for this run.
- **The wrong versions.** Four are wrong about a refusal, or about
  what is asked for, and must differ from zlib on these cases. They
  do, on 6,000 cases drawn: `refusal-forgotten` in 3,901,
  `refused-counts` in 3,877, `asked-for-ignored` in 1,636,
  `asks-for-32k` in 651.
  4 more differ: `end-asks` in 285, `finish-asks` in 49,
  `raw-adler-one` in 2,852, `raw-end-quiet` in 186.
  **5 differ in none of the 6,000, and are not asked to:**
  `asks-twice`, `both-off`, `raw-window-doubled`, `waiting-off` and
  `window-kept`.
  With every request refused no window is ever held, and the
  assistant's reading is that these are wrong only with one. That
  reading is not checked.
- **`make` runs one in 16 of them,** with the kept runs both ways:
  15,466 cases, none different.
- **Limits.** The cases are the set's, and so are the calls after the
  refusal. `inflateInit2` is still always granted its state. The
  timing of whole inputs is not part of this run.

## The window's size and what is given back, on their own; the window at the edge

**Added on 2026-12-29, while the owner was away, on the branch
`milestone-4-delivers`. The collaborator reviewed it that day, and it
is changed on the review:** see
[the review of 2026-12-29](#the-review-of-2026-12-29). The sixth
review said two things of the window that were left not done. The window's size
and the names of what is given back are made by the function's driver,
and warrant comparisons of their own. And the window asked for should
be one that is taken, at the edge.

- **Each row is now checked by the case alone,** zlib's and the
  function's apart (`own_window` in `test.py`). A request has to be
  for the window's size: 2 to the bits the case asks for, or at 0, 2
  to the bits the header names. No second window may be made. What is
  given back has to be the window and the state exactly when a request
  was granted, and the state alone otherwise. The check reads nothing
  the driver makes. **It holds of every row of set 1,** 327,566
  cases, in both, and of every row of the cases refused again.
  133,552 cases of set 1 give back a window and 194,014 do not.
- **The header is read as the caller gave it, since the seventh
  review.** A caller may change bytes that no call has used, and the
  cases do. The check read the header from the input as the case
  first has it. The review's case: the first call is given nothing,
  and the second is given a header changed to name 1K. zlib and the
  function ask for 1,024 bytes, rightly; the check refused that row,
  and took it with 32,768 put in. Now the check makes each call's
  bytes as the driver does, keeps the two that were used as the
  header, and at 0 takes no request before a header zlib takes has
  been used. The counts of what the cases show use the same header.
- **Each stream is followed as not yet asked, granted or refused,**
  for every mix of the allocator's answers, where before only grants
  were followed. A call that asks has written something. A first
  `Z_MEM_ERROR` comes with a request, which the allocator refused.
  After a grant or a refusal no call asks again. What is given back
  is held to that.
- **The check is tried at each run** on eight rows made right and
  twenty made wrong. Among the wrong: a size doubled, a window made
  and not given back, one given back that was never made, a second
  window, a request with nothing written, "no memory" with no
  request, a request after a grant that the allocator then refuses,
  a window given back after a refusal, 32K where the header names
  1K, the header's size where 4K was asked for, and the review's case
  with 32,768.
- **No saved row of either whole run is refused by the check as it
  now stands:** zlib's rows and the function's, of set 1 and of the
  cases refused again.
- **Tried beforehand on zlib's saved rows, with rules made wrong.**
  The rule held of all 327,566. "The header's size always" failed in
  12,777 rows, "32K always" in 124,102, "given back whenever asked"
  in 80,138, "never given back" in 133,552. That trial is not in the
  tree.
- **The cases now have to show a request at each window of each
  kind.** In set 1 the requests of a raw stream at 8 to 15 bits are
  12,469, 15,078, 14,856, 12,839, 11,742, 10,030, 9,535 and 45,410.
  Those of a zlib stream at 0 and at 8 to 15 are 34,590, 2,329, 4,503,
  4,740, 4,610, 3,378, 2,292, 2,255 and 23,034. With the header's
  window below the window asked for there are 12,777, and with the
  same, 34,364. A header is refused for a window one bit above the one
  asked for in 154,649 calls, of 423,206 that refuse a header for its
  window: these two count calls, and a call after the refusal answers
  the same.
- **`edge.c` asks zlib alone which settings it takes.** Of the
  settings from -17 to 15, `inflateInit2` takes 17: -15 to -8 for raw
  Deflate, and 0 and 8 to 15 for a zlib stream. It refuses the rest
  with `Z_STREAM_ERROR`. The window then asked for is 2 to the bits
  set; at 0, the window the header names; with a header one bit below,
  still 2 to the bits set; with a header one bit above, the stream is
  refused and nothing is asked. So the cases ask for every setting
  zlib takes for these two kinds, and no other. Run with one expected
  answer made wrong, the program has to fail, and does.
- **Limits.**
  - **`AnyWindow.v` still takes any number for the window.** Since
    2026-12-30 `taken` of `Taken.v` says in Rocq which are taken, and
    two theorems are stated under it. The function itself is not
    changed. That the test never gives it another, and that zlib
    takes no other, are on test.
  - **Settings above 15 are for gzip** and are not looked at.
  - **The check by the case alone is a check of the rows.** It says
    nothing of when a request is made: that is compared with zlib, as
    before.
  - **The driver still makes both.** The size is the function's
    `window_bytes` read after the call, and the names are the
    function's `window_made` read at the end. Neither is an answer of
    the function's own.

## A first block of no type: obligation 27 on zlib

**Added on 2026-12-29, on the seventh review, which the owner took as
the owner's own decisions.** The review gave a rule for a first block
of the type the format keeps back, as a candidate, and had tried it at
the window of 32K on 3,072 schedules. By the owner's rule a rule is
tried against zlib in every setting before it is written.
[`reserved.py`](reserved.py) does that, and `make` runs it.

**The rule.** At the start of a raw stream, or after the two bytes of
a zlib header that zlib takes and that names no dictionary: when the
first byte of the Deflate data is in hand and its block type is the
kept-back one, bits 1 and 2 both set, the call uses up to that byte
and no more, writes nothing, asks for no memory, and returns
`Z_DATA_ERROR`.

- **135,936 schedules, at 17 settings of kind and window:** a raw
  stream at 8 to 15 bits; a zlib stream at 0 and at 8 to 15, with a
  header that names each window no larger than the one asked for.
  Every first byte with that type, 64 of them. The header and the
  byte cut every way. Room for nothing, for one byte and for 64. The
  three flush values. The allocator granting and refusing. And a call
  after the refusal, which has to answer `Z_DATA_ERROR` and do
  nothing.
- **It held of every one,** in both builds of zlib, and the function
  written out from Rocq answers the same.
- **Three rules made wrong each break the check:** that the byte
  after is used too; that the answer is `Z_BUF_ERROR`; and that a
  first byte of any block type is refused.
- **Five of zlib's answers made wrong are each refused:** a byte
  written; the byte not used; memory asked for; a call that goes on;
  and a byte more used.
- **The rule is obligation 27** of
  [`../streamobligations`](../streamobligations/README.md), and the
  function is proven to keep it in
  [`../wholecall/Reserved.v`](../wholecall/Reserved.v).
- **Limit.** A header that names a larger window than was asked for
  is refused at the header, by another rule, and is not among these.

## What the minute is of

The design's limit is of "each of the fixed inputs whole". **Those are
the 2,988 inputs of the differential test,** 1,859 raw and 1,129 zlib
streams, as they were on 2026-12-25: each given whole in one call, at
32K, with every request granted and room for its data and 300 bytes
more.

- **Both inputs of no bytes are among them,** one of each kind, since
  2026-12-28. Before that the timing left them out and was of 2,986:
  the review found it.
- **So are the five of more than 3,000 bytes,** which are not among
  the set's given inputs: the set cuts only the 2,981 that are not
  empty and are at most 3,000 bytes.
- **The inputs made for this set are not timed:** the crafted ones, the
  made ones and those by hand. The set has 4,209 inputs by name. The
  review timed all of them whole and got 100.8 seconds, over the
  minute. The design's limit was written of the fixed inputs before
  this set was made, and by the owner's decision of 2026-12-28 it
  stays of them.
- **Each figure is one run on one machine.** The review's run of the
  2,988 took 11.2 seconds. The test fails at a minute, and the margin
  is what is relied on, not the figure.

## "The same place", tried directly

**Since 2026-12-28 this is kept as a test of zlib and nothing more.**
By the owner's decision, on the review's recommendation, the milestone
asks for no theorem of it. The same end however it is cut is proven
without it, in `spikes/wholecall`.

The design asked that the stronger hypothesis of its first trial be
tried: two runs brought to the same place by different calls, then
given the same calls. It says what the same place is: the same kind of
stream, the same window asked for, the same dictionary or none, and the
same bytes used and written since `inflateInit2`.

[`place.py`](place.py) tries it against zlib, built with the checkers,
at each build. For each input and each of about eight cuts, twelve ways
of calling bring zlib to the cut, and each is followed by the same
later calls, four lists of them. Runs that reached the same bytes used
and written are compared in what the later calls return, use and write,
the counters, `adler` and the data.

| | Groups of two runs or more | Runs | Groups where the later calls differ |
|---|---|---|---|
| As worded: the bytes used and the bytes written | 93,736 | 1,124,832 | **594** |
| With a refused run a place of its own | 95,624 | 1,124,832 | 0 |

**A group is a place with one list of later calls.** The 93,736 are
23,434 cuts, each with four lists of later calls. Counted as an input,
the bytes used and the bytes written, there are 22,222 places. The
review counted these.

- **As the design words it, the hypothesis does not hold of zlib.**
- **All 594 places are of one kind:** 390 raw streams and
  204 zlib streams. One run has been refused: a call returned
  `Z_DATA_ERROR`. The other read the same bytes with no room left and
  passed over a copy from too far back: its call did not refuse. To a
  call with no room the first answers `Z_DATA_ERROR` and the second
  `Z_BUF_ERROR`. Given room, both answer `Z_DATA_ERROR`.
  - The smallest is the kept run `far_copy_exact_room`.
- **With a refused run taken as a place of its own, no place differs.**
- **`data_type` is not decided by the place:** it differs between runs
  at 4,384 of those places, and in a later call at 52 where
  all else agrees. The design already sets it apart.
- **The check fails** if a place differs with a refused run apart, if
  a place differs as worded where no run was refused, or if none
  differs as worded, which would make this section untrue.

**What the trial is of, in the review's words:** "32 KiB, no setter,
all allocations granted, equal consumed and emitted bytes, same live
or refused status, same later calls". What is compared is what the
later calls return, use and write, the counters, `adler` and the data.
**Not compared:** `data_type`, what is asked of the allocator, and
what `inflateEnd` gives back.

**Why every request must be granted.** The review gave two runs, and
both came out so here:

- **A raw stream, `00 03 00 fc ff 61 62 63 03 92 00`,** with the
  window refused if it is asked for. With room for three bytes and
  with room for four, the first call uses ten bytes and writes `abc`.
  One asks for memory and returns `Z_MEM_ERROR`. The other reaches
  `Z_DATA_ERROR`. Both runs are refused, at the same bytes used and
  written, and the next call's answer differs.
- **A zlib stream, `78 9c 4b 4c 04 00 01 25 00`,** nine of the ten
  bytes of the stream of `aa`, with room for two. One run is given
  the nine at once and refused the window. The other is given the
  header first, then the rest, and refused the window in the second
  call. Both use nine, write `aa` and return `Z_MEM_ERROR`. The next
  call reports `total_in` as nought in one and two in the other. So
  telling the error codes apart is not enough where memory can be
  refused.

**Whether the milestone needs the hypothesis.** The design asked that
this be looked into here, before anything is spent on proving it. The
assistant's reading was that it does not: "the same end however it is
cut" is proven in `spikes/wholecall` without it, and so are the
obligations and the caller's loop. **The review agreed, and the owner
decided so on 2026-12-28:** it is kept as this trial, and dropped as a
theorem the milestone asks for.

## Wrong versions

[`wrong.py`](wrong.py) changes one thing in a copy of the files, and
the build fails unless the proof named stops, with the error named.

| Wrong version | What it says | The proof that stops |
|---|---|---|
| `raw-end-quiet` | The call that ends a raw stream is said never to ask for the window. | `wants_window_tied` of `AnyWindow15.v` |
| `starts-at-16k` | A zlib stream starts with a window of 16K, where the function of Whole.v has 32K. | `start_tied` of `AnyWindow15.v` |
| `raw-adler-one` | A raw stream's adler is one. | `adler_tied` of `AnyWindow15.v` |
| `refused-counts` | A call that was refused the window is counted by total_in. | `any_call_15` of `AnyWindow15.v` |
| `asks-twice` | The window is asked for again by a later call. | `any_call_15` of `AnyWindow15.v` |
| `raw-window-doubled` | A raw stream's window is twice what was asked for. | `step_tied` of `AnyWindow15.v` |
| `fourteen-is-the-same` | Asked for 14, the function is said to be the function of Whole.v, as it is asked for 15. | `start_tied` of `AnyWindow15.v` |
| `equal-window-refused` | A header that names 256 bytes, asked for 256 bytes, is said to be refused. | `header_own_window` of `AnyWindowRuns.v` |
| `f1-pause-ends` | The stream of finding F1, paused where zlib refuses it, is said to come to its end. | `f1_paused_at_257_refused` of `AnyWindowRuns.v` |
| `the-window-half-as-large-at-most` | The window is said to be 16,384 bytes at most, where a setting of 15 makes one of 32,768. | `the_window_is_one_zlib_makes` of `Taken.v` |
| `a-setting-of-seven-taken` | A zlib stream is said to take a setting of 7. | `taken_decided` of `Taken.v` |

**The two switches of the function with a window stop no proof here.**
At 32K the function is `Call.v`'s whatever they are, which
`spikes/windows` proves. The test tells them: `waiting-off` and
`both-off` above.

## Limits

- **That the function is zlib's is on test only,** and only on this
  set. Nothing here is about zlib's C.
- **No dictionary is set in any case.** A request for one is in the
  set, and the calls after it. The design's "same place" speaks of a
  dictionary: none is tried. That is step 7's, and the function of
  `spikes/dictionary` is of the 32K window.
- **`inflateInit2` is always granted its state.** A refusal there is in
  the trial of `uncompress2` in `spikes/wholecall`, and not here.
- **The cases are kept as what makes them and a SHA-256, not as a
  file.** A reader who wants them runs the test, which writes them to
  `build/callbycall`. The given inputs are the differential test's,
  made at each build by the top of the repository; if they change, the
  test fails until the set has a new number.
- **The allocator's answer is one for each call.** A call asks at most
  once, which the zlib side checks.
- **"The same place" is tried at 32K only,** with no dictionary and
  every request granted, on the given inputs and nine by hand. It is a
  test of zlib, not of the function, and nothing is proven. No theorem
  of it is asked for.
- **What the test shows of failures is of this set, and of its cases
  run again.** In the set a refusal by the allocator is drawn for
  each case, and `inflateInit2` is always granted. The review found a
  real refusal of the first request for a window at every call from
  the first to the 41st at which one was seen. That is not every place
  at which a request can be refused: for that, the review said, each
  run would be made again with its first request refused. **Done on
  2026-12-29,** by `make test-refused`: see "Each case again, with
  every request refused". It is not part of the set.
- **The trial of "the same place" compares the data before the cut by
  its length, and the data after it byte for byte.** The review made
  the runs again with the data before the cut compared too, and it
  agreed in every group. The trial here is not changed.
- **The window's size and the names of what is given back are made by
  the function's driver,** `driver.ml`, and compared with zlib's as
  part of each row. The review said they warrant comparisons of their
  own. **Done on 2026-12-29:** each row is checked by the case alone,
  and zlib is asked which windows it takes. See "The window's size
  and what is given back, on their own". The driver still makes both.
- **`AnyWindow.v` gives no theorem for a window smaller than 32K.** It
  is tested there, and proven only where 15 is asked for.
- **A row that is short is now an error.** Since 2026-12-28 the test
  checks, before it counts anything, that each row has an answer of
  every field for every call asked, as many notes beside it, data as
  long as the calls say they wrote, and no more used than the input
  has. The review asked for it.
- **The proof is of 15 only.** At a smaller window nothing ties the
  function to the theorems of step 6, and the design asks for nothing
  there.
- **Lengths are those that fit an `unsigned`.** `Z_BLOCK` and `Z_TREES`
  are not carried.
- **The function keeps all the data, not a window of it,** as the
  functions under it do. It is slow on long data with little room: the
  whole set takes 33 minutes of the function on 16
  processors.
- **One target and one configuration of zlib.**
- **It adds to the full check:** about 10 minutes,
  measured once, on 2026-12-29.
  It was about 7 before the share of the cases refused again was
  part of `make`.
- **The owner has read none of this.**

## What was said beforehand

- **The assistant expected the two functions not to fit without
  change.** They fit: on the first run of 17,094 cases at every window,
  flush value and answer of the allocator, no case differed.
- **The assistant wrote four of zlib's kept answers from a sweep and
  got one wrong:** for the stream of F1 paused at 256 bytes it wrote
  nine bytes used by the first call, and zlib uses seven. The test
  refused it, and the answer is now zlib's.
- **The first timing of the given inputs whole was 178 seconds,** over
  the design's minute. The function was not the cause: the test had
  given each call room for four million bytes, and the function's room
  is a number counted out one by one. With room for the data and 300
  bytes more it was 10.5 seconds.
- **The README said the 10.5 seconds were of "each given input
  whole", and the design that they were of 2,986 inputs "of at most
  3,000 bytes".** They were of 2,986 inputs: every fixed input but
  the two of no bytes, the five longer than 3,000 bytes among them.
  The review found it. The timing is now of all 2,988, and says what
  it is of.

## The review of 2026-12-28

[The review](../../docs/reviews/milestone-4-steps-5-7-review.md) was
of this spike and of `spikes/dictionary`. The owner took its
recommendations as the owner's own.
[What was done](../../docs/reviews/milestone-4-steps-5-7-review-response.md)
is with it. Of this spike:

| What the review said | What was done |
|---|---|
| **Merge it as an exploration** | Merged into `main` on 2026-12-28 |
| **Accept exit criteria 3 and 4 for set 1,** under the design's fixed inputs | Decided so by the owner. The design says it |
| **Say what the timing is of, and include both inputs of no bytes.** Treat each figure as one run | "What the minute is of". The test times 2,988 and prints what they are |
| **"The same place": keep it as a trial, and ask for no theorem** | Decided so. Its words are the review's, and what is not compared is said |
| **The 93,736 are groups, not places** | Said, with the review's counts |
| **Check that each row is whole before the counts are made** | The test does |
| **Say what the test shows of failures, and that `AnyWindow.v` gives no general theorem for smaller windows** | In the limits |
| **Adding cases makes a new set number** | Said under the answer |
| **Keep what makes the cases, the fixed inputs and the hashes; do not keep 1.3 GB of cases** | It is so kept. The owner's point 2 below is closed by it |
| **For every place a request can be refused, make each run again with its first request refused** | **Done on 2026-12-29,** on a branch: 245,608 cases, none different. "Each case again, with every request refused" |
| **Compare the window's size and what is given back on their own. Check the window asked for at the edge** | **Done on 2026-12-29,** on a branch: each row checked by the case alone, in zlib's rows and the function's; `edge.c`. "The window's size and what is given back, on their own" |

## The review of 2026-12-29

[The review](../../docs/reviews/milestone-4-delivers-review.md) was of
the branch `milestone-4-delivers`. The owner took its recommendations
as the owner's own. For this spike it said:

| What the review said | What was done |
|---|---|
| **Eight kept runs that are granted a window have no refusal like them.** Keep the 16 as they are, add copies with every request refused under names of their own, and check that each grant is refused at the same first request | Done: see [each case again](#each-case-again-with-every-request-refused) |
| **The file of cases was written before the cases were changed,** so what was kept was not what was run. Keep the set's digest; write what is run, or its count and digest; fail if a case is lost or still granted | `REFUSED.json`, checked at every run |
| **The check of what the cases show was skipped for the refusal run** | It has a list of its own, and the run fails without each thing on it |
| **The window check reads a header that the caller has since changed** | It reads the header as the caller gave it at each call |
| **The checks take "no memory" with no request, skip a mix of answers, and follow grants only** | Each stream is followed as not yet asked, granted or refused. A first "no memory" comes with a request; a call that asks has written something; none asks twice |
| **Keep the refusal run beside set 1,** and the 13 wrong versions in the set's own test. Of the wrong versions on the refused cases: ask for a difference from those the sample tells, and report the rest as not told | Kept beside the set. Eight are asked to differ on the refused cases, and do. Five are reported as not told on that sample and are not asked to be |
| **A rule for a first block of the kept-back type,** as a candidate | Tried at every window: see [obligation 27 on zlib](#a-first-block-of-no-type-obligation-27-on-zlib) |
| **A Rocq predicate for the window settings that are taken:** 8 to 15 for a raw stream, and 0 or 8 to 15 for a zlib stream | Done on 2026-12-30: `taken` of `Taken.v`, with two theorems of the window under it. `AnyWindow.v` itself still takes any number |
| **The changes of decoding that depend on the window need an argument of their own** before the refused cases are said to stand for every refusal | Not done, and nothing here says so: the refused cases are the set's, with its refusals moved |

## For the owner

1. **Whether exit criteria 3 and 4 are met by set 1.** **Decided on
   2026-12-28: they are.**
2. **How the set is kept.** **Decided on 2026-12-28, as it is kept
   now:** what makes the cases, and the hashes. What follows is as it
   was put. The design says the set is "kept in the
   repository". Here the inputs' makers, the ways of cutting, and a
   SHA-256 of the inputs and of the cases are kept, and the cases are
   made again at each run. The cases as a file would be
   about 1.3 GB.
3. **The words for "the same place".** **Decided on 2026-12-28:** a
   refused run is a place of its own, the words are the review's, and
   the milestone asks for no theorem of it.
4. **The reading of `AnyWindow.v`,** if the function is to be kept
   this way: it is the function exit criterion 3 speaks of.
5. **Whether the cases refused again are to be part of a set.**
   **Decided on 2026-12-29, on the seventh review: they stay beside
   set 1,** and the decision of point 1 stands. What follows is as it
   was put. As they are, they are a run beside set 1: the set, its
   number and the decision of point 1 are untouched. Made part of the
   set they would give it a new number, and exit criteria 3 and 4
   would then be to be met again of it. A set of both was tried in
   scratch and passed whole: 573,174 cases and 4,872,016 calls, none
   different.

## Files

| File | What it is |
|---|---|
| `AnyWindow.v` | The whole call with any window |
| `AnyWindow15.v` | Asked for 15 it is the whole call of `spikes/wholecall` |
| `AnyWindowRuns.v` | Kept runs, computed of the function |
| `Taken.v` | The window settings zlib takes, as a predicate, and the window the function then has. Added 2026-12-30 |
| `AxiomAudit.v` | What the results rest on |
| `Extract.v`, `driver.ml` | The function written out as a program for the test |
| `calls.c` | zlib's side of the test |
| `edge.c` | Which window settings zlib takes, and the window it then asks for |
| `test.py` | The set, the comparison, the kept runs, what is planted; and the cases again with every request refused |
| `SET.json` | The set's number and what it is of |
| `REFUSED.json` | The cases refused again: their count, their calls and their digest |
| `reserved.py` | Obligation 27, a first block of the kept-back type, tried on zlib and on the function at every window |
| `variants.py` | Wrong versions of the function, for the test |
| `wrong.py` | Wrong versions of the files, each to stop a proof |
| `place.c`, `place.py` | "The same place", against zlib |

## Building

```
make differential     # at the top of the repository, once
make -C spikes/callbycall
make -C spikes/callbycall test-all
make -C spikes/callbycall test-refused
```

The first `make` here also builds the four spikes this one reads.
