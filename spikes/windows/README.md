# Spike: the function of step 4 with a smaller window

Run on 2026-12-27 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0. Exploratory. Not part of
`make check`. It is run by `make full`.

An exploration for step 4 of
[the design of Milestone 4](../../docs/design/milestone-4.md), done
while the owner was away, on the branch `milestone-4-windows`.
**Nothing here is text to be trusted, and nothing is about zlib's C.**
It uses no VST. **The collaborator's review of 2026-12-27 read it and
accepted it as exploratory work, with corrections that are made: see
"What the review of 2026-12-27 found". The owner has read none of
it.** It is built over the function of
[spikes/shortread](../shortread/README.md), and changes no file there.

## The question

The function of `spikes/shortread` has one window, 32K, where a copy
may reach back over all the data there is. zlib is given a window from
256 bytes to 32K. The design asks of step 4:

> The function carries smaller windows and the test runs them. A
> theorem for them is not asked.

And it asks that the state keep the windows apart: the one the header
names, the one asked for, the history kept, and what the present call
has written. The design's own trials had found that a smaller window
changes which copies are refused. What zlib does call by call was not
written down, and the function could not say it.

## The answer

**zlib's rule is found, the function says it, and the two agree at
every call of the trial: 324,464 calls, in 61,446
cases, at every window from 256 bytes to 32K.**

1. **What zlib does with a copy,** from reading `inflate.c` and
   `inffast.c` and from runs of zlib, and then on test:
   - **With room, a copy may reach back over all that the present call
     has written, and then into the window.** The window holds the last
     bytes written before the call: as many as the window's size, or
     all of them if they are fewer. What the call itself has written is
     not counted against the window, however much it is.
   - **With no room left, a copy is read and not looked at.** The call
     stops, and the next call looks.
   - **A copy that the room cut is looked at again** by the next call
     that has room, against the window alone. What the last call wrote
     is in the window by then, and no more than the window's size of
     it.
2. **So the same stream, at the same window, comes to its end in one
   way of calling and is refused in another.** Given room for
   everything, a copy from further back than the window is made, since
   the call has written what it reaches. With the room cut before the
   copy, or in the middle of it, the next call refuses. A copy can be
   refused with some of its bytes written. Of 4,842 inputs
   each at a window, zlib does both with 954.
3. **What zlib does with a zlib stream's header.** A header that names
   a larger window than was asked for is refused there, with the two
   bytes used. Asked for nought, zlib takes the window the header
   names. Asked for a larger one than the header names, it takes the
   one asked for.
4. **The function,** `Window.v`: the function with room of
   `spikes/shortread`, and where an item is read that is a copy, the
   window is looked at. It keeps two numbers more between calls: the
   distance of the copy whose data waits, and how far back a copy could
   reach when the call stopped.
5. **Proven, with no axiom:**
   - **With the window of 32K it is the function of
     `spikes/shortread`,** call for call, in the decided shape and with
     the zlib stream around it. So what is proven there holds of this
     one at 32K.
   - **A fast form computes the same,** at any window. The trial runs
     the fast form.
   - **With any window, what the calls have written is the start of the
     stream's data.** A smaller window can make a call refuse. It can
     not make it write a wrong byte.
6. **Two switches, each one thing zlib does, to see that the trial
   tells.** With the second off, a copy once begun is finished: the
   trial tells it from zlib. **With the first off alone it does not,
   and that is as reasoned:** see
   [the first switch](#the-first-switch-changes-nothing-alone).

No zlib crash, out-of-bounds access, hang or sanitizer report was
found. zlib is built with the address and undefined-behaviour checkers.
That a stream is refused or not by how its output is cut is what zlib
does with a window smaller than a distance in the stream. It is no
fault of memory: zlib refuses, and reads nothing it does not hold.

## What was built

| File | What it holds | Result |
|---|---|---|
| `Window.v` | The function with room and a window: `go_room_w` and `room_call_w`. The two switches. With 32K a call is a call of `Room.v`'s function, `room_call_w_32k` | Proven. No axiom |
| `WindowFast.v` | The same as `FastRoom.v` keeps the data, and `room_call_wf_same`: it computes what `Window.v`'s function computes, at any window | Proven. No axiom |
| `WindowCall.v` | The decided shape over both, `call_w` and `call_wf`: the state keeps only bits of bytes taken, and a call answers how many bytes it took. `call_wf_same`, and `call_w_32k`: with 32K a call is a call of `Call.v` | Proven. No axiom |
| `WindowZ.v` | The zlib stream around it, with a window asked for: nought, or 8 to 15. `wrapped_call_w_15`: asked for 32K it is the wrapper of `ZCall.v` | Proven. No axiom |
| `WindowSound.v` | With any window and either switch, what the calls have written, and what waits, are the start of the stream's data: `window_written_is_right` | Proven. No axiom |
| `WindowRuns.v` | Nine runs in Rocq's kernel on two streams made by hand, at windows of 256 and 512 bytes. Each is a run of pristine zlib too | Proven. No axiom |
| `wrong.py` | Nine wrong versions of those files | All fail, each in the proof named |
| `Extract.v`, `driver.ml`, `pieces.c`, `made.c`, `craft.py`, `trial.py` | The trial against pristine zlib | Passes, on every input and on the one in twenty-four that each build runs |
| `AxiomAudit.v` | What 31 results rest on | No axiom |

## What zlib's source says

The project builds zlib without `INFLATE_STRICT`, so the limit `dmax`
that the header's window sets is not looked at. What is left is the
window itself.

- **`inflate.c`, where a copy is made:** if there is no room, it
  leaves. Otherwise the distance is set against what this call has
  written. What reaches further is taken from the window, and if it
  reaches further than the window holds, the stream is refused:
  "invalid distance too far back".
- **`inffast.c`** does the same where there is much room.
- **The window is brought up to date when a call leaves,** with what
  the call wrote. It holds no more than its size.
- **`inflate.c`, where the header is read:** a header that names a
  larger window than was asked for is refused: "invalid window size".

## The function

What is kept between calls is what `Room.v` keeps and two numbers:

| Kept | What it is |
|---|---|
| The place, the data written, the data that waits, whether a far copy was passed over | As in `Room.v` |
| `dp` | The distance of the copy whose data waits, or nought |
| `reach` | How far back a copy could reach when the call stopped: what the call had written, and the window before it |

`reach` is kept for one use. A call that refuses takes the fewest bytes
on which its item is refused, and to find them the item is asked again
on fewer bytes, as `Call.v` does. For a copy, "refused" depends on how
far back it could reach.

**The four windows the design names are apart.** The one asked for is
an argument. The one the header names is read from the header by
`WindowZ.v`, which chooses the size and keeps it beside the function's
state. The history kept is the data written before the call, of which
the last window's worth counts. What the present call has written is
counted from the data's length at the start of the call.

**The function keeps all the data, not a window of it.** It says what
zlib writes and when it refuses. zlib's own buffer of the window, and
when it is asked for and given back, are for the allocation model,
which is not here.

## The first switch, off alone, is not told by the trial

The first switch is what zlib's source does: with no room left a copy
is not looked at until the next call. Turned off, the copy is looked at
where it is read, against what can be reached then.

**Turned off alone, the function differs from zlib in none of the
39,809 cases it was run on.** That is a fact of the trial and no
more. Nothing is proven of it.

**The assistant reasoned that the switch changes nothing, and one step
of that was wrong.** It said that a copy that cannot be reached where
it is read reaches further back than all the data. That overlooks data
that has passed out of the window. With a window of 256 bytes, 257
bytes written by earlier calls and none by this one, a distance of 257
is within all the data and beyond `reach`. The review of 2026-12-27
found this.

**What the two settings do apart.** A copy is read with no room left,
at a distance within all the data written:

| The distance | First switch on | First switch off |
|---|---|---|
| Within the window | The copy waits | The copy waits |
| Beyond the window, within `reach` | A refusal is kept for the next call with room | The copy waits. The next call with room looks at it again, by the second switch, and refuses it |
| Beyond `reach` | Too far | Too far |

In the middle row the two keep different states between the calls. The
answers may still be the same. **That they are the same over every way
of calling on, calls with no room repeated among them, is not
proven.**

**Both switches are kept.** With both off the trial tells, in
3,713 cases, and with the second off alone in
1,851. The first is not to be taken out of the function
unless equal answers are proven first.

## The kept runs

Two streams made by hand, in `WindowRuns.v`. Each is 257 bytes in a
stored block, a copy from 257 bytes back, two letters, and the end. The
copy is of three bytes in one and of 258 in the other. At a window of
256 bytes the copy reaches one byte further than the window holds.

| The window | The calls | What zlib and the function do |
|---|---|---|
| 256 | Room for everything | The stream comes to its end: 262 bytes |
| 256 | Room for 257, then for the rest | The first call writes 257 and takes all but three bytes. The second refuses, taking nothing |
| 256 | Room for 258, of the long copy, then for the rest | The first call writes 258, one byte of the copy. The second refuses, with 257 bytes of the copy not written |
| 256 | The long copy, room for everything | It comes to its end: 517 bytes |
| 512 | The same cuts | Each comes to its end |

And with the second switch off, the run that refuses in the middle of
the copy does not: the copy is finished.

## Wrong versions

**Nine, each one change to a file that is kept. All fail,** in
every build. `wrong.py` makes each in a directory of its own and
requires it to fail inside the proof named, with the error named.

| Version | What it changes | Where it fails |
|---|---|---|
| `sixteen-k-is-the-same` | A window of 16K is said to be the function of `Room.v`, as 32K is | `room_call_w_32k` |
| `reach-forgets-the-window` | A copy is said to reach only what the call has written | `go_room_w_32k` |
| `fast-window-not-cut-down` | The fast function's window is not cut down to the data there was before the call | `reach_f_same` |
| `fast-waiting-against-the-window` | The fast function looks at a copy that waits against the window's size, though less may be written | `room_call_wf_same` |
| `fast-refusal-forgets-waiting` | Whether a call would refuse is asked without the copy that waits | `refused_wf_same` |
| `equal-window-refused` | A header that names the window asked for is refused | `window_of_15` |
| `waiting-before-written` | What waits is said to come before what is written | `window_written_is_right` |
| `a-cut-copy-finished` | At 256 bytes a copy from 257 back, cut by the room, is said to be finished | `cut_in_the_copy_refused` |
| `switch-off-still-refuses` | With the second switch off, that run is said to refuse still | `a_copy_begun_is_finished_with_the_switch_off` |

## The trial against zlib

`trial.py` gives the same calls to pristine zlib and to the function
written out from Rocq, and compares what each call ends with: the
answer, the bytes used, the data so far, and at the end the data.

**The inputs.** The differential test's inputs have few copies from
far back, so most are made here:

- **555 streams made by hand,** `craft.py`: stored blocks of
  data, then one copy with the fixed codes. For each window from 256
  bytes to 32K the distance is a byte under the window's size, the
  size, and a byte over; the data before it is as long as the distance,
  a byte more, 300 more, and a byte less than the window; there are
  no letters, one or five between the data and the copy; the copy is
  of 3 bytes and of 258. As zlib streams, each has a header that names
  its window.
- **72 raw streams and 132 zlib streams made by
  pristine zlib's own deflate,** `made.c`: random bytes of a chosen
  length, from 100 to 32,000, and then parts of them again. The zlib
  streams' headers name windows from 512 bytes to 32K.
- **Some of the differential test's inputs,** one in twenty of those
  under 2,000 bytes.

**The windows.** For each input, the windows about the distance in it:
the size under, the size, and the size over. For zlib's own streams the
smallest and the largest as well, and for the differential test's
inputs 256 bytes, 4K and 32K. Each zlib stream is also run with nought
asked for, which is the header's window, and there the room is cut
about the header's window.

**The ways of calling.** The input whole, or in three or four pieces.
Room for everything; for a window's worth; for random amounts; for one
fortieth of the input at each call. And for the streams made by hand:
room that ends just before the copy, one byte into it, a byte before
it, and a window's worth before it, and with a call that is given no
room between.

**The result, on every input:**

| | Count |
|---|---|
| Cases | 61,446 |
| Calls | 324,464 |
| Cases zlib refuses | 23,349 |
| Cases where the function differs from zlib | 0 |
| Inputs at a window that zlib ends one way and refuses another | 954 of 4,842 |

**The wrong versions of the function, on the smaller inputs,**
39,809 cases:

| Version | Cases that differ from zlib |
|---|---|
| `planted`: one added to the count of data of a call that goes on | 26,603 |
| `waiting-off`: a copy once begun is finished | 1,851 |
| `both-off`: both switches off | 3,713 |
| `larger`: the window twice the one asked for, raw streams | 3,610 |
| `next-off`: the first switch off alone | 0 |

The trial fails if any of the first four is not told from zlib.

**Each build runs one input in twenty-four:** 2,667 cases
and 13,363 calls, none different, and the four wrong versions
told.

## Limits

- **No theorem says that the function is zlib's `inflate`.** That it
  agrees with zlib is on test. Nothing here is about zlib's C.
- **Of smaller windows one thing is proven:** that what is written is
  the start of the stream's data. `window_written_is_right` is of
  calls that pass the bits left over from one to the next, and of
  pieces that, joined, have a continuation that decodes. It does not
  say when a call refuses. It does not say what happens when a caller
  offers other bytes in place of those a call left untaken, which the
  exported interface allows. That a call refuses only where zlib
  does, that a stream given room for everything comes to its end, and
  the bounds on the calls, are proven for 32K only, by way of
  `spikes/shortread`. The design asks no theorem for smaller windows.
- **The rule was found by reading the source and by runs, and the
  trial's inputs were made to try that rule.** A way of calling that
  the trial does not have may show another. Four timings of the
  function with room were found so, two of them by reviews.
- **Raw Deflate and zlib streams.** No dictionary is set, and with a
  dictionary the window holds its bytes before any data is written.
  That is step 7's.
- **`Z_NO_FLUSH` only.** The window is asked for at other times with
  `Z_FINISH`, which the design's trials show.
- **Allocation is not in it.** zlib's window buffer is not modelled:
  the function keeps all the data.
- **`reach` is kept for the refusing call's count of bytes alone,** and
  that count is on test only, as in `spikes/shortread`.
- **The fast form is slow on a long input with little room.** The
  wrong versions are run only on inputs of 4,200 bytes or fewer, which
  leaves out most inputs for the windows of 8K and more.
- **The inputs are made at each build and are not kept as files.** The
  design asks step 5 for kept inputs with header windows from 512
  bytes to 16K. `craft.py` and `made.c` make such inputs, the same each
  time.
- **One target and one configuration.**
- **It adds to the full check:** about 2 minutes, measured once
  with other work beside. Nearly all of it is the trial.

## What was said beforehand

- **The assistant expected the window to be one comparison:** a
  distance against the window's size. zlib counts what the present
  call has written apart from the window, and looks again at a copy
  that the room cut.
- **The assistant wrote the function with two rules and then reasoned
  that the first is not needed.** One step of the reasoning was wrong,
  as the review of 2026-12-27 found. The trial does not tell the first
  switch off from zlib, and nothing is proven. It stays in.
- **The assistant expected the proof for any window to be long.** It
  is the proof of `RoomEnd.v` with one more case, and needed no new
  idea.
- **The function has differed from zlib in no run of the trial.** The
  rule had been taken from the source and from runs of zlib by hand.
  So the switches were added, to see that the trial could have told.
  The trial's first run did fail, for a fault of the trial's own: it
  gave more room than zlib's program holds.

## What it means

- **Step 4's function can carry smaller windows at small cost:** two
  numbers more in the state, one comparison where a copy is read, and
  one at the start of a call.
- **At a smaller window a refusal can depend on the room.** With a
  window smaller than a distance in the stream, whether zlib refuses
  depends on how the output is cut. So "the same end however it is
  cut", which the design asks at 32K, is false of zlib at such a
  window, and the design does not ask it there. A theorem for smaller
  windows would need the condition the design names: that enough
  history is kept. Here that is: no copy reaches further back than the
  window. That is enough, and more than is needed: a copy that reaches
  further can still be written from what the present call has written.
  Such a theorem would also need a header that zlib takes, where there
  is one, and the usual conditions on the caller and on memory.
- **The draft obligations are for the window of 32K.** What a caller
  may rely on at a smaller window is not written, and this is what it
  would have to take into account. The review of 2026-12-27 keeps the
  general obligations at 32K through step 6.

## What the review of 2026-12-27 found

The collaborator's
[review of the night's four branches](../../docs/reviews/milestone-4-night-branches-review.md)
accepted this spike as exploratory work. The owner took its decisions
as their own. What it found here, and what was done:

| Found | Done |
|---|---|
| The reasoning for the first switch overlooked data that has passed out of the window | The section is written again. It says what the two settings do apart, and that equal answers are not proven. Both switches are kept |
| `window_written_is_right` does not settle when a call refuses, nor bytes offered in place of those left untaken | Said under "Limits" |
| The general obligations stay at 32K through step 6. No distance beyond the window is enough for a later theorem, and not needed | Said under "What it means" |
| The trial cut the room at 32K for a zlib stream run with nought asked for, though its header names a smaller window | `trial.py` takes the window from the header there |
| The trial paired the two programs' rows without seeing that each answered every case | `trial.py` fails unless each program gives one row to each case, in order, by name. The wrong versions' rows are held to the same |

## For the owner to read

Nothing here is put forward as text to be trusted. If the function of
step 4 is to carry windows as this one does, what would be read is:

- `Window.v`: `wrules`, `reach_of`, `go_room_w` and `room_call_w`.
- `WindowZ.v`: `window_of` and `head_part_w`.

## Files

| File | What it is |
|---|---|
| `Window.v` | The function with room and a window, and that at 32K it is `Room.v`'s |
| `WindowFast.v` | A fast form, and that it computes the same |
| `WindowCall.v` | The decided shape over both |
| `WindowZ.v` | The zlib stream around it, with a window asked for |
| `WindowSound.v` | With any window, what is written is the start of the stream's data |
| `WindowRuns.v` | Nine runs in Rocq's kernel |
| `Extract.v` | Writes the function out as OCaml. Compiled in the build directory |
| `driver.ml` | Runs the function call by call, and its wrong versions |
| `pieces.c` | Runs pristine zlib call by call, with a window asked for |
| `made.c` | Makes streams with pristine zlib's deflate |
| `craft.py` | Makes streams by hand |
| `trial.py` | Makes the cases, runs both, compares |
| `wrong.py` | The wrong versions of the proofs |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Compiles the proofs; checks the wrong versions and the axioms; runs the trial |

The proof files have 218, 176, 144,
83, 204 and 90 lines that are
not comment, in that order.

## Building

`make check` and `make differential` at the top of the repository
first, for the specification's built files, for pristine zlib and for
the inputs. The build makes `spikes/shortread` first, and what that
reads. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/windows
```

The trial on every input, which took about 72 minutes, measured
once with other work beside:

```bash
tools/in-container.sh make -C spikes/windows trial-all
```
