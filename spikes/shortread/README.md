# Spike: taking up a short read

Run on 2026-12-26 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0. Exploratory. Not part of
`make check`. It is run by `make full`.

An exploration for step 4 of
[the design of Milestone 4](../../docs/design/milestone-4.md), done
while the owner was away. **Nothing here is text to be trusted, and
nothing is about zlib's C.** It uses no VST. No one has read it.

## The question

The function of step 4 says what one call of `inflate` does. It is to be
built from the readers of the Milestone 2 decoder, which answer "ok",
"bad" or "short". The design names one risk of its own there:

> Milestone 2 proves that "ok" and "bad" stay so when more bits come. Of
> "short" it says nothing. To go on from a short read is the new problem
> here.

So: can a decoder built from those readers stop at a short read, be
given more, and go on, and is it then proven to end as the Milestone 2
decoder ends? And does such a decoder do, call by call, what zlib does?

## The answer

**Yes to the first, proven. Yes to the second on test, with six things
that zlib does and the readers by themselves do not.**

1. **A decoder that reads one item at a time can stop and go on.** When
   an item is short it keeps the bits it has and reads the same item
   again when more come. Nothing is asked of "short" but that. This is
   proven of any such decoder, not only of Deflate's.
2. **The Milestone 2 readers, put together an item at a time, are such
   a decoder,** for raw Deflate, under both readings of the format.
3. **However the input is cut into pieces, that decoder ends as the
   Milestone 2 decoder answers for the input whole:** the same data and
   the same count of bytes used, for a stream; waiting, for input that
   is cut short; refusing, for input that is no stream.
4. **Against pristine zlib, call by call,** with room for all the
   output: on 38,412 ways of cutting 1,854 inputs,
   439,784 calls, it differs from zlib on 282 ways. All are
   on input that is no stream, and all are of two kinds, about which
   call refuses. With those two put in, it differs on none.
5. **With room for the output given call by call,** four more things
   had to be said. With them, a function that takes room does what zlib
   does on 1,091,778 calls, 47,556 ways of cutting and of giving
   room: the same answer, the same bytes used and the same bytes written
   at every call.
6. **Four things are proven of that function.** When it says a stream
   has ended, the data written is the stream's. Whatever it has written
   of a stream, at any call, is the start of that stream's data. Given
   a stream, whole or in pieces by a caller's loop that is written
   down, with room for at least a byte at every call, it ends the
   stream, within as many calls as there are pieces and bytes of data.
   And it does not refuse the start of a stream. What each call uses,
   and that input which is no stream is refused, are on test only.
7. **Written out as a program, the decoder is too slow for the design's
   limit, and a variant of it is not.** The design allows the function
   of step 4 a minute on the fixed inputs. The decoder takes six
   minutes and forty-four seconds. A variant proven to compute the same
   takes six seconds. So does the function with room, made fast the
   same way and proven to compute the same.

## What was built

| File | Contents | Result |
|---|---|---|
| `Resume.v` | Any decoder that reads an item at a time: stopping at a short read and going on | Proven. No axiom |
| `Items.v` | The Milestone 2 readers as such a decoder, and that it ends as the Milestone 2 decoder does | Proven. No axiom |
| `Timing.v` | The same with zlib's timing in two places, and that what it decodes the other decodes the same | Proven. No axiom |
| `Examples.v` | The decoder run on two streams and on input that is no stream, and a caller that forgets the bits held | Computed by Rocq's kernel |
| `Room.v` | The same with room for the output, as a function | A definition and two computed examples |
| `RoomEnd.v` | What that function writes is right: at the end of a stream, and before it | Proven. No axiom |
| `RoomProgress.v` | That function brings a stream, given whole, to its end, within a number of calls | Proven. No axiom |
| `RoomPieces.v` | The same for a stream given in pieces by a caller's loop; that the start of a stream is not refused; and that the reader with zlib's timing keeps its answers when more bytes come | Proven. No axiom |
| `Fast.v` | A variant of the decoder that is fast enough to run, and that it computes what the decoder of `Timing.v` computes | Proven. No axiom |
| `FastRoom.v` | The same for the function with room | Proven. No axiom |
| `wrong.py` | Nineteen wrong versions of `Resume.v`, `Items.v`, `Room.v`, `RoomProgress.v`, `RoomPieces.v`, `Fast.v` and `FastRoom.v` | All fail, each in the proof named |
| `Extract.v`, `driver.ml`, `pieces.c`, `trial.py` | The trial against pristine zlib | Passes, on every input and on the one in four that each build runs |
| `AxiomAudit.v` | What 82 results rest on | No axiom |

## Stopping and going on, for any decoder

`Resume.v`. It is not about Deflate.

**The setting.** A decoder keeps a place. A reader takes the place and
some bits, and reads one item: it answers "ok" with a new place and the
bits left, or "short", or "bad". One call reads items until one is
short, one is bad, or the place is the end. It stops in one of three
ways, and it keeps the place it stopped at and **all the bits it has
not used**.

**What is asked of the reader of an item.** Three things:

- An "ok" and a "bad" stay as they are when whole bytes are added
  after the bits. This is what Milestone 2 proved of its readers.
- An "ok" uses at least one bit.
- A property of places that the reader needs is kept from item to item.

**What follows.**

- `run_one`, `run_exists`: from a place and some bits there is exactly
  one way for a call to stop.
- `run_kept`: a call that reached the end, or refused, would have done
  the same with more bytes after.
- **`taken_up`:** a call stopped for want of bits. Going on from where
  it stopped, with the bits it kept and new ones, ends exactly as one
  call from the start would have ended, given all the bits at once.
- **`same_end`:** two ways of cutting the same bits into pieces of
  whole bytes end the same way, at the same place, with the same bits
  unused.
- `fed_whole`, `whole_fed`: calls over pieces end as one call over all
  the bits, and the other way round.
- `call` is one call as a function, and `call_run` says it is the
  relation above.

**Why nothing is needed of "short".** A reader that was short is run
again from the start of its item, on the bits it had and the new ones.
What it answered the first time is not used. So the only thing asked is
that the items read before it stay read, which is the first of the
three things above.

## Deflate, an item at a time

`Items.v`.

**The places:**

| Place | The decoder is |
|---|---|
| `Block` | Before the three bits that start a block |
| `Lengths` | In a stored block, before its length and the length's complement |
| `Data` | In a stored block, with a number of bytes still to come |
| `Tables` | In a dynamic block, before its two codes |
| `Symbols` | In compressed data, before a symbol. It holds the block's two codes |
| `End` | Past the last block |

**The items.** Each is the Milestone 2 decoder's own reading of that
part, cut off where that decoder would go round again: the three bits;
the length and its complement, with the check that they agree; one
byte of a stored block; the two codes of a dynamic block; one literal,
or one length with its distance and the copy they stand for, or the
end of the block.

**Two items are larger than zlib's.** zlib can stop and go on inside
the head of a dynamic block, and between a length and its distance.
Here each is one item, read again from its start. So this decoder may
hold more bits between calls than zlib's 64-bit buffer does. That does
not show in what a call answers, uses or writes. It will matter when
the state is tied to zlib's C.

**Whole bytes.** A stored block's length starts at the next whole
byte. The Milestone 2 decoder finds that place by counting the bits
left, and so does this one. That is right only while every piece is
whole bytes, which is why the first thing asked of a reader says
"whole bytes".

**What is proven,** under each of the project's two readings of the
format:

- The readers meet the three things `Resume.v` asks.
- `whole_agrees`: given all the bytes at once, the decoder ends as
  `inflate_as` of Milestone 2 answers. Where that decodes, this stops
  at the end with the same data and the same count of bytes used.
  Where that answers "incomplete", this waits. Where that answers
  "invalid", this refuses.
- **`pieces_agree`:** the same, for the bytes cut into any pieces.

## zlib's timing, in two places

`Timing.v`. The trial found two places where the readers of Milestone 2
and zlib differ in a call. Both are on input that is no stream.

| | The readers of Milestone 2 | zlib |
|---|---|---|
| A repeat of the previous code length, where there is none | Refuse when the symbol is read | Reads the symbol's two more bits first. With those not yet given, it waits |
| A literal and length code with no code for the end of the block | Do not look, and read on | Refuses when the block's codes have been read |

- **Neither is new.** Both are within what Milestone 2 left open: which
  of "invalid" and "incomplete" is answered for input that is no
  stream. The second is the fixed case `dynamic_no_end_of_block` of the
  differential test.
- `item_z` is the item reader with those two changes.
- **Three things are proven of it.**
  - An item it reads, the reader of `Items.v` reads the same way. So a
    stream that it decodes, that one decodes to the same data
    (`done_z_done`).
  - The other way about, for a stream: items that the reader of
    `Items.v` reads to the end of a stream, it reads too
    (`reads_to_end_z`, in `RoomProgress.v`). So the two decode the same
    streams.
  - It keeps its answer when more whole bytes come (`item_z_kept`, in
    `RoomPieces.v`), as the readers of Milestone 2 do. That is what
    `Resume.v` asks of a reader that is to stop at a short read and go
    on. The theorems of `Resume.v` are not written out for it.
- **Where the two wait or refuse, on input that is no stream, is on
  test only.**

## Examples

`Examples.v`. Computed by Rocq's kernel, on zlib's reading.

- `feed` makes the calls, and `feed_fed` proves that what it computes
  is what the relation of `Resume.v` says.
- **`73 c4 06 00`,** the letter A and a copy of twenty more. Given
  whole, cut after each byte, and a byte at a time: twenty-one A's.
  After the first byte alone the decoder waits and holds five bits.
  After three it holds thirteen, where zlib holds four: the length and
  its distance are one item.
- **A stored block,** cut inside its length and inside its data.
- **A length that does not agree with its complement** is refused in
  the call that gives the last of the four bytes, and the call before
  waits.
- **A caller that forgets the bits held** does not end as the stream
  does, on either stream, once the input is cut.

## Wrong versions

**Nineteen, each one change to a file that is kept. All fail,** in every
build. `wrong.py` makes each in a directory of its own and requires it
to fail inside the proof named, with the error named. A version that
failed elsewhere would be reported. For the two of the function with
room the change is to `Room.v`, which still compiles, and the proof
that stops is in `RoomEnd.v`. The three named `progress-`, and
`pieces-sooner` and `start-never-waits`, change what is claimed, not
the function: each claims more than is so. `pieces-dropped` changes
the caller's loop.

| Version | The change | The proof it stops |
|---|---|---|
| `no-align` | A stored block's length is read where the bits stand, not at the next whole byte | `stored_reads`: the item no longer reads what Milestone 2 reads |
| `any-bits` | A reader is said to keep its answer when any bits are added, not whole bytes only | `item_kept`, at the stored block's length |
| `data-lost` | A byte of a stored block is used and not given out | `data_reads` |
| `copy-swapped` | A copy is made with its length and distance the wrong way round | `compressed_round` |
| `forgets` | A call that stops for want of bits forgets the bits it holds | `go_run`: what the function answers is not a run |
| `ends-early` | A call that stops for want of bits is taken to have ended | `go_run` |
| `room-says-done` | The function with room says the stream has ended when it stops because its room is used up | `go_room_reads` |
| `room-forgets-far` | The function with room passes over a copy from too far back and forgets that it did | `go_room_reads` |
| `fast-back` | The fast decoder takes the byte a distance back from one place too far | `back_rev` |
| `fast-short` | The fast decoder's reader of a number says "short" when exactly the bits it needs are left | `read_number_f_same` |
| `fast-count` | The fast decoder adds a byte of a stored block to the data and does not count it | `item_f_same` |
| `fastroom-count` | The fast function with room does not count the bytes it writes | `go_room_f_same` |
| `fastroom-added` | The fast function with room keeps the bytes an item added the wrong way round | `go_room_f_same` |
| `progress-no-room` | The stream is said to be ended by calls that may be given no room | `drains` |
| `progress-sooner` | The stream is said to be ended one call sooner | `room_comes_to_end`, at a stream with no data |
| `progress-any-code` | zlib's timing is said to read the head of a dynamic block if its code has a code for the byte 255, where what it needs is one for the end of the block | `read_dynamic_codes_ok_z` |
| `pieces-dropped` | The caller's loop, after a call that wants input, gives none and drops the piece it should have given | `loop_ends` |
| `pieces-sooner` | The loop is said to end one call sooner | `loop_ends`, where the first call ends the stream |
| `start-never-waits` | The start of a stream is said never to make a call wait for input, where what is so is that it is never refused | `calls_on_way` |

## The trial against zlib

`trial.py`, with `pieces.c` for zlib and `driver.ml` for the decoders
written out as OCaml.

**How.** The same calls are made of pristine zlib, as a raw stream with
the 32K window, and of the decoder. For each call both print how it
stopped, how many bytes of input it used, and how much data there is so
far; at the end, the data. The trial compares the lines.

- zlib is built with the address and undefined-behaviour checkers.
- **What a call is given is in memory of exactly its size,** made
  afresh for the call and freed after it: the input not yet used and,
  in part two, the room. So zlib cannot read a byte it was not given,
  or a piece again after its call, or write past its room, unseen.
- **The inputs** are the raw Deflate inputs of the differential test:
  streams, and input that is no stream. 1,854 are used. Four are left
  out as longer than 6,000 bytes, and one is empty.
- **Each build runs parts one and two on one input in four,** to keep
  the full check short. `make trial-all` runs them on every input.
  **The numbers below are of every input, run on 2026-12-26.** It was
  not run alone: the full check was building beside it, and it took
  fifteen minutes. Part three is run on every input in every build.

### Part one: input in pieces, room for everything

Each input is given whole, a byte at a time, cut in two at every place
or at sixteen, and three ways drawn at random.

| | |
|---|---|
| Ways of cutting | 38,412 |
| Calls of zlib | 439,784 |
| zlib's last call ends a stream | 5,948 |
| zlib's last call wants more | 27,040 |
| zlib's last call refuses | 5,424 |
| The decoder of `Timing.v` differs from zlib | **0** |
| The fast decoder of `Fast.v` differs from zlib | **0** |
| The decoder of `Items.v` differs, where zlib says "invalid bit length repeat" | 5 |
| The decoder of `Items.v` differs, where zlib says "invalid code -- missing end-of-block" | 277 |
| The decoder of `Items.v` differs anywhere else | **0** |

**Whenever zlib went on, it had used every byte it was given.** The
decoder says that of itself by how it is made, and zlib agreed on every
call. `pieces.c` fails if zlib ever leaves input with room to spare.

### Part two: room given call by call

The calls are those of a caller's usual loop. A piece is given. While a
call fills its room, another call is made with what is left of the
piece and new room. Then the next piece is given. Each input is cut in
up to four ways and given room in up to nine: a byte or two to a call
where the data is short, a fifth of the data, exactly the data, a byte
more, 257 bytes, 258 bytes, and three sizes drawn at random.

**What the trial found zlib to do,** which `Room.v` says as a function:

1. **What an item gives is written as far as there is room. The rest is
   kept, and a call writes it before it reads anything.** With output
   still to write and no room, a call reads nothing.
2. **With no room left, a call reads on for as long as nothing has to
   be written.** So a call that fills its room may also end the stream.
3. **But it does not take a byte of a stored block with no room.** Such
   a byte goes straight to the output.
4. **A copy from further back than there is data is refused only when
   there is room to write.** With none, the call stops having used the
   copy's bits, and the next call refuses it. The design reports this
   from the trials before it; here it is in a function that zlib agrees
   with.

| | |
|---|---|
| Ways of cutting and of giving room | 47,556 |
| Calls of zlib | 1,091,778 |
| Calls that went on | 1,045,558 |
| Calls that ended a stream | 6,835 |
| Calls that refused | 6,152 |
| Calls that could do nothing | 33,233 |
| The decoder of `Room.v` differs from zlib | **0** |
| The fast function of `FastRoom.v` differs from zlib | **0** |

**Each of rules 2, 3 and 4 is a switch, and with any one off the
decoder differs from zlib:**

| With the switch off, the decoder | Ways on which it differs |
|---|---|
| Stops as soon as its room is used up | 14,163 |
| Takes a byte of a stored block with no room | 4,663 |
| Refuses a copy from too far back when it is read | 365 |

So the trial has inputs that tell each rule from its absence.

**The bytes used.** The decoder holds bits, and zlib counts bytes. The
trial takes the decoder to have used every byte when it stops for want
of input, and otherwise every byte of which it has read a bit. zlib
agreed on every call.

### What is proven of the function with room

`RoomEnd.v`. Two theorems, under both readings. In both, whole bytes
are given in any pieces, and the function is called once for each
piece, with any room at each call, from the start.

**`room_end_is_right`.** If the last call says that the stream has
ended, then:

- the Milestone 2 decoder decodes the bytes, all pieces together, and
  the data it gives is exactly the data the calls have written;
- no data is left to write.

**`room_written_is_right`.** Let the pieces be the start of a stream:
with some bytes after them, the Milestone 2 decoder decodes the whole.
Then, whatever the calls answered, the data written so far is the start
of that stream's data. So is the written data with the data read and
still to write after it.

**Both hold with the three switches set any way.** So they do not
depend on the rules the trial found. They depend on what a call does
with the data: it writes what there is room for, keeps the rest, and
loses and adds nothing.

**How.** One call reads items of the decoder of `Timing.v` and does
nothing else to the data (`go_room_reads`). What that decoder reads,
the decoder of `Items.v` reads. And that one, at its end, has the data
the Milestone 2 decoder gives. A call that passed over a copy from too
far back never says the stream has ended, nor does any call after it
(`far_never_done`).

**What those two do not say.**

- **That a stream is ever brought to its end.** A function that always
  answered "full" would meet them. The next section proves it, for a
  stream.
- **That input which is no stream is refused,** or when.
- **Anything of what is written from input that is the start of no
  stream.** The second theorem is about the start of a stream only.
- **Anything about the bytes a call uses,** how many it writes, or its
  answer when the stream has not ended.
- **Anything about the caller's loop.** The calls are any calls.

### That the function with room comes to the end of a stream

`RoomProgress.v` and `RoomPieces.v`. Three theorems, under both
readings, and what they stand on.

**`stream_comes_to_end`.** Take bytes that the Milestone 2 decoder
decodes, to some data. Give all of them to the first call. Give every
call room for at least one byte, and the calls after the first no
input. Then:

- within as many calls after the first as the data has bytes, a call
  says the stream has ended;
- the data written by then is exactly the stream's data, and none is
  left to write.

On the way it shows, of each call before that one: it answers; it does
not wait for input and does not refuse; and it uses all its room. So
each writes at least a byte, and that is where the count of calls
comes from.

**`stream_in_pieces_comes_to_end`.** The same for a stream given in
pieces, by a caller's loop that `RoomPieces.v` writes down as a
function, `loop`:

- it calls the function with a piece of the input and some room;
- after a call that used up its room, it calls again with new room and
  no new input;
- after a call that wants input, it gives the next piece;
- it stops when a call says the stream has ended. It gives up if a
  call refuses, if a call wants input and there is none, or if it runs
  out of rooms.

Take pieces that together are bytes the Milestone 2 decoder decodes,
to some data. Give every call room for at least one byte. Then:

- the loop ends with a call that says the stream has ended, and does
  not give up;
- it has made at most as many calls as there are pieces and bytes of
  data;
- the data written is exactly the stream's data, and none is left to
  write.

**So the end does not depend on how the input is cut or on the room
given,** for a stream and this loop: it is the stream's data.

**The bound is within the design's.** With no piece empty there are at
most as many pieces as bytes of input. Obligation 14 of the design
allows the bytes of input and of data and one.

**`stream_start_not_refused`.** Any calls from the start, with any
pieces and any room, a call with no room among them. If the bytes
given, with some bytes after them, are bytes the Milestone 2 decoder
decodes, then the last call did not refuse, and no call has passed
over a copy from too far back. So when a call refuses, the bytes given
so far are the start of no stream. This is the half of a refusal that
the design calls its soundness. It says nothing of when a refusal
comes.

**All three hold with the three switches set any way.**

**How.** In three parts.

- **`room_comes_to_end`:** the same, of input that the decoder with
  zlib's timing reads to the end of a stream. From a state on the way
  to the end, the item to be read is read (`to_end_step`). So a call
  can stop only at the end, or with its room used up
  (`go_room_to_end`).
- **`reads_to_end_z`:** items that the decoder of `Items.v` reads to
  the end of a stream, the decoder with zlib's timing reads too.
  `Timing.v` proved only the other way about. The two differ in two
  places. Where a length repeats the previous one, they read the same
  bits whenever there is a previous one. And a literal and length code
  with no code for the end of the block is one whose block never ends
  (`end_reads_256`), so no stream that ends has one.
- **`on_way_step`, for pieces:** with only some of a stream's bits in
  hand, the next item is read as it would be with all of them, or it
  is short and there are bits to come. It is not refused. That is
  `item_z_kept`: the reader with zlib's timing keeps an "ok" and a
  "bad" when more whole bytes come.

**What they do not say.**

- **That a stream is ended by calls given no room.** In the two
  theorems of the end, every call has room for a byte.
- **That input which is no stream is refused,** or when. A refusal is
  proven right, not certain. The second half of obligation 14, a bound
  on the calls for any input, is not here.
- **The bytes a call uses,** or what the calls answer on the way.
- **Anything of another loop.** The design's loop keeps the input a
  call did not use and gives it again. Here the function keeps the
  bits it has not used, and the loop gives only what is new. A loop
  that gives a new piece before the function wants it is not this one.
- **Anything about zlib.** They are about the function of `Room.v`.
  That zlib does the same is the trial's.

So of what step 6 of the design asks of the function of step 4,
streaming progress is proven here for a stream, by this loop. The rest
is on test only.

### Part three: every input whole, and the time it takes

The fast decoder of `Fast.v` is given every input that is not empty,
whole, in one call: all 1,858, the four longest among them. The trial
requires that it prints what zlib prints, and that it takes no more
than a minute for all of them.

Then the fast function with room, of `FastRoom.v`, is given the same
inputs whole, with room for 4,096 bytes at each call, and the same is
required of it. Only the four longest have more data than that, so
only they take more than one call.

| | The fast decoder | The fast function with room |
|---|---|---|
| Inputs | 1,858, the longest of 33,044 bytes | The same |
| Calls of zlib | 1,858 | 1,886 |
| Differs from zlib | **0** | **0** |
| Time, with the full check building beside it | 5 to 6 seconds | 5 to 6 seconds |

Part two also runs the fast function with room, on every way of
cutting and of giving room that it runs the function of `Room.v` on,
and requires the same of it.

### Checks on the trial itself

- **A planted difference is caught,** in each part: a decoder that
  says a byte of data more than there is.
- **The review's pending copy** is one of `Room.v`'s computed examples:
  `73 c4 06 00` given whole with room for one byte. The first call uses
  all four bytes and writes one. The second is given nothing, writes
  twenty and ends the stream.

## A decoder fast enough to run

`Fast.v`. The design of Milestone 4 stops the work of step 4 if the
function, written out as a program, cannot be run on the fixed inputs
within a minute.

**The decoder of `Timing.v` does not meet that.** Given each of the
1,858 inputs whole, it takes six minutes and forty-four seconds. Nearly
all of that is four inputs of about 33,000 bytes, a minute and more
each. Without them it takes seven seconds.

**Why, in two parts.** Each makes the time grow as the square of the
length.

1. **The Milestone 2 reader of a number measures all the bits that are
   left, each time it reads.** `read_number` asks whether the bits left
   are fewer than it needs by counting them all. So does everything
   built on it: a byte of a stored block, the bits after a length or a
   distance code, the head of a dynamic block.
2. **The data is a list with the newest byte at its end.** Adding a
   byte goes through all the data, and so does finding the byte a
   distance back.

**The assistant first took the second to be the whole of it, and it is
the smaller part.** With only the data changed the time fell from 404
seconds to 265. With the reader changed as well it fell to 5.

**What `Fast.v` changes.**

- `read_number_f` takes the bits it needs from the front and counts
  those.
- The data is kept newest first, with the count of it beside. A byte is
  added in one step, and the byte a distance back is that many places
  in.
- Nothing else. The places, the items and the two timings are those of
  `Timing.v`.

**What is proven:** `call_f_same`. A call of the fast decoder, from a
state of the decoder of `Timing.v` kept the fast way, gives exactly
what a call of that decoder gives, kept the fast way: the same stop,
the same place, the same data, the same count, the same bits left. So
it holds of any number of calls, each from the state the one before
left. What is proven and tried of the decoder of `Timing.v` holds of
the fast one.

**What is measured.** All with the full check building beside it, on
this machine, once each:

| The decoder | Time for the 1,858 inputs whole |
|---|---|
| Of `Timing.v` | 404 seconds |
| With the data newest first, and the Milestone 2 reader of a number | 265 seconds |
| Of `Fast.v` | 5 to 6 seconds |

The second is not kept as a file. It was a step on the way.

**What is still slow in it, and does not show on these inputs.**

- The head of a dynamic block is read by the readers of Milestone 2,
  which measure all the bits left for each number in it.
- At a stored block's length, the place of the next whole byte is found
  by counting all the bits left: once for each stored block.
- A copy takes, for each byte, as many steps as its distance.
- The bits are a list of bits, eight to a byte, and the numbers are
  Rocq's, written out with nothing mapped to the machine's.

### The function with room, made fast

`FastRoom.v`. The function of `Room.v` is built on the decoder of
`Timing.v` and keeps its data oldest first, so it is slow in the same
two ways. `go_room_f` is that function, line for line, with the data
written kept newest first with its count, and with the fast reader of
an item. The data read and not yet written is kept as `Room.v` keeps
it.

**What is proven:** `room_call_f_same`. A call of the fast function,
from what `Room.v` keeps between calls kept the fast way, gives exactly
what a call of the function of `Room.v` gives, kept the fast way: the
same answer, the same place, the same data written and still to write,
the same bits left, the same room left. So what is proven and tried of
that function holds of the fast one, the theorems above among them.

**What is still slow in it.** At each call it counts the bits it holds,
and joins the new bits after them. So many calls, each with much input
still held, take time that grows as the product of the two. A caller
that gives a long input whole and a byte of room at a time would show
it. The trial has no such case among its long inputs.

## Limits

- **Raw Deflate only.** No zlib header, no check value, no dictionary.
- **One window: 32K.** Smaller windows change which distances are
  refused, and the design's trials show it. Not tried here.
- **`Z_NO_FLUSH` only.** No `Z_FINISH`, `Z_BLOCK`, `Z_TREES` or
  `Z_SYNC_FLUSH`.
- **Allocation is not in it.** Every allocation succeeds.
- **Of the function with room four things are proven:** that it is
  right when it says a stream has ended, that what it writes of a
  stream is that stream's data, that it brings a stream to its end,
  whole or in pieces, within a number of calls, and that it does not
  refuse the start of a stream. Not proven: that it refuses what is no
  stream, a bound on the calls for input that is no stream, and what a
  call uses. Those are theorems of step 6 of the design, of the
  function of step 4. They are not attempted here.
- **The other proofs are about input cut in pieces with no limit on
  room.** What is on test is wider than what is proven.
- **What zlib uses of an input it refuses is not compared.** The
  decoders do not say it. The data written by then is compared.
- **The messages, `data_type` and the counters are not compared,**
  except that `total_out` is checked against the bytes written.
- **A call given no room at all is not tried.** Every call has room for
  a byte at least.
- **Inputs longer than 6,000 bytes are left out of parts one and two of
  the trial,** four of them: the decoders written out as OCaml are slow
  on them. Part three gives them whole to the fast decoder. Given whole
  and once, they were also run through the decoder of `Timing.v`, which
  agrees with zlib on them.
- **The decoder written out as OCaml is trusted for the trial only.**
  Extraction, the OCaml compiler and `driver.ml` have no proof behind
  them. Nothing ties what the program prints to the Rocq definitions
  but extraction; the computed examples are a few.
- **The caller's loop is in two programs,** `driver.ml` and `pieces.c`,
  written to be the same. That they are is by reading.
- **Two items are larger than zlib's,** as said above. The state here
  is not zlib's C state, and nothing ties them.
- **The two timing changes and the four rules are what this trial
  found.** Other inputs, windows and ways of calling may find more.
- **One target and one configuration.**
- **Each build tries one input in four.** On that share: 118,970 calls
  in part one and 264,417 in part two, no difference from zlib, and
  each switch told apart.
- **It adds to the full check:** about six minutes when it was
  measured, with the full check building beside it. Nearly all of that
  is the trial.
- **The design's limit for step 4 is met for input given whole,** with
  room for everything or for 4,096 bytes at a call. It is not measured
  for a long input with little room at each call, where the fast
  function with room is still slow. Part two of the trial leaves out
  inputs with more than 20,000 bytes of data. The times are of one
  machine, measured once, with other work beside.
- **A limit of time inside a check can fail on a slow machine** for no
  fault of the text. The times here are a tenth of the limit.

## What was said beforehand

- **The design called taking up a short read "the new problem".** It
  turned out not to need anything new of the readers: reading the item
  again from its start uses only what Milestone 2 proved.
- **The assistant expected the decoder and zlib to differ in a call
  more than they do.** With room for everything they differ in two
  places, both on input that is no stream.
- **The assistant expected the two larger items to show against zlib.**
  They do not: when zlib stops for want of input it has used every
  byte, whatever it holds inside.
- **Three numbers in the examples were guessed wrongly at first,** and
  Rocq's kernel refused them: the bits held after two bytes and after
  three of the first stream, and the bits unused at a refusal.
- **The function with room agreed with zlib the first time it was
  run.** The four rules were written from reading `inflate.c`, not
  found one by one. So the assistant then made three of them switches,
  to see that the trial could have told.
- **The assistant said the decoder was slow because of how it keeps its
  data.** That was said before it was measured, and it is the smaller
  part: the larger is the Milestone 2 reader of a number.
- **The assistant expected a proof about room to be long.** The two
  of `RoomEnd.v` are short, since a call only reads items and moves
  data from "pending" to "written".
- **The assistant expected the proof that a stream is brought to its
  end to be the hard one.** It was written the same night and compiled
  as first written, for a stream given whole and then for one given in
  pieces, as did the fast function with room. It needed two facts that
  were not written down before: a block whose code has no code for the
  end of the block never ends, and the reader with zlib's timing keeps
  its answers when more bytes come.

## What it means

- **The risk the design names in step 4 is answered** for input in
  pieces: a short read is taken up by reading the item again, and the
  end is proven the same however the input is cut.
- **A shape for the function of step 4:** places, a reader of one item
  built from the Milestone 2 readers, the bits kept, and for room the
  data read and not yet written. `Resume.v` gives the theorems about
  cutting the input for any decoder of that shape.
- **What it adds to the design's list of what zlib does call by call:**
  the two timings of `Timing.v`, and rules 1 to 3 of part two. Rule 4
  the design had.
- **What the model can leave out, on this evidence:** zlib's bit
  buffer. The bytes a call uses follow from the bits read.
- **The function of step 4 cannot be built on the Milestone 2 readers
  as they are and meet the design's minute.** It can be built on
  readers that look only at the bits they need, with the data kept
  newest first, and proven to compute the same. Then the minute is met
  with room to spare.
- **The first half of the design's obligation 14 is proven of a
  function:** for a stream, a caller's loop ends with the stream's
  data, within the obligation's bound. The loop is the one written in
  `RoomPieces.v`. The second half, for any input, is not.
- **A refusal is proven sound:** it comes only on input that is the
  start of no stream of Milestone 2.
- **What is not met:** the rest of the proof about room, which is
  input that is no stream and what a call uses; the
  zlib wrapper and its check; smaller windows; the flush values;
  allocation; and a state
  that is zlib's C state, which [spikes/twocalls](../twocalls/README.md)
  has for five bytes of a stored block.
- **No decision is made here.**

## For the owner to read

Nothing here is trusted text, so nothing has to be read before work
goes on. Two things are worth a look, and neither is long:

1. **The table of places and the list of items,** above, which is the
   shape proposed for the function's state.
2. **The four rules of part two and the two timings.** They are claims
   about what zlib does, on test.

Questions for the owner:

1. **Should the function of step 4 be built on this shape?** The
   assistant recommends yes, with the place made finer where the tie
   to zlib's C needs it.
2. **Should the collaborator look at it before step 4 starts?** The
   assistant recommends yes. The trial passed the first time, and a
   second reader of `pieces.c` and `driver.ml` is the check that the
   two programs make the same calls.

## Files

| File | Contents |
|---|---|
| `Resume.v` | A decoder that reads an item at a time, in general |
| `Items.v` | The Deflate decoder of that kind, and its agreement with Milestone 2 |
| `Timing.v` | The reader with zlib's timing in two places |
| `Examples.v` | Computed examples, and the caller that forgets |
| `Room.v` | The function with room, and its three switches |
| `RoomEnd.v` | Two things proven of the function with room: what it writes is right |
| `RoomProgress.v` | A third: it brings a stream given whole to its end |
| `RoomPieces.v` | The same for a stream in pieces, by a caller's loop; the start of a stream is not refused; zlib's timing keeps its answers |
| `Fast.v` | The fast decoder, and that it computes the same |
| `FastRoom.v` | The fast function with room, and that it computes the same |
| `Extract.v` | Writes the decoders out as OCaml. Compiled in the build directory |
| `driver.ml` | Runs the decoders call by call |
| `pieces.c` | Runs pristine zlib call by call |
| `trial.py` | Makes the cases, runs both, compares |
| `wrong.py` | The nineteen wrong versions |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Compiles the proofs; checks the wrong versions and the axioms; runs the trial |

## Building

`make check` and `make differential` at the top of the repository
first, for the specification's built files, for pristine zlib and for
the inputs. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/shortread
```

The proofs take a few seconds, and the trial on one input in four a
few minutes. The trial on every input:

```bash
tools/in-container.sh make -C spikes/shortread trial-all
```
