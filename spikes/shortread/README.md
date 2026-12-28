# Spike: taking up a short read

Run on 2026-12-26 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0. Exploratory. Not part of
`make check`. It is run by `make full`.

An exploration for step 4 of
[the design of Milestone 4](../../docs/design/milestone-4.md), done
while the owner was away. **Nothing here is text to be trusted, and
nothing is about zlib's C.** It uses no VST. The collaborator reviewed
it on 2026-12-26, and it is changed on that review: see
[what the review found](#what-the-review-of-2026-12-26-found). **The
owner decided the same day what shape the function of step 4 takes,**
and that shape is added here, over the function with room:
[the function in the decided shape](#the-function-in-the-decided-shape).
**The zlib stream is put around that,** the header and the check
value, in the same shape:
[the zlib stream around it](#the-zlib-stream-around-it). The owner has
read neither. **Two facts were added in the night of 2026-12-26,** for
obligation 24 of the draft obligations:
[two facts for obligation 24](#two-facts-for-obligation-24). **And
the function is proven to meet obligation 24 at every call,** on the
branch `milestone-4-ob24-function`:
[obligation 24, of the function](#obligation-24-of-the-function). No
review has seen that proof.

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

**Yes to the first, proven. Yes to the second on test, with eight
things that zlib does and the readers by themselves do not.** Two of
them were not found by this trial. The collaborator's two reviews
found them, each on an input the trial did not have.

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
   call refuses. With those two put in, it differs on none of them.
   **There is a third kind, which none of those inputs has.** The
   review found it, on four bytes. It is put in too, and inputs that
   have it are now kept in the trial. **And a fourth,** found by the
   review of the branch `milestone-4-step-4` on twelve bytes: a
   distance to be read where no distance has a code. It is put in and
   kept in the trial as well.
5. **With room for the output given call by call,** four more things
   had to be said. With them, a function that takes room does what zlib
   does on 1,091,778 calls, 47,556 ways of cutting and of giving
   room: the same answer and the same bytes written at every call, and
   the same bytes used at every call that does not refuse. What a call
   that refuses has used is not compared: 6,152 calls.
6. **Four things are proven of that function.** When it says a stream
   has ended, the data written is the stream's. Whatever it has written
   of a stream, at any call, is the start of that stream's data. Given
   a stream, whole or in pieces by a caller's loop that is written
   down, with room for at least a byte at every call, it ends the
   stream, within as many calls as there are pieces and bytes of data.
   And it does not refuse the start of a stream. What each call uses,
   and that input which is no stream is refused, are on test only.
   **That loop is not the caller the trial runs, and neither is the
   design's:** see [three callers](#three-callers).
7. **Written out as a program, the decoder is too slow for the design's
   limit, and a variant of it is not.** The design allows the function
   of step 4 a minute on the fixed inputs. The decoder takes six
   minutes and forty-four seconds. A variant proven to compute the same
   takes six seconds. So does the function with room, made fast the
   same way and proven to compute the same.
8. **In the shape the owner decided, a call says how many bytes it
   took, and that agrees with zlib at every call, the refusing ones
   among them.** The state keeps only bits of bytes already taken, and
   the caller keeps the rest. A refusing call takes the fewest bytes on
   which the item is refused. Where a call does not refuse, it is
   proven that nothing is lost by the change of shape.
9. **With the zlib stream around it, the function agrees with zlib at
   every call as well:** 1,766,482 calls, on the inputs of the
   differential test for a zlib stream as given and spoiled, at the
   check value where zlib ends a stream, and on every header of two
   bytes. **For a stream given
   whole, it is proven:** if the first call says the stream has ended,
   the bytes it took are a zlib stream of the data written, as the
   trusted text says what one is.
10. **The same is proven for a stream given in pieces,** whatever
   bytes and room the caller gives at each call: when a call says the
   stream has ended, the bytes taken in all are a zlib stream of the
   data written. It took one fact that Milestone 2 does not state, and
   that is proven here: **a reader that says "short", and reads an
   item when more bits come, needs more bits than it was given.** It
   does not say that such a reader ever reads: with more bits it may
   refuse.
11. **And a refusal is proven sound, for any calls:** when a call
   refuses, no zlib stream starts with the bytes taken in all. That is
   of the header, the check value and the Deflate data, and of the
   function that takes at a refusal the fewest bytes on which the item
   is refused, which is the one that agrees with zlib on test. **When
   the calls refuse is not proven:** that bytes which start no stream
   are refused, or at which call.
12. **And a request for a dictionary names one:** when the calls ask
   for a dictionary, the bytes taken are a zlib header that names a
   dictionary, with the identifier asked for, by the trusted text.
13. **And a stream comes to its end, in this shape, within the
   design's bound:** a zlib stream of `N` bytes with `M` bytes of
   data, with any bytes after it. The caller keeps the bytes a call
   did not take, and at every call gives at least one byte and room
   for at least one. Within `N + M + 1` calls a call says the stream
   has ended. The data written is the stream's, and the bytes left
   with the caller are exactly the bytes after the stream. That is the
   first half of the design's obligation 14, of a function. A caller
   that gives all it has at every call ends within `M + 1`.
14. **And for any input the calls are bounded:** a call that stops for
   want of room, given room, has written a byte, and a call that wants
   input has taken every byte it was given. So the design's caller
   makes at most as many calls as the bytes taken, and the bytes
   written, and one: the second half of obligation 14, of a function.
   **It stops for a call that could do nothing only when it has nothing
   left to give.** None of this says that input which is no stream is
   refused.
15. **Both halves of obligation 14 are of one caller,** the design's:
   `OneCaller.v`, the collaborator's proof. That caller, too, ends a
   stream of `N` bytes with `M` bytes of data within `N + M + 1` calls.
   **A bound on the calls is not that a loop ends.** The caller is a
   function over a list of what is given at each call, and a list that
   ran out is not told from a caller that stopped.
16. **A call always answers,** `TotalCalls.v`, the collaborator's
   proof. The function counts down as it reads, so that it is a
   function, and the count does not run out at any state the calls
   reach from the start, whatever bytes and room are given.

## What was built

| File | Contents | Result |
|---|---|---|
| `Resume.v` | Any decoder that reads an item at a time: stopping at a short read and going on | Proven. No axiom |
| `Items.v` | The Milestone 2 readers as such a decoder, and that it ends as the Milestone 2 decoder does | Proven. No axiom |
| `Timing.v` | The same with zlib's timing in four places, and that what it decodes the other decodes the same | Proven. No axiom |
| `Examples.v` | The decoder run on two streams and on input that is no stream, and a caller that forgets the bits held | Computed by Rocq's kernel |
| `Room.v` | The same with room for the output, as a function | A definition and two computed examples |
| `RoomEnd.v` | What that function writes is right: at the end of a stream, and before it | Proven. No axiom |
| `RoomProgress.v` | That function brings a stream, given whole, to its end, within a number of calls | Proven. No axiom |
| `RoomPieces.v` | The same for a stream given in pieces by a caller's loop; that the start of a stream is not refused; and that the reader with zlib's timing keeps its answers when more bytes come | Proven. No axiom |
| `Fast.v` | A variant of the decoder that is fast enough to run, and that it computes what the decoder of `Timing.v` computes | Proven. No axiom |
| `FastRoom.v` | The same for the function with room | Proven. No axiom |
| `Schedules.v` | Four runs from the collaborator's review: the loop and the trial's caller differ; a code for the code lengths with no code in it; and what the function keeps that zlib has not taken | Computed by Rocq's kernel |
| `Call.v` | One call in the shape decided for step 4, over the function with room and over its fast form: the state keeps only bits of bytes taken, and a call says how many bytes it took | Proven, under one condition on the function underneath. No axiom |
| `CallEnd.v` | That condition, of the function of `Room.v`: the bits it leaves are an end of the bits it was given | Proven. No axiom |
| `ZCall.v` | The zlib stream around that call, in the same shape: the header, a dictionary's identifier, the data, the check value | Proven, the end of a stream under three conditions on the function for the data. No axiom |
| `ZCallOne.v` | The end of a zlib stream given whole in one call, with no condition, and of the fast function that the trial runs | Proven. No axiom |
| `Needs.v` | A reader that says "short" needs more bits than it was given: of each reader the decoder uses, and of an item | Proven. No axiom |
| `CallTook.v` | The three conditions of `ZCall.v`, of the function of `Call.v`: so the end of a zlib stream given in any pieces, with any room | Proven. No axiom |
| `CallRefuse.v` | A refusal is sound: when the calls refuse, no zlib stream starts with the bytes taken. And a request for a dictionary names one | Proven. No axiom |
| `CallEnds.v` | A zlib stream given whole comes to its end in this shape, within a number of calls, and the bytes after it are left with the caller | Proven. No axiom |
| `CallGives.v` | The same for a caller that gives part of what it has at each call, within the design's number of calls. No byte past the end of the stream is taken | Proven. No axiom |
| `CallAny.v` | For any input: a call that goes on takes a byte or writes one, so the design's caller makes at most as many calls as the bytes taken, and the bytes written, and one | Proven. No axiom |
| `OneCaller.v` | The first half of obligation 14 of the design's caller, so that both halves are of one caller. The collaborator's proof | Proven. No axiom |
| `TotalCalls.v` | A call always answers: the count the function runs down does not run out at any state the calls reach. The collaborator's proof | Proven. No axiom |
| `Settles.v` | Two facts about every stream that begins with given bytes, which two runs of zlib in `spikes/streamobligations` stand on for obligation 24. After a header and the two bytes that hold the first letter of the stream of `aa`, the first byte of the data is `a`. After a header and the lengths of a stored block of one byte, the next byte of input is the first byte of the data | Proven. No axiom |
| `CallSettles.v` | Obligation 24, of the function: a call that goes on with input left has settled the next byte of the data. The function with room stops for want of room in three places with zlib's rules, and each settles it. Carried through the decided shape and the zlib stream around it, to the words of the obligations spike | Proven. No axiom. On the branch `milestone-4-ob24-function`, unread |
| `wrong.py` | Fifty-seven wrong versions of `Resume.v`, `Items.v`, `Timing.v`, `Room.v`, `RoomProgress.v`, `RoomPieces.v`, `Fast.v`, `FastRoom.v`, `Call.v`, `CallEnd.v`, `ZCall.v`, `ZCallOne.v`, `Needs.v`, `CallTook.v`, `CallRefuse.v`, `CallEnds.v`, `CallGives.v`, `CallAny.v`, `OneCaller.v`, `TotalCalls.v`, `Settles.v` and `CallSettles.v` | All fail, each in the proof named |
| `ztrial.py` | The trial of the zlib stream around the function, against pristine zlib | Passes, on every input and on the one in eight that each build runs |
| `Extract.v`, `driver.ml`, `pieces.c`, `trial.py` | The trial against pristine zlib | Passes, on every input and on the one in four that each build runs |
| `AxiomAudit.v` | What 264 results rest on | No axiom |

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

## zlib's timing, in four places

`Timing.v`. Four places where the readers of Milestone 2 and zlib
differ in a call. All are on input that is no stream. **The trial found
the first two. The collaborator's review of 2026-12-26 found the
third,** on the four bytes `05 00 00 00`. **The review of the branch
`milestone-4-step-4` found the fourth,** on twelve bytes. The inputs of
the differential test have nothing like either.

| | The readers of Milestone 2 | zlib |
|---|---|---|
| A repeat of the previous code length, where there is none | Refuse when the symbol is read | Reads the symbol's two more bits first. With those not yet given, it waits |
| A literal and length code with no code for the end of the block | Do not look, and read on | Refuses when the block's codes have been read |
| A code for the code lengths with no code in it: all its lengths are nought | Refuse when that code's lengths have been read | Reads one bit for each code length the block declares, takes each as nought, and then refuses, for want of a code for the end of the block. Until those bits are given, it waits |
| A distance to be read where no distance has a code: all the lengths of the distance code are nought | Refuse when the distance is to be read, with no bit of it given | Needs one bit of the distance, whichever it is, and then refuses. Until that bit is given, it waits |

- **None is new to the record.** All are within what Milestone 2 left
  open: which of "invalid" and "incomplete" is answered for input that
  is no stream. The second is the fixed case `dynamic_no_end_of_block`
  of the differential test. The third is what the review of the
  Milestone 2 specification called the empty small code, recorded on
  2026-12-25: such a code passes the place in zlib where an incomplete
  one is refused. **The assistant did not carry it to this decoder,**
  and no input of the trial showed it.
- **Why zlib does it.** For a code with no code in it, `inftrees.c`
  makes a table of two entries, each an invalid code of one bit. The
  loop of `inflate.c` that reads the code lengths takes an entry's
  value as a length before it looks at whether the entry is valid, and
  the value is nought.
- **How many bytes.** `05 00 00 00` is three bits that begin a dynamic
  block, fourteen of its head, and twelve for the four lengths of the
  code that it gives, all nought: 29 bits. The block declares 258 code
  lengths, and zlib reads a bit for each: 287 bits, which end in the
  36th byte. So with noughts to 35 bytes zlib waits, and at the 36th it
  refuses. `Timing.v` computes both, and the same a byte later for a
  block that declares 260 (`empty_code_refused_on_time`).
- **Only the code with no code at all.** A code for the code lengths
  that is incomplete and not empty, or over-full, zlib refuses at once,
  as the readers do.
- **The fourth: why zlib does it.** For a distance code with no code
  in it `inftrees.c` makes the same table of two entries, each an
  invalid code of one bit, and answers as for a good code: the error is
  left for the decoding to report. `inflate.c` reads a distance through
  that table. So it needs one bit before it sees that the entry is no
  code.
- **How many bytes.** `0d c1 81 08 00 00 00 00 20 7f eb af` is a last
  dynamic block that gives a code of one bit to the end of the block
  and to the length 3, and no code to any distance. Its last bit is the
  length's. With those twelve bytes zlib waits. With a byte after them
  it refuses, with thirteen taken. With the last bit the other way the
  block ends at twelve. The reader's part is computed in `Timing.v`
  (`no_distance_code_waits`), the three runs in `Call.v`
  (`no_distance_code_on_time`), and the same behind a header in
  `ZCall.v` (`no_distance_code_in_a_zlib_stream`).
- **Only with no bit of the distance, and only a code with no code at
  all.** With a bit given, the readers refuse as zlib does. A distance
  code of a single code longer than one bit, or incomplete, or
  over-full, zlib refuses when the block's codes have been read, as the
  readers do.
- `distance_z` is the reader of a distance's symbol with that change:
  where the reader of Milestone 2 refuses with no bit given, it says
  "short". Every other answer is kept (`distance_z_ok`).
- `item_z` is the item reader with those four changes.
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

### Every place zlib reads, against the reader

Each of the last two timings was found by a reviewer, on an input the
trial did not have, and both came from a code with no code in it. So
after the fourth, every place where `inflate.c` reads bits or refuses
was gone through against the reader, once. **This is by reading the
source, and by test. It is not proof.**

| Place in `inflate.c` | What zlib has read when it can refuse | The reader here |
|---|---|---|
| `HEAD`, the zlib header | Two whole bytes, then the check of the header, the method and the window | `ZCall.v` takes two bytes and then judges. Every pair of bytes is on test |
| `DICTID` | Four bytes, then it asks | The same, four bytes |
| `TYPE`, the kind of block | Three bits. A block of the kind there is none of is refused then | The same |
| `STORED` | The rest of the byte is dropped, then 32 bits. Lengths that do not agree are refused when all four bytes are read | The same |
| `TABLE`, the head of a dynamic block | Fourteen bits. Too many length or distance symbols are refused then | The same |
| `LENLENS`, the code for the code lengths | Three bits for each length, then the table is made. An over-full or incomplete code is refused then. **One with no code at all is not** | The third timing |
| `CODELENS`, a repeat of the previous length | The symbol and its two more bits, before it looks whether there is a previous length | The first timing |
| `CODELENS`, a repeat that runs past the count | The symbol and its two, three or seven more bits | The same |
| After `CODELENS` | No code for the end of the block is refused. Then the two tables are made: an over-full code is refused, and an incomplete one unless it is a single code of one bit. **A distance code with no code at all is not refused** | The second timing, for the end of the block. The rest the same |
| `LEN`, a literal or length | An entry that is no code is met only in the table of a single code of one bit, and takes that one bit. The lengths 286 and 287 are refused when their code is read | The same |
| `DIST`, a distance | **In the table of a code with no code, one bit, whichever it is.** In the table of a single code of one bit, the other bit. The distances 30 and 31 when their code is read | The fourth timing. The rest the same |
| `LENEXT`, `DISTEXT`, the extra bits | Nothing is refused there. zlib as built here does not look at a distance until it copies | The same |
| `MATCH`, a copy from too far back | Refused only when there is room to copy to | Rule 3 of part two, in `Room.v` |
| `CHECK` | Four bytes, then compared | The same, in `ZCall.v` |
| `inflate_fast`, with six bytes in hand and room for 258 | It reads ahead and gives back the whole bytes it did not use. It refuses in the call it is in | Not written apart. A refusing call takes the fewest bytes on which the item is refused, which is what zlib is left with. On test |

**Two fuzzes were then run, in scratch, against the function with the
fourth timing.** Neither is in the repository, and neither is run by a
build.

- **Streams made by zlib and spoiled:** 60,000 inputs, each a raw
  stream that zlib's own `deflate` made, with one to three bits turned
  and sometimes cut short or with bytes added. Each is given a byte at
  a time, a byte at a time with room for a byte, and whole with room
  for three: 180,000 ways, 4,205,365 calls of zlib,
  79,743 of them refusing. **No difference.** It found no
  difference from the function as it stood on the branch either: no
  stream that `deflate` makes is near a block with no distance code.
- **Blocks written bit by bit,** so that the codes are of every shape:
  a distance code with no code, with one code of one bit or of more,
  complete, incomplete and over-full; the same for literals and
  lengths; fixed and stored blocks; a block of no kind. Bits at random
  follow. 35,000 inputs, 140,000 ways,
  6,618,576 calls of zlib, 90,320 of them refusing, and
  every message zlib has for a raw stream among them, the one for a
  repeat of a code length only four times. **No difference.** On the first 20,000 of those ways the function as it
  stood on the branch differed on 128, so this fuzz does find
  the fourth timing.
- **What this does not show:** that there is no fifth. The fuzzes are
  of raw streams with the 32K window and `Z_NO_FLUSH`, and the table
  above is one reading.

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

**Fifty-seven, each one change to a file that is kept. All fail,** in every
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
| `empty-one-bit-sooner` | With a code for the code lengths that has no code in it, the reader refuses one bit sooner than zlib | `empty_code_refused_on_time` |
| `keeps-whole-bytes` | In the decided shape, a call that stops for want of room keeps every bit left, whole bytes among them: the fault of `Room.v`'s shape | `nothing_lost` |
| `says-it-took-all` | A call that stops for want of room says it took every byte | `nothing_lost` |
| `wants-leaves-bytes` | A call that wants input leaves whole bytes with the caller | `wants_takes_all` |
| `refused-bit-by-bit` | What a refusing call takes is counted a bit at a time, where zlib reads whole bytes | `refusals_take`, a computed example |
| `leaves-a-start` | An item is said to leave a start of the bits, not an end | `item_end` |
| `check-backwards` | Around a zlib stream, the four bytes of the check value are read with the least first | `check_part_place` |
| `check-of-nothing` | The check value is compared with the Adler-32 of no data | `check_part_place` |
| `one-call-takes-all` | A call given a zlib stream whole is said to take every byte it was given, where the bytes after the stream are left | `whole_stream_in_one_call` |
| `short-needs-two` | A reader that says "short" is said to need two bits more, where one may be enough | `read_number_needs` |
| `needs-any-bits` | A reader is said to need more bits whatever bits come after, not whole bytes only | `item_needs` |
| `took-every-byte` | A call that does not refuse is said to have taken every byte it was given, where it leaves those it did not use | `took_kept` |
| `keeps-six-bits` | Fewer than seven bits are said to be kept between calls, where there may be seven | `took_kept` |
| `refusal-takes-too-few` | A refusing call is said to start no stream with the bytes before the refused item only, where the item may not be whole in them | `took2_refused` |
| `an-end-starts-no-stream` | The bytes taken are said to start no stream when the calls say the stream has ended | `refusal_is_no_stream` |
| `copy-cut-anywhere` | A copy from too far back is said to be refused without the bytes after it, whether or not it is whole without them | `far_without` |
| `identifier-backwards` | The identifier asked for is said to be the four bytes read backwards | `id_part_id` |
| `one-call-fewer` | The loop is said to end a stream within as many calls as the data has bytes, where a stream of no data takes one call | `whole_stream_comes_to_end` |
| `a-call-with-no-room` | A call of the loop may be given no room | `whole_stream_comes_to_end` |
| `a-byte-after-is-taken` | The loop is said to leave the caller one byte fewer than the bytes after the stream | `whole_stream_comes_to_end` |
| `a-call-given-no-byte` | A call of the loop that gives in parts may be given no byte | `step` |
| `one-call-under-the-bound` | That loop is said to end a stream in one call fewer than the design's bound | `gives_feed` |
| `bound-forgets-the-data` | What is left to do is counted without the data still to write, so that the bound is the bytes of the stream alone | `body_step` |
| `all-taken-is-the-end` | While the stream has not ended, the bytes taken are said to be fewer than the Deflate stream's, where they may be all of them | `took_within` |
| `any-input-without-the-one` | For any input, the loop is said to make no more calls than the bytes taken and the bytes written, without the one more | `calls_within_taken_and_written` |
| `writes-with-no-room` | A call given no room is said to have written when it stops for want of room | `call_takes_or_writes` |
| `refuses-only-with-no-room` | A call that refuses is said to have no room left, as one that stops for want of room has | `go_room_room` |
| `nothing-done-is-want-of-room` | A call that could do nothing is said to have stopped for want of room, where it wants input | `nothing_done_only_with_nothing_given` |
| `the-design-caller-without-the-one` | The design's caller is said to make no more calls than the bytes taken and the bytes written, without the one more | `ok_calls_within_taken_and_written` |
| `distance-refused-with-no-bit` | The fourth timing, turned off: a distance where no distance has a code is refused with no bit of it given | `no_distance_code_waits` |
| `one-caller-one-call-under` | The design's caller is said to end a stream in one call fewer than the bound | `decoded_ok` |
| `a-count-of-only-the-bits` | The function with room is said to answer with a count of only as many as the bits, where it needs one more | `room_has_fuel` |
| `another-letter-settled` | The header and two bytes of the stream of `aa` are said to settle the letter `b` | `aa_start_is_settled` |
| `stored-byte-changed` | The byte after the lengths of a stored block is said to be other than the byte the function gives out | `first_is_each`, which runs the function on each of the 256 bytes |
| `settles-with-another-rule` | The stops for want of room are counted for a function whose far copy is refused at once, not passed over | `go_room_full` |
| `settles-the-byte-after` | Data that waits is said to settle the byte after the next one | `state_settles` |
| `settles-at-any-place` | A stop at any place, not only in a stored block, is said to make the next byte of input the next byte of data | `state_settles` |
| `settles-the-first-byte` | The byte settled is said to be the first of the data, not the next after what is written | `state_settles` |

## The trial against zlib

`trial.py`, with `pieces.c` for zlib and `driver.ml` for the decoders
written out as OCaml.

**How.** The same calls are made of pristine zlib, as a raw stream with
the 32K window, and of the decoder. For each call both print how it
stopped, how many bytes of input it used, and how much data there is so
far; at the end, the data. The trial compares the lines.

- **zlib itself is built here with the address and undefined-behaviour
  checkers,** from the pristine source unchanged, and the build stops
  if `inflate.o`, `inffast.o` or `inftrees.o` does not hold both.
  **Until the review of 2026-12-26 this was not so,** though this file
  said it: only `pieces.c` was built with them, and linked with a zlib
  that had neither. The numbers below are of the checked zlib.
- **What a call is given is in memory of exactly its size,** made
  afresh for the call and freed after it: the input not yet used and,
  in part two, the room. Where the size is nought, the call is given
  the address just past a block of one byte. So zlib cannot read a
  byte it was not given, or a piece again after its call, or write
  past its room, unseen.
- **Each program has a limit of time,** and a program stopped at its
  limit fails the trial.
- **The inputs** are the raw Deflate inputs of the differential test:
  streams, and input that is no stream. 1,854 are used. Four are left
  out as longer than 6,000 bytes, and one is empty.
- **Each build runs parts one and two on one input in four,** to keep
  the full check short. `make trial-all` runs them on every input.
  **The numbers below are of every input, run on 2026-12-26,** with
  the four timings and the checked zlib. Both trials on every input
  took 49 minutes, with other builds beside them.
  Part three is run on every input in every build.
- **Eight inputs are written in the trial itself and run in every
  build,** counted apart from the numbers below: see
  [the kept cases](#the-kept-cases).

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

The calls are those of **a caller that calls again**. A piece is given.
While a call fills its room, another call is made with what is left of
the piece, be it nothing, and new room. Then the next piece is given.
It is not the loop that is proven about, and not the design's: see
[three callers](#three-callers). Each input is cut in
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
agreed on every call that did not refuse. **Of a call that refuses,
the bytes used are not compared:** the decoders do not say them, and
both programs print `?`. That is 5,424 calls in part one and 6,152 in
part two. An earlier text of this file said "on every call".

### The kept cases

Eight inputs written in `trial.py`, run in every build and on every
input alike. They are what the collaborator's two reviews of 2026-12-26
gave, kept so that what they found stays found.

| Input | What it is | What zlib has to answer |
|---|---|---|
| `05 00 00 00` | A code for the code lengths with no code in it, four bytes of it | Waits: `ok:4:0` |
| The same with noughts to 36 bytes | The last byte zlib waits through is the 35th | Waits after 35 bytes, refuses on the 36th |
| The same with noughts to 37 bytes | As above | As above |
| `73 04 00`, cut 2 and 1, room for a byte | The letter A. The first call fills its room and wants input | Three calls: `ok:2:1 buf:0:1 end:1:1` |
| `01 02 00 fd ff 41 42`, room for a byte | A stored block of two bytes | `ok:6:1 end:1:2` |
| `0d c1 81 08 00 00 00 00 20 7f eb af` | A block in which no distance has a code, with a length to copy at its end: twelve bytes | Waits: `ok:12:0` |
| The same with `00` after it | A bit of the distance has come | Refuses, with thirteen bytes taken |
| The same with `2f` for its last byte | The last bit the other way, which is the end of the block | Ends: `end:12:0` |
| The thirteen bytes, cut 12 and 1, room for a byte | The same in two calls | Waits at twelve, and refuses at the next call |

- The six of the two codes with no code are cut in every way the trial
  cuts, and those with room are run as written: 156 ways of cutting
  and 69 with room, 1,010 calls of zlib. **`Timing.v`,
  `Fast.v`, `Room.v` and `FastRoom.v` differ from zlib on none.**
- **Without the third timing the decoder differs on 80 of the
  ways, and without the fourth on 19.** The trial requires
  both, so the cases are known to tell each timing from its absence.
- **What zlib answers on five of them is written in the trial** and
  required, so the trial does not pass on a zlib that does otherwise.
- **The same block is kept behind a zlib header,** in `ztrial.py`:
  see [the zlib stream around it](#the-zlib-stream-around-it).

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

**The bound is within the design's number.** With no piece empty there
are at most as many pieces as bytes of input. Obligation 14 of the
design allows the bytes of input and of data and one. **But the loop is
not the design's caller,** so this is not obligation 14 proven: see
below. For the design's caller it is proven later, of the function in
the decided shape: see
[a stream comes to its end](#a-stream-comes-to-its-end).

#### Three callers

The collaborator's review of 2026-12-26 found that three callers are
in this work, and that an earlier text of this file passed over the
difference. They are:

| | What a call is given | After a call that fills its room | When it stops |
|---|---|---|---|
| **`loop` of `RoomPieces.v`,** which the theorems are about | Only what is new. The function keeps, in its state, what it did not take | If the call wants input, the next piece. If not, new room and no input | At the end, a refusal, or no more to give |
| **The caller that calls again,** of `pieces.c` and `driver.ml`, which the trial runs | What is left of the piece, kept by the caller | Calls again with what is left of the piece, be it nothing | At the end or a refusal. It goes on after a call that could do nothing |
| **The design's caller,** of obligation 14 and of `InflateLoop.v` in [spikes/streamobligations](../streamobligations/README.md) | Some of the input not yet used, while any is left, kept by the caller | Calls again, with input if any is left | At the end, an error, or a call that could do nothing |

- **They make different calls on the same input.** `73 04 00`, the
  letter A, cut 2 and 1 with room for a byte. The first call writes
  the letter, fills its room, and wants input. `loop` then gives the
  last byte: two calls. The trial's caller calls again with nothing,
  which can do nothing, and then gives the byte: three calls. Both are
  computed in `Schedules.v`, and zlib's three calls are a kept case.
  The design's caller does not make a call with nothing while input is
  left, and would stop at one that could do nothing.
- **So what is proven is of `loop`, and what is on test is of the
  trial's caller.** The theorem of the end is not tested call for call,
  and the trial's calls are not proven to end.
- **The bound counts pieces given, not bytes used.** For pieces with no
  empty one that are exactly a stream, it is within the design's
  number. With bytes after the stream, the pieces can be more than the
  stream's bytes. The design's bound is in the bytes of the stream.
- **The function's state holds bytes that are the caller's.** In
  `Room.v` the bytes a call was given and did not take stay in the
  function's state. zlib leaves them with the caller, who may change
  them. `01 02 00 fd ff 41 42` with room for a byte: zlib takes six
  bytes and leaves `42`. A caller who then gives `43` in its place gets
  `43` from zlib. The function has kept `42` (`Schedules.v`,
  `rest_holds_what_zlib_has_not_taken`). **This is a fault of the shape
  for step 4,** not of a proof: see [what it means](#what-it-means).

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
  on the calls for any input, is not here: something like it is
  [further on](#any-input), of the function in the decided shape.
- **The bytes a call uses,** or what the calls answer on the way.
- **Anything of another loop.** The design's loop keeps the input a
  call did not use and gives it again. Here the function keeps the
  bits it has not used, and the loop gives only what is new. A loop
  that gives a new piece before the function wants it is not this one.
- **Anything about zlib.** They are about the function of `Room.v`.
  That zlib does the same is the trial's.

So of what step 6 of the design asks of the function of step 4,
streaming progress is proven here for a stream, by this loop. The rest
is on test only, of this function. Of the function in the decided
shape more is proven, further on.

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
| Time, with zlib built with the checkers | 6 to 7 seconds | 6 to 7 seconds |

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

## The function in the decided shape

`Call.v` and `CallEnd.v`, added on 2026-12-26 after the owner's
decision of that day.

**Why.** The collaborator's review of the branch found that the
function of `Room.v` keeps, between calls, whole bytes that a call was
given and did not take. zlib leaves those with the caller, who may
change them before the next call. The owner took the review's
proposal as the owner's decision:

- the state keeps only bits of bytes already taken;
- a call answers how many bytes it took;
- the caller keeps the rest.

**How it is built.** It is laid over the function with room, and
changes nothing in it. A call is given the bytes the caller has. The
function underneath is run on the bits kept, with the bits of those
bytes after them. From the bits it leaves, the call works out how many
bytes were taken:

| How the call stops | Bytes taken | Bits kept |
|---|---|---|
| For want of input | All it was given | The bits no item has used. There may be more than a byte of them: an item is read whole or not at all |
| For want of room, or at the end of the stream | Those of which some bit was used. The whole bytes after them are left | The bits of the last byte taken that no item has used: fewer than eight |
| It refuses | Those before the refused item, and of the bytes after them the fewest on which the item is refused | None. After a refusal every call refuses, takes nothing and writes nothing |

**What a refusing call takes was not known.** The decoders here did
not say it, and the trial did not compare it: the review named that as
an overstatement. The rule tried is that zlib reads a byte only when it
needs one. So a refusing call takes just the bytes that make the item
refused, as the reader with zlib's timing answers. **It held at every
refusing call of the trial.**

**What is proven,** each on no axiom:

| Result | What it says |
|---|---|
| `takes_what_it_was_given` | A call takes no more bytes than it was given |
| `wants_takes_all` | A call that wants input has taken all it was given |
| `refused_for_good` | After a refusal every call refuses, takes nothing, and leaves the state and the room as they were |
| `nothing_lost` | Where a call does not refuse, the bits it keeps, with the bits of the bytes it left, are exactly the bits the function underneath kept |
| `goes_on_the_same` | So a caller who gives again the bytes a call left, with more after them, goes on exactly as the function of `Room.v` goes on from the bits it kept |
| `room_call_leaves_an_end`, in `CallEnd.v` | The one thing those two ask of the function underneath: the bits it leaves are an end of the bits it was given. Proven of the function of `Room.v`, from its start on |
| `call_fast_same` | Over the fast function with room, a call gives what a call over the function of `Room.v` gives |

`zlib_nothing_lost` and `zlib_goes_on_the_same` are the two for zlib's
reading of Deflate. So what is proven of the function of `Room.v`
holds of calls in this shape, where they do not refuse.

**Three runs are computed by Rocq's kernel,** in `Call.v`:

- **What four refusals take.** A block of a kind there is not: one
  byte of two. A stored block whose two lengths do not agree: five of
  six. A code for the code lengths with no code in it, in a block that
  declares 258 code lengths: 36 of 37. The same a byte short is not
  refused: the call wants more and takes all 35.
- **The stream of the review of the plan,** the letter A and a copy of
  twenty more, given whole with room for one byte. The first call takes
  all four bytes and keeps seven bits. The second is given nothing,
  takes nothing and ends the stream.
- **A stored block of the letters A and B,** given whole with room for
  one byte. The first call takes six bytes of seven and leaves the last
  with the caller, where `Room.v` kept it. The caller gives it again.

**What the trial found.** Every case of the three parts and every kept
case is given to this function as well, over the fast function with
room. zlib's program is asked for the bytes a refusing call used.

| Cases | Calls of zlib | Of them refusing | Ways on which the function and zlib differ |
|---|---|---|---|
| Kept cases, in pieces | 467 | 98 | 0 |
| Kept cases, with room | 543 | 26 | 0 |
| Part one, in pieces | 439,784 | 5,424 | 0 |
| Part two, with room | 1,091,778 | 6,152 | 0 |
| Part three, whole | 1,858 | 264 | 0 |
| Part three, whole with 4,096 bytes of room | 1,886 | 264 | 0 |

- **1,536,316 calls on every input, 12,228 of them refusing, and no
  difference.** On the one input in four that each build runs: 388,141
  calls, 3,605 refusing, and no difference.
- **This is of the inputs of the trial.** Before the review of the
  branch `milestone-4-step-4` this file said that what a refusing call
  takes "is what zlib does". On a block with no distance code it was
  not: the function took a byte fewer than zlib and refused a call
  sooner. That is the fourth timing, and it is put in.
- **A version that takes too little is told apart.** Its refusing call
  takes only the bytes before the item it refuses. It differs from
  zlib on 11,049 ways on every input, and on 2,776 on one in four.
- **A planted difference is caught,** on 255 of 300 ways.
- **Three things are checked at every call of the trial,** and stop it:
  a call that takes more than it was given, one that wants input with
  input left, and one that stops for want of room and keeps a whole
  byte. None happened.
- **It is as fast as the function underneath:** 7.7 seconds on every
  input whole and 8.7 with 4,096 bytes of room at each call, where the
  limit is 60.

**Limits of this shape as built.**

- **That a refusing call takes what zlib takes is on test only.**
  What is proven of the bytes it takes, in `CallRefuse.v`: they are no
  more than were given, and with the bytes taken before they start no
  stream.
- **That fewer than eight bits are kept after a stop for want of room
  is checked at every call of the trial.** What is proven, in
  `CallTook.v`, is a little less: the bits kept are fewer than eight,
  or they are the bits of an item that is not whole, kept by a call
  that wanted input and left as they were by a call that read nothing.
- **Calls after a refusal, or after the end of a stream, are not in
  this trial.** Its caller stops there. The trial of
  [spikes/streamobligations](../streamobligations/README.md) makes
  such calls of zlib.
- **The bits kept are not zlib's.** After a call that wants input in
  the head of a dynamic block, this function keeps every bit of the
  head so far, and reads the head again from its start. zlib keeps the
  code lengths it has read and a few bits. The bytes taken are the
  same. The tie between what is kept here and zlib's C state is not
  written, and the owner's decision asks for enough to be kept to make
  it.
- **The state still holds all the data written.** The windows are not
  in it.
- **Each call turns every byte it is given into bits.** A caller who
  offers a long input again and again, with little room, pays for all
  of it at each call. The trial has no such case among its long
  inputs.
- **Raw Deflate, the 32K window, `Z_NO_FLUSH`, no allocation:** as the
  rest of this spike.

## The zlib stream around it

`ZCall.v` and `ztrial.py`, added on 2026-12-26.

**What it is.** The zlib stream of RFC 1950 put around the call of
`Call.v`, in the same shape: the caller keeps the bytes a call did not
take, and a call answers how many it took. The design lists the zlib
wrapper as not done in step 4; this is a first form of it.

| Where the stream stands | What a call does |
|---|---|
| In the header | Takes bytes until it has two. With fewer it wants more. With two it refuses a header that `header_ok` of the Milestone 2 decoder refuses, having taken both. Otherwise it goes on in the same call |
| In a dictionary's identifier | Takes bytes until it has four, and then asks for the dictionary. Every call after that asks again and takes nothing |
| In the data | The call of `Call.v`, on the bytes not yet taken. When that says the Deflate stream has ended, the call goes on to the check value |
| In the check value | Takes bytes until it has four. With fewer it wants more. With four it compares them with the Adler-32 of the data written: the stream has ended, or it is refused |
| After the end, or after a refusal | Every call answers the same and takes nothing |

**What is proven,** each on no axiom, for any function for the data
that answers as the call of `Call.v` does:

| Result | What it says |
|---|---|
| `wrapped_takes`, `zlib_wrapped_takes` | A call takes no more than it was given. The second is of the function the trial runs |
| `wrapped_wants_takes_all`, `zlib_wrapped_wants_takes_all` | A call that wants input took all it was given |
| `for_good` | After the end, a refusal or a request for a dictionary, every call answers the same, takes nothing and changes nothing |
| `call_keeps_place`, `calls_keep_place` | What the place says of the bytes taken so far is kept by every call, whatever bytes the caller gives |
| `end_is_a_stream` | When a call says the stream has ended, the bytes taken in all are a zlib stream of the data written: the Milestone 2 decoder, given them with any bytes after, decodes that data and uses exactly them. **Under three conditions on the function for the data** |

**The three conditions are proven of the function of `Call.v`,** in
`CallTook.v`, [below](#a-stream-given-in-pieces). They were not when
`ZCall.v` was written. They say that it is right about the bytes of a
Deflate stream:

- `took_start`: at its start it has taken no bytes;
- `took_kept`: a call that does not refuse has taken, after the bytes
  taken before, the bytes it says it took;
- `took_end`: when it says the Deflate stream has ended, the bytes taken
  are a whole Deflate stream of the data written, as the Milestone 2
  decoder decodes it, whatever bytes follow.

So the theorem says that the header and the check value add nothing
that is wrong. That the data's part is right, call after call, takes a
fact that Milestone 2 does not state: that a reader which says "short"
needs more bits than it was given.

**For a zlib stream given whole, that fact is not needed,**
`ZCallOne.v`. The first call starts with no bits kept, so the bytes it
took are counted exactly by what `CallEnd.v` proves, and the function
of `Room.v` is proven right about the data. This was proven first.

| Result | What it says |
|---|---|
| `first_call_ends` | If the first call of the function for the data says the Deflate stream has ended, the bytes it took are a whole Deflate stream of the data written, as the Milestone 2 decoder decodes it, whatever bytes follow |
| `whole_stream_in_one_call` | So for the zlib stream around it: if the first call says the stream has ended, it took no more than it was given, and the Milestone 2 decoder, given the bytes taken with any bytes after, decodes the data written and uses exactly them. For both readings of Deflate |
| `same_wrapped` | Two functions for the data that answer the same make the same function for the zlib stream. So what is proven with the function of `Room.v` holds with the fast one |
| `zlib_whole_stream_in_one_call_f`, `one_call_took_a_zlib_stream` | The same of the function that the trial runs, with zlib's reading. The second says it by the trusted text: the bytes taken and the data written are in `zlib_1_4_stream` |

That is how `uncompress` gives a stream whose lengths fit an
`unsigned`: whole, with all the room the caller has.

### A stream given in pieces

`Needs.v` and `CallTook.v`, added the same day.

**The fact that was missing.** Milestone 2 proves that a reader which
answers "ok" or "bad" for some bits answers the same when more bits
come after them. Of "short" it says nothing. A decoder that is called
again and again needs this of "short":

> If a reader says "short" for some bits, and reads an item when more
> bits come after them, then that item uses all the bits there were and
> at least one of the new ones.

So a reader does not wait for bits it will not use. `Needs.v` proves
it, on no axiom:

| Result | What it says |
|---|---|
| `read_number_needs`, `read_symbol_needs`, `read_table_needs` | Of the readers of a number, a symbol, and the extra bits of a length or distance. For a symbol it holds of any table: the codes need not be prefix codes |
| `read_dynamic_codes_needs` | Of the head of a dynamic block. Not proven reader by reader: Milestone 2 has that a head, once read, is read the same whatever follows the bits it used, and that is enough |
| `item_needs` | Of an item of `Items.v`, where the bits that come after are whole bytes |
| `item_z_not_short` | Where the item of `Items.v` is read, the item with zlib's timing does not say "short" |
| `item_z_needs` | So the same of the item with zlib's timing, which is the one the function with room reads |
| `item_without` | An item read from bits with whole bytes after them, which leaves all of those bytes, is read the same from the bits alone |

**What follows,** in `CallTook.v`, each on no axiom:

| Result | What it says |
|---|---|
| `reads_without` | The bytes a call did not take can be taken away again: items read from the bits of all the bytes given are read the same from the bytes taken alone |
| `after_short` | After a call that wanted input, the next call reads the item it waited for, and that item uses every bit that was held: or the call reads nothing and changes nothing |
| `took_kept` | The second condition. After any calls that did not refuse, the decoder of `Items.v` reads the bits of the bytes taken, from the start to the place kept, and leaves the bits kept; and the bits kept are fewer than eight, or those of an item not whole |
| `took_end` | The third condition. When a call says the Deflate stream has ended, the bytes taken are a whole Deflate stream of the data written, whatever bytes follow |
| `end_of_a_zlib_stream` | **The end of a zlib stream, for any calls.** From the start, with whatever bytes and room the caller gives at each call: when a call says the stream has ended, the Milestone 2 decoder, given the bytes taken in all with any bytes after, decodes the data written and uses exactly them. For both readings of Deflate |
| `zlib_end_of_a_zlib_stream_f`, `calls_took_a_zlib_stream` | The same of the function that the trial runs, with zlib's reading. The second says it by the trusted text: the bytes taken and the data written are in `zlib_1_4_stream` |
| `a_stream_in_two_calls` | That there are such calls: the stream of the letter "a" in two calls, three bytes and then six, run by Rocq's kernel |

**What it does not say.**

- **Nothing of a refusal:** that is [next](#a-refusal).
- **Nothing of a call that does not end the stream** but what
  `took_kept` says: that the bytes taken so far are read as the
  Milestone 2 decoder's items read them. That the data written by
  then is the start of the stream's data is `room_written_is_right`,
  of the function underneath.
- **Not that a stream ends:** that is
  [below](#a-stream-comes-to-its-end).
- **Nothing of zlib's C.**

### A refusal

`CallRefuse.v`, added the same day. **When the calls refuse, no zlib
stream starts with the bytes taken in all.** Whatever bytes come after
them, the whole is no zlib stream by the trusted text, and the
Milestone 2 decoder does not decode it. The design's decision 7 has it
as: an error is never reported of the beginning of a stream.

**What was there before.** `stream_start_not_refused` of `RoomPieces.v`
says it of the function underneath, and of the bytes **given**: it
does not refuse the start of a Deflate stream. Here it is of the
decided shape, with the zlib stream around it, and of the bytes
**taken**, which at a refusal are the fewest on which the refused item
is refused.

**Three refusals are told apart.**

- **The header:** two bytes that are no zlib header.
- **The check value:** four bytes after a whole Deflate stream that
  are not the check of its data. That the Deflate stream is whole is
  what `CallTook.v` proves.
- **The Deflate data:** an item that the reader with zlib's timing
  refuses. The bytes taken hold that item as far as it is refused, and
  what the Milestone 2 decoder reads of them comes to the same place.

**A copy from further back than there is data** is the one refusal
that does not come at once. With zlib's rule the call stops for want
of room first, and refuses when it is given room. Calls may pass in
between. It is proven that the bytes taken by the first of those calls
already start no stream: the copy is whole in them, and it is refused
without the bytes after it.

| Result | What it says |
|---|---|
| `go_room_refused`, `go_room_far` | Where the function with room refuses, or passes over a copy from too far back: the stream has not ended there, and the reader with zlib's timing refuses the bits |
| `far_without` | A copy from too far back, read from bits with whole bytes after it, is refused the same without them. It uses that a reader which says "short" needs more bits |
| `stuck_is_doomed` | Bytes whose items are read to a place where the stream has not ended, and where the reader with zlib's timing refuses what is left, start no Deflate stream |
| `took2_kept`, `took2_refused` | From call to call: once a copy from too far back is passed over, the bytes taken start no Deflate stream; and when a call refuses, the bytes taken with those it took start none |
| `refusal_is_no_stream` | The zlib stream around any function for the data, under four conditions on it: when the calls refuse, the bytes taken in all start no zlib stream |
| `refusal_starts_no_zlib_stream` | **A refusal, for any calls,** of the function of `Call.v`. For both readings of Deflate |
| `zlib_refusal_starts_no_zlib_stream_f`, `refused_bytes_start_no_zlib_stream` | The same of the function that the trial runs, with zlib's reading. The second says it by the trusted text: for any bytes after and any data, the bytes taken with those after are not in `zlib_1_4_stream` |
| `a_wrong_check_in_two_calls`, `a_wrong_header_in_two_calls` | That there are such calls, run by Rocq's kernel: the stream of the letter "a" with a wrong check value is refused with its nine bytes taken, and a header that is no header with two |

**What it does not say.**

- **Not when the calls refuse.** That bytes which start no stream are
  refused, or at which call, is on test only. A function that never
  refused would meet this theorem.
- **Not that a refusing call takes what zlib takes.** That is on test.
  The theorem is of the function with `exact` on, which takes the
  fewest bytes on which the item is refused. With it off the proof
  fails, as it should.
- **Nothing of zlib's C.**

**A request for a dictionary** is the third answer that is for good,
after the end and a refusal. It is proven in the same file, and needs
nothing of the function for the data, which has not been called by
then.

| Result | What it says |
|---|---|
| `request_names_a_dictionary` | When the calls ask for a dictionary, the Milestone 2 decoder, given the bytes taken in all with any bytes after, says that a dictionary with the same identifier is needed |
| `request_names_a_dictionary_f` | Of the function that the trial runs, by the trusted text: the bytes taken and the identifier are in `names_dictionary` |
| `a_request_in_two_calls` | That there are such calls, run by Rocq's kernel: a header that names a dictionary, in two calls, with six bytes taken |

So each of the three answers that are for good is proven right about
the bytes taken, for any calls. **Setting a dictionary is still not in
the function:** after a request every call asks again.

### A stream comes to its end

`CallEnds.v` and `CallGives.v`, added the same day. The results above
say that an answer is right when it comes. **These say that the end
comes,** and within how many calls. `CallEnds.v` is for a caller that
gives all it has at every call, as `uncompress` does. `CallGives.v` is
for the caller of the design's obligation 14, which may give part.

#### Given whole

**The caller's loop,** `zfeed`, is written down. It gives the bytes it
has, with the room for that call. After a call that stops for want of
room it gives the bytes that call did not take, with new room. A call
that wants input, refuses or asks for a dictionary ends the loop with
nothing: this caller has no more to give.

| Result | What it says |
|---|---|
| `shaped_on_way` | One call of the function for the data, on the way to the end of a Deflate stream the caller has whole, with room: it ends the stream, or stops for want of room having written more |
| `whole_stream_comes_to_end` | **Bytes the Milestone 2 decoder decodes as a zlib stream,** using some of them. With room for at least one byte at every call, and rooms enough, the loop ends with a call that says the stream has ended. It has made at most one call more than the data has bytes. The data written is the stream's, and the bytes left with the caller are those the decoder did not use. For both readings of Deflate |
| `zlib_whole_stream_comes_to_end_f`, `a_zlib_stream_comes_to_end` | The same of the function that the trial runs, with zlib's reading. The second says it by the trusted text: a stream in `zlib_1_4_stream` with any bytes after it is ended, its data written, and exactly the bytes after it left |
| `twenty_one_letters_in_six_calls` | A run by Rocq's kernel: a stream of twenty-one letters with two bytes after it, room for one byte and then four at a time. Six calls, the letters written, the two bytes left |

**How it is proven.** The progress is that of the function underneath:
`call_on_way` of `RoomPieces.v`. What `CallTook.v` proves of the bytes
taken puts each call of this shape on the way of that lemma, and tells
where the Deflate stream ends, so that the check value is found in the
bytes left and read in the same call.

#### Given in parts

**The caller's loop,** `zgives`, is written down. For each call it is
told how many of the bytes it has it gives, and the room. After a call
that stops for want of room or of input, it has the bytes that call did
not take, and gives of them first. A call that refuses or asks for a
dictionary ends the loop with nothing.

**That is the caller of the design's obligation 14:** it keeps the
input a call did not use and gives it again first, and it gives some
input, and room for at least one byte, at every call. The bytes may
come in pieces from outside: a caller that gives each piece as it comes
is one of these, as long as it makes no call with nothing to give.

| Result | What it says |
|---|---|
| `took_within` | **No byte past the end of the stream is taken.** While the stream has not ended, the bytes taken are within those the Milestone 2 decoder uses of the Deflate data |
| `shaped_on_way_part` | One call of the function for the data, given some of the bytes the caller has, with room: it ends the stream, or stops for want of room having written more, or wants input with bytes still to give |
| `step` | **One call of the loop,** given at least a byte and room for at least a byte: it ends the stream, with exactly the bytes after the stream left; or it stops for want of room or of input, and less is left to do. What is left to do is the bytes of the stream still with the caller and the data not yet written |
| `stream_in_parts_comes_to_end` | **Bytes the Milestone 2 decoder decodes as a zlib stream of `M` bytes of data, using `N` of them.** With at least a byte and room for at least a byte at every call, the loop ends with a call that says the stream has ended, within `N + M + 1` calls. The data written is the stream's, and the bytes left with the caller are those the decoder did not use. For both readings of Deflate |
| `zlib_stream_in_parts_comes_to_end_f`, `a_zlib_stream_in_parts_comes_to_end` | The same of the function that the trial runs, with zlib's reading. The second says it by the trusted text, for a stream in `zlib_1_4_stream` with any bytes after it |
| `twenty_one_letters_three_bytes_at_a_time` | A run by Rocq's kernel: the stream of twenty-one letters, ten bytes, with two bytes after it, given three bytes at a time with room for five. Seven calls, where the bound is thirty-two |

**How it is proven.** Every call that does not end the stream takes a
byte or writes one. In the header and the check value it takes one,
since one is given. In the data, a call that stops for want of room has
written, and a call that wants input has taken all it was given. That
the count of bytes still to take never goes below nothing is
`took_within`: it stands on the fact of `Needs.v`, that a reader that
says "short" needs more bits than it was given.

#### Any input

`CallAny.v`. The input is anything, and so is what is kept.

| Result | What it says |
|---|---|
| `go_room_room`, `call_room` | What the function with room writes is what its room goes down by, and **it stops for want of room only with none left** |
| `call_takes_or_writes` | **One call, of any bytes, from any place, given room for a byte.** The data written does not go down. A call that stops for want of room has written at least a byte. A call that wants input has taken every byte it was given |
| `calls_within_taken_and_written` | **The calls of a loop are at most the bytes taken, and the bytes written, and one.** The loop, `zany`, is `zgives` for input that may be no stream: it goes on after a call that stops for want of room, and after one that wants input while the caller has a byte left, and it stops at any other call |
| `zlib_calls_within_taken_and_written_f` | The same of the function that the trial runs, from its start |
| `no_stream_in_three_calls`, `a_stream_cut_short_in_five_calls`, `a_wrong_check_in_ten_calls` | Three runs by Rocq's kernel: a header and a block of a kind there is none of; the first five bytes of a stream; a stream with a wrong check value and a byte after it, which is left with the caller |

**The design's caller, word for word.** The caller of obligation 14
stops at any return but `Z_OK`. By the design's obligation 9, with
`Z_NO_FLUSH` a call returns `Z_OK` when it goes on and has used input
or written output, and says it could do nothing when it has done
neither. `zok` is that caller: it goes on after a call that stops for
want of room or of input **and has taken a byte or written one.**

| Result | What it says |
|---|---|
| `nothing_done_only_with_nothing_given` | **A call that goes on and could do nothing was given nothing.** Given room for a byte: a call that stops for want of room or of input, and has taken no byte and written none, was given no byte, and it wants input |
| `ok_calls_within_taken_and_written`, `zlib_ok_calls_within_taken_and_written_f` | **The second half of obligation 14, of a function:** for any bytes, the calls the design's caller makes are at most the bytes taken, and the bytes written, and one. The second is of the function that the trial runs, from its start |
| `a_stream_cut_short_in_six_calls` | A run by Rocq's kernel: the stream cut short of the run above. The design's caller makes the five calls, and one more with nothing, which can do nothing |

**What is in the bound and what is not.** The bound on `zok` follows
from its rule of stopping: a call it goes on after has taken a byte or
written one. **What says something of the function is the first
result:** a caller that gives a byte while it has one, and room for a
byte, is never stopped for nothing done while it has a byte left. So
`zany`, which has no such rule, is bounded too: it is the same caller
stopped sooner, at the first call that wants input once the caller has
nothing left.

**That `zok`'s rule is zlib's `Z_OK` is the design's obligation 9, and
is on test, not proven:** nothing here is about zlib's C.

#### One caller for both halves, and a call that always answers

`OneCaller.v` and `TotalCalls.v`. Both are the collaborator's proofs,
from the review of the branch `milestone-4-step-4`, brought in with
their heads rewritten. Each is on no axiom.

| Result | What it says |
|---|---|
| `decoded_ok`, `valid_stream_ok` | **The first half of obligation 14, of the design's caller `zok`.** A zlib stream of `N` bytes with `M` bytes of data, with any bytes after it; at every call a byte and room for a byte; a list of calls longer than `N + M`. Then `zok` ends the stream within `N + M + 1` calls, with the data written, and leaves the caller the bytes after the stream. The second is by the trusted text, `zlib_1_4_stream` |
| `room_has_fuel` | The function with room answers, from any good place, when its count is above the bits it has |
| `reachable_calls_always_answer` | **A call always answers.** At every state that calls reach from the start, the function that the trial runs answers, whatever bytes it is given and whatever room, none included |
| `a_schedule_that_ran_out_looks_the_same`, in `CallAny.v` | A run by Rocq's kernel: the first five bytes of a stream, given to `zok` by two lists of calls. One caller has nothing left. The other list ran out with bytes still to give. What `zok` answers is the same |

- **So both halves of obligation 14 are of one caller.** Before, the
  first was of `zgives` and the second of `zok`.
- **A bound is not that a loop ends.** `zok` is a function over a list
  of what is given at each call, and it stops when the list does. The
  theorems bound the calls of a list that is long enough. They do not
  say that a loop written as a program ends, and the run above shows
  that `zok`'s answer does not tell a caller that stopped from a list
  that ran out. **For step 6 of the design:** the function for the
  caller's loop is to tell apart a real stop, a list that ran out and
  a failure inside.
- **The calls that the loops count as having answered nothing are
  never made from the start,** by the second result.

#### What these do not say

- **Not that input which is no stream is refused,** or when.
- **Nothing of a call made with nothing to give while the caller has a
  byte,** nor of a call given no room. A call given no room may stop
  for want of room having written nothing.
- **The loops are not the caller the trial runs,** which calls again
  with nothing after a call that fills its room: see
  [three callers](#three-callers). They are four more callers in this
  work: `zfeed`, `zgives`, `zany` and `zok`. What they have over `loop` of `RoomPieces.v` is that the caller
  keeps the bytes, as zlib's caller does.
- **The calls of the loops are not tested against zlib one for one.**
  What is on test is each call of the function, by the trial's caller.
- **Not that going on is zlib's `Z_OK`.** The loops go on after a call
  that stops for want of room or of input. The caller of obligation 14
  goes on after `Z_OK`. That these are the same calls is not proven.
- **One window, one way of flushing, no dictionary set,** as the
  function is.
- **Nothing of zlib's C.**

**Ten runs are computed by Rocq's kernel,** in `ZCall.v`: the stream
of the letter "a" whole; the same with bytes after it, which are left;
a wrong check value, refused with the data written and all four bytes
taken; a check value cut short, where the call wants more; one byte of
a header; a header that is refused, with two bytes taken; a header that
asks for a dictionary, with six; the stream a byte at a time, which
ends at the ninth call; a check value cut short whose one byte is
already wrong, where the call still wants more; and the block in which
no distance has a code, behind a header, which waits at fourteen bytes
and refuses at fifteen.

**The trial,** `ztrial.py`, against a zlib built with the checkers, as
a zlib stream with the 32K window. zlib's program and the function
print, for each call, how it stopped, the bytes it took and the data so
far, and the lines are compared.

- **The inputs** are the 1,127 inputs of the differential test for a
  zlib stream, each in up to six forms, 6,287 in all: itself; its
  last byte changed; its last one to four bytes left off; its header
  changed for one that asks for a dictionary; the second byte of its
  header changed; and one byte in the middle changed.
- **Not every input is a zlib stream.** zlib ends 202 of the 1,127,
  and 90 of those have bytes after the stream. It is still reading 750,
  most of them streams that the differential test cuts short on
  purpose, refuses 170, and asks for a dictionary on 5. **So a changed last byte
  is a wrong check value on at most 112,** and this file said it was
  one on all. The review of the branch `milestone-4-step-4` found that.
- **Each is cut** whole, a byte at a time if short, in two at each of
  the first six places and the last five, and three ways at random. A
  share are then given room call by call: a byte, a fifth of the data,
  exactly the data, a byte more, and sizes at random.
- **At the check value, where zlib ends.** For each of the 202, with
  the bytes zlib took and no more: the last byte of the check value
  changed; its first byte changed, with two bytes after it; none, one,
  two and three of its bytes; and one, two and three bytes of a wrong
  one. Each is given whole and cut where the check value begins, with
  room for exactly the data and for a byte more. For a stream of no
  data, a call with no room is followed by one with room for a byte.
  **Every such input, in every build.**
- **Every header of two bytes,** all 65,536, is given whole and cut in
  two, with a body and a check value after it and bare. **Every one, in
  every build.** Of them zlib takes 32, asks for a dictionary on 34 and
  refuses 65,470. The trial counts that and stops if zlib takes none.
  Before, a build tried one header in eight, and none of those 32.
- **The identifier of a dictionary asked for is compared,** with what
  zlib leaves in its check field.
- **Five cases are written in the trial,** and what zlib answers on
  each is required: the block with no distance code behind a header,
  at fourteen bytes, at fifteen, cut fourteen and one, and with its
  last bit the other way and a check value; and a check value cut
  short whose one byte is already wrong.
- **Every input is given whole, the longest too,** with room for
  everything, and the time is held to the design's minute:
  3.7 seconds for the 1,128. Before the review the check of
  a stream's end turned the data round in quadratic time.
- **The number of lines zlib's program prints is checked** against the
  number of cases.

| Cases | Ways | Calls of zlib | Ended a stream | Refused | Asked for a dictionary | Ways on which the function and zlib differ |
|---|---|---|---|---|---|---|
| In pieces, room for everything | 95,704 | 602,739 | 8,227 | 30,888 | 15,644 | 0 |
| With room call by call | 64,264 | 756,172 | 4,989 | 19,011 | 7,506 | 0 |
| At the check value, where zlib ends | 6,868 | 13,214 | 0 | 1,616 | 0 | 0 |
| Every header of two bytes, with a body and bare | 262,144 | 393,216 | 64 | 261,880 | 68 | 0 |
| The five written in the trial | 10 | 13 | 2 | 4 | 0 | 0 |
| Every input whole | 1,128 | 1,128 | 203 | 170 | 5 | 0 |

- **1,766,482 calls on every input, 313,569 of them refusing and
  23,223 asking for a dictionary, and no difference,** in the
  answer, the bytes taken or the data. On the one input in 8 that
  each build runs for the first two rows, with the other rows whole:
  570,603 calls, and no difference.
- **A planted difference is caught,** on 227 of 300
  ways.
- **The version of `Call.v` whose refusing call takes too few bytes is
  told apart** through the wrapper, on 12,267 ways on every input
  and 1,709 in a build.
- **The trial stops** if a call takes more than it was given, wants
  input with input left, or leaves the data, for want of room or at its
  end, with a whole byte kept. None happened.

**Limits of the wrapper as built.**

- **When the calls refuse is not proven:** that bytes which start no
  zlib stream are refused, or at which call. That a refusal is sound
  is proven.
- **That the calls come to the end of a stream is proven where every
  call is given a byte and room for a byte.** For input that is no
  stream the calls are bounded. That such input is refused is not
  proven.
- **The 32K window and `Z_NO_FLUSH` only.** A header that declares a
  smaller window is read with the 32K window, as zlib reads it when
  it is opened with that window.
- **Setting a dictionary is not in it.** After a call asks for one,
  every call asks again.
- **Calls after the end, a refusal or a request are in the function
  and not in the trial.** Its caller stops there.
- **zlib's counters, its check field and its messages are not
  compared.**
- **Allocation is not in it,** nor the gzip wrapper.
- **A check value cut short is on test only.** That the function
  waits there, as zlib does, is not a theorem. **The rule for it is
  now in the obligations,** as 22, by the owner's decision of
  2026-12-26: see
  [spikes/streamobligations](../streamobligations/README.md).
- **The spike's build takes about 13 minutes with it,** and with
  the proofs of a stream in pieces, of a refusal and of the end.

## Two facts for obligation 24

Added in the night of 2026-12-26. `Settles.v`, 96 lines that are
not comment.

**Why they are here.** Obligation 24 of the draft obligations, in
[spikes/streamobligations](../streamobligations/README.md), speaks of
every stream that begins with the bytes a call has used. To prove that
a run of zlib meets it takes a fact of that kind, and the obligations
spike has no decoder to get one from. This spike has: the function
with room is proven to write only the start of the data of any stream
that begins with what it was given, `zlib_room_written_is_right` of
`RoomEnd.v`. So the function is run in Rocq's kernel on the bytes, and
what it writes is the start of every such stream's data.

- `aa_start_is_settled`: every zlib stream that begins `78 9c 4b 4c`
  has `a` as its first byte of data.
- `stored_start_is_settled`: in every zlib stream that begins
  `78 9c 01 01 00 fe ff`, a byte follows, and it is the first byte of
  the data. The function is run on each of the 256 bytes that may
  follow.
- `aa_no_room_meets_text` and `stored_no_room_meets_text`: with those,
  the two runs of zlib that leave input unread meet the obligations,
  with no premise. And the lives of their streams.

**So this spike reads the built files of the obligations spike.** That
is new: no spike read another's drafts of text to be trusted before.
The obligations spike reads nothing of this one.

**Limits.** Two starts of a stream, and no more. When this was
written, that every call of the function meets obligation 24 was not
proven, and it was said to be step 6's. It was proven the same night:
the next section.

## Obligation 24, of the function

Added in the night of 2026-12-26, on the branch
`milestone-4-ob24-function`. `CallSettles.v`, 504 lines that are not
comment. **The review of 2026-12-27 accepted the proof, with two
corrections that are made. The owner has not read it.**

**What is proven.** Obligation 24 says that a call that goes on with
input left has settled the next byte of the data: in every stream that
begins with the bytes used, either one byte is next, or the next byte
of input is. **Every call of the function meets it,** when the calls
began at the start:

- `full_call_settles_next`: a call of the function for a zlib stream,
  the fast one that the trial runs, that stops for want of room. The
  bytes all the calls have taken, and the data written, are settled in
  the words of the obligations spike, `next_settled`.
- `going_on_with_input_left_settles_next`: the same of any call that
  goes on and has not taken all it was given, be its answer "full" or
  "wants input". A call that wants input has taken everything, so only
  "full" is left.
- `raw_full_call_settles_next`: the same of raw Deflate, for one call
  from any state the calls can have reached.

**How.** With zlib's rules the function with room stops for want of
room in three cases and no others, `go_room_full`. They are the
proof's cases, not zlib's states. In zlib's C a call waits for room in
three states: `COPY`, in a stored block; `MATCH`, at a copy; and `LIT`,
at a literal. A literal that waits and a copy within reach that waits
are both the first row.

| Where it stopped | Why the next byte is settled |
|---|---|
| Data waits to be written | The function writes only the start of the data of any stream that begins with what it took, `room_written_is_right`. What waits is part of that start, so its first byte is next in every such stream |
| A copy from too far back was read with no room left, and waits to be refused | No stream begins with the bytes taken, so there is nothing to show. **This stop is seen from outside:** the call returns `Z_OK` with the copy's bytes used, and the next call that has room refuses |
| In a stored block, with nothing waiting and no room | The bits left of a stored block are whole bytes, `reads_aligned`, and each is a byte of data, `byte_read`. So in every stream that begins with the bytes taken there is a next byte of input, and it is the next byte of data |

`state_settles` is the three together, of a state. `full_settles`
carries it through a call of the decided shape, and
`wrapped_full_settles` through the zlib stream around it, where the
header's two bytes come before.

**Run in Rocq's kernel,** three calls that stop so: the stream of `aa`
with no room, a stored block with no room, and a stored block of four
bytes with room for two. Of the last, `stored_room_for_two_settled`:
the nine bytes taken settle the third byte of the data.

**Four wrong versions,** each failing in the proof named: the function
with another rule for a far copy; the byte after the next one said to
be settled; a stop at any place said to settle the next byte; and the
first byte of the data said to be the one settled.

**Limits.**

- **zlib's rules only,** `as_zlib`. The other settings of `Room.v`
  stop elsewhere.
- **That the function's stop for want of room is zlib's `Z_OK` or
  `Z_BUF_ERROR` with input left is on test, not proven.** Nothing here
  is about zlib's C.
- **A function that reads further than zlib meets 24 too.** 24 does
  not fix where a call stops.
- **The statement for any call that goes on asks that the place kept
  is one the calls keep,** `well_placed`. It is so at the start and
  after every call, `calls_keep_place`, and the statement does not say
  so in itself.
- **The raw statement is of one call,** from a state the calls can
  have reached. There is no relation of raw calls from the start to
  state it with.
- **The copy passed over holds for no stream at all,** so that row
  proves nothing of zlib. The stop itself is zlib's: see
  [what the review of 2026-12-27 found](#what-the-review-of-2026-12-27-found).

## Limits

- **Raw Deflate only, but for `ZCall.v`,** which puts the zlib header
  and check value around the function in the decided shape. No
  dictionary is set.
- **One window: 32K.** Smaller windows change which distances are
  refused, and the design's trials show it. Not tried here. They
  were tried afterwards in [`../windows`](../windows/README.md), on
  the branch `milestone-4-windows`.
- **`Z_NO_FLUSH` only.** No `Z_FINISH`, `Z_BLOCK`, `Z_TREES` or
  `Z_SYNC_FLUSH`.
- **Allocation is not in it.** Every allocation succeeds.
  `Z_FINISH`, `Z_SYNC_FLUSH` and the window's allocation were tried
  afterwards in [`../wholecall`](../wholecall/README.md), on the
  branch `milestone-4-whole-call`.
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
- **What zlib uses of an input it refuses is compared only for the
  function in the decided shape,** which says it. The decoders before
  it do not. The data written by then is compared for all.
- **The messages, `data_type` and the counters are not compared,**
  except that `total_out` is checked against the bytes written.
- **A call given no room at all is tried only at the check value of a
  stream of no data,** in the trial of the wrapper. Everywhere else
  every call has room for a byte at least. A list of rooms that are all
  nought is refused by both programs: their caller calls again while
  the room is filled, and with no room that has no end.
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
- **The four timing changes and the four rules are what this trial
  and two reviews found.** The third and the fourth timing were on no
  input of the trial. After the fourth, every place where zlib reads
  was gone through by reading, and two fuzzes in scratch found no
  fifth: see
  [every place zlib reads](#every-place-zlib-reads-against-the-reader).
  **That is reading and test, not proof.** Other windows and ways of
  calling may find more, and that the trial "differed on none", twice,
  did not show there were none.
- **The function of `Room.v` keeps bytes that zlib leaves with the
  caller,** as said under [three callers](#three-callers). It is right
  only for a caller who gives the same bytes again. The function in
  the decided shape does not keep them.
- **The caller proven about is not the caller on test,** and neither is
  the design's.
- **One target and one configuration.**
- **Each build tries one input in four.** On that share: 118,970 calls
  in part one and 264,417 in part two, no difference from zlib, and
  each switch told apart.
- **It adds to the full check:** about ten and a half minutes when it
  was measured alone, with the function in the decided shape. Before
  that it was about six and a half. Nearly all of it is the trial.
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
- **The assistant said that the proof that every call meets obligation
  24 was step 6's, and that how hard it would be was not known.** It
  was written the same night, in one file. The three places the
  function stops were already known, and what it is proven to write
  of a stream did most of the work. What was new was small: the bits
  left of a stored block are whole bytes.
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
  the four timings of `Timing.v`, and rules 1 to 3 of part two. Rule 4
  the design had.
- **What the model can leave out, on this evidence:** zlib's bit
  buffer, for a call that does not refuse. The bytes such a call uses
  follow from the bits read. What a refusing call uses is not said.
- **What the shape gets wrong, and step 4 must not copy:** the state
  keeps whole bytes the call did not take. The review's proposal, which
  the assistant agrees with: the state keeps only the bits of bytes
  already taken; a call answers how many bytes it took; and the caller
  keeps the rest. Then a theorem about pieces is about what was given,
  with what each call took a count. It is the owner's to decide.
- **The function of step 4 cannot be built on the Milestone 2 readers
  as they are and meet the design's minute.** It can be built on
  readers that look only at the bits they need, with the data kept
  newest first, and proven to compute the same. Then the minute is met
  with room to spare.
- **Something like the first half of the design's obligation 14 is
  proven of a function:** for a stream, a caller's loop ends with the
  stream's data, within the obligation's number of calls. **The loop is
  the one written in `RoomPieces.v`, and it is not the design's
  caller.** So the obligation itself is not proven of that function.
  **Of the function in the decided shape both halves are proven, of
  the design's caller and with its bound:** see
  [a stream comes to its end](#a-stream-comes-to-its-end). That is of
  a function, and a bound on calls, not that a loop ends.
- **A refusal is proven sound:** it comes only on input that is the
  start of no stream of Milestone 2.
- **What is not met:** that input which is no stream is refused, and
  at which call; what a refusing call takes, which is on test; setting
  a dictionary; smaller windows; the flush values; allocation; and a
  state that is zlib's C state, which
  [spikes/twocalls](../twocalls/README.md) has for five bytes of a
  stored block. The zlib wrapper and its check, which this list named
  as not met, were built on 2026-12-26.
- **No decision is made here.**

## For the owner to read

Nothing here is trusted text, so nothing has to be read before work
goes on. Two things are worth a look, and neither is long:

1. **The table of places and the list of items,** above, which is the
   shape proposed for the function's state.
2. **The four rules of part two and the four timings.** They are
   claims about what zlib does, on test.

Questions for the owner:

1. **Should the function of step 4 be built on this shape?** The
   assistant recommended yes, with the place made finer where the tie
   to zlib's C needs it. **Decided on 2026-12-26:** the function keeps
   only bits of bytes already taken, a call answers how many bytes it
   took, and the caller keeps the rest. That is
   [the function in the decided shape](#the-function-in-the-decided-shape).
2. **Should the collaborator look at it before step 4 starts?** The
   collaborator has, on 2026-12-26: see below. The first trial had
   passed, and a second reader found what it could not: an input it
   did not have.

## What the review of 2026-12-26 found

The collaborator's review of the branch is
[docs/reviews/milestone-4-branch-review.md](../../docs/reviews/milestone-4-branch-review.md),
and what was done with each finding is in
[the response](../../docs/reviews/milestone-4-branch-review-response.md).
Of this spike it found four things, and all four stand:

| Finding | What was done |
|---|---|
| A third place where zlib's timing differs: a code for the code lengths with no code in it | Put into `Timing.v`, with the proofs after it re-done, a computed example, a wrong version, and three kept cases. The other three decoders follow, being proven to compute the same |
| The trial said zlib was built with the checkers, and it was not. It said the bytes used agree on every call, and those of a refusing call are not compared. A room of no bytes was a block of one byte | zlib is now built with the checkers here, and the build stops if it is not. The claim about bytes used is narrowed. A room or input of no bytes is the address past a block of one |
| The loop proven about, the caller on test and the design's caller are three | Named, with a run that tells two of them apart computed and kept. The claim about obligation 14 is narrowed |
| The function's state holds bytes that are the caller's | Recorded as a fault of the shape, with the review's proposal for step 4. `Room.v` is as it was. After the owner's decision the proposed shape is laid over it, in `Call.v`, and proven to lose nothing |

**What the assistant had said that was not so:** that the decoder with
two timings "differs on none" was true of the inputs and read as more;
that zlib was built with the checkers; that the bytes used agree at
every call; and that the first half of obligation 14 was proven.

## What the review of the branch `milestone-4-step-4` found

The collaborator reviewed the branch as it stood at commit `766f394`,
also on 2026-12-26:
[docs/reviews/milestone-4-step-4-review.md](../../docs/reviews/milestone-4-step-4-review.md).
What was done with each finding is in
[the response](../../docs/reviews/milestone-4-step-4-review-response.md).
It recommended changes before the branch merges. All of its findings
stand.

| Finding | What was done |
|---|---|
| A fourth place where zlib's timing differs: a distance to be read where no distance has a code. The function refused a byte before zlib | Put into `Timing.v` and `Fast.v` as `distance_z`, with the proofs after it re-done, four computed runs, a wrong version, four kept cases of the raw stream and four behind a header |
| The trial of the zlib stream said more than it did. Its inputs were called zlib streams, and 202 of the 1,127 are streams that zlib ends. Changing the last byte was called a wrong check value. The headers each build tried had none of the 32 that zlib takes | A part at the end that zlib finds, on every input in every build. Every header in every build, bare too. What zlib answers is counted and required. The claims are corrected |
| The check of a stream's end turned the data round in a way that is slow when written out | `data_f` turns it round in one pass, proven the same. Every input, the longest too, is given whole and timed: 3.7 seconds, where the design allows 60 |
| The two halves of obligation 14 were of two callers | The collaborator's proof of the first half for the design's caller is in the spike, `OneCaller.v`. And `TotalCalls.v`: a call always answers. A bound is still not that a loop ends, and a run that shows it is kept |
| A rule for a check value cut short, with a return value | It was the owner's to decide, and was tried against zlib first, in scratch: see the response. **Decided on 2026-12-26:** it is obligation 22 |
| Smaller points: a stale comment, a stale line of this file, a summary that dropped a premise, and two programs that would not end on a list of rooms that are all nought | Corrected. Both programs refuse such a list |

**What the assistant had said that was not so:**

- **That a refusing call takes "what zlib does".** It was so on the
  inputs of the trial. On a block with no distance code the function
  took a byte fewer, and refused a call sooner.
- **That the inputs of the trial of the wrapper are "the 1,127 zlib
  streams",** and that changing an input's last byte makes "the check
  value wrong". Only 202 are streams that zlib ends, 90 of them with
  bytes after the stream. So the check value was changed on at most 112.
- **That a reader that says "short" needs more bits than it was
  given,** said without its premise: that the reader reads an item when
  more bits come.
- **That the zlib wrapper and its check were not met,** in a list of
  this file that was not brought into step when they were built.

## What the review of 2026-12-27 found

The collaborator reviewed the branch `milestone-4-ob24-function` at
commit `accbf9f`, with the three branches above it. The owner gave the
review with the words "Unless you have any serious objections, accept
the decisions as my own". Of this branch it says: accept the proof,
and correct two things. Both are corrected here.

- **A copy from too far back that waits is seen from outside.** The
  table above said a call of the decided shape refuses there, "so this
  stop is never seen from outside". That was wrong. A copy read when no
  room is left is not tested until a call has room. Raw
  `00 03 00 fc ff 61 62 63 03 92 00`, with room for three and then for
  one: zlib returns `Z_OK` with ten bytes used and three written, and
  then `Z_DATA_ERROR` with nothing used or written. The function, with
  the return values of the branch `milestone-4-whole-call`, answers the
  same. The assistant ran both, with the programs of that branch. The
  proof does not change: no stream begins with those ten bytes, so
  obligation 24 asks nothing there.
- **The stored example's check value was wrong.** `of_stored` in
  `CallSettles.v` ended `04 00 01 02`. The Adler-32 of `wxyz` is
  `04 b4 01 e3`. zlib and the function both refuse the first and take
  the second, with room for four. The examples made with it stop
  before the check value, so they stood, and stand unchanged with the
  right bytes.
- **The three rows are the proof's cases.** In C a call waits for room
  at `COPY`, `MATCH` and `LIT`. The table now says so.

## Files

| File | Contents |
|---|---|
| `Resume.v` | A decoder that reads an item at a time, in general |
| `Items.v` | The Deflate decoder of that kind, and its agreement with Milestone 2 |
| `Timing.v` | The reader with zlib's timing in four places |
| `Examples.v` | Computed examples, and the caller that forgets |
| `Room.v` | The function with room, and its three switches |
| `RoomEnd.v` | Two things proven of the function with room: what it writes is right |
| `RoomProgress.v` | A third: it brings a stream given whole to its end |
| `RoomPieces.v` | The same for a stream in pieces, by a caller's loop; the start of a stream is not refused; zlib's timing keeps its answers |
| `Fast.v` | The fast decoder, and that it computes the same |
| `FastRoom.v` | The fast function with room, and that it computes the same |
| `Schedules.v` | Four runs from the review, computed |
| `Call.v` | One call in the shape decided for step 4, and what is proven of it |
| `CallEnd.v` | The function with room leaves an end of its bits |
| `ZCall.v` | One call of a zlib stream, around the call of `Call.v` |
| `ztrial.py` | The trial of that against zlib |
| `ZCallOne.v` | A zlib stream given whole in one call |
| `Needs.v` | A reader that says "short" needs more bits than it was given |
| `CallTook.v` | A zlib stream given in pieces |
| `CallRefuse.v` | A refusal is sound, and a request for a dictionary names one |
| `CallEnds.v` | A stream given whole comes to its end |
| `CallGives.v` | A stream given in parts comes to its end, within the design's bound |
| `CallAny.v` | For any input, a bound on the calls, for the design's caller |
| `OneCaller.v` | A stream comes to its end for the design's caller too |
| `TotalCalls.v` | A call always answers |
| `Settles.v` | Two facts about every stream that begins with given bytes, for two runs of zlib in the obligations spike |
| `CallSettles.v` | Every call of the function meets obligation 24. On a branch, unread |
| `Extract.v` | Writes the decoders out as OCaml. Compiled in the build directory |
| `driver.ml` | Runs the decoders call by call |
| `pieces.c` | Runs pristine zlib call by call |
| `trial.py` | Makes the cases, runs both, compares |
| `wrong.py` | The fifty-seven wrong versions |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Compiles the proofs; checks the wrong versions and the axioms; runs the trial |

## Building

`make check` and `make differential` at the top of the repository
first, for the specification's built files, for pristine zlib and for
the inputs. The build makes `spikes/streamobligations` first, since
`Settles.v` and `CallSettles.v` read its built files. Then, in the
toolchain container:

```bash
tools/in-container.sh make -C spikes/shortread
```

The proofs take a few seconds, and the trial on one input in four a
few minutes. The trial on every input:

```bash
tools/in-container.sh make -C spikes/shortread trial-all
```
