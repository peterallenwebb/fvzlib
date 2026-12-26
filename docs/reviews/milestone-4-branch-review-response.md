# The review of the branch `milestone-4-steps-2-3`: what stands, and what was done

Written 2026-12-26 by the assistant, for the owner.

The owner's collaborator, a language model, reviewed the branch
`milestone-4-steps-2-3` at commit `f47ee46`: the three spikes of
Milestone 4 that the assistant wrote on 2026-12-25 and in the night
after. [The review](milestone-4-branch-review.md) recommends changes
before the branch is merged, then keeping all three spikes and going on
with step 4.

The owner had answered the assistant's question about merging with
"Review first", and then gave the review with the words "Here are some
review notes on the branch from our collaborator". The assistant took
the words as leave to check the findings and to correct its own work on
the branch, which no one had accepted. It changed no accepted text, and
it merged and pushed nothing.

**Later the same day the owner took the review's recommendations as the
owner's own.** Asked "Do you adopt the collaborator's recommendations
in the branch review as your decisions?", the owner answered: "Yes,
adopt them". What that changed is said under finding 2 and at the end.

## In short

- **Every finding stands.** The assistant ran the review's own script
  here, with and without the checkers, and read each place it cites.
  Its ten results in Rocq are closed. Its C checks pass on pristine
  zlib 1.4. Each run it describes came out as it says.
- **No fault of zlib's is among them.** No crash, out-of-bounds access,
  hang or report from a checker was found, now with zlib itself built
  with the checkers.
- **Two findings are faults in what the assistant claimed, not only in
  what it wrote.** The short-read trial said zlib was built with the
  checkers, and it was not. It said the decoder "differs on none" from
  zlib, and a third difference existed that none of its inputs showed.
- **Both gaps in the obligations that the review found are closed,**
  the second on the owner's decision. A narrower one, of a check that
  is cut short, is left open and written down.
- **All three spikes are changed.** The changes were made on the
  branch. It was merged into `main` the same day, on the owner's word,
  after the full check passed on it.

## Finding by finding

### 1. A header that names a dictionary, in pieces, could be refused for good

**It stands.** The review's run meets every obligation of the text as
it was: the two bytes `78 bb` answered `Z_DATA_ERROR`, and the same
again for the four bytes after. zlib answers `Z_OK` and then
`Z_NEED_DICT`.

- **Why the text allowed it.** Obligation 18 asks nothing until the six
  bytes are in hand. No stream that the text takes begins with a header
  that names a dictionary, so obligation 5 allows a refusal.
- **What was done.** A new obligation, 20, in `InflateStream.v`: for a
  zlib stream, with part of a header in hand, the call uses all it was
  given, writes nothing, asks for no memory, and returns `Z_OK` or
  `Z_BUF_ERROR`. "Part of a header" is fewer than two bytes, or fewer
  than six that begin with a header that names a dictionary.
- **It was on test already.** Law 43 of the trial had tried exactly
  this against zlib since 2026-12-25. The review asked that the law be
  made an obligation. The law now also tries pieces of no bytes, where
  zlib answers `Z_BUF_ERROR`.
- **The review's run now fails,** by 20:
  `refuses_part_of_header_fails`. It is still safe in every "never
  done" way, which is proven too, so the run shows what 20 is for.
- **The theorem the review asked for is proven:**
  `dictionary_in_pieces` of `Headers.v`. For any calls that meet the
  obligations, however the six bytes are cut and whatever the room and
  the flush value, the call that has the sixth byte returns
  `Z_NEED_DICT` with the identifier, six bytes have been used and
  nothing written.
- **Three runs of zlib with a header in pieces** are written out by
  `cases.c` and proven to meet the text.
- **Not done:** obligation 20 has not been reviewed.

### 2. A wrong check with room for exactly the data

**It stands. For a whole wrong check it is closed, on the owner's
decision.**

- **With less room than the data, the review settles it.** Its theorem
  `too_little_room` is kept in the spike as `ShortRoom.v`, with its
  proof as given. No byte after the Deflate data is used. The answer is
  "bad data" if all the source was used and "buffer error" otherwise.
  The design had this as an open point for the owner, and the assistant
  had recommended leaving it to the function. It follows from the text.
- **With room for exactly the data, the text allowed "buffer error"**
  where zlib answers "bad data" having read the whole check. The
  review gave two runs that met every obligation and both relations
  for `uncompress2`.
- **Before the owner's decision** the assistant kept the two runs as
  results about the text and put the question to the owner. A new rule
  of trusted text is the owner's to decide.
- **On the owner's decision the rule is written.** It is obligation
  21: a call that was not refused memory, and has in hand the rest of
  the Deflate data and of four bytes after it that are not the check,
  and room for the rest of the data, returns `Z_DATA_ERROR`, with all
  the data written and the input used to the fourth of those bytes and
  no further. The second relation for `uncompress2` has a clause to
  match.
  - **It was tried against zlib first,** by the owner's rule of
    2026-12-25. Each stream of the trial that ends is given a whole
    wrong check in two ways and cut 12 times, with room in pieces, room
    for exactly what is left of the data, and a byte more, over the
    three flush values. At each of the 4,872 calls the rule speaks of,
    zlib did what it says.
  - **The review's two runs now fail,** by 21, and `uncompress2` may
    not answer "buffer error" of either source: `stalled` and
    `stops_at_check` of `WrongDecoders.v`.
  - **`calls_strong` still holds,** as the review asked: the loop of
    `uncompr.c` over calls that meet the obligations gives the new
    clause. `run_wrong_check` is the proof.
  - **Three runs of zlib** with a wrong check and room for exactly the
    data are written out by `cases.c` and proven to meet the text.
- **A check that is cut short is treated apart,** as the review said,
  and is not decided. With room for exactly the data the text still
  lets a decoder stop before the bytes of the check and answer "buffer
  error", where zlib uses all the input and answers "bad data". That
  run is kept as `StillAdmitted.v`.
- **Not done:** obligation 21 and the new clause have not been
  reviewed. 21 is asked only of a call that was not refused memory;
  zlib asks for none at such a call, which is on test and not in the
  text.

### 3. A third place where zlib's timing differs

**It stands. It is the finding that most changes what the short-read
spike can claim.**

- **What it is.** Raw `05 00 00 00` begins a dynamic block whose code
  for the code lengths has no code in it. The readers of Milestone 2
  refuse there. zlib reads on, one bit for each code length the block
  declares, taking each as nought, and refuses only then, for want of a
  code for the end of the block. So zlib waits through the 35th byte
  and refuses on the 36th.
- **It was in the record.** The review of the Milestone 2
  specification noted on 2026-12-25 that such a code passes the place
  in zlib where an incomplete one is refused. The assistant did not
  carry that to the decoder of the spike, and no input of the trial has
  such a code.
- **What was done.** The third timing is in `Timing.v`. The proofs
  after it are re-done: that what it decodes the Milestone 2 reader
  decodes the same, that it reads every stream to its end, and that it
  keeps its answer when more bytes come. The other three decoders are
  proven to compute what it computes, so they follow. A computed
  example fixes the byte at which it refuses, for two inputs. A wrong
  version that refuses one bit sooner fails.
- **Kept in the trial:** the review's input and two longer ones, in
  every build, with the requirement that the decoder without the third
  timing differs on them.
- **What it means for the claim.** "It differs on none" was true of
  the inputs and was read, by the assistant too, as more. The trial
  cannot show that there is no fourth.

### 4. What the trials claimed of their own evidence

**It stands, in each part.**

- **The checkers.** The short-read spike's README said "zlib is built
  with the address and undefined-behaviour checkers". Only the driver
  was. It was linked with the pristine library of the differential
  test, which has neither. The same was so of the trial of the
  obligations and of `held.c` of the two-call spike, which did not make
  the claim in those words. **Now the short-read spike and the
  obligations spike each build pristine zlib with both checkers,** from
  the source unchanged, and stop if zlib's object files do not hold
  both. Every number in their READMEs is of that zlib. The two-call
  spike now does the same for `held.c`.
- **The bytes used by a call that refuses** are not compared: neither
  program says them. The README said the bytes used agree "at every
  call". It now says at every call that does not refuse, and gives the
  counts: 5,424 calls in part one and 6,152 in part two.
- **Room of no bytes** was a block of one byte. It is now the address
  just past a block of one byte, so that a write of one byte is caught.

### 5. Three callers

**It stands.**

- The loop that `RoomPieces.v` proves about, the caller that the trial
  runs, and the caller of obligation 14 make different calls. The
  review's run, the letter A cut in two with room for a byte, takes two
  calls by the first and three by the second.
- **What was done.** The three are named in the README, in a table.
  Both runs are computed in `Schedules.v`, and zlib's three calls are a
  kept case of the trial. The claim that the first half of obligation
  14 is proven of a function is withdrawn: what is proven is of a loop
  that is not the obligation's, with a bound that counts pieces.
- **The state for step 4.** The review shows that the function's state
  keeps whole bytes that a call did not take, which zlib leaves with
  the caller: a caller who changes such a byte gets the new byte from
  zlib and the old from the function. That is computed in
  `Schedules.v` and recorded as a fault of the shape. **`Room.v` is not
  changed.** The review's proposal for step 4 is in the design as an
  open point, with the assistant's recommendation to take it.

### 6. Step 3: accepted for input, with its limits made clear

**It stands.**

- **Both calls of `feed2` had the same room for output.** The design
  counts "the second call has buffers of its own" as success, and the
  assistant had reported it as met. It was met of the input only.
- **What was done.** The review gives two courses: change the
  criterion's words, or prove a version with a second output pointer.
  The assistant took the second, since the first changes the design.
  `feed2` now sets the stream's `next_out` and `avail_out` to a second
  room before the second call. Its contract and proof are changed to
  match, and the proof went through at the first attempt. A wrong
  caller that tells the second call it has the first room fails.
- **What that shows is small,** and the README says so: no call in the
  slice writes a byte, so the second room shows only that the state
  between calls keeps nothing of the first.
- **The explanation of ownership was wrong** and is corrected. The
  function cannot read the earlier buffer because the contract does
  not give it that buffer, not because the caller does not own it.
- **"The same state" is now "the same tracked state",** with what
  `between` leaves unsaid in the limits.

### 7. Smaller changes

| | The review | What was done |
|---|---|---|
| 7.1 | The spoiled-check trial takes the end of the data from the stream's length less four, where the README said a raw decoding; and no spoiled input has a byte after the check | The README is corrected. Two bytes are put after a whole wrong check, and zlib is required to leave them |
| 7.2 | The planted comparison of `held.c` counts any failure as a catch; `next_out` is not checked | The planted program has to end with the answer 1, print nothing on the error stream, report differences in `bits` and `data_type` and no other field, and count 122,880 of them. `held.c` checks `next_out` |
| 7.3 | Two loops of the obligations' trial have no bound; the short-read trial measures time only after a program ends | Both loops are bounded and a run that does not end fails. Each program of the short-read trial has a limit of time |
| 7.4 | The caveat about the bound on what is written says too much | Corrected. The review's proof is kept as `NoExpansion.v` |
| 7.5 | Keep the accounting of `calls_strong`, and at the C boundary use the allocator's history as observed | Nothing to change now. It is for the proofs about the C |

## What the assistant got wrong

Said plainly, since the same kinds of mistake have been made before in
this project:

- **A claim about how a test was built that was not checked.** "zlib is
  built with the checkers."
- **A test's silence read as a result.** "Differs on none", of a
  decoder with two timings where there are three.
- **A fact in the record not carried forward.** The empty code for the
  code lengths had been written down the day before.
- **A success criterion reported as met when half of it was.** "The
  second call has buffers of its own."
- **A theorem named after a stronger one.** "The first half of
  obligation 14", of a loop that is not the obligation's.
- **An open point that was not open.** What `uncompress2` answers with
  less room than the data follows from the text.

## What the owner decided

On 2026-12-26, in the words "Yes, adopt them", the review's
recommendations became the owner's decisions:

1. **Changes before the branch is merged, then the three spikes are
   kept as spikes.**
2. **A whole wrong check with room for the data is bad data.** Written
   as obligation 21 and a clause of the second relation, as said under
   finding 2.
3. **The state of the function of step 4** keeps only bits of bytes
   already taken. A call answers how many bytes it took, and the caller
   keeps the rest. Not yet written: there is no function.
4. **Step 3 is accepted as a result about input,** and exit criterion 2
   is met.
5. **Step 4 goes on with exit criterion 1 open.**

## Still the owner's

1. **A check that is cut short, with room for exactly the data.** The
   assistant recommends requiring what zlib does there too, after it is
   tried.
2. **The reading of the obligations,** 20 and 21 among them, and of the
   state between calls and the contract of step 3.
3. **Whether the design is fixed.**
4. **Pushing.** It waits for the owner's word. The changes were
   committed and the branch merged into `main` on 2026-12-26, on the
   owner's word: "When this check succeeds, or you get a successful
   follow-up branch, go ahead and merge the branch."
