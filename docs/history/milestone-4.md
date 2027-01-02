# Milestone 4: the record, day by day

Milestone 4 is the streaming model: what `inflate` does when it is
called piece by piece. Its design is
[docs/design/milestone-4.md](../design/milestone-4.md), which the owner
fixed on 2026-12-26.

Each entry is written on the day it describes. Read it as a record of what
was known on that day. For the present state see the
[README](../../README.md#milestone-4-the-streaming-model).

## 2026-12-25

**Evening: the plan is drafted, after the least clear question is tried
against zlib.**

- **What was asked.** With Milestone 3 closed and the owner's review of
  the Milestone 2 specification done, the assistant asked "Shall I
  start drafting the plan for the streaming model in scratch?" The
  owner answered: "Yes, start".
- **The owner's decisions were read first:** the order of 2026-12-19,
  the five decisions of 2026-12-25 on the review of the specification,
  what Milestone 2 left for this milestone, and the risk the design of
  Milestone 3 recorded.
- **The least clear question was tried before the plan was written.**
  Whether what one call of `inflate` does depends only on how far the
  stream has been read, the input given and the room. Three trial
  programs, outside the tracked tree, against pristine zlib 1.4 on the
  fixed inputs of the differential test: 1,129 zlib streams and 1,859
  raw ones.
- **What they found** is in the design, under
  [What was tried before it was written](../design/milestone-4.md#what-was-tried-before-it-was-written).
  In short:
  - With the 32K window no way of calling changed the end, and the
    fast loop changes nothing a caller can see.
  - Smaller windows break that on exactly the two inputs whose
    distance exceeds their header's window.
  - A distance too far back is reported only when there is room for a
    byte. This was not expected.
  - zlib and the Milestone 2 decoder report an error at the same
    prefix on all but 68 of 51,870 prefixes.
- **Two things the assistant got wrong in the trials.**
  - One of its own laws was wrong: it expected a distance too far back
    to be reported whatever the room. The trial showed otherwise, and
    that is the third finding.
  - A later change to the trial program read a byte from the wrong
    buffer, and the address checker reported it. The read was in the
    trial program, not in zlib. It was mended and the trial run again.
- **The first draft** was a plan in two layers, a short trusted
  relation of five rules and an exact tested function, with seven
  steps and ten decisions for the owner. The assistant asked whether
  the owner adopted its ten recommendations.

**Night: the collaborator's review, and the owner's decisions.**

- **The owner gave the draft to the collaborator,** and gave the
  assistant [the review](../reviews/milestone-4-plan-review.md),
  asking: "Does it change your view of how we should proceed?"
- **It did, on four points.** The assistant ran the review's runs again
  and each came out as it states.
  - Three of the five rules were false or too loose. One is false of
    raw streams, and the assistant's trials had never tested it. Two
    were contradicted by the assistant's own findings in the same
    draft.
  - Progress does not follow from the rules as they stood.
  - Allocation has to be an input of the model.
  - The second relation for `uncompress` is better written early. The
    assistant had recommended the opposite.
- **What did not change:** the two layers, the two-call proof held to
  three days, and the least clear steps first.
- **What was asked.** "Do you adopt the collaborator's recommendations
  on the ten decisions as your decisions?"
- **The owner's answer.** "Yes, adopt them". The ten are in the design,
  under [Decisions made](../design/milestone-4.md#decisions-made). The
  tenth approves the milestone "following revision".
- **The revision is written,** as `docs/design/milestone-4.md`. It is
  the assistant's, the owner has not read it, and it is not fixed.
  What changed from the first draft:
  - The five rules are replaced by fourteen obligations, with two
    histories kept apart from zlib's counters.
  - Progress is a theorem about a caller's loop that is written down,
    and an exit criterion of its own.
  - The function takes the allocator's answers, and says what is asked
    and what is freed.
  - The first trial's conclusion is stated as what it shows, and the
    stronger proposition as a hypothesis.
  - The obligations and the second relation for `uncompress` are the
    next thing delivered, before the two-call proof.
  - `inflateSetDictionary` has a step and an exit criterion of its own.
- **The revised obligations were tried against zlib before they were
  written down,** on the same inputs. Draining, the bound on calls of
  the caller's loop, the bound of 1,032 bytes written for each byte
  used, and no refusal when input and room are given: none broke. The
  bound on calls held in each of 17,928 loops and was met exactly in
  some. The first draft's second rule broke 89 times on raw streams.
- **One thing is new for the owner to decide:** what is promised of
  output already written when a stream turns out bad. It is in the
  design under
  [Open, for the owner](../design/milestone-4.md#open-for-the-owner),
  with the assistant's recommendation.
- **Limits.** The trials compare zlib with itself, but for the
  comparison of prefixes. The inputs are short. The trial programs are
  not in the repository, and the test of step 5 is to take their place.
  The allocation trials are two streams.
- **No zlib crash, out-of-bounds access, hang or interpreter report
  was found.** The third finding is about which error is reported, and
  not about memory.
- **No proof, no statement and no file of the specification changed.**
- **Checks.** The quick checks (`make check numbers claim`) on the tree
  with the new documents.

**Later: step 2, the obligations in Rocq; a review that broke the first
text; the owner's decisions; and the text revised.**

- **What was asked.** With the design pushed, the assistant asked "Shall
  I start step 2 in scratch: the obligations and the second `uncompress`
  relation in Rocq, with decoders that are wrong on purpose?" The owner
  answered: "Yes, start".
- **The first text** was written outside the tracked tree: the
  obligations, a second relation for `uncompress2`, a caller's loop and
  the loop of `uncompr.c` proven from the obligations, nine runs of
  zlib proven to meet them, ten wrong runs proven to fail, and a guide
  that ended with seven questions for the owner.
  - **Writing the client early did what the review of the plan said it
    would.** The proof that the loop of `uncompr.c` meets the second
    relation could not be done from the design's obligations. Two were
    added for it, 15 and 16, and 7 was made to say more.
  - Each new rule was run against zlib before it was written down:
    330,428 checks, none broken.
- **The owner gave it to the collaborator,** and gave the assistant
  [the review](../reviews/milestone-4-obligations-review.md) with these
  words: "Here's some feedback on the GUIDE.md from our collaborator.
  You can take their decisions as my own."
- **What the review found.** It rebuilt the work and its trial, and both
  came out as reported. Then it proved, in Rocq, that the first text
  let through:
  - a decoder that answers every request for a dictionary with "bad
    data";
  - an `uncompress2` that gives back lengths which are not those of the
    calls;
  - a decoder that writes `bb` for `aa` where the check is wrong;
  - a request for the window made up at a bad header, with "no memory"
    as the answer;
  - a call that stops with input and room to spare.
- **The assistant compiled those proofs against the first text. All ten
  were closed.** The findings are about the text. None is a fault of
  zlib's.
- **The owner's decisions,** by the words above, are the review's:
  go on to the two-call proof of step 3; keep this work as a spike;
  revise the two trusted texts before they are accepted. And its
  answers to the seven questions, which are in the design under
  [Decisions made](../design/milestone-4.md#decisions-made).
- **The text was revised,** and is
  [spikes/streamobligations](../../spikes/streamobligations/README.md).
  - New obligations: 17, where a call stops; 18 and 19, the two headers
    that have an answer of their own.
  - 15 is now said of the Deflate data inside a zlib stream, so it
    holds whatever stands where the check goes.
  - 7 asks that a call which asks for memory has written something.
  - `meets` guards each call by its own input and the input before it.
  - The bound of 1,032 is out of the obligations. Obligation 12 is out
    too, since it follows from 9 and 17.
  - The life of a stream says which piece `inflateEnd` gives back.
  - A third text, `Uncompress2Calls.v`, says what the two lengths of
    `uncompress2` are, and a theorem carries it to the second relation.
- **Each new rule was tried against zlib before it went into the text,**
  on the inputs of the differential test: 1,129 zlib streams and 1,859
  raw ones, 4,487,689 checks in all. None of the rules broke.
- **One guess of the assistant's about zlib was wrong.** It expected the
  loop of `uncompr.c`, on a stream whose check is spoiled, to answer
  "buffer error" whenever the room is short. Where the check is cut
  off, zlib uses all the input with output pending and the answer is
  "bad data". The trial caught it three times. It was a guess about
  zlib and not a rule of the text, and the trial now records what zlib
  does.
- **The review's five wrong decoders each fail the revised text,** as
  theorems. Fifteen wrong runs fail in all, eleven runs of zlib meet
  the obligations with the lives of their streams, and 61 results are
  audited and rest on no axiom.
- **What the review asked for and was not done.**
  - Reading notes for the manual's four entries.
  - A list of requests for memory and their answers. The frees are
    listed by piece; the requests are still one answer for
    `inflateInit2` and one for each call.
  - A proof of the bound of 1,032.
  - A loop for lengths that do not fit an `unsigned`.
  - That a loop as a program reaches a stop. It needs the function.
- **Limits.**
  - The revised text has not been reviewed, and the owner has read
    neither text. The three files are drafts and not accepted.
  - The review's proofs and its C checks are not in the repository. The
    proofs are about the first text, which was never committed. The
    assistant did not run the C checks.
  - Nothing is about zlib's C. That zlib's calls meet the obligations
    is on test.
  - One run of zlib that is written out, a stream given a byte at a
    time, is not proven to meet the obligations.
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** The trial and the program that writes the runs are built
  with the address and undefined-behaviour checkers.
- **Done without asking.** The draft design was brought into step with
  the revised text. The review's request to do so is among what the
  owner adopted.
- **No file of the specification, no proof outside the new spike and no
  claim changed.** The top `Makefile` names the new spike, and
  `.gitignore` the file its program writes.

## 2026-12-26

**The night, while the owner was away.** The owner's words on leaving:
"I am stepping away, and will return tomorrow around 8AM. Until then,
make progress as best you can on fvzlib, using a branch if needed to
commit changes I haven't had a chance to review yet." The work of the
night is on the branch `milestone-4-steps-2-3`. Nothing was pushed, and
`main` is as it was.

**Step 3: two calls of `inflate`.** It is
[spikes/twocalls](../../spikes/twocalls/README.md).

- **What was asked.** No proof had gone through a call of `inflate`
  that leaves mid-stream and a second call that takes it up. The design
  asked for one, on a stored block whose header is cut partway through
  its length or the length's complement, and allowed three days.
- **How it went.**
  - A contract for the four bytes of the length and its complement, cut
    anywhere, went through first, in about half an hour.
  - It was then widened to the header byte, so that the slice is the
    first five bytes of a stored block. That took longer than the first
    proof. There are two ways to the loop that pulls the bytes: the
    header was read by an earlier call, or it is read in this one. The
    proof states the round of that loop once, at its head, and the two
    ways are brought to it.
  - One night in all.
- **What is proven.**
  - `between`: what zlib's state holds between two calls, as a function
    of the bytes read so far. It names the mode, the last-block flag,
    the bit buffer, the bits held and the stored length. It does not
    name the buffer the bytes came from or how they were cut.
  - One contract for `inflate`, for every call of the slice. Before,
    the state is `between` of the bytes read. After, it is `between` of
    those and the bytes just given, the answer is `Z_OK`, and every
    byte given is counted as used.
  - Two callers in C, against that contract. `feed2` calls `inflate`
    twice from two buffers, and writes over the first buffer between
    the calls. `feed_each` calls it once for each byte, through one
    buffer of one byte.
- **The four things the design counted as success.**
  - The postcondition of the first call gives the precondition of the
    second: both are `between`, and the callers' proofs use nothing
    else.
  - The second call has buffers of its own: `feed2` has two, and
    spoils the first before the second call.
  - The state is carried and not rebuilt: the contract asks nothing
    about the buffer that the earlier bytes came from.
  - The counters are right after each call: they are in the contract.
- **Wrong versions: sixteen, all fail.** Four wrong callers fail in
  every build. Twelve wrong versions of `between` and of the contract
  fail when asked for, since each takes up to eleven minutes. Each is
  required to fail at a named place with a named error.
  - **The first run of them showed a weakness in the check, not in the
    proof.** Several failed later than the place of substance, or at
    the end of the proof. The proofs were made to stop where an
    entailment cannot be shown, and one version was changed.
- **zlib as it is built.** A program runs pristine zlib, with the
  address and undefined-behaviour checkers, on all sixteen ways of
  cutting the five bytes, for all 64 headers of a stored block, six
  lengths and five values of `flush`. After each call it compares
  zlib's fields with `between` and the contract: 92,160 calls, none
  differs. With a difference planted on purpose it fails.
- **The audit.** 27 results. The three proofs of contracts and one rule
  they use rest on the six allowed axioms. The other 23 rest on none.
- **Limits.**
  - Five bytes of one kind of block. No call writes output, so the
    window and its allocation are not reached.
  - Before the header no bits are held. After a compressed block a
    header may begin in the middle of a byte, and that is not covered.
  - `Z_FINISH` and `Z_TREES`, a length of 0, a length that does not
    agree with its complement, a byte past the five, and a call given
    no byte are left out.
  - `between` is not tied to a model, since the function of step 4 does
    not exist, and no call here is written as a call of the
    obligations.
  - The callers are proven function by function. There is no whole
    program and no statement about executions or about termination.
  - The program that runs zlib is a test, of one configuration: a zlib
    stream with the 32K window, at its first block.
  - **The predicate and the contract are the assistant's. No one has
    read them.**
- **What it costs.** The proof of the contract takes seven minutes
  alone and holds 7.5 GB. The spike is named among those that hold much
  memory, and adds about eleven minutes to the full check.
- **Done without asking.**
  - The proof is a spike in the tree and not a proof in scratch, which
    is what the design said. The full check builds it.
  - The slice is wider than the design's: the header byte is in it.
  - The design, the README and this record were brought into step.
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**
- **No file of the specification, no proof outside the new spike and no
  claim changed.** The top `Makefile` names the new spike, and
  `.gitignore` what its build makes.

**An exploration for step 4: taking up a short read.** It is
[spikes/shortread](../../spikes/shortread/README.md). It was written
while the proof of step 3 compiled and while the full check ran.

- **Why this.** With step 3 done, the next unclear thing in the design
  is the risk it names in step 4: Milestone 2 says nothing of a reader
  that answers "short", and a decoder called piece by piece has to go
  on from one. By the owner's rule of 2026-12-19 the least clear step
  comes first.
- **What is proven.**
  - Of any decoder that reads one item at a time: stopping at a short
    read and going on ends as one call with all the bits would, and two
    ways of cutting the same bits end the same.
  - Of the Milestone 2 readers put together an item at a time, for raw
    Deflate, under both readings: they are such a decoder, and on input
    cut into any pieces it ends as `inflate_as` answers for the input
    whole.
  - **The risk turned out smaller than the design said.** A reader that
    was short is run again from the start of its item. Nothing new is
    asked of the readers.
- **What is on test, against pristine zlib, call by call.**
  - With room for all the output: 1,854 inputs, 38,412 ways of cutting,
    439,784 calls. The decoder differs on 282 ways. All are on input
    that is no stream, and all are of two kinds: zlib reads two more
    bits before it refuses a repeat of a code length that has none
    before it, and zlib refuses a code with no end-of-block symbol as
    soon as the block's codes are read. With those two put in, no
    difference.
  - With room given call by call: 47,556 ways, 1,091,778 calls. A
    function that says four things of zlib agrees with it at every
    call, in the answer, the bytes used and the bytes written. With any
    one of three of them turned off it differs, on 14,163, 4,663 and
    365 ways.
  - **That function agreed with zlib the first time it was run.** The
    four things were written from reading `inflate.c`. So three were
    then made switches, to see that the trial could have told.
- **Two things are proven of the function with room.** Called on
  bytes in any pieces with any room: if a call says the stream has
  ended, the data written is what the Milestone 2 decoder gives, and
  none is left to write; and if the bytes are the start of a stream,
  what is written at any call is the start of that stream's data. Both
  hold with the switches set any way. Neither says that a stream is
  ever brought to its end.
- **Checks on the work.** Eight wrong versions of the proofs' files
  fail, each in a named proof. A planted difference is caught in each
  part of the trial. 51 results are audited and rest on no axiom. zlib
  is run with the address and undefined-behaviour checkers, and each
  call's input and room are in memory of exactly their size.
- **Limits.**
  - Raw Deflate, the 32K window, `Z_NO_FLUSH`, every allocation
    succeeding. No zlib header, check value or dictionary.
  - Of the function with room only those two things are proven. What
    is on test is wider than what is proven.
  - Two items are larger than zlib's, so the state is not zlib's C
    state.
  - The decoder written out as OCaml is trusted for the trial only.
  - The trial leaves out four inputs longer than 6,000 bytes. Given
    whole and once they were run, and agree.
  - **The decoder as written is over the design's limit of a minute:**
    six minutes and forty-four seconds on the fixed inputs given whole,
    seven seconds without the four longest.
  - Each build runs the trial on one input in four. The numbers above
    are of every input, run once this night beside the full check.
- **Three guesses of the assistant's were wrong,** and Rocq's kernel
  refused them: numbers of bits in three computed examples.
- **Done without asking.** The exploration was begun, and it is a spike
  in the tree. No text to be trusted is in it. The design's step 4 says
  what was found, and is not begun.
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** The differences from zlib are in which call refuses input
  that is no stream. None is about memory.

**The decoder made fast enough to run.** Added to
[spikes/shortread](../../spikes/shortread/README.md) the same night,
as `Fast.v`.

- **Why.** The design stops the work of step 4 if its function, written
  out, cannot be run on the fixed inputs within a minute. The decoder
  of the spike took six minutes and forty-four seconds. By the owner's
  rule of 2026-12-19 that was the next thing to settle.
- **What was found.** Two things make it slow, each by the square of
  the length.
  - The Milestone 2 reader of a number, `read_number`, counts all the
    bits that are left each time it reads.
  - The data is a list with its newest byte last.
- **The assistant had said it was the data.** That was written into the
  spike's README before it was measured. With the data changed alone
  the time fell from 404 seconds to 265. With the reader changed as
  well it fell to 5.
- **What is proven.** A call of the fast decoder gives exactly what a
  call of the decoder of `Timing.v` gives, state for state, kept the
  fast way. No axiom.
- **What is on test.** The fast decoder gives zlib's answer on every
  way of cutting of part one of the trial, and on all 1,858 inputs
  given whole, the four longest among them, in six seconds. Each build
  now runs that and fails if it takes more than a minute.
- **Three more wrong versions fail,** eleven in all, and 57 results are
  audited.
- **Limits.** There is no fast function with room. The head of a
  dynamic block is still read by the Milestone 2 readers. The times are
  of one machine, once, with the full check building beside.
- **No file of the specification changed.** `read_number` is as it was.
  Whether the Milestone 2 decoder itself should read a number another
  way is the owner's to say, and is not proposed here.

**The function with room: that it comes to the end, and a fast form.**
Added to [spikes/shortread](../../spikes/shortread/README.md) the same
night, as `RoomProgress.v`, `RoomPieces.v` and `FastRoom.v`.

- **Why.** Of the function with room, that it ever brings a stream to
  its end was on test only: a function that always answered "full" met
  what was proven. And the design's minute was met only by a decoder
  that takes no room. By the owner's rule of 2026-12-19 those were the
  next things to settle.
- **What is proven of the end.** Bytes that the Milestone 2 decoder
  decodes, given whole or in pieces by a caller's loop that is written
  down as a function, with room for at least a byte at every call. The
  loop ends with a call that says the stream has ended, within as many
  calls as there are pieces and bytes of data, and the data written is
  exactly the stream's. It holds with the three switches set any way.
- **What is proven of a refusal.** Any calls from the start, with any
  pieces and any room: if the bytes given are the start of a stream of
  Milestone 2, no call refuses. So a refusal comes only on input that
  is the start of no stream. When it comes is not proven.
- **The loop:** after a call that used up its room it calls again with
  new room and no new input; after a call that wants input it gives
  the next piece. It is not the design's loop word for word: here the
  function keeps the bits it has not used.
- **Two facts were needed that were not written before.**
  - Items that the Milestone 2 readers read to the end of a stream,
    the reader with zlib's timing reads too. It rests on this: a block
    whose literal and length code has no code for the end of the block
    never ends.
  - The reader with zlib's timing keeps its answer when more whole
    bytes come, as the readers of Milestone 2 do.
- **What is proven of the fast form.** A call of the fast function
  with room gives exactly what a call of the function of `Room.v`
  gives, kept the fast way.
- **What is on test.** The fast function with room gives zlib's answer
  on every way of cutting and of giving room of part two of the trial,
  47,556 ways when run on every input, and on all 1,858 inputs given
  whole with 4,096 bytes of room at a call, in about six seconds. Each
  build runs that and fails if it takes more than a minute.
- **The assistant had expected the proof of the end to be the hard
  one.** All three files compiled as first written.
- **Eight more wrong versions fail,** nineteen in all, and 82 results
  are audited.
- **Limits.**
  - Not proven: that input which is no stream is refused, what a call
    uses, and that a stream is ended by calls given no room.
  - The loop is the one written there. A loop that gives a new piece
    before the function wants it is another.
  - The fast function with room counts the bits it holds at each call.
    A long input given whole, with little room at a call, is still
    slow, and is not timed.
  - No one has read it.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**The morning: the collaborator's review of the branch.** The assistant
reported the night's work and asked: "Shall I merge the branch
milestone-4-steps-2-3 into local main, without pushing?" The owner
answered: "Review first". The owner then gave the collaborator's
review, with the words: "Here are some review notes on the branch from
our collaborator". It is
[docs/reviews/milestone-4-branch-review.md](../reviews/milestone-4-branch-review.md),
and what was done with each finding is in
[the response](../reviews/milestone-4-branch-review-response.md).

- **What the review recommends:** changes before the branch is merged,
  then keeping all three spikes on `main` and going on with step 4. It
  would accept step 3, as a result about input.
- **The owner had not yet said that its recommendations were the
  owner's decisions.** The assistant took the owner's words as leave to
  check the findings and correct its own work on the branch. Nothing
  was merged or pushed. The owner's decision came later in the morning,
  and is the next entry.
- **Every finding stands.** The assistant ran the review's script here,
  with and without the checkers. Its ten results in Rocq are closed,
  its C checks pass on pristine zlib 1.4, and each run it describes
  came out as it says.
- **The obligations: one gap closed.** A header that names a
  dictionary, given in pieces, could be refused for good by a decoder
  that met every obligation. Obligation 20 is new: with part of a
  header in hand, a call uses all it was given, writes nothing, asks
  for no memory, and returns `Z_OK` or `Z_BUF_ERROR`.
  - The review's run now fails, by 20.
  - `dictionary_in_pieces` is proven from the obligations: however the
    six bytes are cut, the call that has the sixth returns
    `Z_NEED_DICT` with the identifier.
  - Three runs of zlib with a header in pieces are proven to meet the
    text. Fourteen runs in all.
  - It was on test since 2026-12-25, as law 43 of the trial, and not in
    the text. The first review's third check had asked it.
- **The obligations: one gap left open at that point, and written
  down.** A whole
  wrong check, with room for exactly the data, may be answered "buffer
  error", where zlib answers "bad data". The review's two runs are
  kept in `StillAdmitted.v`. To require what zlib does is a new
  obligation about `inflate`, and it is put to the owner.
- **An open point is settled.** With less room than the data, what
  `uncompress2` answers follows from the text. The collaborator proved
  it. The proof is kept as `ShortRoom.v`. The assistant had put this to
  the owner as open and recommended leaving it to the function.
- **The short-read decoder: a third timing.** Raw `05 00 00 00` begins
  a block whose code for the code lengths has no code in it. The
  readers of Milestone 2 refuse there. zlib reads on a bit at a time
  and refuses at the 36th byte.
  - It is put into `Timing.v`, and the proofs after it are re-done.
  - A computed example fixes the byte, and a wrong version that
    refuses a bit sooner fails. Twenty wrong versions in all.
  - Five inputs from the review are kept in every trial. Without the
    third timing the decoder differs on 80 ways of cutting them.
  - **The assistant had reported that the decoder "differs on none".**
    That was so of the trial's inputs, none of which has such a code.
    The review of the Milestone 2 specification had recorded such a
    code the day before, and the assistant did not carry it over.
- **The trials: what they claimed and did not do.**
  - **zlib was not built with the checkers.** The record above says of
    two trials that pristine zlib was run "with the address and
    undefined-behaviour checkers". Only the programs that call zlib
    were built with them. Now each of the three spikes builds pristine
    zlib itself with both, from the source unchanged, and stops if
    zlib's object files do not hold both. All three trials were run
    again on that zlib. Nothing broke and nothing differed.
  - **The bytes used by a call that refuses are not compared.** The
    short-read spike had said the bytes used agree at every call.
  - The planted comparison of the two-call spike counted any failure
    as a catch. It now requires the planted difference and nothing
    else.
- **Three callers.** The loop that is proven about, the caller the
  trial runs and the caller of obligation 14 make different calls. They
  are named, and a run that tells two apart is computed and kept. The
  claim that the first half of obligation 14 was proven of a function
  is withdrawn.
- **A fault of the shape for step 4.** The function's state keeps whole
  bytes that a call did not take. zlib leaves them with the caller.
  `Room.v` is not changed. The review's proposal for step 4 is put to
  the owner.
- **Step 3: a second room for output.** Both calls of `feed2` had the
  same room for output, so "the second call has buffers of its own"
  was so of the input only. `feed2` now gives the second call a second
  room. The proof went through at the first attempt, and a wrong caller
  that names the first room fails. Seventeen wrong versions in all.
  With nothing written in the slice, it shows only that the state keeps
  nothing of the first room.
- **What was run, on the spikes as they then stood, outside the
  tree.**
  - The obligations spike: 76 results, each on no axiom. 8,819,113
    checks against zlib, none broken.
  - The two-call spike: the contract proven again, five wrong callers
    fail, 27 results as before, and 92,160 calls of zlib, none differs.
    The twelve wrong versions of the contract were not run again: the
    contract and the state are not changed.
  - The short-read spike: 87 results, each on no axiom. On every
    input: 439,784 calls with room for everything and 1,091,778 with
    room given call by call, and the decoder differs from zlib on
    none, as before.
- **Six things the assistant had said that were not so** are listed in
  the response.
- **Done without asking.** The three spikes were changed, obligation 20
  was added to a draft of trusted text, and the collaborator's proofs
  were brought into the spikes with their heads rewritten.
- **No file of the specification changed,** and no proof outside the
  three spikes.
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found,** now with zlib itself built with the checkers.

**Later that morning: the owner's decision, and obligation 21.** The
assistant reported what it had done with the review and asked: "Do you
adopt the collaborator's recommendations in the branch review as your
decisions?" The owner answered: "Yes, adopt them".

- **What that decides,** as the design now records:
  - changes before the branch is merged, and then the three spikes are
    kept as spikes;
  - a whole wrong check, with room for the data, is bad data, with all
    the data written and the input used to the fourth byte of the check
    and no further;
  - the function of step 4 keeps only bits of bytes already taken, a
    call answers how many bytes it took, and the caller keeps the rest;
  - step 3 is accepted as a result about input, and exit criterion 2 is
    met;
  - step 4 goes on with exit criterion 1 open.
- **The full check that was running was stopped,** by the assistant,
  two minutes in: the decision meant another change to the tree. It
  had got as far as the differential test, which was then run again by
  itself to put back what it makes.
- **The rule was tried against zlib before it was written,** by the
  owner's rule of 2026-12-25. It is law 47 of the trial. Each stream
  that ends is given a whole wrong check in two ways and cut 12 times:
  six with room in pieces, three with room for exactly what is left of
  the data at each call, and three with a byte more, over the three
  flush values. At each of the 4,872 calls that had the wrong check in
  hand and room for the rest of the data, zlib returned `Z_DATA_ERROR`
  with all the data written and the check used and no more.
- **Obligation 21** says that of a call that was not refused memory.
  The second relation for `uncompress2` has a clause to match.
  - The review's two runs now fail, by 21, and `uncompress2` may not
    answer "buffer error" of either source.
  - `run_wrong_check`: the loop of `uncompr.c`, over calls that meet
    the obligations, gives the new clause. So `calls_strong` holds of
    the stronger relation, as the review asked.
  - Three more runs of zlib, with a wrong check and room for exactly
    the data, are written out and proven to meet the text. Seventeen
    in all, and eighteen wrong runs.
- **A narrower gap is known and kept.** With the check cut short, and
  room for exactly the data, a decoder may still stop before the bytes
  of the check and answer "buffer error", where zlib uses all the input
  and answers "bad data". The review said to treat a check that is cut
  short apart. The run is kept as `StillAdmitted.v`, and the point is
  put to the owner.
- **What was run, outside the tree:** the obligations spike whole, with
  21: 86 results, each on no axiom, and 8,990,769 checks against zlib
  built with the checkers, none broken.
- **Limits.**
  - Obligation 21 and the new clause have not been reviewed.
  - 21 is asked only of a call that was not refused memory. zlib asks
    for none at such a call. That is on test and not in the text.
  - The two-call spike and the short-read spike are as the first entry
    of the day left them.
- **Done without asking:** the run that is still let by was written and
  kept; and the response to the review was changed to say what was
  decided.
- **No file of the specification changed,** and no proof outside the
  three spikes.
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Midday: the full check, and the branch merged.** The owner's words:
"When this check succeeds, or you get a successful follow-up branch, go
ahead and merge the branch. Then, work autonomously until 6pm,
continuing progress on fvzlib."

- **`make full` passed** on the tree with the changes made on the
  review and obligation 21: all 32 spikes, in 120 minutes, the tree the
  same before and after.
- **The changes were committed on `milestone-4-steps-2-3`, and the
  branch was merged into `main`,** with nothing to reconcile. It was
  not pushed: the owner's word was for the merge.
- **What follows was done on a new branch, `milestone-4-step-4`,** as
  the owner had said of work not yet seen.

**The afternoon: the function in the decided shape.** It is added to
[spikes/shortread](../../spikes/shortread/README.md): `Call.v` and
`CallEnd.v`.

- **Why this.** The owner decided that morning what shape the function
  of step 4 takes: the state keeps only bits of bytes already taken, a
  call answers how many bytes it took, and the caller keeps the rest.
  Nothing had that shape yet, and what a refusing call takes had never
  been compared with zlib.
- **How it is built.** Over the function with room, which is not
  changed. A call that wants input takes all it was given. One that
  stops for want of room, or at the end, takes the bytes of which some
  bit was used. One that refuses takes the bytes before the refused
  item and the fewest after them on which the item is refused: zlib
  reads a byte only when it needs one.
- **On test, against zlib built with the checkers, at every call:**
  1,535,995 calls on the inputs of the spike's trial, 12,202 of them
  refusing, in pieces and with room. No difference in the answer, the
  bytes written or the bytes taken. A version whose refusing call takes
  only the bytes before its item differs on 11,049 ways.
- **Proven:** where a call does not refuse, the bits it keeps, with the
  bits of the bytes it left, are the bits the function with room kept;
  so a caller who gives the bytes left again goes on as that function
  goes on. That needed one new fact of the function with room: the bits
  it leaves are an end of the bits it was given.
- **Limits.** What a refusing call takes is on test only. That fewer
  than eight bits are kept after a stop for want of room is checked at
  every call and not proven. The bits kept are not the bits zlib's C
  keeps: the tie the owner's decision asks for is not written.

**The afternoon: the zlib stream around it.** `ZCall.v`, `ZCallOne.v`
and `ztrial.py` of the same spike. The design lists the zlib wrapper
as not done in step 4.

- **What it is.** The header, a dictionary's identifier, the data and
  the check value, in the same shape. A call takes the bytes of a
  header or of a check value as it gets them, refuses a header when it
  has both bytes and a check value when it has all four, and asks for
  a dictionary when it has the identifier. Setting one is not in it.
- **On test, at every call:** 1,555,519 calls of zlib over 291,040
  ways. The 1,127 zlib streams of the differential test in up to
  six forms, 6,287 in all: itself, a wrong check value, a check value
  cut short, a header that asks for a dictionary, a header that is
  refused, and a byte changed in the middle. Each cut in pieces, at the
  header and at the check value among other places, and a share given
  room call by call. And every header of two bytes, whole and cut in
  two. 13,280 calls ended a stream, 180,839 refused and 23,218
  asked for a dictionary. **No difference** in the answer, the bytes
  taken or the data.
- **Proven, for a stream given whole:** if the first call says the
  stream has ended, it took no more than it was given, and the bytes it
  took and the data written are in `zlib_1_4_stream` of the trusted
  text. It is proven of the function the trial runs, on no axiom.
- **Proven under conditions, for a stream in pieces:** the same, if the
  function for the data is right about the bytes of a Deflate stream
  from call to call. The three conditions are written in `ZCall.v` and
  are not shown of the function.
- **What stands in the way is one fact that Milestone 2 does not
  state:** a reader that says "short" has used all the bits it was
  given. Milestone 2 proves that "ok" and "bad" are kept when more
  bits come, and says nothing of "short". With that fact the bits kept
  between calls hold no whole byte the stream does not use, and the
  bytes taken are exact. It is as large as the proof that "ok" is kept:
  one lemma for each reader.
- **One thing went as expected and is worth saying:** the proof for a
  stream given whole needed nothing new of the readers. Every fact it
  uses was proven by the night before.
- **Checks on the work.** Twenty-eight wrong versions fail, each in a named
  proof: three are of the wrapper. 130 results are audited, each on no
  axiom. A planted difference is caught, and the version whose refusing
  call takes too little is told apart through the wrapper, on
  12,267 ways.
- **Limits.**
  - Nothing is proven of a refusal: that the function refuses only what
    is no zlib stream, or when.
  - The 32K window and `Z_NO_FLUSH` only. No dictionary is set. Calls
    after the end, a refusal or a request are in the function and not
    in the trial.
  - zlib's counters, its check field and its messages are not compared.
  - Nothing is about zlib's C.
  - The spike's build now takes about 14 minutes, from about
    six and a half.

**The afternoon: a rule for a check value that is cut short, tried.**
The point is the owner's, and nothing is decided.

- **The rule:** a call that has the rest of the Deflate data in hand,
  and room for it, writes all the data and uses every byte of the check
  value it is given.
- **It holds of zlib** at each of the 24,208 calls it speaks of: each
  stream that ends, with its check value wrong or cut short at none to
  three bytes, cut 12 times, with room in pieces, room for exactly the
  data and a byte more, over the three flush values.
- **It is law 48 of the trial of
  [spikes/streamobligations](../../spikes/streamobligations/README.md),**
  marked as tried only. It is not in the text of the obligations. The
  trial now makes 9,014,977 checks, none broken.
- **It would shut out the run of `StillAdmitted.v`.** The assistant
  recommends it, with a clause to match for `uncompress2`.

**For all three:**

- **Done without asking:** the new branch; the function in the decided
  shape, the wrapper and their proofs and trials, all in a spike; and
  law 48 in the trial.
- **No file of the specification changed,** and no proof outside the
  two spikes.
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Later in the afternoon: a stream given in pieces, a refusal, and
that a stream comes to its end.** `Needs.v`, `CallTook.v`,
`CallRefuse.v`, `CallEnds.v`, `CallGives.v` and `CallAny.v` of the same
spike.

- **What was missing is proven.** A reader that says "short" needs
  more bits than it was given: if it reads an item when more bits come
  after, the item uses all the bits there were and at least one of the
  new ones. It is proven of the readers of a number, a symbol and the
  extra bits of a length or distance, of an item of `Items.v`, and of
  the item with zlib's timing.
- **It was smaller than the assistant had said.** The entry before
  this one puts it at a lemma for each reader, as large as the proof
  that "ok" is kept. The head of a dynamic block is the largest reader,
  and it needed none: Milestone 2 already has that a head, once read,
  is read the same whatever follows the bits it used. For zlib's
  timing one lemma was new: where Milestone 2's reader of the code
  lengths reads them, the one with zlib's timing does not say "short".
- **The three conditions of `ZCall.v` are proven of the function of
  `Call.v`.** So, from the start, with whatever bytes and room the
  caller gives at each call: when a call says the zlib stream has
  ended, the bytes taken in all and the data written are in
  `zlib_1_4_stream` of the trusted text. It is proven of the function
  the trial runs, on no axiom.
- **What is kept between calls,** proven: fewer than eight bits, or
  the bits of an item that is not whole.
- **A refusal is proven sound.** When a call refuses, no zlib stream
  starts with the bytes taken in all: whatever bytes come after, the
  whole is not in `zlib_1_4_stream`. It is of the header, of the check
  value, and of the Deflate data. A copy from too far back is refused
  only when there is room, and calls may pass in between: the bytes
  taken by the first of them already start no stream. The design's
  decision 7 has this as: an error is never reported of the beginning
  of a stream. It keeps that apart from when an error is reported.
- **A request for a dictionary names one.** When the calls ask for a
  dictionary, the bytes taken and the identifier asked for are in
  `names_dictionary` of the trusted text. So each of the three answers
  that are for good, the end, a refusal and a request, is proven right
  about the bytes taken, for any calls.
- **What was there before of a refusal.** `stream_start_not_refused`
  says it of the function underneath, and of the bytes given. The new
  theorem is of the decided shape with the zlib stream around it, and
  of the bytes taken.
- **A zlib stream given whole comes to its end, in the decided
  shape.** A caller's loop is written down: it gives the bytes it has,
  with room for at least a byte, and after a call that stops for want
  of room gives the bytes that call did not take. For a stream in
  `zlib_1_4_stream` with any bytes after it, the loop ends with a call
  that says the stream has ended, within one call more than the data
  has bytes. The data written is the stream's, and the bytes left with
  the caller are exactly the bytes after the stream.
- **The same for a caller that gives part of what it has,** in
  `CallGives.v`: at every call at least one of the bytes it has, and
  room for at least one byte. For a stream of `N` bytes with `M` bytes
  of data the loop ends within `N + M + 1` calls. Every call that does
  not end the stream takes a byte or writes one. **No byte past the end
  of the stream is taken:** that is `took_within`, and it stands on the
  fact of `Needs.v`.
- **How that stands to obligation 14.** It is the obligation's first
  half, of a function, with the obligation's bound. The design says of
  that half that it "needs the function" and is part of step 6. The
  caller is the obligation's: it keeps the input a call did not use and
  gives it again first, and gives some input and room for at least a
  byte at every call. It is written down as a function over the
  function of step 4, which has one window and `Z_NO_FLUSH`. It goes
  on after a call that stops for want of room or of input, where the
  obligation's caller goes on after `Z_OK`: that these are the same
  calls is not proven.
- **For any input the calls are bounded,** in `CallAny.v`. One call,
  of any bytes, from any place, given room for a byte: if it stops for
  want of room it has written at least a byte, and if it wants input it
  has taken every byte it was given. The function with room stops for
  want of room only with none left. So the calls of a loop are at most
  the bytes taken, and the bytes written, and one. The loop goes on
  after a call that stops for want of room, and after one that wants
  input while the caller has a byte left.
- **That is like the obligation's second half, and not it word for
  word.** After a call that wanted input and took the caller's last
  byte, the design's caller calls once more with nothing, and stops
  when that call can do nothing. The loop here stops a call sooner.
- **The design's caller, word for word, was added after,** in the same
  file. It stops at any return but `Z_OK`, and by the design's
  obligation 9 that is a call that goes on and has taken a byte or
  written one. For any bytes its calls are at most the bytes taken,
  and the bytes written, and one: the obligation's second half, of a
  function. The bound follows from the caller's rule of stopping.
  What says something of the function is that, given a byte and room
  for a byte, no call that goes on does nothing. So the caller stops
  for nothing done only when it has nothing left to give. That the
  rule is zlib's `Z_OK` is on test, not proven.
- **That there are such calls** is run by Rocq's kernel: the stream of
  the letter "a" in two calls, the same with a wrong check value, a
  header that is no header, and a header that names a dictionary. Six
  runs of the loops are computed too. Twenty-one letters in six calls
  given whole, and in seven given three bytes at a time, with the two
  bytes after the stream left. And three of input that is no stream: a
  block of a kind there is none of, a stream cut short, and a wrong
  check value with a byte after it, which is left with the caller.
  The stream cut short is run by the design's caller as well: one call
  more, which can do nothing.
- **Checks on the work.** Twenty more wrong versions fail, forty-eight
  in all. 217 results are audited, each on no axiom.
- **Limits.**
  - When the calls refuse is not proven: that bytes which start no
    stream are refused, or at which call. A function that never
    refused would meet the theorem.
  - That a refusing call takes what zlib takes is on test only.
  - The end is proven to come where every call is given a byte and
    room for a byte. Nothing is proven of a call made with nothing to
    give while the caller has a byte, or of a call given no room.
  - The loops' calls are not tested against zlib one for one. What is
    on test is each call of the function, by the trial's caller.
  - The fact about "short" is proven in the spike, over Milestone 2's
    readers. No file of Milestone 2 is changed. It belongs with them
    when step 4 is built in the main line.
  - Nothing is about zlib's C.
- **Done without asking:** the six proof files, in the spike.
- **No file of the specification changed,** and no proof outside the
  spike.
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**The evening: the collaborator's review of the branch with step 4.**
The owner gave it with the words "Take a look at this review of the
milestone-4-step-4 and let me know what you think". It is
[kept](../reviews/milestone-4-step-4-review.md), with
[what was done](../reviews/milestone-4-step-4-review-response.md).

- **What it found.** It recommends changes before the branch merges.
  - **The function refuses a byte and a call before zlib** on a block
    in which no distance has a code. zlib needs one bit of the
    distance first. Twelve bytes show it, and the trial had nothing
    like them.
  - **The trial of the wrapper said more than it did.** Of its 1,127
    inputs zlib ends 202. A changed last byte is a wrong check value
    on at most 112. Each build tried none of the 32 headers that zlib
    takes.
  - **The check of a stream's end was slow when written out.**
  - **The two halves of obligation 14 were of two callers,** with the
    collaborator's proof of the first half for the design's caller,
    and a proof that a call always answers.
  - **A rule for a check value cut short,** for the owner.
- **The assistant ran the review's scripts** against the zlib built
  with the checkers. Each finding came out as the review says, and its
  five files of proofs compile on no axiom. It told the owner so, and
  asked: "Shall I make the review's changes on the branch
  milestone-4-step-4, without merging or pushing?" The owner answered:
  "Yes, make them".
- **The fourth timing is put in.** `distance_z`, in `Timing.v`, used
  by the reader with zlib's timing and by the fast one. Six proofs
  after it were re-done. Runs by Rocq's kernel show the function now
  waits at twelve bytes and refuses at thirteen, and the same behind a
  header at fourteen and fifteen. The cases are kept in both trials.
- **Every place where zlib reads was gone through, once,** against the
  reader: a table in the spike. Two fuzzes were run in scratch against
  the mended function: 60,000 streams made by zlib and spoiled,
  4,205,365 calls, and 35,000 blocks written bit by bit with
  codes of every shape, 6,618,576 calls. No difference from zlib.
  The second finds the fourth timing in the function as it was. **That
  is reading and test, and does not show there is no fifth.**
- **The trial of the wrapper is mended.** The check value is changed
  and cut where zlib finds the end of a stream, on every such input in
  every build. Every header of two bytes is tried in every build, with
  a body and bare. What zlib answers is counted and required. The
  identifier of a dictionary is compared. On every input:
  1,766,482 calls, 313,569 of them refusing, and no difference.
- **The check of the end is made fast,** and every input is given
  whole and timed in every build: 3.7 seconds for 1,128, where
  the design allows 60.
- **The collaborator's two proofs are in the spike,** `OneCaller.v`
  and `TotalCalls.v`. Both halves of obligation 14 are now of the
  design's caller. A bound is not that a loop ends, and a run kept in
  `CallAny.v` shows two lists of calls that the caller does not tell
  apart.
- **The rule for a check value cut short was tried, in scratch, and
  holds of zlib** at 19,336 calls. It is not put into the obligations
  or into the tree's trial: that is the owner's to decide.
- **Checks on the work.** 51 wrong versions fail. 239 results
  are audited, each on no axiom. The spike's own build and the mainline
  check pass on the tree as changed.
- **What the assistant had said that was not so.**
  - That a refusing call takes "what zlib does": it was so on the
    trial's inputs.
  - That the trial's inputs are "the 1,127 zlib streams", and that a
    changed last byte is "a wrong check value".
  - That a reader that says "short" needs more bits, without the
    premise that it reads an item when more come.
  - That the wrapper and its check were not met, in a stale list.
- **Done without asking:** the table of zlib's reads and the two
  fuzzes; trying the rule in scratch; every header in every build, not
  only the 66 the review asked for.
- **Not done:** the rule is not in the obligations. The review's file
  about `uncompress2` is not brought in. The full check was not run:
  no other spike reads this one.
- **Nothing was merged or pushed** while this was done.
- **No file of the specification changed,** and no proof outside the
  spike.
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found,** in the trials or in the fuzzes. The fourth timing is a
  difference in the function, not a fault of zlib's.
- **The owner had the changes committed on the branch, and then the
  branch merged into `main`.** Asked "Shall I merge the branch
  milestone-4-step-4 into local main, without pushing?", the owner
  answered: "Yes, merge". There was nothing to reconcile: `main` had
  not moved. It was not pushed: the owner's word was for the merge.

**The owner had `main` pushed.** Asked "Shall I commit the two edits
that record the merge on local main, and push main to the remote?", the
owner answered: "Yes, commit and push". The mainline check on the
remote passed.

**Later that evening: the four open points, put to the collaborator.**
The owner asked: "Write a quick guide so that I can have our
collaborator comment on the open questions you just mentioned." The
assistant wrote one in scratch. It asked whether the rule for a check
that is cut short goes into the obligations, whether obligations 20
and 21 and the two-call contract are ready for the owner's reading,
and whether the design is fixed.

- **The review came the same evening.** The owner's words: "Here's the
  response. Let me know what you think." It is
  [kept](../reviews/milestone-4-open-questions-review.md), with
  [what was done](../reviews/milestone-4-open-questions-review-response.md).
- **The assistant ran the review's script here.** Its six results in
  Rocq are closed, and its runs against zlib built with the checkers
  came out as it says.
- **The review found one more gap in the obligations.** A plain
  header, with room for nothing, could be left unread by a decoder
  that met every obligation. `uncompress2` would then answer "buffer
  error" with nothing used, where zlib answers "bad data" with two
  used.
- **The owner's decision.** Asked "Do you adopt the collaborator's
  four recommendations as your decisions?", the owner answered: "Yes.
  Adopt the collaborator's opinions as my own."
  - The rule for a check that is cut short goes into the obligations,
    with its return value, and what follows from it into the second
    relation.
  - Obligations 20 and 21 stand as written, and a rule is added that a
    header in hand is taken.
  - The two-call contract is accepted for its slice. Exit criterion 2
    stays met.
  - The design is fixed after a short revision of five edits. Step 4
    goes on meanwhile.
  - When memory is asked for stays with the function.
- **Obligation 22, a check that is cut short is waited for,** and
  **obligation 23, a header is taken when it is in hand,** are in the
  spike's text, with a new clause of the second relation. Each was
  tried against zlib before it was written: 19,336 calls for 22, and
  40,848 for 23 with each of the 32 plain headers given alone.
- **Proven from them:** the loop of `uncompr.c` gives "bad data", all
  the data and all the source used, for a check that is cut short with
  room for the data; and "bad data" with two bytes used for a plain
  header alone. The second is the collaborator's proof.
- **The run that was kept as let by now fails,** and so does the
  review's. Three more runs of zlib are proven to meet the text.
- **The assistant found one more gap after the review, and it is
  kept.** A decoder may take the header and stop at the next byte when
  there is no room: `78 9c 03` and a destination of no bytes. A run
  with a proof that the text takes it is in the spike.
- **A wider rule was tried, in scratch only, and holds of zlib:** a
  call that returns `Z_OK` or `Z_BUF_ERROR` with input left has not
  written all the data of a stream that begins with what it has in
  hand. 49,238 calls on zlib streams and 27,996 on raw ones. It is not in
  the text. Whether it goes there is the owner's to decide.
- **The design has the review's five edits.** The loop's assumptions;
  exit criteria that can be checked; evidence that a loop ends; the
  scope of windows and dictionaries; history apart from what stands.
  The assistant does not call the design fixed: nobody has read the
  edits.
- **The two-call spike's README says the review's three
  qualifications,** and the head of its `Makefile` says five wrong
  callers, where it said four.
- **Checks on the work.** The obligations spike builds in under a minute:
  99 results audited, each on no axiom, twenty wrong runs fail, and
  9,078,137 checks against zlib built with the checkers, none broken. The
  two-call spike's own build and the mainline check pass on the tree
  as changed.
- **What the assistant had said that was not so.**
  - That the rule for a check cut short had been tried with the return
    value obligation 9 chooses: the scratch test was looser.
  - That the end of the data in the trial is found by a raw decoding,
    in the head of `trials.c`.
  - That three laws of the trial were zlib's alone: two.
  - That the two-call spike checks four wrong callers.
  - That `Uncompress2.v` had 49 lines that are not comment: 56.
  - That no proof had gone through two calls, and that step 4 was not
    begun, in passages of the design left from before.
  - That the remote check on the last push was running long: it had
    passed.
- **Done without asking:** a new file for the review's theorem; where
  22 and 23 stand in the text; three more runs of zlib and two more
  wrong runs; the wider rule tried in scratch; the wording of the five
  edits.
- **Not done:** the wider rule is not in the text. The second
  relation, taken apart from the calls, has no clause for a header
  alone. The twelve slow wrong versions of the two-call contract and
  the full check were not run.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** Each gap is in the draft text, not in zlib.

**The night: the collaborator's review of the owner's decisions, and
obligation 24.** The owner gave the collaborator's answers to the four
things that were open: "Here are some responses from our
collaborator:". [The review](../reviews/milestone-4-decisions-review.md),
and [what was done with it](../reviews/milestone-4-decisions-review-response.md).
The assistant ran the review's script, which came out as it says, and
asked: "Do you adopt the collaborator's four recommendations as your
decisions?" The owner answered: "Yes, adopt them".

- **The four decisions.**
  - The design is fixed, and step 4 goes on. "The same place" of step
    5 is said more exactly.
  - A rule stronger than the one the assistant had tried goes into the
    obligations, to be tried in the spike first: 24.
  - The second relation, taken apart from the calls, has a clause for
    a short source.
  - Obligations 20 to 23 are accepted as written, within their stated
    scope. The text as a whole stays a draft, exit criterion 1 stays
    open, and 2 stays met.
- **What the review found.** The assistant's wider rule let two more
  wrong runs by, both with room for nothing: a stop at the header of
  the whole stream of `aa`, and a stop in the middle of the lengths of
  a stored block. It judged a call by all it was offered, and the
  caller may change what a call did not use.
- **Obligation 24.** A call that returns `Z_OK` or `Z_BUF_ERROR` with
  input left has settled the next byte of the data: one byte is next in
  every stream that begins with the bytes used, or in every such stream
  the byte that follows them is next. It is in `never_done`, beside 17,
  as the review worded it.
- **Proven with it.**
  - The three early stops are runs that fail.
  - Four runs of zlib that leave input unread, or come close to it, are
    written out from zlib and proven to meet the text. Every run kept
    before still does: none goes on with input left.
  - The simpler rule, and what it gives of `uncompress2`: with "buffer
    error", every stream that begins with the bytes used has more data
    than the room. The review's proofs, restated.
- **Two of those runs need a fact about every stream that begins with
  given bytes.** The obligations spike has no decoder. The short-read
  spike's function is proven to write only the start of the data of
  such a stream, so the two facts are proven there, in `Settles.v`, by
  running the function in Rocq's kernel. **The short-read spike now
  reads the obligations spike,** which is new.
- **The clause for a short source.** A source of two bytes or fewer,
  or of fewer than six that begin with a header that names a
  dictionary, is "bad data" with all of it used and nothing written.
  The review's proof that the loop of `uncompr.c` gives it is in the
  spike. The answer of a header alone that the relation took before is
  now refused.
- **The review's pair, kept as two runs with proofs.** Nine bytes of
  the stream of `aa` with `Z_NO_FLUSH` and with `Z_FINISH`, and then
  the last byte. The same bytes used and written, and `inflateEnd`
  gives back two pieces in one and one in the other.
- **Tried against zlib.**
  - A short source, through `uncompress2`: 275,715 checks.
  - 24 cannot be run as it is written. A stand-in was: at each call
    that went on with input left, 105,291 on zlib streams and
    78,308 on raw ones, there was no room left, and zlib had a
    byte in hand, or no stream began there, or the next byte of input
    came out as it was given. The byte in hand was the next byte of
    the data all 77,417 and 60,953 times.
  - Two wrong versions of that check, in scratch, both break.
- **The design is brought into step:** its head, the obligations, the
  second relation, steps 2, 5 and 6, exit criteria 1 and 5, the
  decisions and the open points.
- **Checks on the work.** The obligations spike: 123 results audited,
  each on no axiom; twenty-three wrong runs fail; 9,675,821 checks
  against zlib built with the checkers, none broken. The short-read
  spike, which builds the other first: 248 results audited, each
  on no axiom, and fifty-three wrong versions fail. The mainline
  check passes on the tree as changed.
- **What the assistant had said that was not so.**
  - That the wider rule would close the gaps of 22 and 23 as well as
    the one then known: it let two more by.
  - That its scratch test was of every call that stopped with input
    left: the review counted more.
  - That proving a run of zlib meets 24 would be the hard part: it
    took one short file, with the short-read spike's theorem.
  - In the main README, the short-read spike's counts of wrong
    versions and audited results were those of before the review of
    the branch with step 4.
- **Done without asking:** the dependency of one spike on the other;
  two runs proven from a premise; laws J and K of the trial, which
  draw from a random sequence of their own so that the laws before
  them count as before, 9,078,137; `StillAdmitted.v` rewritten; the
  wording of the design's edits.
- **Not done.**
  - That every call of the function of step 4 meets 24. It is step
    6's, and how hard it is is not known.
  - A clause of the relation that stands alone for a byte of a block
    with no room: it still takes "buffer error" with two bytes used of
    `78 9c 03`. The assistant recommends one, and nobody has asked for
    it.
  - No review has seen 24 or the clause for a short source as they
    stand in the text.
  - The full check, and the twelve slow wrong versions of the two-call
    contract.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** Each gap is in the draft text, not in zlib.
- **Committed to `main`, and not pushed.** While the work was being
  done the owner wrote: "When you are done, merge to main if everything
  is ready. I will be away until 8:00AM. Proceed independently until
  then, furthering the work on fvzlib. Work in a branch if there are
  pending issues that need my decisions." The builds of the two spikes
  and the mainline check passed on the tree with the sources, which
  hashed the same before and after. What follows that night is on a
  branch.

## 2026-12-27

**After midnight, on a branch: obligation 24, of the function.** The
owner was away until 8:00, and had written: "Work in a branch if there
are pending issues that need my decisions." The branch is
`milestone-4-ob24-function`, made from `main` at `d3053e4`. Nothing is
pushed and nothing is merged.

- **What was proven.** Every call of the function of step 4 meets
  obligation 24: a call that goes on with input left has settled the
  next byte of the data. `spikes/shortread/CallSettles.v`, 504 lines
  that are not comment, with no axiom.
  - With zlib's rules the function with room stops for want of room in
    three places and no others: data waits to be written; a copy from
    too far back was passed over; or the place is in a stored block
    with nothing waiting and no room.
  - Data that waits is the start of what any stream that begins with
    the bytes taken goes on to give: the function is already proven to
    write only that. A copy passed over means that no stream begins
    with the bytes. In a stored block the bits left are whole bytes,
    and each is a byte of data, so the next byte of input is the next
    byte of data.
  - It is carried through the decided shape and the zlib stream around
    it, to `next_settled`, the words of the obligations spike, for the
    fast function that the trial runs.
  - Three calls that stop so are run in Rocq's kernel.
- **Checked:** the spike's own build, which builds the obligations
  spike first, on the tree with the sources, which hashed the same
  before and after. 264 results audited, none on an axiom. 57 wrong
  versions fail, four of them new, each in the proof named. The trials
  against the checker-built zlib pass. The quick checks pass on the
  tree with these documents. **The mainline check and the full check
  were not run for this commit:** the change is to one spike, and no
  other spike reads it.
- **The first build failed, and not for the proof.** A lemma was named
  `body_settled`, and the audit takes any lemma whose name begins
  `body_` for the proof of a C function's contract, which must be
  printed. It was renamed `settled_past_header`.
- **What had been said that was not so.** The assistant wrote, in the
  design, in two READMEs and in the entry before this one, that this
  proof was step 6's and that how hard it would be was not known, and
  told the owner it expected it to be the hard part. It was written the
  same night in one file. Those passages are changed to say what was
  said and what was then found. The head of this record still called
  the design a draft, a day after the owner fixed it. It is changed.
- **Limits.**
  - zlib's rules only.
  - That the function's stop for want of room is zlib's `Z_OK` or
    `Z_BUF_ERROR` with input left is on test, not proven. Nothing is
    about zlib's C.
  - 24 does not fix where a call stops: a function that reads further
    than zlib meets it too.
  - The statement for any call that goes on asks that the place kept
    is one the calls keep, which they do.
  - The statement for raw Deflate is of one call from a state the
    calls can have reached.
- **Done without asking:** the branch; the new file; four wrong
  versions; the corrections above.
- **Not done:** no review has seen the proof, and the owner has not
  read it. Exit criterion 1 stays open on the owner's reading.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**The same night, on a second branch: smaller windows.** The branch is
`milestone-4-windows`, made from `milestone-4-ob24-function`, so it
holds that branch's commit as well. Nothing is pushed and nothing is
merged. The design lists smaller windows as not done in step 4, and
the standing rule is to take the unclear steps first: what zlib does
at a smaller window had been seen only in the design's trials.

- **What was found, from zlib's source and from runs of zlib.**
  - With room, a copy may reach back over all that the present call
    has written, and then into the window. The window holds the last
    bytes written before the call, as many as its size.
  - With no room left a copy is read and not looked at. The next call
    looks.
  - A copy that the room cut is looked at again by the next call that
    has room, against the window alone.
  - So the same stream at the same window comes to its end in one way
    of calling and is refused in another. Of 4,842 inputs
    each at a window, zlib does both with 954.
  - A zlib header that names a larger window than was asked for is
    refused with its two bytes used. Asked for nought, zlib takes the
    header's window.
- **What was built.** A new spike, `spikes/windows`: the function with
  room of `spikes/shortread`, given a window from 256 bytes to 32K,
  with the decided shape and the zlib stream around it, and a fast
  form.
- **Proven, on no axiom:** with 32K it is the function of
  `spikes/shortread`, call for call; the fast form computes the same;
  and with any window, what the calls have written is the start of the
  stream's data. 31 results audited.
- **On test.** Against the checker-built zlib, on inputs made for it,
  at every window and the header's own: 61,446 cases,
  321,593 calls, none different, on every input; and
  2,667 cases, 13,239 calls in the spike's own
  build. Wrong versions of the function are told from zlib. 9
  wrong versions of the proofs fail, each in the proof named.
- **Checked:** the spike's own build, which builds the obligations
  spike and the short-read spike first; and, after it, the mainline
  check and the spike's whole trial. The tree with the sources hashed
  the same before and after each. The quick checks pass on the tree
  with these documents. **The full check was not run:** no other spike
  reads this one.
- **What it means for the design.** "The same end however it is cut",
  which step 6 asks at 32K, is false of zlib at a window smaller than
  a distance in the stream, and the design does not ask it there. The
  draft obligations are for 32K. What a caller may rely on at a smaller
  window is not written.
- **What had been said that was not so.**
  - The assistant expected the window to be one comparison of a
    distance against the window's size. zlib counts what the present
    call has written apart from the window.
  - The assistant wrote the function with two rules and then reasoned
    that the first is not needed. The trial agrees. It was left in,
    with a switch that shows it changes nothing alone.
  - The trial's first run failed for a fault of the trial's own: it
    gave more room than zlib's program holds.
- **Limits.**
  - That the function is zlib's is on test only, and the rule was
    found by reading and by runs. A way of calling that the trial does
    not have may show another. Four timings of the function with room
    were found so.
  - Of smaller windows one thing is proven. The bounds on the calls
    and that a call refuses only where zlib does are proven for 32K
    only.
  - No dictionary, `Z_NO_FLUSH` only, and no allocation.
  - The inputs are made at each build and are not kept as files, which
    step 5 asks for.
- **Done without asking:** the branch; the new spike and its place in
  the list of spikes; the line that ignores its wrong versions'
  directory; that it reads `spikes/shortread`.
- **Not done:** no review has seen it, and the owner has not read it.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**The same night, on a third branch: the whole call.** The branch is
`milestone-4-whole-call`, made from `milestone-4-windows`, so it holds
the two branches' commits before it. Nothing is pushed and nothing is
merged. Step 6 asks that the function meets every obligation, and the
obligations are written of more than the function of step 4 gives: the
return value by flush value, the window's memory, the counters and
`adler`. Whether those could be added so that the function is still
zlib's at every call, and whether the obligations would then follow
from what step 4 has proven, was not known.

- **What was built.** A new spike, `spikes/wholecall`. `Whole.v` adds
  to the function of `spikes/shortread`:
  - the return value: `Z_BUF_ERROR` from a call that goes on with
    `Z_FINISH`, or that did nothing; `Z_OK` otherwise;
  - the window: asked for once, by a call that wrote something, with
    exceptions at the end of a stream and at the check value with
    `Z_FINISH`; and after a refusal every call returns `Z_MEM_ERROR`;
  - the counters, which a call refused memory does not move, though
    what it used and wrote is reported;
  - `adler`: the Adler-32 of the data counted, the identifier at a
    request for a dictionary, and nought for a raw stream.
  Each rule is zlib's code as read. The function answers in the record
  of `spikes/streamobligations`.
- **On test.** Against the checker-built zlib, call by call, each
  answer whole: 436,976 cases on 2,988 inputs,
  3,567,000 calls, none different, on every input; and
  55,696 cases, 455,720 calls in the spike's own build.
  9 wrong versions of the function are each told from zlib.
- **Proven, on no axiom: every run of the function on a zlib stream
  meets the draft obligations.** `every_run_meets` in `WholeMeets.v`:
  whatever calls are made, the function answers each, and the events
  are such as `meets` of `spikes/streamobligations` asks, with that
  text unchanged.
  - That is all of "what is never done", 0 to 10, 15, 17 and 24, and
    all of "what is always done", 13, 16 and 18 to 23, of every call
    that was given bytes, as were the calls before it.
  - 121 results audited. 30 wrong versions of the proofs
    fail, each in the proof named.
- **How it went.** By the first evening sixteen clauses were proven,
  from the theorems of step 4 and one invariant over the calls. The
  assistant took the other six for the hard part. They followed the
  same night:
  - 13, 16, 21 and 22 from one lemma, that a call with the rest of the
    Deflate data in hand and room for it finishes the data, from
    wherever the calls before left the stream. Step 4's lemmas about a
    call on the way to the end gave it.
  - 4 and 15 from a statement of what holds after a refusal, and step
    4's lemma that a state takes no byte past the end of a stream.
  - That what is written is bytes, from the readers' text.
- **Then the rest of step 6,** each on no axiom, written first for a
  zlib stream:
  - **The bound of 1,032,** which the draft marks "to be established":
    `run_expands`. Every item the function reads adds at most 129
    bytes for each bit it uses: one byte for a bit at least, or a pair
    of at most 258 bytes for two bits at least. What is kept from call
    to call counts the bits taken and not yet read.
  - **The caller's loop as a program,** `WholeLoop.v`. Its answer
    tells a stop from a count of calls that ran out and from a call
    that answered nothing. No call answers nothing. On any input of
    `n` bytes it stops within `1033 × n + 1` calls. On input that
    begins with a stream it stops with `Z_STREAM_END`, exactly the
    data and exactly the stream, so two callers that cut differently
    end the same. The bounds are the obligations spike's; the program
    and the bound of 1,032 are what was missing.
  - **The life of a stream,** `life_lives`: with `inflateEnd` giving
    back the state, and the window if it was made.
  - **`uncompress2` as a program,** `uncompress2_fn_meets`: it
    returns, whatever the source, the room and the allocator; it meets
    the draft's `uncompress2_calls`, and so the second relation and
    Milestone 2's `uncompress2_spec`.
  - **That program against zlib's `uncompress2`,** on test: the
    result, both lengths and every byte of the destination are the
    same in each of 136,192 cases on 2,988 inputs, with
    sources whole, cut short, changed and with a byte after, and rooms
    from none to more than enough. Four wrong versions of the program
    are each told from zlib. One change is not told: `Z_FINISH` at
    every call in place of `Z_NO_FLUSH` gave the same in every case of
    a run in scratch, with memory always granted.
- **And for a raw Deflate stream, on no axiom:** whatever calls are
  made, the function answers each, the run meets the draft
  obligations, and no more than 1,032 bytes are written for each byte
  used. `every_raw_run_meets_and_expands` in `WholeRaw.v`;
  `every_run_of_either_kind` says it of both kinds at once.
  - The clauses of a header, a check value, a dictionary and `adler`
    say nothing of a raw stream. The others each follow from one of
    step 4's lemmas about the function for the data.
  - What is kept from call to call: the state's bytes are the bytes
    taken, or it has refused and no stream begins with them.
  - One fact was new. A zlib stream's function keeps its place, and a
    settled place answers the same for good by its text. The function
    for the data has none. So it is shown that after the end a call
    given bytes ends the stream again and takes and writes nothing.
  - Four wrong versions of what its lemmas say each stop a proof. No
    wrong version of the function is tried against this proof: the
    script builds one changed file against the others as built.
- **Then the loop and the life of a stream, for a raw stream too.**
  Their proofs name what a call is proven to do, not the kind of
  stream. With four statements of either kind at the end of
  `WholeRaw.v`, the theorems of `WholeLoop.v` and `life_lives` are
  stated of a kind that is not named, and their proofs did not
  change. Two runs of the loop on a raw stream are kept: a byte at a
  time takes twenty-three calls, of which the last nineteen are given
  nothing and write what is still to be copied.
  - `uncompress2` is of a zlib stream, as zlib's is.
- **What it means for step 6,** in the assistant's judgment. Every
  item of step 6 now has a proof, for a zlib stream and for a raw
  one, if the draft texts stay as they are. It also shows that the draft obligations
  can be met together, by a function that answered as zlib did at
  every call tried.
- **Checked:** the spike's own build, which builds the obligations
  spike and the short-read spike first; the spike's whole trial; and
  the full check, which builds every spike, this one and the two
  branches' under it among them. The tree with the sources hashed the
  same before and after. The quick checks pass on the tree with these
  documents. Two earlier rounds of these checks were stopped: one when
  the bound, the loop and `uncompress2` were added, and one when the
  trial on every input failed its own check, as said below. The checks
  named are of the tree committed.
- **What had been said that was not so.**
  - The trial's first run on a share of the inputs failed its own
    check: the share held no stream that asks for a dictionary. Six
    inputs were added that every run has.
  - The assistant expected obligation 2 to need the readers taken
    apart. Two lemmas already there gave it.
  - The assistant took 13, 16, 21, 22, 4 and 15 for the hard part of
    step 6, and wrote so in drafts of these documents. They followed
    in the same night from lemmas step 4 already had.
  - The assistant proved again a lemma that step 4 already had, that a
    state takes no byte past the end of a stream, before finding it in
    `spikes/shortread/CallGives.v`. The copy was removed.
  - The assistant judged the proof for a raw stream a second proof of
    some 700 lines, not to be started that night, and wrote in these
    documents that nothing is proven of a raw stream. It was written
    the same night.
  - The trial on every input failed its own check once. The wrong
    versions were run on every 72nd case, and most inputs have 144
    cases: the same two of each input, neither with `Z_FINISH` at the
    check value, so one wrong version went untold. The function and
    zlib differed in no case. The sample is now taken by a fixed
    seed.
- **Limits.**
  - That the function is zlib's is on test only.
  - The obligations are a draft. The owner has not read them in Rocq,
    and 22, 23, 24 and the clause for a short source have had no review
    as Rocq. A clause that changes has its proof to do again.
  - Meeting the obligations does not show they are enough.
  - `uncompress2` there is a program in Rocq written from `uncompr.c`
    as read. That it gives what zlib's gives is on test only, with
    memory always granted, and nothing ties it to the C.
  - One window, 32K. No dictionary is set. `Z_BLOCK` and `Z_TREES` are
    not carried.
  - A raw stream's `adler` is modelled as nought, which is what zlib
    gives a caller who zeroed the stream.
  - The allocator is one answer for a call, and one for the state.
    `inflateInit2` and `inflateEnd` are no more than what the draft's
    life of a stream says of them.
- **Done without asking:** the branch; the new spike and its place in
  the list of spikes; the line that ignores its wrong versions'
  directory; that it reads `spikes/shortread` and
  `spikes/streamobligations`; the shape of what is kept between calls;
  the shape of the caller's loop and of `uncompress2` as programs; and
  `inflateEnd` as a function of what is kept.
- **Not done:** no review has seen it, and the owner has not read
  `Whole.v`.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**The same night, on a fourth branch: a dictionary.** The branch is
`milestone-4-dictionary`, made from `milestone-4-whole-call`, so it
holds the three branches' commits before it. Nothing is pushed and
nothing is merged. Step 7 is `inflateSetDictionary`, and the design
asks that each of its rules be tried against zlib before it is
written. What the rules are, whether the function could carry them,
and whether the trusted text can say what data such a stream gives,
were not known.

- **The rules, tried against zlib.** Read from the manual and from
  `inflate.c`, and checked by a script that follows each run of calls:
  5,132 scripts, 3,125,566 calls of the checker-built zlib, every rule
  held, at every window from 256 bytes to 32K. Four rules made wrong
  each break the check.
  - A zlib stream takes a dictionary only when the last call asked for
    one, and only if its Adler-32 is the identifier. Otherwise the
    call is refused and nothing changes.
  - Taking it makes the window. If that memory is refused the stream
    is dead.
  - After it the next call goes on, the data is what the stream gives
    with the dictionary as the bytes before it, and the check value
    and `adler` are of the data alone.
  - A raw stream takes a dictionary at any time, as if it had been
    written and not given to the caller.
  - The history is the last bytes of the dictionaries taken, as many
    as the window's size; and the window is the one `inflateInit2` was
    asked for, not the one the header names.
- **The function.** A new spike, `spikes/dictionary`. `DWhole.v` is the
  whole call of `spikes/wholecall` written again over a state that can
  hold a dictionary, with `inflateSetDictionary` beside `inflate`. The
  zlib wrapper of `spikes/shortread` is used as it is.
- **On test.** Against zlib, call by call: 7,633 scripts, 427,857
  calls, none different; 840 scripts and 30,649 calls in the
  spike's own build. 416 scripts of many calls on long data are
  not run on the function, which as written out from Rocq is too slow
  for them. Eleven wrong versions of the function are each told from
  zlib. In 151 scripts the function answers nothing, as said
  under the limits.
- **Proven, on no axiom.**
  - With no dictionary set the function is the whole call, call for
    call: `dwhole_call_same`. So what the third branch proves of the
    obligations and the bound holds of it: `no_dictionary_set_meets`.
  - Each rule that holds by the function's text, said of it, in
    `DRules.v`.
  - **The data.** The trusted relation for a series of blocks takes
    the data before them. `the_data_with_a_dictionary`: when the
    function for the data, started with a dictionary before it, says
    the stream has ended, the bytes taken in all are such a series
    with the dictionary before it, and it gives the data the function
    counts as written. For any calls.
  - **A whole stream.** `a_run_with_its_dictionary`: calls of
    `inflate` on a new stream until one returns `Z_NEED_DICT`;
    `inflateSetDictionary` returns `Z_OK`; calls of `inflate` until
    one returns `Z_STREAM_END`; every request for memory granted. Then
    the bytes the answers say were used are a header that names a
    dictionary, its identifier, the Deflate data with the dictionary
    before it, and the Adler-32 of the data alone; and the data is
    what the calls after the dictionary wrote.
  - **A raw stream.** `a_raw_run_with_its_dictionary`: given a
    dictionary before its first call, the bytes used to the end are a
    series of Deflate blocks that, with the dictionary before it,
    stands for the bytes written.
  - 97 results audited. 18 wrong versions of the proofs
    fail, each in the proof named.
- **Two drafts of trusted text are in the spike.** `deflate_after` is
  the trusted `deflate_as` with data before the blocks where that has
  none. With nothing before, it is `deflate_as`. `zlib_stream_after`
  is the trusted `zlib_stream_as` with the dictionary's identifier
  after the header, as the trusted `names_dictionary` has it, and
  `deflate_after` for `deflate_as`. The owner has read neither, and
  neither is in `spec/`.
- **Found, for the owner.**
  - A dictionary can be given twice before `inflate` is called, and
    both are then history. A stream written by hand decodes only so.
  - For a raw stream a dictionary given in the middle of a copy
    changes the rest of the copy; and a copy from too far back that
    has not been refused yet is not refused if a dictionary then comes
    that it reaches.
  - For a raw stream that was refused memory, giving a dictionary can
    succeed, and the stream is still dead.
  - The identifier is checked against the whole dictionary, and only
    its last 32,768 bytes are kept.
- **Checked:** the spike's own build, which builds the three spikes it reads
  first; its two trials on every script; and the mainline check. The
  tree with the sources hashed the same before and after. The full
  check was not run on this branch: it was run on the branch under
  it, and no other spike reads this one. The quick checks pass on the tree with these
  documents.
- **What had been said that was not so.**
  - The scripts first made could not tell "only the last dictionary
    kept" from zlib, as a wrong function or as a wrong rule: a
    compressor does not reach into the first of two copies of a
    dictionary. Streams written by hand were added.
  - The assistant wrote in a draft of the spike's README that the rule
    for the data could not be proven without doing the proofs of
    `spikes/shortread` again. Two of them written again with data
    before the stream were enough.
  - The assistant wrote two of the kept runs wrong before computing
    them. zlib gives what the function computes on both.
  - The assistant set the trial to run every script on the function.
    It did not end in forty minutes, and was stopped: the function as
    written out works the check value out again at each call. The
    heaviest scripts are left out of its run, and counted.
- **Limits.**
  - That the function is zlib's is on test only.
  - No obligation for a dictionary is written.
  - The theorems about the data and the whole stream are of the end
    only, and of one dictionary before the first byte of the data.
    The one of the whole call's answers is with every request for
    memory granted; the counters and `adler` are not in it.
  - `deflate_after` and `zlib_stream_after` are drafts that nobody has
    read.
  - Two cases of a raw stream are left out of the function: a
    dictionary given while a copy is cut by the room, or while a copy
    from too far back waits.
  - The data expected by the rules' check is that of the zlib in the
    toolchain's Python, given the same history, but for the streams
    written by hand.
  - The function is of one window, 32K; the rules were tried at every
    window. `inflateGetDictionary`, `inflateReset` and `inflateCopy`
    are not tried.
- **Done without asking:** the branch; the new spike and its place in
  the list of spikes; the line that ignores its wrong versions'
  directory; that it reads the three spikes under it; the shape of
  what is kept; that the function is written beside `Whole.v` and not
  in place of it; and the drafts `deflate_after` and
  `zlib_stream_after`.
- **Not done:** no review has seen it, and the owner has not read
  `DWhole.v`.

**Midday: the collaborator's review of the night's four branches, and
the owner's decisions.** The owner gave the review with the words
"Here are the review notes from our collaborator. Unless you have any
serious objections, accept the decisions as my own:".
[The review](../reviews/milestone-4-night-branches-review.md). It is of
`d3053e4`, then local `main`, and of four branches stacked above it:
`milestone-4-ob24-function`, `milestone-4-windows`,
`milestone-4-whole-call` and `milestone-4-dictionary`.

- **The assistant had no serious objection.** It ran the review's
  script against this checkout and zlib built with the checkers. Every
  finding it could run came out as the review says, and the review's
  two Rocq files are closed here.
- **The decisions, which are the owner's by those words:**
  - `d3053e4`: ready to push. It was pushed that hour.
  - `milestone-4-ob24-function`: accept the proof, and correct two
    things.
  - `milestone-4-windows`: accept the exploration, with corrections to
    its README and its trial.
  - `milestone-4-whole-call`: hold, for the order in which memory is
    given back and a test of it.
  - `milestone-4-dictionary`: hold, for its two test drivers, what the
    function leaves out, and how much the trial covered.
  - Obligation 24 and the clause for a short source are kept.
- **Corrected on `milestone-4-ob24-function`,** which this entry is
  written on:
  - The README's table said that a copy from too far back which was
    passed over is "never seen from outside". It is seen: the call
    returns `Z_OK`, and the next call that has room refuses. The
    review's run of raw `00 03 00 fc ff 61 62 63 03 92 00`, with room
    for three and then one, came out so here, of zlib and of the
    function. The proof is unchanged: no stream begins with the bytes
    taken there.
  - The stored example of `CallSettles.v` ended in a check value that
    was not the Adler-32 of its data. It is corrected. The examples
    stop before the check value and are unchanged.
- **Checked:** the spike's own build, and the quick checks.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found,** by the review or in what the assistant ran of it.

**Midday: the corrections on `milestone-4-windows`,** which this entry
is written on, after the corrections above were merged into it.

- **The trial cut its rooms by 32K where the window is the header's.**
  The review found it. The trial now reads the window from the header
  where none is asked for.
- **The trial checks each program's lines against the cases it
  asked:** how many, and their names, for zlib, the function and each
  wrong version.
- **The trial's numbers, given again:** 61,446 cases and
  324,464 calls, none different from zlib; zlib refuses
  23,349 of the cases. Of 4,842 inputs each at a window,
  zlib brings 954 to the end at a window it does not end at
  otherwise.
- **The first switch.** The README argued that the first of the
  function's two switches changes nothing. The review showed that the
  argument missed history that has gone out of the window: a copy read
  with no room, from within all the data and beyond the window. The
  README now says what each setting does there, that the trial does
  not tell the first switch off alone from zlib (0 cases), that the
  second off alone differs in 1,851 cases and both off
  in 3,713, and that nothing is proven. Both switches are
  kept.
- **`window_written_is_right` is said to be what it is:** of calls
  that pass their bits on, with a continuation that decodes. It says
  nothing of when a call refuses, nor of a caller that replaces the
  input a call did not take.
- **General obligations stay at 32K through step 6,** by the review.
- **Checked:** the spike's own build, with the spikes it reads; its
  trial on every input; and the quick checks. The machine powered off
  during the trial on every input, and that trial was run again from
  the start. The tree hashed the same before the build and after the
  second trial.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Evening: the two held branches corrected, the clause for "buffer
error", and the merges.** The owner wrote at midday: "Continue
independently until 6PM, merging the open branches if possible, and
continuing to push forward the goals of fvzlib." The machine powered
off at 13:50 with a check running, and nothing was lost. The owner
wrote at 18:28: "It looks like the laptop shut down. Can you determine
where things were interrupted and pick up where we left off?"
[What was done with each finding of the review](../reviews/milestone-4-night-branches-review-response.md).

- **Local `main` was brought to `milestone-4-windows`,** the two
  branches the review accepted, with their corrections.
- **A branch `milestone-4-corrections`** was made from
  `milestone-4-dictionary`, and `milestone-4-windows` merged into it.
  What follows is on it.
- **The whole call.**
  - `end_of` gives back the window and then the state, as zlib's
    `inflateEnd` does. A kept run has the order, and a wrong version
    with the state first stops its proof.
  - The trial of `uncompress2` wraps zlib's allocator and `inflate` at
    the link, with zlib unchanged. It compares the requests for memory
    and what is given back, refuses the first request or the second,
    and tells `Z_FINISH` at every call and the wrong order from zlib.
  - A copy from too far back read with no room is an input that every
    run has, with a check of zlib's two answers to it.
  - **The trials, on every input.** The whole call agrees with zlib at each
    of 3,567,808 calls in 437,120 cases. `uncompress2` agrees in each of
    217,388 cases on 2,988 inputs: the first request for memory was
    refused in 13,974, the second in 20,556, and the window and then the
    state were given back in 27,619. 6 wrong versions are each told from
    zlib: `Z_FINISH` at every call in 5,375 cases, and the state given
    back first in 27,619.
- **The dictionary.**
  - **The function was changed:** a raw stream that has failed takes a
    dictionary, as zlib's does, and the next call of `inflate` still
    reports the failure. What the function leaves out is now one
    thing, a live raw stream with data waiting. At each such call of
    the trial, and at no other, zlib's mode is `LIT` or `MATCH`.
  - **The comparison with the function** allows a stop only there,
    compares the data written before it, and checks that each side's
    output is whole. The number of scripts that stop is fixed in the
    Makefile.
  - **The check of the rules** takes each call's answer by its kind
    and checks the phase before the return value.
  - **Both programs are tried on changed answers at each run** and
    have to refuse each.
  - **"Every call was granted" is now "had its memory":** asked for
    none, or was granted.
  - **`DBytes.v`, new, which no review has seen.** Of the trusted
    relation for a series of blocks: with bytes before the blocks, the
    data after them is bytes; and the last 32,768 bytes of what is
    before them give the same data as all of it. So the two drafts
    give bytes for a dictionary of bytes, and the same for a
    dictionary and for its last 32,768 bytes as history. The drafts
    are not changed.
  - **The trials, on every script.** Every rule held in 5,132 scripts and
    3,125,566 calls of zlib. The function was run on 7,639 scripts, with
    416 left out for their weight: 7,515 compared whole and 124 up to a
    stop, 428,397 calls compared, none different. A refusal of memory
    was set in 1,593 scripts, and zlib returned `Z_MEM_ERROR` in 874.
    The check of the rules refuses each of 8 changed answers, and the
    comparison each of 10. 13 wrong versions of the function are each
    told from zlib.
- **The clause that "buffer error" needs more room,** in the words
  the review gave, is the last of `with_memory`. It is proven for the
  loop of `uncompr.c` from obligation 24 at the last call. It was
  tried against zlib first, by a stand-in: 29,190 calls of `uncompress2`. It answered `Z_BUF_ERROR` 8,593 times,
  each with less room than the stream's data, and 1,904 of them with
  room one byte short.
  - The run it shuts out is kept, and so is the run the review found
    that still meets the draft: all of a body taken with no room.
- **The owner's decisions on the rules for a dictionary,** from the
  review, are recorded in the design under step 7.
- **Checked,** on one tree, which hashed the same before and after:
  the builds of the five spikes that read a changed file, the `mainline`
  check, and the trials of the whole call and of the dictionary on every
  input. All passed. The documents were written after, from the outputs,
  and the quick checks pass with them.
- **Merged:** `milestone-4-corrections` into local `main`, which so holds the night's
  four branches and their corrections.
- **Tried in scratch, and not in the repository: "the same place".**
  Step 5 asks that two runs brought to the same place by different
  calls, then given the same calls, be compared. The design says the
  same place is the same kind of stream, window and dictionary, and
  the same bytes used and written.
  - Against zlib built with the checkers, on the 2,981 fixed inputs of
    at most 3,000 bytes and nine by hand, 32K, no dictionary, memory
    always granted: 1,124,832 runs at 93,736 places with two runs or
    more.
  - **At 594 places the later calls answered differently.** All are
    of one kind. One run has been refused with `Z_DATA_ERROR`. The
    other read the same bytes with no room and passed over a copy from
    too far back, and returned `Z_OK`. To a call with no room the
    first answers `Z_DATA_ERROR` and the second `Z_BUF_ERROR`.
  - **With a refused run taken as a place of its own, no place
    differed,** in two runs of about 95,600 and 95,900 places.
  - `data_type` differed between runs at the same place about 4,380
    times. The design already sets it apart.
  - So the design's words for "the same place" need a word about a
    refusal. That is for the owner. Nothing is proven.
- **Done without asking:** the function for a dictionary changed, where
  the review allowed either that or a narrower account; `DBytes.v`;
  two laws of the obligations' trial for the new clause; the fixed
  number of stopped scripts; the corrections put on one branch and
  checked together; the trial of "the same place".
- **Not done:** the obligations for a dictionary are not written;
  nothing is proven about the first switch of the function with a
  window; step 5's kept tests are not written; the full check was not
  run. Nothing after `d3053e4` is
  pushed: the owner has not said to.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Late evening: the full check, and the push.** The assistant asked
whether to push local `main` once the full check passed. The owner:
"Push after full check".

- **The full check passed on `19142ce`:** 6,581 seconds, and the
  tree hashed the same before and after.
- **Pushed:** the twelve commits up to `19142ce`. Before the push the
  commits were read for a path on the owner's machine, an email, and
  anything about a fault in zlib: none.
- **The `mainline` run on the remote passed.**

**The night, on a branch: step 5, the test call by call.** The owner:
"I'll be away until about 8AM. Until then, continue to make progress
independently as effectively as possible." The branch is
`milestone-4-step-5`, made from `main` at `19142ce`. It is not pushed
and not merged: no review has seen it.

- **Read first:** step 5 of the design, exit criteria 3 and 4, the
  owner's decisions on `data_type` and `msg`, and the review of
  2026-12-27, which asked step 5 to keep one run.
- **The riskiest part first: whether the two functions go together.**
  The whole call of `spikes/wholecall` is of the 32K window; the
  function of `spikes/windows` has smaller windows and neither the
  flush value nor the memory. `AnyWindow.v` puts the first around the
  second, changing neither. On its first run, of 17,094 cases at
  every window, flush value and answer of the allocator, no case
  differed from zlib. The assistant had expected a difference.
- **Then that it is still the function that was proven.**
  `run_any_15_from_start`: asked for 32K it is the whole call of
  `spikes/wholecall`, call for call. 23 results, on no
  axiom. 9 wrong versions each stop the proof named.
- **The set, numbered 1:** 4,209 inputs, 327,566 cases,
  2,784,461 calls. Kept as what makes it and a SHA-256, in
  `SET.json`; the test fails if what it makes is another set.
- **On every case the function gives what zlib gives.** The test on
  every case took 42 minutes. The build's own run is
  of one case in 16, with the kept runs and the planted differences
  always in it.
- **Nine planted differences are each reported, and nothing else.**
  13 wrong versions of the function are each told from
  zlib.
- **Given each fixed input whole: 10.5 seconds for
  2,986.** The first timing was 178 seconds. The cause
  was the test, which gave each call room for four million bytes: the
  function's room is a number counted out one by one.
- **"The same place" is now a check in the tree,** `place.py`, run at
  each build: 1,124,832 runs of zlib. As the design words it, the
  later calls differ at 594 of 93,736
  places; with a refused run apart, at none of
  95,624. The scratch trial of the evening found the
  same.
- **One of zlib's kept answers was written wrong by the assistant,**
  from a sweep: for a stream of F1 paused at 256 bytes, nine bytes
  used by the first call where zlib uses seven. The test refused it.
- **Memory.** The first build of the spike held 4,800 MB, over the
  4,000 MB above which a spike has to be named as heavy. The check of
  "the same place" kept every run's calls and data. It now keeps of
  each run whether a call refused and a SHA-256 of the data, and runs
  its cases in batches: 2,359 MB, and the same counts.
- **Checked,** on one tree, which hashed the same before and after:
  the full check, `make full`, passed in 6,753 seconds, with this spike's own build in it (469 seconds). The tree it ran on also held the additions to `spikes/dictionary` that are on the next branch; this spike reads none of them, and they are not in this commit. The test on every case of the set was run apart, before the README was written from it. The documents were written from the outputs, and the
  quick checks pass with them.
- **Done without asking:** the branch; the spike, its place in the
  list of spikes and in the ignore file; the shape of the function;
  the set and how it is kept; the kept runs chosen; and the change to
  the sentence "Next" in the main README, which still named step 4.
- **For the owner:** whether exit criteria 3 and 4 are met by set 1;
  how the set is kept; the words for "the same place"; the reading of
  `AnyWindow.v`. They are in the design, under "Open, for the owner".
- **Not done:** a dictionary in the test, which is step 7's;
  `inflateInit2` refused; a proof of anything at a smaller window.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

## 2026-12-28

**After midnight, on a second branch: a dictionary, for step 7.** The
owner was away. The branch is `milestone-4-step-7`, made from
`milestone-4-step-5`. It is not pushed and not merged: no review has
seen it.

- **Read first:** step 7 of the design, exit criterion 9, and the
  owner's decisions of 2026-12-27 for the obligations of the step:
  "Progress, completeness on a valid stream, refusal only of a wrong
  one, and that the bytes used begin the stream, are to be obligations
  of their own."
- **The least clear part first: whether what is proven of a stream can
  be had for a stream with a dictionary without proving it again.**
  The proofs of steps 4 and 6 stand on an invariant of the function
  that begins at the start of a stream. A dictionary sets the function
  somewhere else.
- **Found: a dictionary is stored blocks.** Blocks that hold the
  dictionary, none the last, of 255 bytes at most, read from the start
  of a raw stream, leave the function exactly where
  `inflateSetDictionary` does. So the invariant holds there with those
  blocks as the bytes taken, for a dictionary of any length. And by
  the trusted text, the blocks before a stream stand for the
  dictionary before its data.
- **From that, proven on no axiom,** of the function for the data and
  then of the whole call's answers, for a zlib stream after its
  dictionary and a raw stream given one first: what is written begins
  the data; a refusal is only of bytes that begin no stream; a whole
  stream with room comes to `Z_STREAM_END`, all used and the data
  written; and every call answers. The end for a stream supposes the
  window is made, which a dictionary taken makes it.
- **Four files,** `DStored.v`, `DAsBlocks.v`, `DOfRuns.v` and
  `DOfZlib.v`. Twelve wrong versions each stop the proof named: 35 in
  all.
- **A first draft of the obligations for a dictionary,**
  `DObligations.v`, for a zlib stream, as the owner decided they are
  to hold. Eight runs that break a rule are each proven refused, in
  `DObligationsRuns.v`. **The function is not proven to meet it.** The
  assistant looked at what that needs: one invariant that ties the
  draft's four phases to the function's state, and about six facts of
  the function not yet stated, among them that the function stands at
  a request only when the last call returned "needs a dictionary", and
  that no window is made before a request; and the bounds of a call
  after a dictionary, which are not proven. It was not begun.
- **151 results are audited,** each on no axiom.
- **Two lemmas were first left out of the audit,** `body_step` and
  `body_calls`: the audit holds every name that begins `body_` to be
  one of a C function's proofs. The build refused, and they were
  added.
- **Checked:** the full check, `make full`, passed in 6,753 seconds on one tree, hashed the same before and after, with this spike's build in it: 194 seconds, 690 MB, all 35 wrong versions failing, and the trials and the rules passing against zlib. That check ran before the README's sentence on what is not proven was corrected, which changed no proof. The documents were written from the outputs, and
  the quick checks pass with them.
- **Done without asking:** the branch; the four files and the device
  of stored blocks; the draft of the obligations and its place in the
  spike; the eight runs.
- **For the owner:** the draft's shape, and whether the device is
  acceptable. In the design, under "Open, for the owner".
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Later the same night: the function is proven to meet the draft.**
On the branch `milestone-4-step-7`, as a second commit. The owner was
away. Not pushed, not merged, and no review has seen it.

- **What was said beforehand, and was not so:** the entry above says
  of this proof "It was not begun", which was so when written. It
  named an invariant, about six facts and the bounds as what was
  missing. That was right, and the proof was then done the same night.
- **The theorem,** in `spikes/dictionary/DMeets.v`:
  `the_function_meets_the_draft`. Whatever is done to a zlib stream,
  calls of `inflate` and of `inflateSetDictionary` in any order, with
  any bytes, room, flush value and answers of the allocator, the
  function's answers are a run that the draft `DObligations.v`
  permits. On no axiom.
- **How:** `agrees` ties the draft's four phases to the function's
  state. `step_agrees` keeps it, and `step_rule` gives the phase's
  rule where it holds. While no dictionary is taken, the calls of
  `inflate` are a run with no dictionary, which `DWholeSame.v` proves
  to meet the obligations without one.
- **Proven for it, and not stated before:** the function comes to a
  request only by a call that returns "needs a dictionary"; at a
  request the window is not made and the stream is not dead; and, in
  `DBounds.v`, the bounds of a call after a dictionary: no more taken
  than given, no more written than the room, and bytes if the
  dictionary is.
- **The draft was not changed** for the proof.
- **The function always answers:** `every_call_answers` and
  `every_dictionary_is_answered`. So the theorem is not of a function
  that answers nothing. The first supposes that bytes were given.
- **Eleven wrong versions were added,** 46 in all. Ten change the
  draft's text to something the function does not do, and each stops a
  proof in `DMeets.v`. One changes a bound in `DBounds.v`.
- **162 results are audited,** each on no axiom.
- **Limits.** The draft is a draft: the owner has not read it and no
  review has looked for a wrong decoder that meets it. The theorem is
  of the function, which is tested against zlib and not proven of
  zlib's C. It is for a zlib stream at the 32K window. The draft says
  nothing of the counters or `adler` after a dictionary, of progress,
  or of a raw stream.
- **Checked:** the spike's own build passed on one tree, hashed the
  same before and after: 181 seconds, 725 MB, all 46 wrong versions
  failing as they should, the audit, the rules and the trial against
  zlib. The quick checks passed on that tree, and again with this
  entry. **The full check was not run again:** only files of
  `spikes/dictionary` and documents changed, and no other spike reads
  that one.
- **Done without asking:** the two files, the eleven wrong versions,
  and the documents.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Later still: the draft is found wanting by the one who wrote it, and
made stronger.** On the branch `milestone-4-step-7`, as a third
commit. The owner was away. Not pushed, not merged, and no review has
seen it.

- **What was said beforehand, and was not so:** the entry above and
  the documents of that commit say that no review has looked for a
  wrong decoder that meets the draft. That was so. The assistant then
  looked, as each review of the obligations without a dictionary has,
  and the draft as committed let five kinds by:
  - after `Z_STREAM_END`, or after `Z_DATA_ERROR`, a call that uses a
    byte and writes one;
  - a whole right stream given with a byte after it, refused with
    that byte used;
  - a wrong check, and other data written in the call that refuses;
  - `Z_OK` with `Z_FINISH`, or with nothing used and nothing written;
  - a call that stops with input and room left.
- **Why it let them by:** each is refused without a dictionary by
  obligations 4, 8, 9, 12, 15 or 17 of `spikes/streamobligations`, and
  the draft did not say them again of a call after a dictionary. Its
  rule that nothing wrong is written speaks only while some stream
  begins with the bytes used; past the end, or with a wrong check,
  none does.
- **The order was wrong.** The function was proven to meet the draft
  before the draft was read for what it lets by. The reading is the
  cheaper of the two and comes first.
- **Each added rule was tried against zlib before it went into the
  text,** as step 7 asks: `spikes/dictionary/after.py`. Zlib streams
  with a dictionary at each window the compressor makes, 512 bytes to
  32K; as they are, with bytes after them, with themselves after
  them, and with a wrong check; `inflateInit2` given the stream's
  window, 32K and 0. Every rule held, in 13,314 scripts and 401,829
  calls. Three rules made wrong each break the check. **Not in it:** a
  window of 256 bytes, a raw stream, and memory refused.
- **The draft, `DObligations.v`, now has** a fifth phase, *over*, in
  which every call of `inflate` returns the same and does nothing and
  a dictionary is a stream error; and of a call after a dictionary:
  never past the end; the return value by flush value; the data
  whatever the check, and the check last; where a call stops; and a
  whole stream comes to its end whatever follows it, with none of
  what follows used.
- **A second draft relation, `data_after`,** in `DStream.v`: the
  Deflate data after a dictionary, then any bytes. The rule about the
  data whatever the check is stated with it.
- **The function is proven to meet the stronger draft,** on no axiom:
  `the_function_meets_the_draft`, as before. New for it, in
  `DExact.v`: what a refused stream is, either refused Deflate data or
  a check that is not the data's; from that, no byte past the end, the
  data whatever the check, and the check last; and a whole stream with
  other bytes after it comes to its end. In `DBounds.v`: a call that
  stops for room has filled it, and one that stops for input has taken
  all it was given.
- **Eleven more runs are proven refused,** nineteen in all, in
  `DObligationsRuns.v`. Those of a stream use ten bytes after the
  dictionary `abcdef`, in `DExample.v`, shown to be a stream by
  running the function inside the proof.
- **Thirteen wrong versions were added,** 59 in all. Nine change the
  stronger text to something the function does not do. Four change
  what `DExact.v` and `DBounds.v` say.
- **189 results are audited,** each on no axiom.
- **Limits.** The reading was by the one who wrote the draft, so it is
  not a second pair of eyes, and what else the draft lets by is not
  known. The owner has not read the draft or `data_after`. Nothing
  checks that the Rocq text says what `after.py` checks of zlib. The
  theorem is of the function, at the 32K window, for a zlib stream.
  Still not in the draft: the counters and `adler` after a dictionary,
  what a call leaves unread, a bound on a caller's loop, and a raw
  stream.
- **Checked:** the spike's own build passed on one tree, hashed the
  same before and after: 204 seconds, 728 MB, all 59 wrong versions
  failing as they should, the audit, the rules, the new check of the
  rules after a dictionary, and the trial against zlib. The quick
  checks passed with this entry. **The full check was not run again:**
  only files of `spikes/dictionary` and documents changed, and no
  other spike reads that one.
- **Done without asking:** the stronger draft and `data_after`; the
  three new files; the runs, the wrong versions and the documents.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Before morning: a draft of the obligations for a raw stream, and the
function is proven to meet it.** On the branch `milestone-4-step-7`,
as a fourth commit. The owner was away. Not pushed, not merged, and no
review has seen it.

- **Why this:** exit criterion 9 of the design said of the draft "it
  has no raw stream".
- **The owner's decisions it follows,** of 2026-12-27, for a raw
  stream: "The promise about the data starts with one dictionary,
  given before the first call of `inflate`"; "What a dictionary does
  after a failure is recorded apart, and is not part of that promise";
  and a dictionary given in the middle is put off.
- **The draft,** `spikes/dictionary/DRawObligations.v`. A raw stream
  stands at the start, plain, going, over, dead or free. The
  dictionary given at the start asks for the window once, and is taken
  if that is granted. A call of `inflate` after it meets the rules for
  the data that the stronger draft for a zlib stream has, without the
  check. With no dictionary given the calls are a run of the
  obligations without one. **After a dictionary given at any other
  time the stream is free, and nothing more is promised.**
- **That is wider than the decision.** The decision puts off a
  dictionary "given while a copy is cut". The draft puts off every
  dictionary that is not the first thing done. It is the owner's to
  say whether a dictionary between blocks should be promised.
- **The reading for wrong decoders came before the proof this time.**
  The rules are those the zlib draft ended with, so the five kinds
  found there are refused from the start.
- **Each rule was tried against zlib before the proof,** in
  `after.py`: raw streams from the compressor at windows of 512 bytes
  to 32K and three levels; dictionaries of 0, 3 and 300 bytes and one
  longer than the window; as they are, with bytes after them, with
  themselves after them, cut short by a block of a kind that there is
  not, and with the window refused. Every rule held, in 27,756 scripts
  and 759,915 calls. Three rules made wrong each break the check.
- **The function is proven to meet the draft,** on no axiom:
  `the_function_meets_the_raw_draft` in `DRawMeets.v`. After the
  dictionary the function stands where the function with no
  dictionary stands when it has taken the dictionary as stored
  blocks, and what steps 4 and 6 prove of a raw stream gives each
  rule. **Nothing new had to be proven of the function for the data.**
- **The function answers,** where the draft promises something: the
  dictionary at the start, and the next call of `inflate` wherever
  the stream is not free.
- **Thirteen runs are proven refused,** in `DRawRuns.v`.
- **Nine wrong versions were added,** 68 in all, each a change to the
  draft that stops the proof.
- **212 results are audited,** each on no axiom.
- **What was said beforehand, and was not so:** the assistant wrote
  the runs with the stream as ten bytes. It is eleven, and the proofs
  did not compile until that was put right.
- **Limits.** Where the stream is free the theorem says nothing, and
  there the function can answer nothing at all: a live raw stream
  given a dictionary while data waits is left out of it. The owner has
  not read the draft, and no review has looked for a wrong decoder
  that meets it. What is written in the call that meets bytes that
  begin no stream is not constrained beyond the bounds, as without a
  dictionary. Not in the draft: the counters and `adler`, what a call
  leaves unread, a bound on a caller's loop, and a window smaller than
  32K. The theorem is of the function, and `deflate_after` is a draft.
- **Checked:** the spike's own build passed on one tree, hashed the
  same before and after: 224 seconds, 1293 MB, all 68 wrong versions
  failing as they should, the audit, the rules, the check of the rules
  after a dictionary for both kinds of stream, and the trial against
  zlib. The quick checks passed with this entry. **The full check was
  not run again:** only files of `spikes/dictionary` and documents
  changed, and no other spike reads that one.
- **Done without asking:** the draft; the choice to put off every
  dictionary in the middle; the three new files; the wrong versions
  and the documents.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Before morning: the counters in both drafts, a read by another hand,
and three rules of what is always done.** On the branch
`milestone-4-step-7`, as a fifth commit. The owner was away. Not
pushed, not merged, and the collaborator has not seen it.

- **Why the counters:** both drafts listed them as left out, and exit
  criterion 9 waits on what the drafts lack.
- **The counters,** as obligation 10 has them without a dictionary.
  For a zlib stream: 6 and 0 at a request; after the dictionary,
  `total_in` is 6 and what has been used since, `total_out` what has
  been written since, and `adler` the Adler-32 of that; after the end
  or a refusal they stay; a dead stream reports 6, 0 and the
  identifier. For a raw stream the two totals, counted from the
  dictionary, and nothing of `adler`.
- **Tried against zlib first,** at every call, with scripts added for
  a call while the request stands, the dictionary given twice and the
  window refused. Every rule held.
- **The function is proven to meet both drafts with them,** on no
  axiom. Eight runs are proven refused for a counter alone, and eight
  wrong versions each stop a proof.
- **Why another reader:** the history of the night says twice that the
  only reading for a wrong decoder was by the one who wrote the
  drafts. The assistant started a reader with no part in them, gave it
  the files and what was already known to be left out, and asked for
  wrong decoders that meet the drafts. **It is another run of the same
  kind of model, started by the assistant. It is not the
  collaborator's review, and does not stand in for one.**
- **What it found,** in twenty minutes: six things of one cause. The
  drafts said again what is never done, and left out three of what is
  always done. So a decoder met the drafts that wrote none of a whole
  stream's data and stalled; that used a wrong check and returned
  `Z_OK`; that kept all the data back while the check had not come;
  that wrote a byte and then answered `Z_BUF_ERROR` with room; or that
  refused a check at its first byte. Five are runs proven to meet the
  drafts as they stood. The assistant rebuilt each proof: all compile,
  on no axiom. The sixth: nothing says that `inflateEnd` gives back
  the window that `inflateSetDictionary` asked for.
- **What was done with it.** Obligations 21, 22 and 13 are said again
  in the zlib draft, and 13 in the raw one, worded as they are without
  a dictionary. Each was tried against zlib before it went in, with
  scripts added that reach output waiting with no room: every rule
  held, in 50,350 scripts of both kinds and 1,374,401 calls, and
  13 rules made wrong each break the check. **The function is
  proven to meet both drafts as they stand,** on no axiom. What that
  took: `writes_on` in `DAsBlocks.v`, that the function for the data
  writes when data waits and there is room; and three facts of the
  call for a zlib stream in `DExact.v`. Five runs are proven refused,
  and five wrong versions each stop a proof.
- **Not closed:** the window and `inflateEnd`. Both drafts list it as
  not said. `lives` of the text without a dictionary counts the
  windows granted to calls of `inflate`, and after a dictionary there
  is none; where the life of a stream with a dictionary is said is for
  the owner.
- **Found on the way:** with `Z_FINISH` the text without a dictionary
  says nothing of output that waits, and the drafts follow it. In a
  run outside the tree zlib wrote in each of 326 such calls, and the
  function is proven to write whatever the flush value. Whether the
  rule should hold with `Z_FINISH` too is the owner's to say.
- **What was said beforehand, and was not so:** the assistant wrote,
  in the spike's files and its test, that the drafts say of a call
  after a dictionary what the obligations without one say of any call.
  Three obligations were missing. The assistant had read for wrong
  answers, and not for answers kept back.
- **In all:** 81 wrong versions, each failing in a named
  proof; 247 results audited, each on no axiom; 28 runs proven
  refused by the zlib draft and 17 by the raw one.
- **Limits.** Two readings have each found the drafts wanting, and
  nothing shows there is not a third thing. The reader's report says
  what it did not settle: wrong Deflate data, where a decoder may
  write anything within the bounds in that call and after, as without
  a dictionary; and a dictionary that is not bytes. Still not in the
  drafts: what a call leaves unread, a bound on a caller's loop, and a
  window smaller than 32K. The theorems are of the function, not of
  zlib's C, and `deflate_after`, `body_after` and `data_after` are
  drafts.
- **Checked:** the spike's own build passed on one tree, hashed the
  same before and after: 267 seconds, 1,530 MB, all 81
  wrong versions failing as they should, the audit, the rules, the
  check of the rules after a dictionary for both kinds of stream, and
  the trial against zlib. An earlier build with the counters alone
  passed too. The quick checks passed with this entry. **The full
  check was not run again:** only files of `spikes/dictionary` and
  documents changed, and no other spike reads that one.
- **Done without asking:** the counters; starting the reader; adding
  the three rules to the drafts; the new scripts of the test; the
  wrong versions and the documents.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Before morning: every obligation checked against the drafts by a
table, and a draft for the life of a stream with a dictionary.** On
the branch `milestone-4-step-7`, as a sixth commit. The owner was
away. Not pushed, not merged, and the collaborator has not seen it.

- **Why a table:** two readings had each found the drafts wanting, and
  each time for obligations of the text without a dictionary that were
  not said again. So the assistant went through that text by number,
  0 to 24 and the life of a stream, and looked for each in the two
  drafts.
- **What the table showed.** Each obligation that applies after a
  dictionary is in the drafts, but three: what a call leaves unread,
  24, which both drafts list as left out; the bound of 1,032, which is
  kept apart from the obligations there too; and the life of a stream,
  which the reader had found. Before the request the drafts hand the
  calls to the text without a dictionary whole, so 18, 19, 20 and 23
  are there by that.
- **The life of a stream.** `lives` counts the windows granted to
  calls of `inflate`. With a dictionary `inflateSetDictionary` asks,
  and `lives` would have the window kept.
- **Tried against zlib first,** as the owner's rule asks. The driver's
  allocator now keeps what it grants and, with `--end`, reports what
  `inflateEnd` gave back. In 164,228 scripts and 4,128,614 calls,
  streams ended wherever they stand and with requests refused:
  `inflateEnd` returned `Z_OK` and gave back the state once and the
  window once if it was granted and not otherwise, whichever function
  asked. `lives` read of these calls breaks the check 105,432
  times.
- **The draft,** `spikes/dictionary/DLife.v`: one relation for both
  kinds of stream, counting a window granted to either function.
- **The function is proven to meet it,** on no axiom, for both kinds:
  `DLifeMeets.v`. The window is proven granted once at most. With no
  dictionary given the draft is proven to say what `lives` says. Five
  runs are proven refused, the leak among them, and five wrong
  versions each stop a proof.
- **In all:** 86 wrong versions, and 269 results
  audited, each on no axiom.
- **What was said beforehand, and was not so:** the entry before this
  one, and the commit before this one, say that the window is "not
  closed". It is closed as far as a draft and a proof of the function
  go. And the new check as first written held 4,107 MB in one
  process, over the 4,000 MB that a spike may hold unless the Makefile
  names it as heavy, and the spike's build failed for that alone. The
  check now runs its scripts a thousand at a time and keeps no
  answers; the scripts and the counts are the same.
- **Limits.** The order of what is given back is not in the draft:
  zlib gave back the window first every time. What the function gives
  back is not compared with zlib directly, since it is not in the
  extracted function: it is tied by the trial's comparison of each
  call's request for memory, and by the test of zlib's `inflateEnd`.
  A stream that is never ended is refused, as by `lives`. The owner
  has not read the draft and no one else has read it at all: the
  reader started in the night saw none of this.
- **Checked:** the spike's own build passed on one tree, hashed the
  same before and after: 298 seconds, 1,540 MB, all 86
  wrong versions failing as they should, the audit, the three checks
  of rules against zlib, and the trial. The quick checks passed with
  this entry. **The full check was not run again:** only files of
  `spikes/dictionary` and documents changed, and no other spike reads
  that one.
- **Done without asking:** the table; the change to the driver, whose
  output without `--end` is as before; the draft; the new check; the
  wrong versions and the documents.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** The driver is built with the address and undefined-
  behaviour sanitizers, and a block given back twice or never would
  have been reported by them as well as by the check.

**Before morning: what a call leaves unread, obligation 24, in both
drafts for a dictionary.** On the branch `milestone-4-step-7`, as a
seventh commit. The owner was away. Not pushed, not merged, and the
collaborator has not seen it.

- **Why:** the table of the entry before this one showed three things
  of the text without a dictionary that the drafts did not say. The
  life of a stream was drafted then. Of the other two, 24 is a rule of
  what a call does, and the bound of 1,032 is kept apart there too.
  Without 24 a decoder could meet both drafts and, given the rest of a
  stream with no room, use none of it; zlib reads on until it has a
  byte to write.
- **Tried against zlib first,** as the owner's rule asks, and by a
  decoder that is not zlib's C. At each call after the dictionary that
  went on with input unread, Python's decoder was given the dictionary
  and the bytes used. Of a zlib stream the bytes used alone gave the
  next byte of the data 71,000 times, and the stream stood in a
  stored block, where the next byte of input is the next byte of the
  data, 43,480 times; of a raw stream, 113,978 and
  44,070. No call broke it.
- **Streams of stored blocks were added for a zlib stream,** since the
  check had none and the second way would not have been met:
  3,024 scripts and 332,187 calls, counted apart, so
  that the counts recorded before stand as they were. Every other
  rule of a zlib stream held on them too.
- **The rule,** the same clause in `DObligations.v` and
  `DRawObligations.v`: `next_settled_by`, which is `next_settled` of
  `InflateStream.v` with the streams after the dictionary for its
  streams. `InflateStream.v` is not changed.
- **The function is proven to meet both drafts with it,** on no
  axiom. A call that stops for want of room has settled the next byte
  as the decoder of Milestone 2 decodes the dictionary's stored blocks
  and then the bytes used, by what `spikes/shortread` proves of 24;
  the check value never stops for want of room; and what that decoder
  settles, the drafts' relations settle.
- **A run is proven refused for each kind of stream,** and five wrong
  versions each stop a proof. In all: 91 wrong versions, and
  279 results audited, each on no axiom.
- **Limits.** That a caller's loop ends is still not said after a
  dictionary. The rule is of the next byte only. Two of the five
  wrong versions stop a proof at its first step, for its form. The
  owner has not read the rule, and no one else has read it at all.
- **Checked:** the spike's own build passed on one tree, hashed the
  same before and after: 320 seconds, 1,735 MB, all 91
  wrong versions failing as they should, the audit, the checks of
  rules against zlib with their wrong rules, and the trial. The quick
  checks passed with this entry. **The full check was not run again:**
  only files of `spikes/dictionary` and documents changed, and no
  other spike reads that one.
- **Done without asking:** the rule in both drafts; the streams added
  to the check; the proofs, the runs, the wrong versions and the
  documents.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Before morning: a second reading by another hand, and what it found:
data may be kept back in the middle of a stream.** On the branch
`milestone-4-step-7`, as an eighth commit. The owner was away. Not
pushed, not merged, and the collaborator has not seen it.

- **The reader.** A second run of a model with no part in the drafts,
  started by the assistant on `DObligations.v`, `DRawObligations.v`
  and `DLife.v` as they stood before what a call leaves unread was
  added. **It is not the collaborator's review.** Its report is model
  output, and the assistant built its proofs again before relying on
  them.
- **One finding, proven.** After the dictionary a call is given a
  stream up to a sync flush, with room for all the data and
  `Z_SYNC_FLUSH`. The decoder uses all the bytes, writes nothing and
  returns `Z_OK`; then, given nothing, it returns `Z_BUF_ERROR` for
  ever. Both drafts are met. zlib and the function write the data in
  the first call.
- **It is not closed by what a call leaves unread,** which was added
  in the commit before this one: the run leaves nothing unread. The
  proofs were changed for that rule and still stand.
- **The obligations without a dictionary are met by the same kind of
  run.** The reader argued that and did not prove it. The assistant
  proved it: `KeptBackPlain.v`, a zlib stream of `aaaaaa` and a sync
  flush. **So this is a gap in the text that the owner has decided,**
  found by way of the drafts. That text is not changed.
- **A rule tried against zlib,** as the owner's rule asks before one
  is proposed: when the bytes used reach the end of a block that a
  flush has put on a byte, the data up to there is written, if there
  is room. In 8,656 scripts and 309,882 calls, with a dictionary and
  without, zlib streams and raw, sync flushes and full: it held
  214,065 times. With room to spare, what zlib wrote was what one
  call of Python's decoder writes of the bytes used, 206,755 times;
  that decoder is zlib's C, so this is of how the calls are cut and
  not of what is right. The rule made wrong breaks the check 2,657
  times.
- **The rule is in no text.** It would be a new obligation of the text
  without a dictionary, and that is the owner's. Writing it needs a
  relation for blocks that are not the last. Two shorter wordings look
  false of zlib, by the assistant's reasoning, not run: one by an
  empty last block put after the bytes used, and one by what the bytes
  used settle. And the function is not proven to meet any such rule.
- **Recorded in the spike:** the three proofs, as runs that are still
  let by, and the check. 330 results are audited, each on no
  axiom; 91 wrong versions, none new.
- **Believed by the reader, and not proven:** no run can refuse an
  `inflateSetDictionary` that writes output or changes `adler`, since
  a dictionary given records neither; and after a dictionary in the
  middle of a raw stream the draft of the life of a stream can ask for
  the window to be given back more than once.
- **What the reader tried and did not break,** by reading: the clauses
  by number, the phases, the calls handed to the text without a
  dictionary, the counters, `DLife.v`, and the draft relations against
  zlib's window.
- **Checked:** the spike's own build passed on one tree, hashed the
  same before and after: 347 seconds, 1,737 MB, the wrong
  versions, the audit, the checks of rules against zlib with their
  wrong rules, and the trial. The quick checks passed with this entry.
  **The full check was not run again:** only files of
  `spikes/dictionary` and documents changed, and no other spike reads
  that one.
- **Done without asking:** the second reader; the proof of the text
  without a dictionary; the check of a candidate rule; the files added
  to the spike.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** The finding is of what the obligations permit, and not of
  zlib: zlib does what the candidate rule says, every time on test.

**Before morning: the two wordings that looked false of zlib are run,
and are false.** On the branch `milestone-4-step-7`, as a ninth
commit. The owner was away. Not pushed, not merged.

- **Why:** the entry before this one says that two shorter wordings of
  a rule for data kept back "look false of zlib, by the assistant's
  reasoning, not run". A rule put to the owner should not rest on
  that.
- **The first wording:** the bytes used, with an empty last stored
  block after them, are a whole stream, so its data is written. The
  assistant made 23 bytes by hand that stop at the head of a last
  block with codes of its own; in those codes the five bytes of the
  empty block are 23 bytes of data and an end. `KeptBackWordings.v`
  proves, on no axiom, that the 28 bytes are a whole stream by the
  trusted text. Pristine zlib, given the 23 with room and
  `Z_SYNC_FLUSH`, used them and wrote nothing; given the five, it
  wrote the 23 bytes and ended.
- **The second wording:** whatever the bytes used settle is written.
  Fourteen bytes stop after a length where the distance code has one
  code. zlib used them with room and wrote seven bytes. Each of the 256
  bytes that can follow was tried: 128 were refused at once, and after
  the other 128 the eighth byte was the same. So the eighth byte is
  settled, on test, and zlib does not write it until the bit comes.
- **What it means for a rule:** it has to be of blocks that are whole,
  and neither stream refuses that. It is still not written.
- **What was said beforehand, and was not so:** nothing. The reasoning
  held on both.
- **Checked:** the spike's own build passed on one tree, hashed the
  same before and after: 350 seconds, 1,736 MB; 333
  results audited, each on no axiom. The quick checks passed with this
  entry. The full check passed on the commit before this one, and was
  not run again.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** Both streams are right streams, and zlib decodes both.

**In the afternoon: the collaborator's review of steps 5 and 7, and the
owner's decisions on it.** The owner gave the review with the words
"Please address the following review issues provided by our
collaborator, and unless you have serious objections, take the
recommendations as my own decisions:".
[The review](../reviews/milestone-4-steps-5-7-review.md) and
[what was done](../reviews/milestone-4-steps-5-7-review-response.md)
are kept.

- **The assistant had no serious objection.** It ran the review's
  script here. The review's three Rocq files are closed, its six
  changed answers passed the trials as they stood, and its runs of
  zlib came out as it says.
- **The owner's decisions, which are the review's recommendations:**
  - **Data kept back:** "Add a common obligation requiring delivery
    through completed blocks whenever room permits."
  - **The drafts for a dictionary:** "Keep the phase-based structure
    and the stored-block proof technique."
  - **A raw stream:** "Initially guarantee decoding with one
    dictionary supplied before the first call. Preserve basic resource
    and accounting guarantees thereafter."
  - **The life of a stream:** "Keep the separate relation and
    explicitly require at most one successful window allocation."
  - **`Z_FINISH`:** "Extend the draining guarantee to it."
  - **Exit criteria 3 and 4:** "Accept both under the existing
    fixed-input benchmark."
  - **The same place:** "Retain as an empirical investigation. Drop it
    as a theorem required for the milestone."
  - **Reading ahead with no room:** "Keep as an explicit limitation
    and regression test for now."
  - **And:** merge step 5; correct step 7's tests and bound the window
    before it is merged.
- **Step 5 is merged into local `main`,** which is `a859d81`. Not
  pushed.
- **Two rules for data that must have been written, 25 and 26, are
  drafts in Rocq:** `spikes/streamobligations/Delivered.v`, and
  `spikes/dictionary/KeptBackRules.v` after a dictionary. 25 is of
  whole blocks, and 26 of a stored block so far, which the review
  found 25 lets by. Each run that was let by is proven refused, on no
  axiom. Tried against zlib first: 36,812 scripts and 2,541,487 calls,
  25 at 841,669 checks and 26 at 705,212, none broken.
- **The function is not proven to meet 25 or 26,** and they are not
  yet clauses of what a run must meet. Exit criterion 1 stays open.
- **Obligation 13 is of every flush value.** This changes
  `spikes/streamobligations/InflateStream.v`, which is text the owner
  had decided; nothing else of it is changed. The function is proven
  to meet it, for a zlib stream and a raw one, with a dictionary and
  without. On test it held 53 and 15 times with `Z_FINISH` in the
  trial of the obligations, and 70 and 70 after a dictionary.
- **The window is granted once at most,** in the draft of the life of
  a stream with a dictionary. The review's run of a second window is
  proven refused.
- **A raw stream given a dictionary at another time than the start
  keeps its bounds, its counters and its memory.** The draft had
  dropped every rule there. Tried against zlib first: 2,880 scripts
  and 34,872 calls. The function is proven to meet the draft so, and
  eleven more runs are proven refused. A stream that was refused
  memory stays refused after a dictionary that is granted, which zlib
  does and the manual does not say.
- **The trials of step 7 took wrong answers, and are corrected.** The
  assistant's trial of the flush rule began two bytes early at 1,890
  boundaries. Six answers changed by the review passed. `probes.py`
  now changes zlib's answers in eleven ways at each build, and each
  must be refused.
- **A dictionary given leaves the counters and `adler`:** proven of
  the function, and the program that runs zlib fails if zlib's does
  otherwise. The drafts cannot say it. And a refused dictionary
  changes nothing: proven of the function.
- **Step 5's timing was not of what the documents said.** It was of
  2,986 inputs, and the design called them "of at most 3,000 bytes".
  It is now of all 2,988 fixed inputs, both of no bytes among them:
  10.7 seconds, timed once. The test checks that each row is whole
  before it counts.
- **"The same place" is a trial of zlib and no theorem,** worded for
  what was tried.
- **What was said beforehand, and was not so:** that the flush rule
  "held of zlib 214,065 times"; that the timing was of 2,986 fixed
  inputs of at most 3,000 bytes; that 93,736 places were tried, which
  are groups; that all the drafts left out was a bound on a caller's
  loop; and that the trials refuse wrong answers.
- **Done without asking:** 25 and 26 kept apart from `meets`, in a
  file of their own; the rule for a dictionary given to a free raw
  stream, which is tighter than the review asked; `probes.py` and
  five changed answers beyond the review's; the guards around
  `inflateSetDictionary` in the program that runs zlib; and a run that
  the raw rules take and the life of a stream refuses.
- **Not done:** the proof that the function meets 25 and 26; a bound
  on a caller's loop after a dictionary; step 5's wider test of
  refusals; the other direction of "with no dictionary the life is
  what `lives` says"; and a contract for what `inflateSetDictionary`
  leaves, which is the C contract's.
- **Checked:** the full check passed on the final tree of
  code, hashed the same before and after: exit 0 in 7,094 seconds, all
  36 spikes built. In it `spikes/streamobligations` has 133 results
  audited and 9,693,075 checks against zlib, none broken;
  `spikes/wholecall` 121 results and its 32 wrong versions failing;
  `spikes/dictionary` 364 results, all 96 wrong versions failing as
  they should, and every trial passing; `spikes/callbycall` 23 results
  and its test. Each changed spike's own build passed before that, and
  the dictionary trials on every script, in 576 seconds. The 2,988
  fixed inputs took 10.7 seconds in the spike's own build and 13.1 in
  the full check, each timed once. The documents were written from
  those outputs, this line after the full check, and the quick checks
  passed on the tree with them.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** Every finding is of the draft text, of the assistant's
  tests or of its documents. zlib does what the new rules say, every
  time on test.

**In the evening: step 7 merged and pushed.** The full check had
passed on the tree of the review's corrections, and the owner said
"Yes, commit" and then "Yes, merge and push".

- **`main` is `a19858e`, here and on the remote.** The branch
  `milestone-4-step-7` went into it with no merge commit. The
  `mainline` run on it passed.
- **Said beforehand, and not so:** the assistant told the owner that
  the branch was four commits ahead of local `main`. It was ten, and
  eleven commits were pushed.

**In the night: the function is proven to meet rules 25 and 26, and
the proof found rule 25 false of zlib as it was written.** The owner
was away, with the words "I will be away until about 9:00AM. Until
then, make progress on the goals of fvzlib as best you can." The work
is on the branch `milestone-4-delivers`, not merged and not pushed. No
review has seen it.

- **Why this first.** It was the riskiest thing left in the
  milestone: exit criterion 1 was open on it, and nobody knew whether
  the function met rules that were written after it.
- **Proven, on no axiom:** whatever calls are made, the function keeps
  back no data that the two rules say it must write.
  - **A zlib stream and a raw one, with no dictionary:**
    `run_delivers` of `spikes/wholecall/WholeDelivers.v`, over four
    new files there.
  - **With a dictionary, whatever is done to the stream:**
    `the_function_delivers` and `the_function_delivers_raw` of
    `spikes/dictionary/DDelivers.v`. It stands on the first, with the
    dictionary put in front as stored blocks.
- **What the proof needed that step 4 did not have.** Step 4's
  invariant says nothing of what has been read once a copy from too
  far back is passed over. A new one, `seen`, says it then too. And
  two readings of the same bits are shown to be in a line, so that
  what the format's relation says of whole blocks can be said of the
  function's own reading.
- **Rule 25 as the assistant had written it was false of zlib.** For
  a zlib stream it took every byte after the first two for Deflate
  data. After a header that names a dictionary the next four bytes are
  the identifier. The bytes `4b 04 00`, read as Deflate, are a whole
  last block of one byte. Given `78 bb 4b 04 00` with room, pristine
  zlib 1.4 uses the five bytes, writes nothing and returns `Z_OK`; the
  rule said it must have written a byte. zlib is right.
  - **Found by the proof,** which could not be closed at the header.
  - **The trial had passed.** `held.py` checks the rules at the calls
    after the header and the dictionary, where the wording was true.
    It was written from the rules in plain words.
  - **Corrected:** the Deflate bytes of a zlib stream are those after
    a header that names no dictionary. After one that does, the rules
    say nothing until the dictionary is given.
  - **Kept:** the run of zlib, in `cases.c` of
    `spikes/streamobligations`; proofs that it meets every obligation,
    that the first wording refuses it and that the corrected one does
    not; and the run made again at every build by `wordings.py` of
    `spikes/dictionary`.
- **The two rules after a dictionary now say that the stream was
  given bytes,** as the drafts they stand beside do. They had left it
  out.
- **Ten wrong versions of the new proofs each fail in a named proof:**
  six in `spikes/wholecall` and four in `spikes/dictionary`.
- **Two runs of bad Deflate data that the text lets by are written
  out,** in `spikes/streamobligations/BadData.v`. The assistant came on
  them while reading the manual's sentences about `Z_DATA_ERROR`
  against the obligations, for step 8.
  - **The bytes:** a plain header and a block of the type the format
    keeps back, `78 9c 07`. Pristine zlib 1.4 uses the three, writes
    nothing and returns `Z_DATA_ERROR`.
  - **A decoder that never reports it** uses them, and what follows,
    and returns `Z_OK`; given nothing it returns `Z_BUF_ERROR`.
  - **A decoder that writes bytes of its own** uses them, writes `hi`
    and returns `Z_OK`.
  - **Both meet every obligation,** rules 25 and 26, the bound and the
    life of a stream: proven.
  - **Both follow from the owner's decisions of 2026-12-25,** which
    leave to the function when an error is reported and what is
    written of Deflate data that is itself bad. Neither had been
    shown as a run, and exit criterion 1 asks a run for each thing
    let by on purpose.
  - **No rule is proposed.** "A call that goes on has used bytes that
    some stream begins with" is false of zlib. A run of zlib is kept
    that returns `Z_OK` having used four bytes which hold three code
    lengths that no code can have, and refuses six bytes later. That
    no stream begins with those four bytes is proven from the trusted
    text of the format, and the run is proven to meet the
    obligations.
- **Step 8 is begun: the manual's text for the five functions is read
  sentence by sentence.** The design had it as not done since step 2.
  - **An entry for each of the 97 sentences,** in a new file,
    `trace/inflate.toml`. The check that the entries reproduce the
    manual's text passes.
  - **None is covered:** the drafts are in spikes, and the check
    takes names only from the trusted text and the C proofs. 62 are
    pending, each with the draft obligation that speaks to it and
    what the draft leaves out. 35 are not covered, each with the
    reason: advice, or what the milestone promises nothing about.
  - **`trace/waits.toml` is changed.** "The streaming model" is now
    open, as Milestone 4, where it said "not specified yet". A new
    piece of work, "the C proofs of inflate", is listed as later: five
    sentences about the fields as C values wait for it.
  - **What the reading found** is in the design under step 8: the two
    runs above; what the drafts leave to the function on purpose;
    sentences about a call made wrongly; and five places where the
    manual says less, or other, than zlib does. None of the five is a
    fault in zlib's code.
  - **A count is checked:** the number of entries, which the main
    README states.
- **Two sentences that said rule 25 is of blocks "not the last" are
  corrected,** in the design and in the obligations spike's guide. The
  Rocq never said so: the stream's last block is among the whole
  blocks it speaks of.
- **Limits.**
  - **25 and 26 are still drafts,** apart from `meets`, `dmeets` and
    `rmeets`. The owner has not read them, and the correction changes
    a draft that the owner decided is to become an obligation.
  - **Nothing is said, or proven, of a raw stream given a dictionary
    at another time than its start,** nor of data inside a block with
    codes that is not whole.
  - **That zlib meets the two rules is on test only.**
  - **Nothing here is about zlib's C.**
- **What was said beforehand, and was not so:** that rule 25 "held of
  zlib" on test, which was true of the rule in plain words and not of
  the Rocq as written.
- **Done without asking:** the correction to `Delivered.v`; the bytes
  condition in `KeptBackRules.v`; the new invariant and the proofs;
  the new run in `cases.c`; the third wording in `wordings.py`; a new
  open point for the owner in the design; and then `BadData.v`, two
  more runs in `cases.c`, and a second open point; and the entries
  for the manual's text, with the two changes to `trace/waits.toml`
  and a number added to `audit/numbers.toml`.
- **Checked:** the full check passed on the final tree, hashed the
  same before and after: exit 0 in 7,052 seconds, all 36 spikes
  built. In it `spikes/streamobligations` has 166 results audited
  and 9,693,075 checks against zlib, none broken;
  `spikes/wholecall` 156 results and all 38 wrong versions failing
  as they should; `spikes/dictionary` 390 results, all 100 wrong
  versions failing, and every trial passing. An earlier full check
  was stopped by the assistant nine minutes in, to add `BadData.v`
  and the entries for the manual's text; it showed nothing. This
  line was written after the full check, from its output, and the
  quick checks passed on the tree with it.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.** The finding is of the assistant's draft. zlib did what the
  manual says there. Where the reading found the manual and zlib
  apart, it is the manual's wording that is loose.

## 2026-12-29

**In the early hours: a caller's loop with a dictionary is proven to
end.** The owner was still away. The work is on the branch
`milestone-4-delivers`, after the night's first commit, not merged and
not pushed. No review has seen it.

- **Why this.** The sixth review listed a bound on a caller's loop
  after a dictionary as not done. Both drafts list "that a caller's
  loop ends" under what they do not say. Whether what they do say is
  enough for it was not known, and a clause found missing is better
  found before the owner reads the drafts.
- **From the drafts alone, for a stream: proven, and no clause was
  missing.** `spikes/dictionary/DLoop.v`, with no decoder in it. The
  caller calls `inflate` until a call returns other than `Z_OK`, gives
  the dictionary when it is asked for, and calls again; for a raw
  stream it gives the dictionary first. On input that begins with a
  stream of `N` bytes for `M` bytes of data:
  - **The request comes within six calls,** with the six bytes of the
    header used and nothing written.
  - **The dictionary is taken,** and the window is asked for.
  - **The loop stops with `Z_STREAM_END`,** exactly the data written
    and exactly the stream used, in `N + M + 1` calls of `inflate` at
    most.
  - **One argument serves both drafts:** ten clauses that both say of
    a call after a dictionary. Rules 25 and 26 are not among them.
- **Of the function, for any input: proven.**
  `spikes/dictionary/DCaller.v`. The caller is a program over the
  function, and its answer tells apart a stop, a count of calls that
  ran out, and a call that answered nothing.
  - **No call answers nothing.**
  - **It stops on any finite input,** each loop allowed more than
    `1033 * n + 1031` calls for `n` bytes.
  - **On a stream it ends with the data,** allowed more than
    `N + M + 1` calls. So two callers that cut differently end the
    same: the return values, the data and the bytes used.
- **What is written after a dictionary is bounded, with 1,031 more.**
  `spikes/dictionary/DExpands.v`: no more than 1,032 bytes for each
  byte used since the dictionary, and 1,031. The 1,031 is the proof's
  and may not be zlib's. The count that the whole call's proof keeps
  starts at the dictionary's length made up to a multiple of 1,032.
- **Tried against zlib,** in a new trial, `loop.py`. The loop is cut
  five ways, on zlib streams and raw ones, alone and with bytes after
  them. Every rule held in 564 loops of 120 streams,
  164,386 calls of `inflate`, and the function written out from
  Rocq answered each call as zlib did. Five rules made wrong each
  break the check, and seven answers of zlib made wrong are each
  refused.
- **Nine wrong versions of the three files each fail in a named
  proof.** The spike now has 109, and 434 results audited, each on no
  axiom.
- **Limits.**
  - **One caller:** it has the dictionary in hand and is granted the
    window. A caller that is refused the window, gives a wrong
    dictionary or gives one at another time is not here.
  - **One loop:** no `Z_FINISH`, room for a byte at every call, and
    all the input in hand.
  - **For input that is no stream the drafts give no bound.** The
    bound is of the function.
  - **The longest loops are left out of the trial,** since the
    function written out from Rocq takes long over thousands of
    calls.
  - **Nothing here is about zlib's C,** and the drafts are still
    drafts.
- **Done without asking:** the three files, the trial, the wrong
  versions, and the paragraphs in the design under step 7 and exit
  criteria 6 and 9. No draft was changed.
- **Checked:** the spike's own build, exit 0 in 661 seconds: all 109 wrong
  versions fail, 434 results are closed on no axiom, and every trial
  passed, the loop's in 356 loops of 72 streams and 85,412 calls. The
  spike's trials on every script, exit 0 in 1,279 seconds: the loop's
  in 564 loops and 164,386 calls. The mainline check, exit 0 in 1,028
  seconds. All three on one tree, hashed the same before and after,
  with another long run of the assistant's on the machine beside
  them. No other spike reads this one, so the full check was not run
  again. The documents were written after, from the output, and the
  quick checks were run on the tree with them.
- **No file of the specification changed.**
- **No zlib crash, out-of-bounds access, hang or sanitizer report was
  found.**

**Before morning: each case of set 1 run again with every request for
memory refused.** The owner was still away. On the branch
`milestone-4-delivers`, as its third commit, not merged and not
pushed. No review has seen it.

- **Why this.** The sixth review said what the test of step 5 shows of
  failures: the allocator's answers are drawn, so a request is refused
  where the draw falls. "For exhaustive coverage, replay each distinct
  granting prefix with the first actual request denied." The response
  listed it as not done.
- **What was tried first, and set aside.** A set 2: set 1, and beside
  each case drawn as granted or as a mix a twin with every request
  refused. It passed whole, in scratch: 573,174 cases and 4,872,016
  calls, none different. It is not in the tree. A new number would have meant
  that exit criteria 3 and 4, which the owner decided are met for set
  1, were no longer met of the set in the tree, on the assistant's
  word.
- **What is in the tree instead.** The test has an option,
  `--refused-again`, and the spike a target, `make test-refused`. It
  runs each case of set 1 whose answers were drawn as granted or as a
  mix, again, with every request refused, and the kept runs. 4,370
  of them are a mix that had come out with every answer a refusal,
  and are run again as they are. Nothing is drawn, the set is made as
  before, and `SET.json` is not changed. `make` runs one in 16 of
  them.
- **On every one of them the function gives what zlib gives:**
  245,608 cases and 2,087,555 calls, none different. 160,182 come to
  a request for the window, which is refused, at calls from the 1st
  to the 41st; 85,426 come to none. Every size of window from 256
  bytes to 32K is refused, at each of the three flush values.
- **In zlib a refused request is not made again.** No case comes to a
  second request, and each of the 1,145,640 calls after
  a refusal returns `Z_MEM_ERROR` having used, written and asked
  nothing. The test now fails otherwise, in this run and in the set's
  own cases with every request refused. The check is tried at each
  run on two rows made right and four made wrong.
- **The test still tells wrong answers and wrong functions.** A
  difference planted in each of the nine fields is reported and
  nothing else. The four wrong versions that are wrong about a
  refusal or about what is asked for each differ from zlib:
  `refusal-forgotten` in 3,901, `refused-counts` in 3,877,
  `asked-for-ignored` in 1,636, `asks-for-32k` in 651, of 6,000 cases
  drawn. 5 wrong versions differ in none of the 6,000 and are not
  asked to: `asks-twice`, `both-off`, `raw-window-doubled`,
  `waiting-off` and `window-kept`.
- **Limits.**
  - **The cases are the set's,** and so are the calls after the
    refusal.
  - **`inflateInit2` is still always granted its state.**
  - **Not done still, of what the review asked:** the window's size
    and what is given back compared on their own, since the
    function's driver makes both; and a check of the window asked for
    at the edge.
  - **Why the 5 wrong versions do not differ is the assistant's
    reading,** that they are wrong only with a window held. It is not
    checked.
- **Done without asking:** the option, the target, the share in
  `make`, the check of what follows a refusal, and the paragraphs in
  the spike's README, the top README, the design under step 5 and the
  response to the review. **Set 1, `SET.json` and the owner's decision
  on exit criteria 3 and 4 are untouched.** A fifth point is put to
  the owner in the spike's README: whether these cases are to be part
  of a set.
- **Checked:** the spike's own build (619 seconds, with the share of this
  run in it) and then `make mainline` (906 seconds), on the tree with
  the changes to `test.py` and the `Makefile`, the same before and
  after. The whole run was made twice, the second time with the
  check of what follows a refusal; three comments in `test.py` and
  one in the `Makefile` were reworded after it, and nothing else.
  The documents were written after,
  from the outputs, and the quick checks were then run on the tree
  with them. **The full check was not run:** no other spike and no
  tool reads this spike.
- **No file of the specification changed.**
- **In this run no zlib crash, out-of-bounds access, hang or sanitizer
  report was found.**

**Before morning: the window's size and what is given back, checked on
their own, and the window at the edge.** The owner was still away. On
the branch `milestone-4-delivers`, as its fourth commit, not merged
and not pushed. No review has seen it.

- **Why this.** It is the rest of what the sixth review asked of step
  5's test: "Window size and release labels synthesized by the driver
  warrant their own comparisons", and "Ensure valid bit settings at
  the boundary." The response listed both as not done.
- **How the review's words were read is the assistant's.** "Their own
  comparisons": a check of each row that reads nothing the driver
  makes. "Valid bit settings at the boundary": which settings zlib
  takes, and that the cases ask for those and no others. The
  collaborator may have meant more.
- **Each row is checked by the case alone,** zlib's and the
  function's apart. A request is for 2 to the bits the case asks for,
  or at 0 for 2 to the bits the header names; no second window is
  made; a window is given back exactly when one was granted. **It
  holds of every row of set 1,** 327,566 cases and 2,784,461
  calls, and of the 245,624 cases refused again.
- **The rule was tried first on zlib's saved rows,** in scratch, with
  the rule made wrong four ways: each wrong rule fails in 12,777 rows
  or more. The check in the tree is tried at each run on five rows
  made right and seven made wrong.
- **The cases have to show more.** A request at each window of each
  kind; a request with the header's window below the one asked for,
  and the same as it; a header refused for a window one bit above.
  Set 1 shows each: 12,777 requests, 34,364 requests and 154,649
  calls of the last three. The set is not changed.
- **`edge.c`, of zlib alone.** Of the settings from -17 to 15
  `inflateInit2` takes -15 to -8, 0, and 8 to 15, and refuses the
  rest. The window then asked for is 2 to the bits set, or at 0 the
  header's. With one expected answer made wrong the program fails.
- **Limits.**
  - **`AnyWindow.v` still takes any number for the window,** and
    nothing in Rocq says which are taken.
  - **The driver still makes the size and the names,** from the
    function's `window_bytes` and `window_made`.
  - **Settings above 15, for gzip, are not looked at.**
- **Done without asking:** the check, the counts, `edge.c`, its place
  in the Makefile, and the paragraphs in the spike's README, the
  design under step 5 and the response to the review. **Set 1,
  `SET.json` and the owner's decision on exit criteria 3 and 4 are
  untouched.**
- **Checked:** on the tree with the changes to `test.py`, the
  `Makefile` and `edge.c`, the same before and after: the spike's own
  build (607 seconds), the test on every case of set 1
  (2,561 seconds), every case refused again (1,281 seconds),
  and `make mainline` (887 seconds). The documents were written
  after, from the outputs, and the quick checks were then run on the
  tree with them. **The full check was not run:** no other spike and
  no tool reads this spike.
- **No file of the specification changed.**
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.**

**In the evening: the seventh review, of the branch
`milestone-4-delivers`, and the owner's decisions on it.** The
collaborator reviewed the branch at its fourth commit. The owner gave
the review with the words "Incorporate the following review notes, and
take the recommendations as my own decisions unless you find
significant issues with them:". The assistant found none.
[The review](../reviews/milestone-4-delivers-review.md), and
[what stands and what was done](../reviews/milestone-4-delivers-review-response.md).
On the same branch, not merged and not pushed.

- **The review held the merge for three faults in the tests.** None is
  a difference between the function and zlib; the review found none.
  - **The trial of the caller's loop passed with no answers from the
    function.** Now one row for each script, in order and under its
    name, and five ways of spoiling the rows each fail the trial.
  - **Eight kept runs that are granted a window had no refusal like
    them.** The 16 kept runs now go twice, as they are and with every
    request refused, and each grant has to be refused by the same
    call. What is run is kept as a count and a digest,
    `spikes/callbycall/REFUSED.json`.
  - **The check of the window's size read a header the caller had
    since changed.** It reads the header as it was given at each call,
    and follows each stream as not yet asked, granted or refused.
- **The assistant did not run those faults on the tests as they
  were.** It read the code, corrected it, and ran the review's cases
  on the corrected tests.
- **Decided, in the review's words:**
  - "Adopt the correction to rule 25 and integrate rules 25 and 26."
  - "Reconsider the bad-data decision", by "a narrow additional
    obligation that excludes this behavior for a reserved first block
    type".
  - "Remove the extra 1,031 from the dictionary expansion bound."
  - "Keep refusal testing alongside set 1. Retain the existing
    milestone decisions."
  - "Promote the table work to a separate spike. Prioritize proving
    the 852- and 592-entry capacity bounds."
- **Rules 25 and 26 are in the texts.** In
  `spikes/streamobligations/InflateStream.v`, as `delivers`, and in
  the two drafts for a dictionary, as `ddelivers` and `rdelivers`.
  `Delivered.v` is removed. What a run must meet is `obliged`, and
  with a dictionary `dobliged` and `robliged`. The function is proven
  to meet each.
- **Obligation 27 is new.** The review proved that a decoder may
  report a first block of the kept-back type rightly, at once, and
  write two bytes of its own, and meet everything written. Its rule:
  the call that has the first byte of such a block uses up to that
  byte, writes nothing, asks for no window and returns
  `Z_DATA_ERROR`.
  - **Tried against zlib first, at every window:** 135,936 schedules
    at 17 settings, both builds, and the function the same. Three
    rules made wrong and five answers made wrong are each refused.
    The review had tried it at 32K.
  - **It refuses the review's decoder and the two the assistant had
    written out,** each proven, and zlib's own run keeps it.
  - **The function is proven to keep it:**
    `spikes/wholecall/Reserved.v`. The review had called the rule a
    candidate "with a proof still owing"; with the proof done it is
    joined to `obliged`. That joining is the assistant's.
  - **Limit.** The first block only, and one kind of bad data. Not
    after a dictionary. When other bad data is reported is still the
    function's to say.
- **zlib's 30 kept runs are checked against `obliged`.** Each is a run
  of the function, call for call, by computation:
  `spikes/wholecall/WholeObliged.v`. The build fails if a kept run is
  left out.
- **The bound after a dictionary is 1,032 bytes for each byte used
  since,** with nothing more. The invariant of
  `spikes/wholecall/WholeExpands.v` carries what was there before
  apart, as the review's proof does. A caller's loop is allowed more
  than `1033 * n` calls of `inflate`.
- **The trace of the manual:** three notes that said too much are
  corrected, of `Z_FINISH`, of obligation 16 and of obligation 10.
  Nothing is sent to zlib's maintainers.
- **The design is brought up to these,** with the decisions in its
  table, and exit criteria 1, 9 and 10 reworded. "For ever", of a
  decoder that never reports a bad block, is replaced by what is
  proven: three calls.
- **The tables of codes become a spike of their own after the
  streaming work,** with the room a table needs proven first. Nothing
  of them is in this change.
- **Done without asking:** the wording of 27 in Rocq, and its joining
  to `obliged`; the lemmas for the 30 kept runs; the runner of
  `life.py` held to names; and the copy of the review in the tree
  leaves out its section on the tables in scratch and one sentence of
  the summary, and says so.
- **Not done:** a Rocq predicate for the window settings that are
  taken; an argument that the refused cases stand for every refusal;
  27 after a dictionary; the owner's five readings.
- **Checked:** the full check on the final tree of code, hashed the same
  before and after, exit 0 in 8,257 seconds with all 36 spikes built;
  then the whole of set 1, 327,566 cases and 2,784,461 calls, none
  different, in 2,647 seconds; then the whole of the refused cases,
  245,608 of set 1 and the 32 kept runs, 2,087,613 calls, none
  different, in 1,304 seconds. Each of `streamobligations`,
  `wholecall` and `dictionary` passed its own build before that, on
  the tree as it then was. The 2,988 fixed inputs took 22.3 seconds in
  the full check and 10.7 in the run of the whole set, each timed
  once. The documents were written from those outputs, and the quick
  checks passed on the tree with them. Nothing was run on the remote.
  Nothing is pushed.
- **`spikes/streamobligations/InflateStream.v` changed,** which is
  text the owner had decided. **No file of the specification
  changed.**
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.**

## 2026-12-30

**In the morning: the branch of the seventh review merged into local
`main`.** The owner had said "Merge the branch to main when the checks
complete." The three runs ended at 01:25, all passed. The assistant
was stopped before it read them, and went on when the owner said "Yes,
go on".

- **Local `main` is `32f5b2b`.** The branch `milestone-4-delivers`
  went into it with no merge commit: five commits after `a19858e`.
- **Nothing is pushed.** The remote's `main` is `a19858e`. The owner
  has not been asked for a push since the review.
- **Checked:** as the entry above says, on the tree that was
  committed. This entry is added after the merge, and the quick
  checks, `make check numbers claim`, passed on the tree with it.

**In the morning: the tables of codes as a spike, on a branch.** The
owner's decision of 2026-12-29, by the seventh review, is that the
tables become a spike of their own, with the room proven first. The
work was done in scratch in the two nights before, while the owner was
away. It is now `spikes/tables`, on the branch `tables-of-codes`,
which is not merged and not pushed.

- **It answers the first two parts of question 4 of Milestone 3, of a
  model.** A model in Rocq follows `inftrees.c`. For every complete
  code of lengths up to 15, a lookup in the model's table gives
  exactly what the specification's reader reads. With the numbers of
  symbols and the roots that `inflate` passes, the model never says
  "not enough room": 852 and 592 entries are enough.
- **The two numbers no longer rest on zlib's search.** The spike has a
  search of its own, proven to cover every complete code, and run
  inside Rocq. It comes to 852 and 592. Risk C of Milestone 3 named
  them as unchecked.
- **The model is zlib's function on every list tried:** 21,018 lists
  in the spike's build and 105,018 in the longer run, with the same
  table in every place. 26 wrong versions are told from zlib, and 8
  answers made wrong are refused.
- **The third part is not begun in the tree:** that `inflate_table`
  builds the model's table. Nothing ties zlib's C to the model but
  the test. In scratch, a VST proof shows that the C returns -1 where
  the model's two checks of the lengths refuse. It is not in the tree.
- **Limits, as the spike's guide lists them:** no one but the
  assistant has read the proofs; the room is proven at two roots in
  the default build; the lookup is the spike's own, not the code of
  `inflate` and `inflate_fast`; the callers' bounds on the lists are
  read from the source and not proven.
- **Said beforehand, and not so:** that the room would rest on zlib's
  search, proven. A search of another shape was easier to prove
  complete, and zlib's is not used.
- **Done without asking:** the spike was put together in scratch and
  brought onto a branch; the top `Makefile` names it, so `make full`
  builds 37 spikes on this branch.
- **Checked:** on the tree of code, hashed the same before and after:
  the spike's own build, exit 0 in 697 seconds, 746 MB at most, with
  all 56 wrong versions failing as they should and 73 results audited,
  each on no axiom; the test on 100,000 lists, exit 0 in 2,029
  seconds; and `make mainline`, exit 0 in 1,052 seconds. The figures
  in the spike's guide, a comment in its `Makefile`, the row in the
  top guide and this entry were written after, from those outputs, and
  the quick checks passed on the tree with them. **Not run:** `make
  full` with the new spike, and nothing on the remote.
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found** on the test's lists, which stay within
  what zlib's callers pass.

**In the morning: obligation 27 after a dictionary, on a branch.** The
record of the seventh review listed it as not done. It was worked out
in scratch in the night, while the owner was away, and is now in
`spikes/dictionary` on the branch `dictionary-reserved`, which is off
`main`, not merged and not pushed.

- **The rule:** of a stream that has taken its dictionary and has used
  none of the Deflate data, the call of `inflate` that is given a
  first byte of the reserved type returns `Z_DATA_ERROR`, has used
  that byte and no more, has written nothing, and asks for no memory.
  `drefuses` for a zlib stream and `rrefuses` for a raw one.
- **Tried against zlib first:** `reserved.py`, 23,994 scripts. The
  rule spoke once in each and held in each. Three rules made wrong
  each break the check, and three of zlib's answers made wrong are
  each refused.
- **Proven of the function, on no axiom:** `the_function_refuses` and
  `the_function_refuses_raw` in `DReserved.v`.
- **Done without asking:** `dobliged` and `robliged` take the rule as a
  third part, as 27 was joined to `obliged`. Both are drafts that the
  owner has not read. `wrong.py` was changed: a wrong version may name
  the files between the changed one and the proof.
- **Limits:** only the reserved type, and only before any data is
  used; nothing of a raw stream given a dictionary at another time
  than its start; the trial's streams are short; nothing of zlib's C.
  No review has seen it.
- **Corrected in passing:** the top guide's row for this spike said
  109 wrong versions and 434 results audited. On `main` the spike has
  110 and 437. On this branch it has 119 and 459, and the row says so.
- **Checked:** on the tree of code, hashed the same before and after:
  the spike's own build, exit 0 in 1,039 seconds, 1,665 MB at most,
  all 119 wrong versions failing as they should, 459 results audited,
  each on no axiom, and every trial passed; then `make mainline`, exit
  0 in 1,057 seconds. The row in the top guide, one sentence of the
  spike's guide on its time, and this entry were written after, from
  those outputs, and the quick checks passed on the tree with them.
  **Not run:** `make full`, and nothing on the remote.
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.**

**In the afternoon: the eighth review, of `main` and the two branches.**
The collaborator reviewed local `main` at `432cfee` and the two
branches of the morning. The owner gave the review with the words:
"Here is a review from our collaborator. Take the recommendations and
decisions as my own, unless you have a strong objection." The
assistant had none, so the review's recommendations are the owner's
decisions.
[The review](../reviews/milestone-4-branches-review.md), and
[what stands and what was done](../reviews/milestone-4-branches-review-response.md).

- **`main` is pushed,** as the review authorized: six commits, from
  `a19858e` to `432cfee`. The remote was at `a19858e` when looked at.
  The mainline run that the push started on the remote had not begun
  when this was written, three and a half hours after the push: it was
  still waiting for a runner.
- **The two branches are brought together on a branch,
  `milestone-4-eighth-review`,** by a merge. Only the history
  conflicted; both entries are kept, the tables' first. The review
  said to merge the dictionary's branch first; one branch for both
  was the assistant's choice, so that both are corrected and checked
  once.
- **The tables test is corrected.** The review took every result out
  of its decode rows and it passed. Now each answer is first checked
  to be an answer: a row for each list it is owed for, its words, its
  numbers, its 50 draws. The test spoils its good answers 22 ways and
  each is refused. The review's case fails the test. The lists that
  `inflate`'s own calls do not pass are counted and named as tests of
  the builder.
- **The dictionary trial for rule 27 is corrected.** The rule made
  wrong about memory asked for no request and one request at once;
  it now asks for one, and an answer made wrong the same way is
  added. Every row is first checked to be the trial's, and is spoiled
  four ways. Each script is run again with two calls that give no
  input between the dictionary and the data: 47,988 scripts. The
  function is run on those with a window of 15 bits, 5,580.
- **A life with every obligation:** `lives_obliged`, and
  `dlives_obliged` and `rlives_obliged` with a dictionary. The review
  proved that `lives` takes a life that breaks obligation 27. The
  function is proven to have all three. `lives`, `dlives` and
  `rlives` are kept for the proofs that stand on them.
- **The bound of 1,032 does not follow from the obligations:** the
  review's example, kept as `Expansion.v` of the obligations spike.
  The bound stays apart; the design now says it is proven of the
  function and not of zlib's C, and that a caller is to be given it.
- **The review's proofs are taken in:** `Expansion.v`; in the tables
  spike `Returned.v`, `Refused.v` and `Review.v`; in the dictionary
  spike `DLifeObliged.v`.
- **Texts corrected:** "1 to 24" is 0 to 10, 13 and 15 to 24; a
  comment that named the wrong obligations; the exclusions of the two
  drafts, which now name rule 27; `RFree` said precisely; the count
  theorem of the tables stated narrowly.
- **Done without asking:** the one branch; `Taken.v` brought from
  scratch into `spikes/callbycall`, the predicate for the window
  settings that three reviews asked for; `WholeLife.v`, the
  assistant's proof that the function's life has every obligation;
  ten wrong versions for the new proofs; the function compared
  inside `reserved.py`; the edits to the design.
- **What the assistant had said that was not so** is listed in the
  response: eight things, the passing tables test and the broken
  memory rule first among them.
- **The five readings stay the owner's.** The review recommends
  keeping each design.
- **Not done:** the dictionary spike's `trial-all`; `safe` tied to
  the steps of `make`; anything more of zlib's C; an argument that
  the refused cases stand for every refusal.
- **Checked:** on the tree of code, hashed the same before and after:
  `make full`, exit 0 in 8,352 seconds, all 37 spikes built, each
  audit on no axiom and every wrong version failing as it should; then
  the tables test on 100,000 lists, exit 0 in 2,032 seconds, none of
  105,018 lists different. The spikes' guides, the rows in the top
  guide, the copy of the review, the response and this entry were
  written after, from those outputs, and the quick checks passed on
  the tree with them. **Not run:** the dictionary spike's `trial-all`;
  `test-all` and `test-refused` of `spikes/callbycall` on this tree;
  and on the remote nothing but the push of `432cfee`.
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.** The review reports none.

**In the evening: the branch of the eighth review merged into local
`main`.** The review, taken as the owner's decision, said of each
branch to correct it and then merge. The full check and the tables
test on 100,000 lists ended at 17:26, both passed.

- **Local `main` is `1134fde`.** The branch `milestone-4-eighth-review`
  went into it with no merge commit: four commits after `432cfee`,
  the two of the morning's branches, the merge that joins them, and
  the review's corrections.
- **Those four commits are not pushed.** The remote's `main` is
  `432cfee`. The review's authorization was of the six commits to
  `432cfee`; the owner has not been asked for a push of what came
  after.
- **The mainline run on the remote for `432cfee` had still not begun
  at 17:31,** three and a half hours after the push. It waits for a
  runner.
- **Checked:** as the entry above says, on the tree that was
  committed. This entry is added after the merge, and the quick
  checks, `make check numbers claim`, passed on the tree with it.

## 2026-12-31

**In the night: `inflate_table` proven of zlib's C, as two spikes on
a branch.** The owner had said, on the evening of 2026-12-30: "I will be
away until about 8AM. Until then, make progress as best you can." The
tables spike had left one part of question 4 of Milestone 3 open, and
called it the largest risk of the three: that zlib's `inflate_table`
builds the model's table, in VST. The assistant took it up, by the
owner's rule of 2026-12-19 that the riskiest steps come first. It was
done in scratch and is now two spikes, `spikes/tableproven` and
`spikes/switchended`, on the branch `inflate-table-proven`, which is
not merged and not pushed.

- **For two of the three kinds of code, zlib's function does what the
  model says:** `body_inflate_table`. The function is zlib's with its
  four structure copies split. For every list of lengths of 15 at
  most, with no more symbols than the kind has, it returns 0 with the
  model's table written, `*table` moved on and `*bits` set to the
  model's root; -1 with nothing changed where the model refuses; and 1
  where the room is not enough. The kinds are the code of the code
  lengths, and literal and length codes.
- **Distance codes are not proven of zlib's function.** The last case
  of its `switch` runs off the end with no `break`. VST's rule for a
  `switch` gives no way out of a last case that does: its
  `switch_ret_assert` has `RA_normal := FF`. This is a limit of VST's
  rule and no fault of zlib's.
- **With a `break` added there, the same proof goes through for all
  three kinds:** `body_inflate_table_ended`. The two proofs are one
  text but for eight places, and the build checks that. That function
  is not zlib's.
- **A `break` at the end of a `switch` is proven to keep a program's
  behaviour,** in `spikes/switchended`: `switches_ended_behaviour`. A
  transformation of Clight gives the last case of a `switch` a
  `break`, in the functions named, where that case does not already
  end by leaving. If the program so changed never goes wrong, then
  whatever the program as written does, the changed program does. The
  proof has the shape of the two transformations in `proofs/lib`, and
  rests on nothing those do not. The transformation makes, from zlib's
  function, the one proven for every kind:
  `ended_is_the_transformation`.
- **A small whole program is taken through it:**
  `written_never_goes_wrong`. `last.c` is ours, with a `switch` of
  zlib's shape. VST verifies it with the `switch` ended, and the
  theorem carries that to the program as written. No program with
  `inflate_table` in it is taken through, so distance codes are still
  not proven of zlib's function.
- **Of zlib's 12 `switch`es, 9 run off the end,** by a count in Rocq
  over the translated functions. `inflate`, `inflateBack` and
  `inflate_table` have one each. The one in `inflate` is its `switch`
  on the type of a block, at line 729 of `inflate.c`, which is read
  from the source. So a proof of `inflate` in VST will meet the same.
- **VST's rule has a second gap, of the same kind.** A `switch` with
  no `default`, taken for a value that no case names, runs no case,
  and the rule gives no way out of that either. The transformation
  does not help there. A contract has to rule such values out, as the
  one for `inflate_table` does.
- **The program's four constant tables are computed to be given the
  model's values,** in `Constants.v` of `spikes/tableproven`. The
  contract still takes their contents in memory as a premise.
- **The room is a premise of the contract, and can be had:** by zlib's
  own check, 852 and 592; and for the code of the code lengths at a
  root of 7 with lengths of 7 at most, 128. These are of the model.
- **The contract is the assistant's.** No one else has read it or the
  proofs. Nothing here is text to be trusted.
- **Not proven:** that any caller keeps the contract; that the two
  constant tables still hold their values at a call; anything of an
  execution of zlib. The proof is of the split function, and the theorem
  that a split program behaves as the program written,
  [T0004](../../ledger/T0004-structure-copies.md), is about whole
  programs; no whole program is joined here.
- **In `spikes/tableproven` 147 results are audited,** 127 on no axiom
  and 20 on the six allowed. 24 wrong versions each stop a named
  proof: 10 of what the contract says the function returns and writes,
  6 of what it asks of the caller, 1 that allows distances, 1 that
  gives zlib's own `switch` to the proof of the ended one, 1 that says
  the transformation gives zlib's own function back, 1 of the constant
  tables, and 4 of the room.
- **In `spikes/switchended` 36 results are audited,** 25 on no axiom
  and 11 on the six allowed axioms and the five that results about
  executions may use. 8 wrong versions each stop a named proof: 3 of
  the transformation, 2 of the relation the proof keeps, 1 of the
  theorem with its premise taken away, and 2 of the small program.
- **For the owner to decide:** what to do about the `switch`. The
  transformation could be taken into `proofs/lib`, as a third
  transformation there with a ledger entry, and its theorem read. A
  patch of one line to `inftrees.c` is the other way, and `inflate.c`
  would want one too. Or distance codes are left out of what is proven
  of the C.
- **What the assistant had said that was not so:** that the whole
  function was unlikely to be proven in a night; and, by saying
  nothing of it, that VST would take the function's `switch`.
- **Done without asking:** the branch; the two spikes and their
  names; two rows in the top guide; two notes in the tables spike's
  guide that this part is taken up; and the transformation, its
  proof, the count and the small program, which no one had asked for.
- **The two runs on the remote that the record left open both
  passed.** The mainline run for `432cfee` began at 18:20 on
  2026-12-30, after waiting four hours and twenty minutes for a
  runner, and passed at 18:45. The five commits to `581d50d` were
  pushed that evening on the owner's word, "Yes, push", and the run
  for `581d50d` passed at 23:14.
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.**
- **Checked:** `make full` with all 39 spikes, exit 0 in 7,775
  seconds, on the tree with everything above but this bullet, hashed
  the same before and after. In it `spikes/tableproven` took 1,104
  seconds and 2,437 MB, and `spikes/switchended` 50 seconds and
  1,190 MB; the counts of results and wrong versions are from its
  output. Then this bullet was added, and the quick checks, `make
  check numbers claim`, passed on the tree with it. **Not run:** the
  tables spike's test on 100,000 lists, the dictionary spike's
  `trial-all`, and `test-all` and `test-refused` of
  `spikes/callbycall`; nothing they read is changed.

**Later the same night: a whole program that asks for a distance
table, proven as written.** The entry above left distance codes
proven of no program with `inflate_table` in it, and no caller proven
to keep the contract. The assistant took both up in what was left of
the night, in scratch and then in `spikes/tableproven`, as a second
commit on the same branch.

- **`client_never_goes_wrong`:** `inftrees.c`, as zlib compiles it,
  with a `main` of ours after it, never goes wrong. `main` asks
  `inflate_table` for the table of a distance code of two symbols,
  with the room zlib keeps, 592 entries.
- **How:** the client's `inflate_table` is computed to be zlib's. The
  split of copies and then the `break` make of it the function proven
  for every kind. VST verifies the whole program so changed. The
  theorem of `spikes/switchended` takes the `break` away, and
  [T0004](../../ledger/T0004-structure-copies.md) puts the copies
  back.
- **`main` keeps the contract,** in VST: `body_main`. The room is by
  `room_dists`. The two constant tables are what the program is given
  when it starts, so for this program they are no premise.
- **Its hypotheses are in the statement:** the two of
  `proofs/lib/Executions.v` and `outside_calls_within_reach` of
  `proofs/lib/Reach.v`.
- **VST's start of `main` did not end.** It unpacks every variable of
  the program, and `inftrees.c` has the fixed tables of
  `inflate_fixed`, 512 and 32 entries of three fields. It was stopped
  after forty minutes. `leave_globvar` leaves a variable as it is
  given, and the start of `main` is done by hand with it. A proof of a
  `main` over `inflate.c` would meet the same.
- **Limits:** one small program of ours, one list of two lengths, one
  call. The statement is that it does not get stuck; that `main`
  returns 0 is in VST's postcondition only. `inflate_fixed` is given a
  contract that can never be used. The client is one file that
  includes `inftrees.c`, not that file compiled apart and linked. No
  caller in zlib is proven to keep the contract. The contract of
  `main` and the two statements are the assistant's and unread.
- **In `spikes/tableproven` 165 results are now audited,** 137 on no
  axiom and 28 on axioms that are allowed: the six, and for the
  client's executions the five that such results may use. 28 wrong
  versions each stop a named proof; the 4 new ones are of the client.
- **Done without asking:** the client, its contract for `main`, and
  the second commit on the branch.
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.** The start of `main` that did not end
  is VST's tactic at work in Rocq, and no run of zlib.
- **Checked:** the spike's own build, `tools/build_spike.py
  tableproven`, exit 0 in 1,086 seconds, on the tree's code as
  committed; the counts are from its output. Then `make mainline`,
  exit 0 in 889 seconds, on the tree with everything above but this
  bullet, hashed the same before and after. Then this bullet was
  added, and the quick checks, `make check numbers claim`, passed on
  the tree with it. **Not run:** `make full` on this tree. The full
  check of the entry above ran before the client was added; since
  then only `spikes/tableproven` has changed in code, and no spike
  reads it.

## 2027-01-01

**The collaborator's review of the branch `inflate-table-proven`, and
the changes it recommends.** The owner gave the review on 2027-01-01
with the words: "Incorporate the changes recommended by the following
review by our collaborator, unless you find issues with the review. I
will be away until 5:30PM, so after you do that, work autonomously to
advance the goals of fvzlib until then."
[The review](../reviews/inflate-table-review.md), and
[what stands and what was done](../reviews/inflate-table-review-response.md).

- **The assistant found no issue with the review.** It read each
  finding against the files, and each is as the review says. The
  review found no flaw in the two results in VST, in the client's
  argument, or in the direction of the simulation.
- **The owner's words are taken as of the changes.** They are not
  taken as the owner's acceptance of the contract or the theorem, as a
  decision about the `switch`, or as a word to merge. The review keeps
  those apart too.
- **The audit let through what it should have refused.** Both spikes
  hold proofs of C contracts and theorems about executions, and were
  checked against the six allowed axioms and the five for executions
  together, for every result. A proof in VST that rested on one of the
  five would have passed. None did: the review checked each of the 201
  results.
- **Each spike now has two audit files.** `AxiomAudit.v` is held to
  the six, and has every proof in VST. `ExecutionAudit.v` has the
  results about executions, which may also rest on the five. The build
  fails unless every lemma, theorem and example of the spike is in one
  of the two.
- **`tools/check_axioms.py` is stricter for every directory.** It
  refuses the proof of a contract, a lemma named `body_`, that rests
  on one of the five, whatever list it is given. It looks for each such
  proof under the name of its file; a script that modules are made
  from, as in `spikes/onescript`, is looked for in a printed module
  whose file names it. And it tests itself, on twelve small cases,
  first thing in `make proofs`. The ten other directories that give
  the list for executions and are built pass as they are.
- **The first full check failed, on `spikes/onescript`.** The rule for
  where a contract's proof is printed had been made stricter after it
  was tried on the other directories, and it refused that spike's four
  scripts. The rule was corrected as the line above says, tried on all
  42 audited directories, and the full check run again from the start.
- **The three results are told apart** in both guides and in the top
  guide: in VST, zlib's function with its copies split, for two kinds
  of code; in VST, that function with a `break` added, for all three;
  and of one whole program as written, under three hypotheses about
  outside calls, that every behaviour does not go wrong and is one of
  the verified program. The hypotheses are named with the right files:
  two are in `proofs/lib/Soundness.v`, where the guide had said
  `Executions.v`.
- **The contract says the size of a table that is built:** it is no
  longer than the room. The review's patch is applied as given. Both
  proofs of the function compile with it, and the client's compile
  unchanged.
- **The review's proofs are taken in.** `same_behaviours_if_ended_safe`:
  under the premise of the `switch` theorem, the two programs have the
  same behaviours. `room_exact_on_success`: where a table is built,
  the room is exactly that the table fits. `enough_after_lens`: room
  for a table of distance codes after one of literal and length codes,
  in 1,444 entries. Three cases at the room's edges. And `first_read`
  and `linked_read`: every entry a decoder reads is in the contract's
  memory as the model has it.
- **The count of `switch`es is said of the text.** In nine of zlib's
  twelve the last case does not end by leaving. Four of the nine, in
  `zlibCompileFlags`, cannot be reached on this target. All fifteen
  translated files are counted, and the build checks that none is
  left out.
- **`Count.v` of the switch spike is renamed `SwitchCount.v`.** The
  table spike reads that spike and `spikes/tables`, which has a
  `Count.v` too.
- **In `spikes/tableproven` all 176 results are audited:**
  172 held to the six, with 148 on no axiom and 24 on the six; and 4
  about the client's executions. 34 wrong versions each stop a named
  proof; the 6 new ones are of the size, the room by the table built
  and what is read back.
- **In `spikes/switchended` all 58 results are audited:** 48 held to
  the six, with 41 on no axiom and 7 on the six; and 10 about
  executions. 10 wrong versions each stop a named proof; the 2 new
  ones are of the converse and of the count over the other files.
- **The review's recommendations to the owner are recorded and not
  taken as decided:** to take the transformation into `proofs/lib`
  with ledger entry T0005 after the owner has read it, leaving zlib
  unchanged and keeping distance codes; to accept the contract's
  shape; to merge the branch as exploratory work; and to keep each of
  the five designs whose readings are owed.
- **What the assistant had said that was not so:** that each result
  was held to the axioms it should be; "Every result" in the switch
  spike's audit, with 17 lemmas not printed; that two of the client's
  hypotheses are in `Executions.v`; that nine `switch`es "run off the
  end"; that -1 comes "with nothing changed", where the work area is
  not said; and that 1 is returned "where the room is not enough",
  where it is zlib's own limit.
- **Done without asking:** the rule that every result is printed; the
  stricter rule made to hold in every directory; the script that
  checks every file is counted; eight wrong versions; a shorter proof
  in `ReadBack.v`, which the size clause allows; and the checker's own
  test in `make proofs`.
- **Not done:** no merge and no push; the transformation is not moved
  to `proofs/lib`; the next client the review describes; the client's
  start of `main` taken by name; `make build-check` for `inftrees.c`.
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.** No finding of the review is of zlib.
- **Checked:** `make full` with all 39 spikes, exit 0 in 8,749
  seconds, on the tree with everything above but this bullet and the
  checks section of the response, hashed the same before and after;
  the counts are from its output. That was the second run. The first
  failed after 1,252 seconds on `spikes/onescript`, as said above.
  Then the two texts were filled in, and the quick checks, `make check
  numbers claim`, passed on the tree with them. **Not run:**
  continuous integration; nothing is pushed.

**Later the same day: two clients that read back what `inflate_table`
wrote, as a spike on a second branch.** While the owner was away, as
the step the review names next. It is
[spikes/tableread](../../spikes/tableread/README.md), on the branch
`inflate-table-client`, which stands on `inflate-table-proven`.
Neither branch is merged or pushed. Nothing here is text to be
trusted, and no one but the assistant has read it.

- **`readone.c`** asks for a distance table and reads back what was
  returned, the root, where the pointer stands, and both entries: nine
  checks. It is the table spike's client with the data read.
- **`readtwo.c`** holds one array of 1,444 entries. It asks for a
  literal and length table at its start, with a root of 9, and a
  distance table where the first ended, with a root of 6, as `inflate`
  does. It reads back both roots, where each table ends, the link at
  entry 511 of the first table, the two entries at the offset read
  from the link, and both distance entries: 21 checks.
- **Each `main` returns the number of the first check that fails, and
  0 if none does. In VST each is proven to return 0:** `body_main` in
  `OneMain.v` and in `TwoMain.v`. Each value comes from the
  postcondition of the call and the model's answer, by computation.
- **The second call is given what the first left.** The array is
  split where the first table ends, and 930 entries are room for any
  distance code by the collaborator's `enough_after_lens`. The size
  clause the review asked for is what lets the array be split.
- **Of each client as written: it never goes wrong,** under the three
  hypotheses of the table spike's client. That `main` returns 0 is in
  VST's postcondition and is not in that statement. The project has no
  theorem yet that carries what `main` returns to executions.
- **Compiled and run against zlib, both clients return 0,** with the
  address and undefined-behaviour sanitizers and no report; and each
  of 8 clients with one check made wrong returns that check's number.
- **15 wrong versions each stop the proof named.** Nine are a client
  that expects something that is not so or reads past the array: the
  C is changed and translated again, and `body_main` fails. Eight of
  those nine are the clients that are also run.
- **41 results are audited:** 33 against the six, 26 on no axiom and 7
  on the six; and the 8 about executions apart.
- **Three steps of VST took minutes each, and each has a way round.**
  Taking in a call's result ran the model inside the proof, and for
  the table of 514 entries did not end; `cancel` took 280 seconds to
  turn an array of 592 entries into one of which nothing is said;
  `sep_apply` took 500 seconds to join two parts of an array. The two
  proofs of `main` took 340 and 650 seconds, and take 22 and 63.
- **Limits:** two clients with their codes fixed in their text; small
  tables, one link; not `inflate`, and nothing is decoded; the code
  lengths are in two arrays where `inflate` has one; each client is
  one file that includes `inftrees.c`; no caller with codes from its
  input, for which the values cannot come by computation.
- **What the assistant had said that was not so:** nothing said
  beforehand expected the three slow steps. The assistant expected VST
  to refuse a load through an entry it could not compute; it takes it.
- **Done without asking:** the second branch; the spike and its name;
  the two clients and the contract of each `main`; the run against
  zlib; its entries in the top `Makefile` and `.gitignore`; a row in
  the top README.
- **Not done:** `DistMain.v` of the table spike keeps its own start of
  `main` and its slow `cancel`, 329 seconds; nothing is moved to
  `proofs/lib`.
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.**
- **Checked:** the spike's own build, `tools/build_spike.py
  tableread`, exit 0 in 796 seconds and 2,573 MB at most, on the
  spike's code as committed; the counts are from its output. Then
  `make mainline`, exit 0 in 897 seconds, on the tree with everything
  above but this bullet, hashed the same before and after. Then this
  bullet was added, and the quick checks, `make check numbers claim`,
  passed on the tree with it. That the top `Makefile`'s list names
  every directory of `spikes/`, and everything the new spike reads,
  was checked by a script of the assistant's and not by `make`.
  **Not run:** `make full` on this tree. The full check of the entry
  above ran on the commit below this one; since then only
  `spikes/tableread` is added, and no spike reads it. Continuous
  integration is not run; nothing is pushed.

**Late in the evening: the collaborator's second review, and the
checker made stricter again.** The owner gave the review with the
words: "Take a look at the review comments below and treat them as my
own unless you find mistakes. I'll be away until 8:30AM. Proceed
independently until then." It is of `9f711a4` on this branch and of
`c567c4a` on the branch above it, `inflate-table-client`.
[The review](../reviews/inflate-table-followup-review.md). What stands
and what was done with each point is in the response, which is on the
branch above with the changes to that branch.

- **The assistant found no mistake in the review.** It ran the
  review's ten cases against the checker as it stood: five passed that
  should have been refused, as the review says. It ran the review's
  case of the count of `switch`es: a file left out of the count and
  named in a comment was taken as counted, as the review says.
- **How the owner's words are taken.** The review's recommendations
  are the owner's decisions: to merge both branches into local `main`,
  this one first, after the changes below; to choose the
  transformation for the `switch`, leaving zlib unchanged and keeping
  distance codes; to accept the shape of the contract as revised; and
  to keep each of the five designs whose readings are owed. **The
  review puts the owner's own reading before the move of the
  transformation to `proofs/lib` with ledger entry T0005, and says of
  the five that "Your own readings remain open."** So no reading is
  taken here as done, and the transformation is not moved. The words
  are not a word to push.
- **The check that every result is printed could pass with one left
  out.** Five ways, each the review's:
  a print in an audit file that no build compiles was counted; a file
  that only mentioned another file's name, in a comment, was taken as
  made from it, which let one contract's proof stand for another's; a
  `Local Lemma` was not seen; a result inside a module of a file could
  stand for one outside it of the same name; and a result printed in
  both audit files was counted twice. **None of these had happened:**
  the review checked the results of the three spikes against Rocq's
  own index, and each of the 275 is printed once.
- **`tools/check_axioms.py` is written again where it finds what is
  proven and what is printed.** The review gave a patch. The assistant
  did not apply it as given: it wrote the same changes and some more,
  and the review's ten cases are among the checker's own. What it now
  asks, for every directory:
  - an audit file holds nothing but `Require` and `Print
    Assumptions`, and no `Require Import`, so nothing it defines or
    opens can stand in the place of a printed name. All 44 audit files
    of the repository were so already;
  - no result is printed twice;
  - the directory holds no file named `*Audit.v` that the run does not
    compile;
  - a module is made from a script only if it is named `made_`, says
    in its first line which script, and ends with the script's whole
    text. That is what `spikes/onescript/form.py` writes.
- **What it asks where every result has to be printed,** with
  `--complete`, which the two spikes of this branch give:
  - both audit files are compiled in one run, `AxiomAudit.v` against
    the six and `ExecutionAudit.v` against the five more. The option
    `--audit`, which named the second file in a run of its own, is
    gone;
  - a result is looked for as `File.name` exactly;
  - no result is in both files, and no proof of a contract is in the
    second, whatever it rests on;
  - no file opens a module of its own, and no file has the name of a
    file of another directory loaded under the same logical name.
- **What is proven is found in the text with comments and strings
  taken out,** wherever on a line the word stands, and whether or not
  `Local`, `Global`, `Program` or an attribute comes first. **A proof
  that ends a `Definition` or an `Instance` is still not found,** and
  the checker's own text says so. The one such proof that matters in
  the spikes of these two branches, `TwoMain.first_table` of the branch
  above, is printed by hand.
- **The checker's own test has 31 cases, where it had 12.** The five
  ways above are each a case, with the review's controls, and so are:
  a lemma that does not start its line, a print that is only in a
  comment, an audit file that proves a lemma of its own, and a closed
  proof of a contract in the second file.
- **The count of `switch`es is checked by statement.** `units.py` of
  the switch spike now counts a file only where the statement of an
  example applies the count to it, with comments taken out, and asks
  that each is counted once. It tries six changed copies of the count
  at each build, and each has to be refused for its reason.
- **What the assistant had said that was not so:** that the build
  "fails unless every lemma, theorem and example of the spike is
  printed in one of the two files". It could pass with one not
  printed, in the five ways above.
- **Done without asking:** everything in the checker beyond the
  review's patch, which is the rule for what an audit file may hold,
  the text read without comments and strings, a lemma found anywhere
  on a line, the refusal of a file's own module and of a shadowed
  name, a closed contract refused in the second file, and the option
  `--audit` taken away; and the test of `units.py` on changed copies.
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.** No finding of the review is of zlib.
- **Checked:** the checker's own test, 31 of 31 cases as they should
  be; the checker run, compiling each audit, on every directory of
  `proofs/` and `spikes/` that has one, 41 directories and 2,285
  results, each with exit 0, in 2,218 s; `make survey`, which runs the
  checker its own way, exit 0 in 56 s; the switch spike's own build,
  exit 0 in 50 s; and `make check numbers claim`, exit 0 in 37 s. The
  table spike's own build and `make full` were not run on this commit.
  They are run on the branch above it, which has this commit.

## 2027-01-02

**In the night: the second review's changes to the reading
clients.** The rest of what
[the collaborator's second review](../reviews/inflate-table-followup-review.md)
asked before merging, on the branch `inflate-table-client`. What was
done with each finding is in
[the response](../reviews/inflate-table-followup-review-response.md).

- **The first branch's revision is merged into the second** as a merge
  commit, so that the commits the review names keep their names. The
  history file had an entry from each branch for 2027-01-01; both are
  kept, in the order they were written.
- **The reading clients' audit is run once, over both files.** The
  second run, with `--audit`, is taken out of the spike's Makefile, as
  on the first branch.
- **The guide no longer says the size clause is used there.** Both
  proofs of `main` set the inequality aside and take the sizes from
  the model by computation. The guide now says so in the review's
  words.
- **The guide says the second client's first code is not one `inflate`
  can pass:** it has 11 symbols, and `inflate` asks for 257 and more,
  with a code for the end of a block.
- **Decided, by the review taken as the owner's:** both branches are
  to be merged into local `main`, the first and then the second, when
  the full check of the two together has passed; the
  transformation is the answer to the `switch`, with zlib unchanged
  and distance codes kept, and moves to `proofs/lib` with ledger entry
  T0005 after the owner has read it; the contract's shape as revised
  is accepted; the two contracts for `main` are accepted for their
  purpose; each of the five earlier designs is kept. **No reading is
  recorded as done.** The review says "Your own readings remain open."
- **Not done, and named by the review as able to follow the merge:**
  one tactic for the clients' globals by name, and the generated type
  name `__1195` kept in one place. The review's two proofs of the
  general split and its block of 23 bytes are not in these branches;
  they go with the next client, which takes its codes from outside.
- **Not pushed.** The owner's words were to treat the review as the
  owner's own, and the review asks for local merges.
- **In this work no zlib crash, out-of-bounds access, hang or
  sanitizer report was found.**
- **Checked:** `make full` on the tree of the two branches together,
  hashed the same before and after: exit 0 in 9,581 seconds, all 40
  spikes built. In it the checker's own test, 31 of 31 cases; the
  reading clients' 15 wrong versions, each failing as it should; and
  their audit in one run, 33 results against the six and 8 about
  executions. Before it, the reading clients' audit by itself, exit 0
  in 133 s. After it, `make check numbers claim`, exit 0, on the tree
  with these figures written in.

**In the night: both table branches merged into local `main`.** The
second review, taken as the owner's decision, said to merge both, the
first and then the second, after its changes. The full check of the
two together ended at 02:55 and passed.

- **Local `main` is `c5c87ee`.** The branches `inflate-table-proven` and
  `inflate-table-client` went into it with no merge commit of their
  own: seven commits after `581d50d`, which are the four of the
  first branch, the reading clients, the merge that joins the two, and
  the second review's changes to the reading clients.
- **Those commits are not pushed.** The remote's `main` is `581d50d`.
  The review asks for local merges, and the owner has not been asked
  for a push of these.
- **Nothing else is changed by the merge.** The transformation for
  the `switch` stays in its spike until the owner has read its
  theorem. No reading is recorded as done.
- **Checked:** as the entry above says, on the tree that was
  committed. This entry is added after the merge, and the quick
  checks, `make check numbers claim`, passed on the tree with it.

**In the morning: the collaborator's review of the three spikes about a
dynamic block's tables, and a gap closed in the check of the axioms.**
[The review](../reviews/dynamic-tables-review.md) is of local `main`
at `2aca761` and of the three branches above it. The owner gave it with
the words "Collaborator's recommendations. Take them as my own if there
are no mistakes in them". What was done with each finding is in
[the response](../reviews/dynamic-tables-review-response.md).

- **The assistant found no mistake in the review,** so its
  recommendations are the owner's decisions: to push `main` once the
  checker's gap is closed; to keep the three spikes and merge the three
  branches in order after their corrections, with one `make full` on
  the three together; to go on path by path, with the conditions a
  dynamic header begins and ends with said once; and to keep the
  earlier positions on the `switch`, the builder's contracts and the
  five readings. No reading is taken as done.
- **A comment could hide a result from the check.** The checker took
  comments out of a file leaving nothing where they stood, so it read
  `Lemma(* c *)name` as the one word `Lemmaname`, and a lemma written
  so could go unprinted. A space now stands where a comment began. The
  checker's own test has 33 cases, where it had 31; the checker as it
  was takes the two new ones.
- **Nothing in the tree was hidden this way.** Of the 576 tracked Rocq
  files at the tip of the three branches, the checker as it was and as
  it is read the same results, modules and audit sentences.
- **This entry is of `main` only.** The three branches' corrections
  are in the entries after it.
- **Checked:** `make mainline` on the tree that was committed but for
  this line, hashed the same before and after: exit 0 in 902 seconds,
  with the checker's own test at 33 of 33 cases. Then the quick
  checks, `make check numbers claim`. The spikes' audits are not run
  again here: the checker reads the same from every file, and they are
  run in the full check of the three branches together.
