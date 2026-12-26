# The reviews of the specification of Milestone 2: what stands, and what is the owner's to decide

Written 2026-12-25 by the assistant, for the owner.

The owner's collaborator, a language model, reviewed the four trusted
files of Milestone 2 and the assistant's
[account of them in plain words](milestone-2-specification-account.md),
by [the list](milestone-2-specification-review-list.md) written for
that. It did so twice on 2026-12-25, at commit `fde67a1`:

- [the first review](deflate-specification-review.md), with findings
  S1 to S7 on the specification and A1 to A12 on the account;
- [the follow-up](milestone-2-specification-review-findings.md), with
  findings F1 to F4 and a table of corrections to the account.

The reviewer says the follow-up is not a second blind reading: it had
seen the account in the first.

## In short

- **The reviewer recommends keeping the four differences, and found no
  fifth** in which complete streams decode, and no call with separate
  storage whose result the specification forbids. Those are results of
  bounded tests.
- **Every finding stands.** The assistant checked each against the
  text in Rocq and in zlib's source, and ran the main cases again
  against pristine zlib 1.4 and both decoders in Rocq. Each came out as
  the reviewer says.
- **Nothing in the four files is found wrong.** Four findings say the
  specification is unclear or weak where the streaming model will
  stand on it: the window, the two lengths, what a failed call
  promises, and memory.
- **The account was wrong or thin in twelve places.** All are
  corrected in it. This is the second account by the assistant that a
  check found wrong on the day it was written.
- **No file of the specification was changed, and nothing was sent to
  anyone.** Those were put to the owner, with a recommendation each.
  **The owner decided five of them the same day:** see
  [What the owner decided](#what-the-owner-decided) at the end. The
  review's inputs are now fixed tests.

## The four findings about the specification

### F1: the window (S1 of the first review). Unclear

- **What the files say.** The window size in the header is read and
  limits nothing. A distance may reach back as far as the output goes,
  to 32,768. That is reading note Z1.
- **What the reviewer found.** A stream of 14 bytes whose header names
  a window of 256 bytes and whose last copy reaches back 257. Both
  decoders in Rocq take it. `uncompress` takes it. **With a window of
  256, asked for by `inflateInit2` with 8 or with 0, the same build of
  zlib takes it or refuses it according to where the caller pauses.**
- **Run again by the assistant.** With all the input given and room
  for all the output, zlib takes it at every window. With a window of 8
  or 0 bits it answers "invalid distance too far back" when the first
  call is given 7 or 8 bytes of input, or room for 257, 258 or 259
  bytes of output, and at no other place to pause. With 15 bits it
  never fails. The stream whose copy reaches back 256 never fails.
- **Why.** Within one call a copy can reach output that the call has
  written. Between calls zlib keeps only as much history as the window
  it was asked for. The check of a distance against the header's
  window is compiled only with `INFLATE_STRICT`.
- **What it means.** The claim for the window of 32K is untouched. A
  claim that "the result does not depend on where the caller pauses"
  is false for smaller windows without a condition that enough history
  is kept. The streaming model has to tell apart the window the header
  names, the window the caller asked for, the history kept, and the
  output of the present call.

### F2: two lengths in one variable. Unclear

- **What the files say.** `uncompress2_spec` gives back two lengths:
  what was written and what was used.
- **What the reviewer found, and the assistant ran again.** Given one
  variable for both, `uncompress2` succeeds on a stream of ten bytes
  for `aa` and leaves 2 in the variable. The length used, 10, is lost.
  The manual does not say the two must differ.
- **What it means.** The relation can stay. The C contract has to ask
  that the two lengths are separate from each other and from the
  buffers. In VST that is how a contract is normally written.

### F3: what a call that fails promises (S3 and S4). Weak

- **What the files say.** On any error, nothing of either length. For
  a source that begins with no stream: either of two errors at any
  room, and nothing of the destination. Reading notes Z2 and Z3.
- **What zlib does,** in the seven calls of the review, which the
  assistant ran again with the same results. It reports what it
  consumed and produced. An empty source gives "data error". A header
  that asks for a dictionary gives "data error" with six bytes used. A
  wrong checksum gives "buffer error" while there is no room, and "data
  error" once there is. In 5,802 calls of the reviewer's that answered
  "buffer error", the destination was full and input was left over.
- **What it means.** A function that answers "buffer error" for an
  empty source with room to spare meets the specification. The
  reference function of `UncompressFacts.v` shows the specification
  can be met. It is no reference for what an error reports.

### F4: memory (S5). Weak

- **What the files say.** "Memory error" may be answered for any call,
  and then nothing else is promised. `mem_error_meets_spec` proves that
  a function that always answers it meets the specification.
- **What the reviewer found,** by making chosen allocations fail. The
  assistant read the source for this and did not run it. If the first
  allocation fails, both lengths are left as they were. If the second
  fails, the one for the window, zlib has already written a byte and
  reports it.
- **What it means.** "Memory error means nothing happened" would be
  wrong. The claim about the C has to tie this result to an allocation
  that failed, and say apart what holds when every allocation succeeds.
  The contracts of `spikes/poolclient` already let an allocation fail.

### Smaller choices the reviewer names, and agrees with

- **Which distance symbols are "used"** (S2). The files look at the
  lengths a block gives, not at the symbols it emits. A block that
  gives two distance symbols a code and emits one is taken by both
  readings and by zlib. The reviewer supports this and asks that
  reading note R1 say it.
- **Bytes after the stream** (S6). Success with the exact length of
  the first stream is a promise about zlib that the manual does not
  spell out. Keep it, under Z4.
- **The destination is seen through its beginning** (S7). Nothing asks
  that it have as many elements as the room, or that they be bytes.
  That belongs to the C contract.
- **Dictionaries.** `names_dictionary` asks nothing of what follows the
  identifier, not even that it is bytes. A theorem that uses it has to
  carry that the source is bytes.

## The account: twelve corrections, all made

The account is corrected in place, and says at its head that it was.
The heaviest of the twelve:

- **The null pointer.** The account said a null pointer gives
  `Z_STREAM_ERROR`. `uncompress2_z` takes a null buffer of length
  zero, and the assistant ran the reviewer's four calls: success,
  "buffer error", "data error", and `Z_STREAM_ERROR` only for a null
  destination with room of one.
- **`zlib_stream_unique`.** The account said it shows there is one way
  to cut a stream into its parts. It says the same bytes stand for one
  piece of data.
- **"Distances 30 and 31".** It is distance symbols 30 and 31 that have
  no meaning. Distances of 30 and 31 bytes are ordinary.
- **The numbering of the differences.** The account called R4 the
  third and R2 the second, against its own table. It now uses the
  names.
- **The empty small code.** The account said the small code is always
  refused when it leaves codes unused. One with no codes at all passes
  that place in zlib and the block is refused later, for having no
  code for its end.
- **"Agree everywhere".** The claim of the fourth file is about which
  bytes decode, to what, and how many are used. It is not about which
  error is reported: for a block whose code has no end, both decoders
  say "incomplete" and zlib says "invalid". The assistant ran it.
- **"A fifth difference would show as a proof that cannot be
  finished."** Not if only one direction is proven.
- **"Every other decoder agrees"** about the order of the extra bits
  was not checked, and is taken out.

The others add what the account left out: the widths and ranges at the
head of a block that describes its codes; that the dictionary bit must
equal its argument; that `used` is no more than the length of the
source; the conditions of `uncompress_takes_common`; and that the
overview is about streams with no preset dictionary.

## The review materials: corrected

- **The guide of 2026-12-06:** the reading notes run to R12, not R10;
  its questions 7, 15 and 19 repeated three of the mistakes above; and
  "agree on every one" now says on what.
- **`tests/differential/inflate_unreached.txt`:** line 504 of
  `inflate.c` was said to refuse "no room to write to". It refuses a
  null pointer. No room with a pointer is allowed.
- **The list:** a note at its head says the reading was made and what
  the reviewer found unclear in it.

## What the assistant ran again, and what it did not

- **Against pristine zlib 1.4,** with a driver in C: the two streams of
  F1 at windows of 0, 8 and 15 bits, at every place to pause the input
  and every room from 0 to 260; the call of F2 with separate and with
  shared lengths; the seven calls of F3; four calls with null buffers;
  and five raw streams, for R2 with 30 and with 31 codes, R4, the block
  with no end, and the block with two distance codes of which one is
  used.
- **In Rocq:** the same two streams and the same five raw streams,
  under both readings.
- **Every result is the reviewer's.**
- **Not run again:** the allocation failures of F4; the 81,482 and
  146,030 calls and the 14,561 sources of the reviewer's own
  comparisons; all 65,536 headers.
- **The driver is not in the tree.** The inputs are, since the owner's
  decision: see the end.

## One thing to know before this is pushed

**Decided by the owner on 2026-12-25:** "I agree the uncompress2 and
uncompress pointer issues aren't vulnerabilities we need to hold back."

The reviews observe that `uncompress2` and `uncompress` read through
their two length pointers before any check, where `uncompress2_z`
checks them for null. A caller that passes a null length pointer has
broken the manual's terms, and the reviewer did not try it. The
assistant counts it with the null buffer of `adler32`, F0001, which
the project made public as a hardening: not a vulnerability, and not a
crash anyone observed. It is said here so that the owner decides, by
the rule of 2026-12-02.

## For the owner to decide

1. **Whether the four files stay as they are.** The assistant
   recommends that they do. The reviewer found no fifth difference
   and nothing the specification forbids that zlib does, and says the
   relation of `uncompress` can stay as a least contract.
2. **The window, before the plan for the streaming model is fixed
   (F1).** The assistant recommends: the first claim about `inflate`
   is for the window of 32K only; the model keeps the four things of
   F1 apart from the start; and "the result does not depend on where
   the caller pauses" is claimed only with a stated condition that
   enough history is kept.
3. **What a failed call promises (F3).** The assistant recommends a
   second, stronger relation for the claim about the C, beside
   `uncompress_spec` and not in place of it: both lengths bounded and
   equal to what was used and written once the stream is set up;
   "buffer error" only with a full destination and input left; and the
   bad header and the dictionary each with its own result.
4. **Memory (F4).** The assistant recommends that the claim about the
   C says "memory error" only where an allocation failed, and says
   apart what holds when none does. That is question 5's work.
5. **The two lengths (F2).** The assistant recommends that every C
   contract with two lengths asks that they are apart. No decision is
   needed beyond saying so.
6. **Whether the review's inputs become fixed tests.** The two streams
   of F1, the 20 sources of the follow-up and the seven raw streams of
   the first review. The assistant recommends it. The test of F1 at
   places to pause needs a new runner, which belongs with the streaming
   model.
7. **Whether zlib's maintainers are asked about R2.** The reviewer
   would send the blocks that declare 30, 31 and 32 distance codes as
   a question, and present R1 and R4 as matters of reading. Nothing is
   sent without the owner's word and the owner's text.
8. **Whether the corrected account is the owner's reading of the
   specification,** or the owner will read the Rocq text, in whole or
   at the places the account ranks first.
9. **Whether reading notes R1, Z1, Z2 and Z3 are to say what the
   review found.** They are design documents, and the assistant has
   not changed them.

## What the owner decided

On 2026-12-25 the assistant put five of the nine to the owner as the
ones that matter most, each with its recommendation. The owner's
answer, whole:

> 1. Yes.
> 2. Yes.
> 3. Yes.
> 4. Yes.
> 5. Make a note to follow up with the maintainers, but don't wait on it.
>
> I agree the uncompress2 and uncompress pointer issues aren't
> vulnerabilities we need to hold back.

What each "yes" was to, in the numbers of the list above:

- **The four files stay as they are** (1).
- **The window** (2). The first claim about `inflate` is for the window
  of 32K only. The streaming model keeps apart, from the start, the
  window the header names, the window the caller asked for, the history
  kept, and the output of the present call. That the result does not
  depend on where the caller pauses is claimed only with a stated
  condition that enough history is kept.
- **A second, stronger relation for the claim about the C** (3 and 4),
  beside `uncompress_spec` and not in place of it. It is to say: both
  lengths bounded, and equal to what was used and written once the
  stream is set up; "buffer error" only with a full destination and
  input left; the bad header and the dictionary each with its own
  result; and "memory error" only where an allocation failed. It is not
  written yet. It is new text of a specification, and goes to the owner
  when it is.
- **The review's inputs are fixed tests** (6). Done on 2026-12-25:
  - `tests/differential/deflate_cases.txt` has eight more cases: the
    seven raw streams of the first review, and its block with two
    distance codes of which one is used.
  - `tests/differential/zlib_cases.txt` has twelve more: the two
    streams of F1, the stream with distances of 30 and 31, and nine
    others of the follow-up's 20 sources.
  - **The rest of the 20 are there already.** Its stream for no data
    is the case `of_nothing`, byte for byte. Its seven streams on
    which the readings differ are the raw cases, to which the test puts
    a header itself.
  - **Not done: the test of F1 at places to pause.** The fixed tests
    give a stream whole. That test needs a runner that pauses, which
    belongs with the streaming model.
- **zlib's maintainers** (7). A note is made, in the README's list of
  what Milestone 2 left open: follow up with them, starting from the
  blocks that declare 30, 31 and 32 distance codes, and wait on it for
  nothing. Nothing has been sent, and nothing is sent without the
  owner's text.

**The account as the owner's review (8).** Decided later the same
day. Asked "Do you take the corrected account, with your
collaborator's two reviews, as your review of the Milestone 2
specification?", the owner answered: "Yes, take it". The owner did not
read the Rocq text. The review that the design asks for before the
plan for the streaming model is fixed is thereby done.

**The reading notes (9).** Decided the same day, "Yes": R1, Z1, Z2 and
Z3 each have a dated addition that says what the review found. On the
two lengths (5) nothing was asked. Nothing of the nine is left open.
