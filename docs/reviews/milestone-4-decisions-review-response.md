# The review of the owner's decisions: what stands, and what was done

Written 2026-12-26 by the assistant, for the owner.

After obligations 22 and 23 went in, four things were open for the
owner:

1. whether the revision of the design is the one the owner asked for,
   so that the design is fixed;
2. whether a wider rule, which the assistant had tried in scratch, goes
   into the obligations;
3. whether the second relation, taken apart from the calls, is to say
   what `uncompress2` answers of a plain header alone;
4. the reading of the obligations in Rocq.

[The review](milestone-4-decisions-review.md) answers each. The owner
gave it with the words "Here are some responses from our
collaborator:". The assistant ran the review's script, said that it
agreed with the four answers, and asked: "Do you adopt the
collaborator's four recommendations as your decisions?" The owner
answered: "Yes, adopt them".

## In short

- **Everything the assistant could run of the review stands.** Its
  twelve results in Rocq are closed here. Its runs against zlib, built
  with the checkers, came out as it says.
- **No fault of zlib's is among the findings.** No crash,
  out-of-bounds access, hang or sanitizer report. The new findings are
  two more places where the draft text let a wrong decoder by.
- **The design is fixed.**
- **There is one more obligation, 24, in the spike to be tried,** and
  one more clause of the second relation. No file of the specification
  changed.
- **The rule the assistant had tried was not strong enough,** and the
  review showed it with two runs.
- **Open after it:** 24 and the new clause have not been reviewed as
  they stand in the text; the function of step 4 is not proven to meet
  24; and one clause that the assistant raises below.

## 1. The design

**Decided: it is fixed, and step 4 goes on.** The review found all five
edits present. The design's head says so, and says that the
obligations are still a draft.

- **"The same place" of step 5 is said more exactly,** as the review
  asked: the same kind of stream, window and dictionary history, and
  the same bytes used and written. What the calls do with the stream
  is compared. What is asked of the allocator and what is given back is
  checked for each run against its own history.
- **The review's pair is kept, as two runs of zlib with proofs:**
  `aa_nine_window` and `aa_nine_no_window` of the spike. Nine of the
  ten bytes of the stream of `aa`, room for two, every request granted.
  zlib did as the review says: `inflateEnd` gave back two pieces after
  `Z_NO_FLUSH` and one after `Z_FINISH`. `same_bytes_another_cleanup`
  states it.

## 2. The wider rule

**Decided: a stronger rule than the assistant's, tried in the spike
first, as obligation 24.**

- **In the text:** `next_settled` of `InflateStream.v`, and the last
  clause of `never_done`, beside 17. It is the review's `pending`,
  with the names of this text. A call that returns `Z_OK` or
  `Z_BUF_ERROR` with input left: either one byte is the next byte of
  the data of every stream that begins with the bytes used; or in
  every such stream a byte follows them and is the next byte of the
  data.
- **The simpler rule is kept as a lemma for clients,** as the review
  asked: `not_all_written` of `Unread.v`. What it gives of
  `uncompress2` is `calls_buffer_error_needs_more`: with "buffer
  error", every stream that begins with the bytes used has more data
  than the room. Both are the review's proofs, restated here.
- **The three early stops are runs that fail:**
  `stalls_at_block_byte`, `stalls_at_header_of_aa` and
  `stalls_in_stored_length` of `WrongDecoders.v`. Each fails 24.
- **zlib's own runs are kept as runs that pass.** Four new runs, each
  written out from zlib and proven to meet the text: `aa_no_room`,
  `stored_length_no_room`, `stored_no_room` and
  `pending_copy_and_more`.
- **Two of them need a fact about every stream that begins with given
  bytes,** and the obligations spike has no decoder to get one from.
  The short-read spike has: its function is proven to write only the
  start of the data of any stream that begins with what it was given.
  So the two facts are proven there, in `Settles.v`, by running the
  function in Rocq's kernel. In the obligations spike the two runs are
  proven from the facts as premises.
- **What the review asked to be checked before the rule goes
  further.**
  - *The runs already kept:* all still meet the text. None of them
    goes on with input left, so 24 says nothing of them.
  - *Unread input replaced:* the trial does it, at every call that
    left a stored byte unread. The byte the caller gives is the byte
    that comes out.
  - *A copy that waits, with nothing after the stream:*
    `pending_copy_and_more`.
  - *A stored block:* `stored_no_room`, and the trial.
  - *The model of step 4:* at two starts of a stream only. **Not done
    in general.**
- **On test, by a stand-in.** 24 speaks of every stream that begins
  with the bytes used, so it cannot be run as it is written. At each
  call that went on with input left, 105,291 on zlib streams and
  78,308 on raw ones, there was no room left, and: a copy of the
  stream given room for a byte wrote one, 77,417 and 60,953 times,
  and it was the next byte of the data each time; or no stream begins
  there, 15 and 27 times; or the next byte of input, of five
  values, came out as it was, 27,859 and 17,328 times.
- **Exact timing stays with the function and the test call by call.**
  24 does not say at which byte a call stops. 21 to 23 are kept.

## 3. The clause of the relation that stands alone

**Decided: yes, and wider than a plain header.** It is the third part
of `own_results` of `Uncompress2.v`.

- **As the review worded it.** After a successful setup, for any room:
  a source of two bytes or fewer, or of fewer than six that begin with
  a header that names a dictionary, gives `Z_DATA_ERROR`, with all of
  it used and nothing written.
- **Through every answer of the allocator but a refused state,** which
  is as it was.
- **`short_result` is the review's proof** that the loop of
  `uncompr.c` gives it. It uses the obligations as they stood before
  24, and not `calls_strong`, which now uses it.
- **The answer that showed the gap is refused:**
  `header_alone_not_uncompress2`.
- **On test:** every source of none, one or two bytes, and each header
  that names a dictionary with one to three bytes of its identifier,
  through `uncompress2` with three rooms. 275,715 checks.

## 4. The Rocq of 20 to 23

**Decided: accepted as written, within its stated scope.** None is
changed. The text as a whole stays a draft.

## What the assistant had said

**That was not so:**

- That the wider rule would close the gap that was known, and those of
  22 and 23. It closed that one. It let by the two that the review
  found, because it judged a call by all it was offered.
- That the scratch test of that rule was of every call that stopped
  with input left. The review counted more such calls, on more ways of
  calling: 114,628 and 87,182 against the assistant's 49,238 and
  27,996.
- That what the relation that stands alone lacked was a clause for a
  plain header alone. It lacked one for every short source.
- That proving a run of zlib meets 24 would be the hard part. With the
  short-read spike's theorem it took one file of 96 lines that are
  not comment.
- In the main README, that the short-read spike has forty-eight wrong
  versions and 217 audited results. It had fifty-one and 239 since the
  review of the branch with step 4. The row now has today's numbers.

**That was so:** that none of the runs kept before goes on with input
left, so that new runs were needed.

## Done without asking

- **The short-read spike now reads the obligations spike.** No spike
  read another's draft text before. The top `Makefile` orders them by
  itself.
- **Two runs of zlib are proven from a premise in the obligations
  spike,** and without one only in the short-read spike.
- **Two wrong versions of `Settles.v`** are among the short-read
  spike's, and fail.
- **The trial's laws J and K,** and that K asks zlib by `inflateCopy`.
  They draw from a random sequence of their own, so that the laws
  before them are run on the same cuttings as before: those still
  come to 9,078,137 checks.
- **`StillAdmitted.v` is rewritten.** Two of its three runs are now
  refused, and are in `WrongDecoders.v`. One new one is in it.
- **The wording of the edits to the design.**

## Not done

- **That every call of the function of step 4 meets 24.** It is step
  6's, and how hard it is is not known.
- **No clause of the relation that stands alone for a byte of a block
  with no room.** See below.
- **No review has seen 24 or the new clause as they stand here.**
- **The full check was not run,** and neither were the twelve slow
  wrong versions of the two-call contract, which did not change.
- **The review's own files are not in the repository.**

## Checks

- **The obligations spike:** 123 results audited, each on no axiom;
  twenty-three runs that are wrong on purpose fail; twenty-six runs of
  zlib meet the text; 9,675,821 checks against zlib built with the
  checkers, none broken.
- **The short-read spike,** which builds the other first: 248
  results audited, each on no axiom; fifty-three wrong versions fail;
  its trials pass. 12 minutes.
- **The mainline check** passes on the tree as changed.
- **Two wrong versions of the trial's new check,** made in scratch,
  both break: so the check can fail.

## For the owner

1. **The reading of the obligations in Rocq,** 24 and the clause for a
   short source among them.
2. **Whether the relation that stands alone is to refuse "buffer
   error" where a stream that begins with the bytes used could have no
   more data than the room.** Of `78 9c 03` and no room it still takes
   "buffer error" with two used: `block_byte_by_itself`. The calls
   refuse that, by 24. The assistant recommends the clause, after 24
   has been reviewed as it stands. Nobody has asked for it.
