# The review of the night's branches: what stands, and what was done

Written 2026-12-27 by the assistant, for the owner.

In the night of 2026-12-26 and on the morning after, the assistant made
four branches, each on the one before: the proof that the step 4
function meets obligation 24, smaller windows, the whole call, and a
dictionary. Local `main` was one commit ahead of the remote, with the
owner's decisions of the day before.

[The review](milestone-4-night-branches-review.md) is of those five
commits. The owner gave it with the words "Here are the review notes
from our collaborator. Unless you have any serious objections, accept
the decisions as my own:". The assistant had none: it ran the review's
script here, against zlib built with the checkers, and every finding it
could run came out as the review says. So the review's decisions are
the owner's.

Later that day the owner wrote: "Continue independently until 6PM,
merging the open branches if possible, and continuing to push forward
the goals of fvzlib."

## In short

- **Every finding the assistant could run stands.** The review's Rocq
  files are closed here, and its runs of zlib came out as it says.
- **No fault of zlib's is among the findings.** No crash,
  out-of-bounds access, hang or sanitizer report. Each finding is of
  the assistant's function, its tests or its documents, or of the
  draft text.
- **`d3053e4` was pushed,** and its run of the `mainline` workflow
  passed.
- **The two branches the review accepted are corrected.**
- **The two branches the review held are corrected:** the order in
  which memory is given back, with a test that tells it; and the
  dictionary's two trials, what its function leaves out, and how much
  was compared.
- **The second relation has the clause the review asked for:** "buffer
  error" is said only where more room is needed.
- **Two things the review asked for before the dictionary drafts are
  trusted text are proven,** though it did not ask for them now: bytes,
  and the cut of the history.
- **No file of the specification changed.**

## 1. `d3053e4`, local `main`

| The review | What was done |
|---|---|
| Ready to push | Pushed on 2026-12-27. The `mainline` run passed |
| Keep obligation 24 and the clause for a short source | Kept as they stand |
| Add the implication for "buffer error" in a follow-up | Done: see 6 |

## 2. `milestone-4-ob24-function`: accepted, with two corrections

| The review | What was done |
|---|---|
| A copy from too far back that was passed over is seen from outside: `Z_OK`, then `Z_DATA_ERROR` at the next call with room. The README said it is never seen | The README's table is corrected. The review's run came out so here, of zlib and of the function. The proof is unchanged |
| The stored example ends in a check value that is not its data's | Corrected to the Adler-32 of the data. The examples stop before the check value |

## 3. `milestone-4-windows`: accepted as an exploration

| The review | What was done |
|---|---|
| **Keep both switches.** The argument that the first changes nothing overlooks history that has gone out of the window. Where a copy read with no room is within all the data and beyond the window, one setting keeps a refusal put off and the other leaves a copy pending, which the second switch refuses when there is room. Prove equal answers before removing it | Both are kept. The README no longer argues that the first changes nothing: it says what the two settings do, that the trial does not tell them apart, and that nothing is proven |
| **`window_written_is_right` is narrower than the README said:** calls that pass their bits on, with a continuation that decodes; nothing of when a call refuses, nor of a caller that replaces what was not taken | Said in the limits |
| **Keep general obligations at 32K through step 6** | Recorded in the design |
| **The trial cut its rooms by 32K where the window is the header's** | It reads the window from the header. The numbers of the trial changed and are given again |
| **Check each program's lines against the cases asked** | Checked, for zlib, the function and each wrong version |

## 4. `milestone-4-whole-call`: held, and corrected

| The review | What was done |
|---|---|
| **Memory is given back in the wrong order.** zlib gives back the window, then the state. The function gave the state first, and neither the proof nor the trial could see it | `end_of` gives the window first. A kept run has the order, and a wrong version with the state first stops its proof |
| **`Z_FINISH` at every call of `uncompress2` can be told,** by wrapping zlib's allocator at the link | The trial of `uncompress2` does so. It compares the requests for memory and what is given back, refuses the first or the second request, and tells that wrong version and the wrong order |
| **A wrong version for the raw proof must have the files between built again** | The review's wrong version is added, built that way |
| **Say what the function is of:** the first request and not the update of a window; counters behind at a refusal; a raw `adler` from nought; 32K, no dictionary, three flush values | Said in the spike's README |
| **A copy from too far back read with no room, by name** | A seventh input that every run has, with a check of its two answers |

**The trials, on every input.** The whole call agrees with zlib at each
of 3,567,808 calls in 437,120 cases. `uncompress2` agrees in each of
217,388 cases on 2,988 inputs: the first request for memory was refused
in 13,974, the second in 20,556, and the window and then the state were
given back in 27,619. 6 wrong versions are each told from zlib:
`Z_FINISH` at every call in 5,375 cases, and the state given back first
in 27,619.

## 5. `milestone-4-dictionary`: held, and corrected

| The review | What was done |
|---|---|
| **The function leaves out more than the README said.** 68 of the 151 scripts that stopped were of a byte waiting or of a stream that had failed | A failed raw stream now takes a dictionary, as zlib's does, and stays failed. What is left out is one thing, said exactly and proven: a live raw stream with data waiting. At every such call of the trial, and at no other, zlib is in its mode `LIT` or `MATCH` |
| **The comparison with the function took wrong answers:** a stop at any call, and no comparison of the data before it | A stop is allowed only where zlib's mode says data waits at a raw stream's dictionary. It must be there, with no answer after. The data before it is compared. Each side's output is checked to be whole. The number of scripts that stop is fixed in the Makefile, so that more of them fail the build |
| **The check of the rules took wrong answers:** a request repeated after a dictionary was taken; `Z_MEM_ERROR` from nowhere; an answer missing; a raw stream that goes on after `Z_DATA_ERROR` | Each call's answer is checked by its kind; the phase is checked before the return value; nothing moves after `Z_DATA_ERROR` or `Z_STREAM_END`; `Z_MEM_ERROR` only at a refused request |
| **Add tests that change the answers** | Both programs are tried on changed answers at each run and have to refuse each |
| **Report exact coverage:** whole, up to a stop, above the limit of weight; refusals set and refusals that happened | In the README's table, from the run |
| **The premise "every call was granted" is stronger than needed** | "Had its memory": asked for none, or was granted |
| **The guide's 7,632 scripts were 7,633** | The guide was scratch and is not in the repository. The README's numbers are from the run |
| **The two drafts: bytes, and the cut of the history, before they are trusted text** | Proven beside the drafts, in `DBytes.v`, which no review has seen. The drafts are not changed and stay in the spike |
| **The theorems about the end are sound only where the end is reached** | Recorded in the design as obligations to be written |
| **The decisions on the rules** | Recorded in the design, under step 7 |

**The trials, on every script.** Every rule held in 5,132 scripts and
3,125,566 calls of zlib. The function was run on 7,639 scripts, with 416
left out for their weight: 7,515 compared whole and 124 up to a stop,
428,397 calls compared, none different. A refusal of memory was set in
1,593 scripts, and zlib returned `Z_MEM_ERROR` in 874. The check of the
rules refuses each of 8 changed answers, and the comparison each of 10.
13 wrong versions of the function are each told from zlib.

## 6. The clause that "buffer error" needs more room

The review gave the words. The clause is the last of `with_memory` in
`spikes/streamobligations/Uncompress2.v`: if the result is
`Z_BUF_ERROR`, every zlib stream that begins with the bytes used has
more data than there was room for.

- **Proven for the loop of `uncompr.c`,** from obligation 24 at the
  last call: `run_buf_more`. `Unread.v` now holds the fact about one
  call and is read before the proofs about the loop.
- **Tried against zlib before it was written into the text,** by a
  stand-in, since the clause is of every stream that begins with the
  bytes used: each zlib stream of the inputs cut short and given to
  `uncompress2` with rooms about what the cut source gives.
  29,190 calls of `uncompress2`. It answered `Z_BUF_ERROR` 8,593 times,
  each with less room than the stream's data, and 1,904 of them with
  room one byte short.
- **The run it shuts out** is `78 9c 03` with two bytes used:
  `block_byte_not_uncompress2`.
- **The run the review found that still meets the draft is kept:**
  `reads_ahead_accepted`. All of a body is taken with no room, and
  `uncompress2` then answers "bad data" with six used where zlib
  answers "buffer error" with four. Whether the text is to say how far
  a call may read ahead is open.

## What the assistant had said that was not so

- That a copy from too far back which was passed over is "never seen
  from outside".
- That the first switch of the function with a window changes nothing,
  as an argument. It is not proven, and the argument missed a case.
- That `inflateEnd` gives back the state and then the window.
- That the trial cannot make the allocator of `uncompress2` refuse,
  and that `Z_FINISH` at every call cannot be told.
- That the dictionary function leaves out two cases of a raw stream.
- That the dictionary trial compared "every call": it passed a script
  that stopped anywhere, and counted refusals from what was set.

## Done without asking

- **The function for a dictionary was changed,** not only its
  documents: a failed raw stream takes a dictionary. The review allowed
  either documenting the narrower domain or handling failed states.
- **`DBytes.v`,** the two proofs about the drafts.
- **A law of the obligations' trial for the new clause,** and a second,
  stronger one that zlib kept and the text does not ask.
- **The number of scripts that stop is fixed in the dictionary spike's
  Makefile.**
- **The trial's own program reads zlib's mode** through zlib's private
  headers. zlib is not changed.
- **A scratch worktree** was used to try the merge. It is removed.

## Not done

- **Nothing was proven about the first switch.**
- **The obligations for a dictionary are not written.**
- **The drafts for a dictionary are not changed,** and are not trusted
  text.
- **Step 5's kept tests are not written.** The review's run of a body
  taken with no room is to be among them.
- **The owner has not read** the obligations in Rocq, the function of
  the whole call, or the function for a dictionary.

## Checks

- **The windows corrections,** committed as `a7400ef`: the spike's own
  build with the spikes it reads, its trial on every input, and the
  quick checks. The machine powered off during the trial on every
  input, and it was run again from the start.
- **The rest, on one tree,** which hashed the same before and after:
  - the builds of the five spikes that read a changed file, which
    passed: `streamobligations` (125 results closed), `shortread`
    (264), `windows` (31), `wholecall` (121) and `dictionary`
    (114), with 57, 9, 32 and 23 wrong versions of the last four's
    proofs failing as they should;
  - the `mainline` check, which passed;
  - the trials of the whole call and of the dictionary on every
    input, which passed.
- **The documents were written after those runs,** from their
  outputs, and the quick checks pass on the tree with them.
- **The full check was not run.** No spike outside those five reads a
  file that changed.
- **The commits between `a7400ef` and the last were not each built:**
  the tree checked is that of the last commit of code.

## For the owner

1. **Whether local `main` is pushed.** It holds the four branches and
   their corrections. Nothing after `d3053e4` is on the remote.
2. **How far a call may read ahead when it has no room.** The review's
   run of a body taken with no room still meets the draft. It is open
   point 3 of the design.
3. **The words for "the same place" in step 5 of the design.** A trial
   in scratch, recorded in the history of 2026-12-27, found that the
   same bytes used and written do not say whether a call has refused,
   and that zlib's later answers then differ. With a refused run taken
   as a place of its own, no difference was found.
4. **The rules for a dictionary as obligations, and the two drafts.**
   The decisions are recorded in the design. Nothing is written as an
   obligation yet.
5. **The readings:** the obligations in Rocq, step 3's contract, the
   function of the whole call and the function for a dictionary.
