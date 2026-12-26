# A review of the first draft of the plan for the streaming model

Given by the owner on 2026-12-25, from the owner's collaborator, a
language model. It is here word for word, but for its links. This head
is the assistant's.

- **What it is about.** The first draft of the plan for the streaming
  model, which the assistant wrote that evening outside the tracked
  tree. That draft is not kept.
  [docs/design/milestone-4.md](../design/milestone-4.md) is the draft
  revised as this review asks, and its table of
  [rules that were wrong](../design/milestone-4.md#rules-that-were-wrong-and-the-runs-that-show-it)
  quotes the five rules the review speaks of.
- **The links.** Three named files of the repository on the owner's
  machine, and now name the same files here. Six named the first draft
  and the assistant's trial programs, which are not in the repository.
  Those are left as plain words, with the file and line in brackets.
- **Its runs were run again by the assistant** against pristine zlib
  1.4, and each came out as it states: the raw stream `73 c4 06 00`
  with room for one byte, the same with `Z_FINISH`, the stream of `aa`
  with the second allocation made to fail in three ways of calling,
  and the raw stream with all the room under each flush value.
- **The owner adopted its recommendations on the ten decisions** on
  2026-12-25: "Yes, adopt them".
- **The mistake it found in the memory trial** was in a number the
  assistant had not reported. The trial was written again with
  `inflateEnd` called first.

---

**I would approve the direction of Milestone 4, subject to revisions to the plan.** The two-layer specification is a good choice, and the proposed two-call C proof is worth doing. My main concern is that the proposed trusted relation already contains several statements that zlib 1.4 does not satisfy.

I checked the plan [the first draft] against the existing specifications, the scratch experiments and the pinned C implementation. I also ran some additional experiments against the project's pristine zlib 1.4 build.

## 1. Revise the trusted relation before proceeding

The five rules at lines 175–195 [of the first draft] need another iteration.

**Rule 2 is false for raw Deflate.** Consider the complete raw stream `73 c4 06 00`, which decompresses to 21 copies of `A`. I obtained these results with `Z_NO_FLUSH` and a 32K window.

| Call | Input supplied | Room | Input consumed | Output written | Result |
|---|---:|---:|---:|---:|---|
| 1 | 4 | 1 | 4 | 1 | `Z_OK` |
| 2 | 0 | 63 | 0 | 20 | `Z_STREAM_END` |

After the first call, `I` is a whole stream. The decoder still has work to do.

I would replace the equivalence with two separate obligations.

- `Z_STREAM_END` implies that exactly one complete stream has been consumed, its entire output has been delivered and any required checksum has been verified.
- Given sufficient input and room, a valid stream, sufficient history and successful allocations, the decoder must finish.

The second obligation must cover draining pending output without supplying further input.

**Rule 4 needs to distinguish flush modes.** The plan's own experiments establish this. I independently obtained `Z_BUF_ERROR` from `Z_FINISH` after consuming five bytes and writing one. Restrict the no-progress interpretation of `Z_BUF_ERROR` to the ordinary flush modes.

**Rule 5 needs separate accounting rules.** In particular,

- Raw Deflate has no output checksum.
- `Z_NEED_DICT` exposes the dictionary identifier through `adler`.
- A failed window allocation can leave the public totals and checksum behind the actual input consumption and output production.

I would maintain mathematical histories of bytes consumed and produced separately from the observable C counters and checksum.

**Rule 1 also has a weakness on malformed input.** Once no valid stream extends `I`, its implication becomes vacuous. Decide explicitly what correctness is promised about output already produced when, for example, the trailer checksum is wrong.

## 2. Make streaming progress a separate exit criterion

This is probably the most important change to the proof plan.

The draft says that streaming progress should follow from rules 1–4, but those rules permit a decoder to return `Z_BUF_ERROR` indefinitely when no input remains, even if it has pending output and ample room.

Streaming progress is also missing from the actual step 6 and exit criteria [of the first draft, line 280], despite being an explicit [project objective](../../README.md#L505).

I would require a theorem about a specified caller loop, including its obligations to preserve unused input, supply positive output capacity and continue draining at end of input.

For a valid stream of length `N` producing `M` bytes, I would aim for a bound of `N + M + 1` calls under suitable assumptions. Each ordinary nonterminal call must decrease the remaining input or remaining output.

There should also be a termination statement for finite malformed and incomplete inputs.

## 3. Make allocation an explicit input to the model

The proposed exact function takes state, input, room and flush. It also needs an account of allocation outcomes.

This matters directly to the pause-independence theorem. I tested the wrapped stream `78 9c 4b 4c 04 00 01 25 00 c3`, which produces `aa`, with the second allocation forced to fail.

| Calling pattern | Result | Allocations attempted |
|---|---|---:|
| All ten bytes, `Z_NO_FLUSH` | `Z_STREAM_END` | 1 |
| First nine bytes, `Z_NO_FLUSH` | `Z_MEM_ERROR` | 2 |
| First nine bytes, `Z_FINISH` | `Z_BUF_ERROR` | 1 |

In the memory-error case, two bytes had already been written, while both public totals remained zero.

There is a further wrinkle. With the complete four-byte **raw** stream above and room for all 21 bytes, `Z_NO_FLUSH` attempted the window allocation even though decoding had finished. `Z_FINISH` avoided it. The allocation observation in finding 5 therefore needs to remain explicitly qualified by wrapper and flush mode.

I recommend a model that records allocation requests, their outcomes and frees, including the persistent memory-error state. This should fit naturally with the earlier work on `zcalloc` and `zcfree`.

The pause-independence theorem should assume successful allocations and compare final decoded data, stream extent and applicable checksum. Allocation histories themselves can legitimately differ.

## 4. Reopen step 1 as a hypothesis

I would soften the conclusion that one call is a function of the place in the stream [the first draft, line 64].

The experiments are valuable evidence, but the scratch runner [the assistant's trial program, `laws.c`, line 189] checks a narrower collection of properties. In particular, the input-offset comparison is made at repeated output offsets under particular stopping conditions.

There are two distinct propositions worth separating.

- Different legal calling schedules produce the same eventual decoded result.
- Two executions that reach corresponding intermediate positions behave identically under every subsequent calling schedule.

The second is considerably stronger. I would require the first and investigate whether the second is necessary before committing to proving it.

## 5. Keep the two-call proof, with a sharper success criterion

I agree with making the three-day exception to the previously agreed ordering.

The success criterion should be that the first call's postcondition establishes the second call's precondition, with fresh caller buffers, preserved internal state, accurate accounting and no reconstruction of the decoder state from the original input.

A stored-block header split partway through `LEN` or `NLEN` is a sensible first example. I would also make the pending-copy example above a mandatory executable test.

There is an important limitation to the proposed reuse of Milestone 2. [DeflateDecodeContinued.v](../../spec/format/DeflateDecodeContinued.v#L15) proves stability for `Ok` and `Bad`. It explicitly says nothing about `Short`. Resuming an incomplete read is precisely the new problem here. I would identify that as a separate technical risk in step 4.

## 6. Write the stronger `uncompress` relation first

This is the decision where I disagree most clearly with the implementer's recommendation.

The [owner's recorded decision](milestone-2-specification-review-response.md#L276) already identifies independent requirements for the stronger relation.

I would write those requirements alongside the streaming relation in step 3, have the owner review them, and subsequently prove that running the streaming function according to `uncompr.c` satisfies them.

That gives the streaming model an independent client against which its adequacy can be judged. It also exposes missing guarantees early, particularly around allocation failure, length accounting and incomplete input.

## My recommendations on the ten decisions

| Decision | Recommendation |
|---|---|
| 1. Two layers | Approve. |
| 2. Two-call proof | Approve, with the three-day limit and strengthened success criterion. |
| 3. Functions and streams | Include the relevant configurations of `inflateInit2`, since raw streams and configurable windows require it. |
| 4. Flush modes | Approve the three proposed modes. |
| 5. `data_type` and `msg` | Defer their exact specification, but record them in differential testing. |
| 6. Dictionaries | Approve staging. Give `inflateSetDictionary` its own steps and exit criteria within Milestone 4. |
| 7. Error timing | Approve the distinction between soundness of errors and exact reporting time, qualified by the selected zlib reading and window configuration. |
| 8. Memory | Include an explicit allocation model and resource accounting. |
| 9. Stronger `uncompress` relation | Specify early, prove later. |
| 10. Milestone 4 | Approve following revision. |

One minor experimental issue worth correcting too. In `mem.c` line 28 [the assistant's trial program], `inflateEnd(&z)` and `frees` are arguments to the same `printf`. C leaves their evaluation order unspecified. Call `inflateEnd` separately before reporting the free count.

**My overall recommendation to the owner** is to retain the architecture and the risk-first approach, but make the next deliverable a revised set of independently stated correctness obligations and executable counterexamples. Once those are agreed, the two-call proof and the Rocq implementation have a much clearer target.

I have left the plan and repository unchanged.
