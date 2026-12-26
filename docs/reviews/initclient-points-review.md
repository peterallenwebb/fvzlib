# A review of the seven points put to the owner for `spikes/initclient`

Given by the owner on 2026-12-25, from the owner's collaborator, a
language model. It is here word for word, but for its links, which
named places on the owner's machine and now name the same files in the
repository. This head is the assistant's.

- **What it is about.** The seven points of
  [What was put to the owner](../../spikes/initclient/README.md#L533)
  in the guide to the client that calls `inflateInit2_`. The owner
  answered the first five on 2026-12-22, "They stand.". Points 6 and 7
  were left open.
- **What it is not about.** The owner gave it in answer to a question
  about another spike, `spikes/inputclient`, the client fed from
  outside. It says nothing of that client, of the contract for `next`,
  or of its model. That reading is still owed.
- **Its facts were checked by the assistant** and are so: `old_from_new`
  in `OldContract.v`, the copy of `Whole.v` in the Makefile, the
  statement in `InitClient.v`, and what the pool client's README says
  of `report`.
- **Its recommendations are the collaborator's.** When this was
  written the owner had not said that they are the owner's decisions.
- **The owner adopted the two on points 6 and 7, later the same day:**
  "Yes, adopt both". What it says of points 1 to 5, which the owner
  had already decided, was not asked and is not recorded as decided.

---

I read [What was put to the owner](../../spikes/initclient/README.md#L533) alongside the contracts, the earlier client and the subsequent allocator work.

**I would endorse the first five decisions, with qualifications, and settle the two remaining questions as follows.**

| Point | My recommendation |
|---|---|
| 1. Reading the contracts | Accept them for the exploratory work. Require another review before adopting them in a published verification claim. |
| 2. Memory functions | Keep zlib’s own functions. The subsequent `poolclient` work demonstrates that their implementation can be verified against an allocator interface. |
| 3. Allocation token | Keep it abstract and parameterized. Require a concrete allocator model to establish its intended meaning whenever a claim depends on allocation lifetime. |
| 4. `state_made` | Keep the 23 specified values for this proof. Preserve the initialization of the decoding tables when extending the proof to compressed blocks. |
| 5. `inflateEnd` | Definitely keep it. Strengthen the eventual client contract so that omitting cleanup makes verification fail. |
| 6. First client | Retain it in the repository as historical evidence. Retire it from routine verification. |
| 7. Does not get stuck | Accept it as sufficient for Milestone 3. Require substantially more for the eventual verification claim. |

### Whether the first client stays

The first client answered a useful methodological question. The second exposed two shortcomings that the first concealed, concerning the initial mode and memory ownership.

[OldContract.v](../../spikes/initclient/OldContract.v#L21) now establishes that the older contract follows from the newer one. I see little value in maintaining both verification exercises indefinitely.

There is a practical qualification. The [initclient Makefile](../../spikes/initclient/Makefile#L63) copies `Whole.v` from the first client. Preserve that dependency or extract the shared file before retiring the earlier spike.

### Whether “does not get stuck” is enough

This is the more important decision.

The [execution theorem](../../spikes/initclient/InitClient.v#L72) establishes a genuine safety property. It leaves open whether the program terminates, produces the correct output, reports the correct status or releases its allocations.

The subsequent [poolclient work](../../spikes/poolclient/README.md#L358) makes meaningful progress, but its output theorem still concerns the transformed program and remains conditional on `report` being called.

For the eventual claim, I would require four independently identifiable guarantees:

- **Safety** — execution never goes wrong.
- **Termination** — execution finishes within the stated bound.
- **Functional correctness** — status, consumed input and produced output agree with the specification.
- **Resource correctness** — all allocations are released on every applicable exit path.

I would record those requirements now and leave their implementation to the planned work.

**I would not reopen Milestone 3.** Its purpose was to establish that the verification approach could reach execution-level statements about the original Clight program. That question has been answered. The remaining challenge is ensuring that those statements eventually express everything fvzlib intends to claim.
