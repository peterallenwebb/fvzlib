# Milestone 2: a proposal

Written 2026-12-02. **A proposal, not adopted.** The README's entry for
Milestone 2 is unchanged until this is decided. Where the text below
recommends something, the decision is still open, and "Decisions to make"
at the end lists each one.

## What the README says today

> Build the executable model of inflate, including its precise acceptance
> set, and fuzz zlib 1.4 against it. This has value without any C proof and
> may surface real discrepancies.

That is a direction. This proposal turns it into a scope and a set of exit
criteria that each name what will exist and how it is checked. The lesson
from Milestone 1 was that criteria met "as worded" left its main question
partly open, so each criterion below also says what would count as not
met.

## The question the milestone answers

**For every sequence of bytes, what should decompressing it give?**

The answer has to be exact: this output, or rejected, or incomplete. It
has to come from the documents, not from zlib. And it has to be compared
with what zlib 1.4 actually does, on enough inputs that a disagreement
would have shown.

Nothing here proves anything about C. What it produces is the
specification that the C proofs of inflate will later be proven against,
and evidence about whether zlib meets it.

## Scope

### In

- **The Deflate format, RFC 1951.** Stored, fixed and dynamic blocks.
- **The zlib wrapper, RFC 1950.** The two-byte header and the Adler-32
  trailer. The Adler-32 work of Milestone 1 plugs in here, and its one
  pending traceability sentence is resolved.
- **Decoding a whole input in one go.** A function from a sequence of
  bytes to an outcome.
- **zlib 1.4 as built on the first target,** with a window of 32K, which
  is what `inflateInit` and `uncompress` use.

### Out, and why

| Left out | Why | Where it goes |
|---|---|---|
| The gzip wrapper, RFC 1952, and CRC-32 | A second checksum and a larger header. Nothing in the zlib path needs them. | A later milestone |
| Calling `inflate` piece by piece: partial input, partial output, the flush modes | It needs an abstract stream state, which is Layer 2 work of its own and larger than this milestone | The milestone after this one |
| Preset dictionaries | The model will say "needs a dictionary" and stop | With the streaming model |
| Windows smaller than 32K | A dimension of its own. It changes which distances are accepted. | Later |
| `inflateBack`, `inflateSync`, `inflatePrime`, and the rest of the API | Not needed to say what a stream decodes to | Later |
| Compression | zlib's own `deflate` is used to make test inputs. Nothing is specified about it. | After inflate |
| Any C proof | By design | The milestone after the streaming model |

## What will be built

### 1. The format as a relation

A Layer 1 definition of which bytes encode which data, written to be read
beside RFC 1951. It follows the RFC's own order: bits packed into bytes,
blocks, the three block types, code lengths to codes, lengths and
distances.

This is the trusted reading. It is what a reviewer compares with the RFC.

### 2. An executable decoder

A Layer 1 function that takes bytes and returns one of:

| Outcome | Meaning |
|---|---|
| Decoded | The data, and how many bytes of input were used |
| Invalid | No stream begins with these bytes |
| Incomplete | These bytes are the start of at least one valid stream, and more are needed |
| Needs a dictionary | A zlib header that names a preset dictionary |

The difference between invalid and incomplete is part of the acceptance
set, and zlib reports the two differently.

### 3. A theorem that ties the two

The decoder returns "decoded" with some data exactly when the relation
says those bytes encode that data. One direction says the decoder is
right. The other says it misses nothing, which needs the fact that a
prefix code can be read in only one way.

This is the Deflate counterpart of what Milestone 1 did for Adler-32,
where two readings of the RFC were proven equal. It is also the largest
single piece of the milestone.

### 4. Two acceptance sets, and how they differ

The README already decided that inflate gets two: the streams the RFC
allows, and the streams zlib accepts. This milestone makes both exact and
proves how they relate.

From reading `inflate.c` and `inftrees.c` of zlib 1.4, these are checks
zlib makes whose agreement with the RFC is not obvious. None has been
compared with the RFC's text yet. Doing that is part of the work, and the
list is a starting point, not a result.

| Where | What zlib does |
|---|---|
| The counts of codes in a dynamic block | Rejects more than 286 literal and length codes, or more than 30 distance codes |
| The end-of-block code | Rejects a dynamic block whose code has no end-of-block symbol |
| Incomplete codes | Accepts an incomplete literal, length or distance code only when its longest code is one bit. Never accepts an incomplete code-length code. |

Each place where the two do differ becomes a line in a table with three
columns: what the RFC says, what zlib does, and which of the two the
acceptance set for zlib follows. A difference that the manual documents
is a leniency. One that it does not is a finding for the ledger.

### 5. A specification of `uncompress`

A Layer 2 relation for `uncompress` and `uncompress2`, in terms of the
decoder. They are the manual's one-shot interface, so they can be
specified without the streaming state:

- success, with the data and its length, when the source is a complete
  zlib stream and the destination is large enough;
- a data error when the source is "corrupted or incomplete";
- a buffer error when there is not enough room;
- for `uncompress2`, the number of source bytes consumed.

This gives the model a real function of the library to be compared with,
and gives a later milestone its contract for `uncompr.c`.

### 6. Traceability

RFC 1951 is added to `references/`. It is not in the repository yet, so
the section numbers here are from memory and are to be confirmed then.
Every sentence of its section 3, the detailed specification, and of
section 2 of RFC 1950, gets an entry in a traceability file. So does the
manual's text for `uncompress` and `uncompress2`. The other sections of
RFC 1951, such as the introduction, the overview, and the advice to
compressors, are each either traced or listed as left out with the
reason.

### 7. A differential test against zlib

The harness of Milestone 1, extended. A C program runs zlib on each input
and records what it returned. The model is evaluated on the same input,
and the two must agree.

**What is run on the zlib side:**

- `uncompress2`, the one-shot function;
- `inflate` on the whole input, as a zlib stream and as a raw Deflate
  stream;
- `inflate` on the same input cut at random places, with the output
  buffer cut too. The result must not depend on the cuts. This is a test
  of chunking independence, not a proof, and is evidence for the
  milestone after this one;
- `puff`, the reference decoder that ships in zlib's `contrib`, on raw
  Deflate. A third opinion costs little, and where `puff` and `inflate`
  disagree the model has to say which is right.

All of it on three builds, as in Milestone 1: pristine, patched, and
patched with the compiler's address and undefined-behavior checkers. A
report from a checker is a finding whatever the model says.

**Where the inputs come from:**

| Source | What it exercises |
|---|---|
| Streams made by zlib's `deflate`, at every level and strategy, from varied data | Valid streams of the kinds seen in practice |
| Those streams with bits flipped, bytes cut off, and pieces spliced | Streams that are nearly valid |
| A generator written from the relation | The corners: the longest codes, a distance code with one symbol, incomplete and over-full codes, the largest counts, distances at the edge of the window, stored blocks with a wrong length |
| Hand-written cases | One for each row of the table of differences, and one for each error zlib can report |

**Two tiers,** because evaluating a decoder inside Rocq is slow:

- **In every full build:** a fixed set of a few thousand inputs, evaluated
  by Rocq itself, as the Adler-32 test is. Nothing new is trusted.
- **In a campaign, run on request:** the decoder extracted to OCaml and run
  on millions of inputs. Extraction is trusted for this, which is
  acceptable for evidence and would not be for a proof. The two tiers are
  tied by running the extracted decoder on the fixed set and requiring the
  same answers.

### 8. Checks on the test itself

A test that never fails proves little. Two measurements say how strong it
is.

- **Coverage of zlib.** The fixed set is run against a build of zlib that
  records which lines ran. Every place where `inflate.c`, `inffast.c` or
  `inftrees.c` reports an error has to be reached, and every line of
  those three files that these calls can reach is either reached or
  listed with the reason it is not.
- **Mutants of the model.** Small changes are made to the decoder: a
  table entry, a bound, a comparison. Each changed decoder has to disagree
  with zlib on at least one input of the fixed set. A mutant that agrees
  everywhere is either the same function or a hole in the test, and is
  listed with which.

## Exit criteria

| | What will exist | How it is checked | Not met if |
|---|---|---|---|
| 1 | The relation for Deflate and for the zlib wrapper, in Layer 1 | The layer check. It is definitions only. Its size in lines is recorded. | It depends on anything but the standard library and the Adler-32 definitions |
| 2 | The decoder, with the four outcomes | Test vectors computed at build time | Any outcome is left unspecified for some input |
| 3 | The theorem tying decoder and relation, in both directions | The assumption audit: it depends on no axiom | Either direction is missing. One direction alone is recorded as half met, not as met. |
| 4 | The acceptance set of zlib 1.4, and a theorem stating exactly how it differs from the RFC's | The assumption audit, and the table of differences with a ledger entry for each undocumented one | A known difference is described in prose only |
| 5 | The relation for `uncompress` and `uncompress2`, in Layer 2, with theorems that it can be met and that it fixes the result | The layer check and the assumption audit | |
| 6 | The traceability file for RFC 1951 section 3, RFC 1950 section 2, and the manual's text for the two functions | `check_trace.py`, with no entry pending except for a stated later milestone | A sentence of those passages has no entry |
| 7 | The fixed set, and the harness that runs it on three builds of zlib and on `puff` | `make full`. Zero disagreements that are not in the table of differences. Zero reports from the checkers. | A disagreement is waived without a ledger entry |
| 8 | A campaign of at least ten million inputs through the extracted decoder | A recorded run: the count, the sources, the time, and every disagreement | The run is shorter, or a disagreement is unexplained |
| 9 | The coverage report and the list of surviving mutants of the model | A check that fails if an error site is unreached or a survivor is unlisted | |
| 10 | Every disagreement found, classified | The ledger | |
| 11 | A review guide for the new specification text | It exists before the milestone closes | |

Criterion 10 needs a word. A disagreement between zlib and the model is
one of four things, and each has a place:

| It is | Then |
|---|---|
| A mistake in the model | Fix it, and add the input to the fixed set |
| An ambiguity in the RFC | Record the reading chosen, in the traceability file |
| A place where zlib departs from the RFC | A row in the table of differences, and a ledger entry if the manual does not document it |
| A defect in zlib | A ledger entry with the input as witness. If it bears on security, see the first decision below. |

## What is not promised

- **That zlib decodes correctly.** That is what the C proofs are for.
  Agreement on ten million inputs is evidence.
- **Anything about a stream fed in pieces,** beyond the test that cutting
  does not change the result.
- **Anything about time or memory.**
- **That the specification is right.** It will have been compared with
  zlib and with `puff`, and traced to the RFC. It will not have been
  reviewed by a Deflate expert unless one is found.

## Risks

- **The tying theorem may be large.** The one published formalization of
  Deflate in Rocq, listed under Related work in the README, was a doctoral
  thesis. Ours has a narrower goal, but this is the piece most likely to
  overrun. If it does, the honest outcome is criterion 3 half met, with
  the missing direction named.
- **Evaluating the decoder inside Rocq may be too slow** even for a few
  thousand inputs. Then the fixed set shrinks, or its inputs do, and the
  proposal says so.
- **The RFC may be ambiguous in more places than we expect.** Each one
  costs a decision. That is a result, not a failure.
- **Extraction is a new trusted step.** It is used for evidence only. It
  must not creep into anything called proven.

## What this does not settle

Three open decisions in the README are untouched by this milestone, and
none blocks it: how to stop writing each proof several times, when to
take up the two unproven transformation theorems, and what client each
file gets. All three must be settled before the first C proof of an
inflate function. This milestone would be a good time to do the second
of them alongside.

## Decisions to make

1. **Where a finding goes before it is public.** This is the first
   milestone that sets out to find defects in a released zlib. The
   objectives say a finding with security impact is reported privately to
   the maintainer first. This repository is pushed to a remote, and so
   are its build logs. Before any fuzzing starts, decide where such a
   finding is written down, and who decides whether it bears on security.
   **This should be settled first.**
2. **Whether the gzip wrapper is in.** Recommended: no.
3. **Whether the relation and the tying theorem are in,** or the decoder
   alone is the specification. Recommended: in. A decoder is close to
   zlib's code and far from the RFC's prose. Without the relation, the
   specification is one reading, by one author, of the kind of text where
   Milestone 1 found it useful to have two.
4. **Whether to specify `uncompress`.** Recommended: yes. It is small and
   gives the model a real function to face.
5. **Whether to use extraction for the campaign.** Recommended: yes, tied
   to the in-Rocq tier as described.
6. **How large the campaign is.** Ten million is a proposal. What matters
   more is the coverage criterion.
7. **Whether to add a coverage-guided fuzzer to the container.** The
   container has gcc and no fuzzer. Adding one changes the pinned image,
   which is part of the first target. Recommended: not yet. Start with
   the generator and the coverage measurement, and add a fuzzer only if
   coverage stalls.
8. **Whether `puff` is used as a third opinion.** It is in `contrib`,
   which the project puts out of scope as a subject. Recommended: yes, as
   a witness and not as a subject.

## Order of work

1. Settle decision 1.
2. Add RFC 1951 and write the traceability entries. This forces a close
   reading before any definition is written.
3. The relation.
4. The decoder, and test vectors.
5. The harness and the fixed set, against zlib and `puff`. Disagreements
   start arriving here, and they shape the acceptance set.
6. The acceptance set of zlib, and the table of differences.
7. The tying theorem.
8. `uncompress`.
9. Coverage, mutants of the model, and the campaign.
10. The review guide, and closing.

Steps 5 and 6 come before the theorem on purpose. Evidence that the
definitions are wrong is cheapest to act on before anything is proven
about them.
