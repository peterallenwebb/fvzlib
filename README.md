# fvzlib

A formal verification effort for [zlib](https://zlib.net).

## Goal

Produce either a world-class demonstration that zlib is correct, safe, and
secure, or a set of patches that bring it to that state.

No demonstration can be absolute. "Correct" here always means correct relative
to a specification, a set of build configurations, and a trusted base. The
objectives below exist to make those three things explicit, small, and
independently checkable.

## Contents

- [Status](#status)
- [Building and checking](#building-and-checking)
- [What is in the repository](#what-is-in-the-repository)
- [Guiding principles](#guiding-principles)
- [How we will work](#how-we-will-work)
- [Objectives](#objectives)
- [Known risks and limits](#known-risks-and-limits)
- [Decisions](#decisions)
- [Milestones](#milestones)
- [Related work](#related-work)
- [Open decisions](#open-decisions)
- [Spikes](#spikes)

This file says where the project stands and why it is set up as it is. What
was done on which day is in [docs/history](docs/history/milestone-1.md).

## Status

As of 2026-12-19.

- **One of zlib's fifteen library source files is done: `adler32.c`.** Its
  five functions are proven memory safe, and proven to return what the
  manual promises, for zlib 1.4 with one patch, on x86-64 Linux, under
  CompCert's semantics of C.
- **The claim is in [claims/adler32.md](claims/adler32.md),** with what it
  rests on and what it leaves out. It is a claim about one file and not
  about zlib.
- **Not covered by the claim:** termination of every call, the rest of
  what ISO C leaves open, and the compiled library. Since 2026-12-24 the
  claim's file also says that one program, which calls all five
  functions, ends.
- **Milestone 1 is closed,** with open items listed under
  [Milestone 1](#milestone-1-adler-32-end-to-end).
  [Milestone 2](#milestone-2-the-inflate-reference-model) was closed on
  2026-12-19, with open items listed under it. The Deflate format is written as a relation, traced to RFC 1951.
  There is a decoder, proven to decode exactly what the relation allows:
  it answers "decoded", with every byte used, for some bytes and some
  data when, and only when, the relation says those bytes are a stream
  for that data. So a stream
  stands for one sequence of data only, and bytes the decoder refuses
  have no stream at their start. Its other two answers are proven to
  mean what the specification says: if it answers "invalid", no stream
  begins with the bytes, and every beginning of a stream, short of the
  whole, is answered "incomplete". The zlib stream of RFC 1950 is defined
  around it, the header and the Adler-32 of Milestone 1, with a decoder
  that has the four answers and the same theorems. The Deflate relation
  holds of seventeen streams made by zlib 1.4. Every full build gives a
  first fixed set of 1859 inputs to zlib's decoder, to `puff` and to
  ours, and compares the answers. It gives another 1129, which are zlib
  streams, to zlib's `inflate` and `uncompress` and to ours, and every
  one of the 65,536 pairs of header bytes. zlib's `inflate` is given each
  input whole, a byte at a time, and cut into pieces in two ways drawn at
  random, and must answer the same. Of the inputs, 450 are streams that
  zlib made with a few bits or bytes changed. zlib still decodes 114 of
  them, and the other decoders must decode those to the same data.
  Another 264 are made by a program that follows the rules of the
  definition with random choices: streams, streams that break one rule,
  and streams that show one of the known differences. The
  set shows four places
  where zlib accepts more or less than the RFC as we read it, and none in
  the header or the checksum. `uncompress` and `uncompress2` are specified
  from the manual, as relations in Layer 2, with theorems that the
  specification can be met and that, a memory error aside, it fixes what
  a call gives back for a source that begins with a stream, as far as it
  speaks of it. Every full build calls zlib's two
  functions 3164 ways, with more and less room than the data needs, and
  checks what they give back against the specification. Nothing is proven
  of `uncompr.c` yet. Rocq also writes the decoders out as an OCaml
  program, for sets of inputs too large to run inside Rocq. Every full
  build has Rocq's kernel check that, on each input of the fixed set, the
  decoders answer exactly what that program printed. Beyond the fixed set
  the program is trusted for evidence only. A campaign outside the build
  gave zlib and the program ten million inputs made nearly valid by
  small changes, of which eight million differ from one another. It
  found no fifth, and nothing that the address or undefined-behavior
  checker reports. Its reports and the 3974 inputs behind the four
  differences are [kept](tests/campaign). Every full build checks that
  they agree with one another, and gives each of those inputs to zlib
  and the decoders again: each must be answered as the record says, for
  the same known difference. The fixed set runs 709 of the 1026 lines of zlib's
  inflate code, and every full build checks that each of the other 317
  is [listed](tests/differential/inflate_unreached.txt) with a reason why
  these calls cannot run it. The reasons are our reading of the source,
  which nothing checks. A reading of them by a model, on 2026-12-10,
  found no listed line that those calls could reach. A check outside the
  build makes 1036 small
  changes to the definitions the decoders are made of, one at a time, and
  asks whether the fixed set notices. Of the 880 that change the
  decoders it catches 779. The first run caught 602, and showed among
  other things that no input used twelve rows of the table of lengths or
  seven of the table of distances. Inputs were added for what it showed.
  The 101 that are left are [listed](audit/mutants-model.toml): 96 as the
  same decoders written another way, which is our reading and which
  nothing checks, and 5 that differ only for input that is not bytes,
  which the test cannot give and the proofs catch. What zlib accepts is
  now a second definition beside the RFC's, and
  [a table](docs/design/deflate-differences.md) says where they differ.
  Each difference is proven real: there are bytes that one definition
  takes and the other does not. The owner closed the milestone on
  2026-12-19.
  [Where each of its eleven exit criteria stands](#where-each-exit-criterion-stands)
  is set out below: eleven are met as worded, three of them by the
  owner's word on that day.
- **[Milestone 3](#milestone-3-the-foundations-of-the-proofs-of-inflate)
  was adopted on 2026-12-19 and begun the same day.** It asks whether
  the foundations of the C proofs of `inflate` hold. The first of its
  four questions, whether the proof can be checked in pieces, was
  answered yes on 2026-12-20, the second of its two criteria by the
  owner's word. The second, what the rest of the library holds that
  the verifier refuses, was answered by a survey of 2026-12-21, and
  the owner took it as answered that day. The third has three parts.
  The first, a theorem that the removal of forward jumps keeps a
  program's behaviour, was proven the same day. The second, the same
  for the split of structure copies, was proven on 2026-12-22, for
  copies of the shape zlib has and under a premise about memory;
  whether zlib only copies entries that were written was then tested,
  on 638 streams, and on each it does, which proves nothing. The owner
  has not read the statement of either, takes the first
  as correct for now, and owes the reading by the end of the project.
  (Since then: on 2026-12-24 the owner took both as read, from an
  account of them in plain English.)
  One small client of `inflate` was then taken through both, on
  2026-12-22, in a first pass at the third part, made before the
  reading the owner had asked for: the program, with `inflate.c` as
  zlib compiles it, never goes wrong, for one stored block and under
  four hypotheses. The owner then asked for a client that calls zlib's
  own init. Its contracts were drafted and put to the owner with a
  guide the same day, and the owner said they stand. None of them is
  proven. A spike then showed, for a small program, that memory got
  from an outside function can be taken to executions, and that a model
  of zlib's two memory functions meets the contracts drafted for
  them. The whole of that client is proven since, against the contracts
  as the owner read them: with `inflate.c` as zlib compiles it, the
  program never goes wrong, under four hypotheses, one of which is that
  four outside functions meet their contracts. That hypothesis is had
  since from four about the bytes of memory, one for each function,
  which stand beside it. An earlier
  spike of 2026-12-22 found how a contract that is assumed, as the one
  for `memcpy` is, can be carried to a statement about executions: as a
  hypothesis of that statement, which the owner decided to keep. The
  third and the fourth question were answered on 2026-12-24, and **the
  owner closed the milestone on 2026-12-25,** with open items listed
  under it.
- **No one outside the project has reviewed the specification.** A guide
  for a review is in
  [docs/reviews](docs/reviews/adler32-specification-guide.md), and
  [a second](docs/reviews/deflate-specification-guide.md) for the text
  that Milestone 2 added. No one has made the review it describes.
  For the owner's review of that text, which comes next, there is since
  2026-12-25
  [an account of it in plain words](docs/reviews/milestone-2-specification-account.md),
  written by its author, and
  [a list](docs/reviews/milestone-2-specification-review-list.md) by
  which a second reader checks the text and the account. The owner's
  collaborator, a language model, made that reading the same day, in
  two passes:
  [the first](docs/reviews/deflate-specification-review.md) and
  [a follow-up](docs/reviews/milestone-2-specification-review-findings.md).
  It found no fifth difference between zlib and the RFC's reading, and
  four places where the specification is unclear or weak for the
  streaming model. [What stands and what is the owner's to
  decide](docs/reviews/milestone-2-specification-review-response.md).

Each function ends in one of three states: proven as is, proven after a
named patch, or excluded with a stated reason.

| File | State |
|---|---|
| `adler32.c` | Done. `adler32_z` is proven after patch 0001. `adler32`, `adler32_combine`, `adler32_combine64`, and the internal combine function are proven as is. |
| `compress.c`, `crc32.c`, `deflate.c`, `gzclose.c`, `gzlib.c`, `gzread.c`, `gzwrite.c`, `infback.c`, `inffast.c`, `inflate.c`, `inftrees.c`, `trees.c`, `uncompr.c`, `zutil.c` | Not started |

What stands behind the one file that is done:

- **One finding about zlib 1.4.** `adler32` with a null buffer and a length
  of 1 read through the null pointer, against the manual. It is
  [F0001](ledger/F0001-adler32-null-buffer-length-one.md), and the one
  patch in the patch sequence resolves it.
- **Proven equals built.** The source given to the verifier is, token for
  token, what the upstream build compiles, apart from one accepted
  difference.
- **The reference model agrees with zlib as gcc builds it,** pristine and
  patched, on about five thousand inputs in every full build.
- **Mutation testing.** Of 525 small changes to the file, 521 make a proof
  fail, and the other 4 are explained.
- **Every precondition is reviewed,** and the build fails if one changes
  without its review.
- **Traceability.** The 31 sentences about Adler-32 in RFC 1950 and the
  manual are each mapped. None is pending. The one that belonged to the
  stream format was mapped on 2026-12-04.
- **A statement about executions, for one program.** A client that calls
  all five functions never goes wrong in CompCert's semantics, given two
  hypotheses about external calls. See
  [proofs/adler32_client](proofs/adler32_client/README.md).
- **Cost.** Each function with a tick counter added is proven to meet a
  cost bound. That does not yet give a theorem that a function as shipped
  terminates.
- **One command checks all of it,** in a container defined by one file. It
  passes on the development laptop and on a hosted runner that builds the
  container from nothing.

## Building and checking

On a machine that has only git and Podman:

```
git submodule update --init
tools/in-container.sh make full
```

That runs every check and every proof, but for the spikes that the
Makefile names as kept and no longer built: one, `spikes/inflateclient`,
from 2026-12-25. Once the toolchain container
exists it takes about forty minutes on a machine with 16 processors and
61 GB of memory, and about an hour in continuous integration, on 4
processors and 16 GB. Most of that is the spikes. They are built side by
side where one does not read another. The proofs of five of them hold
from 4.5 to 9.7 GB each, and a machine with under 30 GB builds those
five one at a time. The spike of 2026-12-19, `spikes/pieces`, adds
about fifteen minutes of its own, which those two figures do not
include. The first run builds the container, which
took about fifteen minutes on a 16-core machine and will take longer on a
smaller one. See [The build environment](#the-build-environment-a-container)
and [docs/moving-to-linux.md](docs/moving-to-linux.md).

**The spikes are not built on every push.** From 2026-12-24, by the
owner's decision, `make mainline` runs everything `make full` runs but
the spikes, and continuous integration runs that on every push. It runs
`make full` once a week, and when started by hand. The times above are
old: on 2026-12-24 `make full` took about 100 minutes on the 16-processor
machine and from 137 to 172 minutes in continuous integration. A change
to a spike, or to a file a spike reads, such as one of `proofs/lib`, is
to be given `make full` by hand: on a push nothing else builds the
spikes for a week.

`make full` refuses to pass anywhere but x86-64 Linux, the project's first
target. Without a container, `tools/bootstrap.sh` installs the toolchain
into an opam switch on the machine itself, and on a machine that is not the
target `make full EXPLORATORY=1` runs the same checks and labels the result
exploratory.

For everything but the proofs, with the pinned toolchain active and a C
compiler available:

```
git submodule update --init
make check
```

That compiles the Rocq sources of the two specification layers, which runs
the test vectors. It then checks the layer dependency rules, the assumption
audit, and traceability against RFC 1950 and the pinned `zlib.h`. It
applies the patch sequence to a copy of upstream and runs each witness
against both trees. Last, it checks that the review of preconditions lists
every clause of every contract.

Mutation testing is separate, since it takes most of an hour:
`tools/in-container.sh make mutants JOBS=14`. So is mutation testing of
the reference decoders, which takes about 45 minutes and needs `make
differential` first: `tools/in-container.sh make model-mutants`. With
`PART=K/N` either one checks part K of N of its mutants. A second
workflow, `.github/workflows/mutants.yml`, runs both once a week on
GitHub, each in four parts. It does not gate a push. Its first run,
started by hand on 2026-12-09, passed in every part and took 42 minutes.
Its first run on the schedule, on 2026-12-13, passed in every part too.

A campaign is run by hand, after `make differential`:
`tools/in-container.sh python3 -B tools/campaign.py --inputs 10000000`.
Ten million inputs took four and a half hours. It writes under `build/`,
which `make clean` removes, so what the record cites of a run is copied
to `tests/campaign`. `make full` runs the inputs kept there again, with
`make campaign-inputs`, which takes some seconds.

Numbers in this README and in the reviewers' guides are held to a fresh
count, by `make numbers` in every full build. The numbers it holds are
listed in [`audit/numbers.toml`](audit/numbers.toml), each with where
it is stated and how it is counted: lines of files, entries of lists,
and figures from the report the differential test has just written. A
number that is not listed is not checked, and that file says which are
left out. The words around a number are not checked at all.

## What is in the repository

| Path | Contents |
|---|---|
| `spec/format/` | Layer 1. Format specifications. Standard library only. |
| `spec/api/` | Layer 2. API behavior. Depends on Layer 1 only. |
| `proofs/` | Layers 3 and 4. C contracts and the VST proofs that the code meets them. `proofs/adler32` is the one file done so far, `proofs/adler32_client` is a whole program that calls it, and `proofs/lib` holds what the proofs share. `proofs/zlib.mk` holds the flags under which zlib sources are given to the verifier. |
| `claims/` | What is claimed, one file per claim, each with a list of what it refers to that the build checks. So far `adler32.md`. |
| `ledger/` | Findings about zlib, differences between zlib and the RFCs that the manual does not document, and obligations about program transformations with the status of each, one file each |
| `trace/` | Traceability from source sentences to definitions and theorems |
| `audit/` | What the checks compare against. See the list below. |
| `upstream/zlib/` | Pristine zlib 1.4, a git submodule pinned to the release commit |
| `patches/` | The patch sequence: one file per patch, and the `sequence` file that orders them. It holds one patch. |
| `tests/witness/` | Programs that fail on pristine zlib and pass once patched |
| `tests/differential/` | The differential test of the reference model against zlib: a C program that records what zlib returns, and the Rocq file that compares the model with it |
| `tests/extracted/` | The reference decoders written out by Rocq as an OCaml program, and the driver that runs it. For evidence only. |
| `tests/campaign/` | What is kept of the campaigns: the report of each run, and the inputs on which zlib and the decoder of the RFCs' reading differed. `make full` checks that they agree with one another, and gives the inputs to zlib and the decoders again. |
| `references/` | Source documents, unmodified |
| `tools/` | Checks run by the build, `bootstrap.sh`, which installs the pinned toolchain, and `in-container.sh`, which runs a command in the toolchain container |
| `env/` | The pinned package versions, the `Containerfile` that defines the toolchain container, and the list of accepted differences for the build check |
| `spikes/` | Exploratory experiments, each with its own README. Nothing the record cites lives here. `make full` builds them, and `make mainline` does not. |
| `docs/design/` | Design notes, as written before the work they describe |
| `docs/history/` | What was done on which day, one file per milestone |
| `docs/retrospectives/` | A look back at each milestone |
| `docs/reviews/` | Guides for reviewers, and their findings |
| `docs/moving-to-linux.md` | How to run the work on x86-64 Linux, and what the move found |
| `build/` | Generated. Holds the pristine and patched trees. Not committed. |
| `.github/workflows/` | Continuous integration. `mainline.yml` runs `tools/in-container.sh make mainline` on a fresh machine on every push. `full.yml` runs `make full`, which adds the spikes, once a week. `mutants.yml` runs the two mutant checks once a week. |

In `spec/`, a file named after a topic holds definitions only and is trusted
reading. Its `Facts` and `Tests` companions hold evidence and need not be
read to know what is claimed.

What is in `audit/`:

| File | Contents |
|---|---|
| `Adler32.v` | The results of the specification layers that must depend on no axiom |
| `allowed-axioms.txt` | The six axioms a proof of a C contract may depend on |
| `execution-axioms.txt` | Five more that a result about executions may depend on |
| `semantics-parameters.txt` | Two names CompCert leaves undefined, which a result about executions may mention |
| `preconditions-adler32.toml` | The review of every precondition of the Adler-32 contracts |
| `mutants-adler32.toml` | The mutants of `adler32.c` that survive mutation testing, each with its reason |
| `mutants-model.toml` | The mutants of the reference decoders that the differential test does not catch, each as the same decoders or as a hole in the test, with its reason |
| `numbers.toml` | Numbers that this README and the reviewers' guides state, each with how it is counted afresh and the words it is stated in |
| `survey/` | The survey of the fourteen source files without a proof: the table of what VST makes of each function, the counts, six facts about CompCert's semantics, seven probes, a rule for zlib's unions, and a README |

This layout is final, by the owner's decision of 2026-12-25.

## Guiding principles

The first four are the reason the project exists. The rest support them.

1. **No vulnerabilities for dependents.** Maintainers who depend on zlib should
   have the highest possible confidence that using it introduces no
   vulnerability of any kind.
2. **It does what is claimed.** They should have the highest possible
   confidence that the code does what is claimed, and that new releases do not
   break that claimed behavior.
3. **Bounded work.** Every function call terminates after a well-characterized
   number of operations.
4. **Releases are checkable.** New releases of zlib can be checked for
   regressions against these criteria.
5. **The trusted base is explicit.** Every guarantee rests on something
   unproven: the proof checker, the C semantics, the platform ABI, the
   specification text. We enumerate these and keep the list short.
6. **The specification is the primary product.** A proof against a vague or
   wrong specification is worth nothing. Specifications are short, readable by
   a zlib maintainer who is not a proof engineer, and stated in terms of byte
   sequences.
7. **Correctness is defined by the documents, not by the implementation.** The
   zlib manual (`zlib.h`) and RFCs 1950, 1951, and 1952 define correct
   behavior. Where the code and the documents disagree, we decide consciously
   and record the decision.
8. **Guarantees hold under ISO C.** Dependents build with many compilers. A
   property that holds only under one verifier's C semantics is not enough.
9. **Every input is adversarial.** Preconditions may constrain only what the
   caller controls, such as a valid stream structure and buffers of the stated
   size. They never constrain data content.
10. **Every resource is bounded.** Time, memory allocated, allocator calls,
    stack depth, and output per call are each bounded by a stated function of
    documented parameters.
11. **Claims are honest.** We never claim more than is proven. Limits are
    stated as prominently as results.
12. **Change is local.** Proofs are modular, so a change to one function
    requires re-proving that function and little else.
13. **Specifications are a consumer artifact.** A downstream project doing its
    own verification can import our function contracts.

## How we will work

These objectives are ambitious, and we will not attempt them end to end from
the start.

- **Incremental value.** Each step must deliver knowledge or a usable result on
  its own. A partial result that is honest about its scope is a success.
- **Common builds first.** We begin with the build options most commonly used
  in release builds, on the most widely deployed platform, and widen from
  there.
- **Verify what ships.** We do not verify a configuration that is easier to
  prove but that nobody runs.
- **Demonstrate first, upstream later.** We do not expect upstream appetite
  without a complete product and considerable trust building. The first target
  is a demonstration on a patched copy of the most recent zlib release. Patches
  are kept upstream-ready but are not submitted officially until that
  demonstration exists.
- **Every line accounted for.** Each function ends in exactly one of three
  states: proven as is, proven after a named patch, or excluded with a stated
  reason. That table is both the progress tracker and the final result.
  Its present form is under [Status](#status).
- **The riskiest steps first.** Decided 2026-12-19. Work is planned by
  seeking out the most unclear and risky steps and doing them first, to
  reduce long-term risk. A step whose answer could change the plan is taken
  before the steps that would build on it. An answer of no is a result.

## Objectives

### The claim

- **One headline claim.** A single sentence a dependent can quote, naming the
  zlib release, the configurations, and the limits.
- **One top-level theorem.** The claim is backed by a single linked theorem
  with its assumptions printed, not by per-function proofs joined by unchecked
  glue.
- **Four guarantees, each told apart.** Decided 2026-12-25, when the
  owner adopted a collaborator's review of what a statement about
  executions says. "Never goes wrong" alone is not the claim. The
  eventual claim gives four things, each as a statement of its own that
  a reader can find, about executions of the program as written:
  - **Safety:** execution never goes wrong.
  - **Termination:** execution ends, within a stated bound.
  - **Functional correctness:** the status returned, the input
    consumed and the output produced agree with the specification.
    For a program that takes its input from outside, the statement
    relates the input it received to the output it produced (decided
    the same day, on the review of `spikes/inputclient`).
  - **Resource correctness:** every allocation is released on every
    way out that applies.

  The sections below say what each asks. How each is reached is left
  to the planned work.

### Subject and scope

- **Upstream source, verbatim.** The subject is the most recent upstream zlib
  release, pinned by tag and hash. Every deviation from it is a named patch.
- **The library proper.** Scope is the code that compiles into the zlib
  library and the API in `zlib.h`. The `contrib` directory, including minizip,
  is out of scope and we say so prominently.
- **A configuration matrix.** Coverage is declared per cell of a matrix of
  build options, data models, and byte orders. The first cell is the most
  common release build.
- **Inflate first.** Decompression of untrusted input is the main attack
  surface and takes priority over compression.
- **Proven equals built.** A mechanical check ties the preprocessed source
  given to the verifier to what the official build compiles.

### Safety and security

- **Memory safety.** No out-of-bounds access, use after free, null
  dereference, or read of uninitialized memory, for every exported function
  under its documented preconditions.
- **No undefined behavior under ISO C.** Each difference between the
  verifier's C semantics and ISO C is enumerated and closed by a proof, a
  second tool, or a patch. Known candidates are shifts of negative values,
  aliasing, implementation-defined conversions, and evaluation order.
- **A written threat model.** The attacker may control compressed input,
  plaintext, every integer parameter, gzip header fields, and allocator
  failure at any call.
- **Minimal preconditions.** Each precondition is reviewed for being necessary
  and checkable by the caller.
- **No leaks.** Every path, including every error path, releases what it
  allocated.
- **Stream independence.** Operations on distinct streams do not interfere,
  which is the basis of the library's thread-safety claim.
- **Output depends only on input.** Output is a function of the input,
  parameters, and call sequence. No unrelated or uninitialized memory can
  reach it.
- **Historical CVEs.** Every past zlib CVE becomes a regression test, and each
  memory-safety CVE becomes a stated corollary of the proofs.

### Functional correctness

- **Reference models.** Executable models of Deflate, the zlib and gzip
  wrappers, CRC-32, and Adler-32, validated against RFC test vectors and
  differentially against upstream.
- **Inflate.** Inflate produces exactly what the model decodes, or reports a
  data error.
- **A precise acceptance set.** The model defines exactly which byte streams
  inflate accepts, including its documented leniencies.
- **Deflate.** Deflate output is format-valid and inflates to the input.
- **Bounds.** The output bound functions are sound.
- **Chunking independence.** Results do not depend on how the caller splits
  input and output across calls, except where the manual says they do.
- **Documented modes.** Flush modes, strategies, levels, and dictionary
  functions behave as the manual states.
- **Checksums.** The checksum functions equal their mathematical definitions.
- **Determinism.** Output is deterministic within a release. Byte-stable
  output across releases is tested, not proven.

### Termination and cost

- **Termination.** Every exported function terminates on every input. There
  is no recursion.
- **A defined cost unit.** "Number of operations" has one fixed, formal
  meaning across the project.
- **Per-call bounds.** Each exported function has a proven cost bound in terms
  of input length, output space, and documented parameters.
- **Streaming progress.** Each streaming call consumes input, produces output,
  or reports that it cannot, so a correct caller loop terminates on finite
  input.
- **Space bounds.** Allocation and stack depth have proven bounds.

### Specification validation

- **Traceability.** Every normative sentence in `zlib.h` and the three RFCs
  maps to a theorem, a test, or an explicit "not covered" entry.
- **Mutation testing.** Reintroducing each historical CVE, and random
  mutations of the source, must make a proof fail. This guards against vacuous
  specifications.
- **A verified client.** zlib's own canonical usage example is proven to
  round-trip any input, showing the specifications are strong enough to build
  on.
- **Informal arguments become theorems.** Safety margins that upstream
  justifies in comments or by separate programs are proven. Examples are the
  decoding table size bound, the shared buffer layout in deflate, and the
  margins of the fast inflate loop.

### Findings and patches

- **A findings ledger.** Every failed proof attempt resolves into a defect
  with a witness input, an undocumented precondition, or a tool limit.
- **Three patch classes.** Defect fixes, hardening that removes undefined
  behavior, and restructuring done only for provability. The third class is
  kept minimal and each such patch carries an equivalence argument.
- **Documentation patches count.** Making an implicit precondition explicit in
  the manual is a valid result.
- **Upstream-ready patches.** Patches follow upstream style and portability
  rules and come with benchmarks showing no regression, so they can be
  submitted once the demonstration is complete.
- **Responsible disclosure.** A finding with security impact on released zlib
  is reported privately to the zlib maintainer before it is made public. This
  is separate from, and not deferred with, official patch submission.

### Evidence, reproducibility, and review

- **Machine-checked proofs.** Proofs are checked by a small trusted kernel,
  with no admitted lemmas or project-specific axioms beyond a published list.
- **Independent evidence.** A second tool with a different trusted base checks
  the same source. The verified source is fuzzed differentially against the
  reference models. Of all the objectives, this has the lowest priority.
- **Named assumptions.** The C library functions zlib calls, and any
  operating system or instruction behavior we rely on, are listed as named
  assumptions.
- **Reproducibility.** The whole result rebuilds from an archived, pinned
  environment with one command.
- **External review.** The specifications are reviewed by a zlib expert and a
  verification expert.
- **Prior art.** A survey positions this work against existing verified
  compression efforts. A first pass is under [Related work](#related-work).
- **A reusable specification layer.** Models and specifications are
  independent of the implementation, so other Deflate libraries can be checked
  against them.

### Regression checking

- **Verification is a gate.** Continuous integration rechecks every proof from
  a clean environment and compares the assumption list against an allowed set.
- **Status per upstream tag.** Each upstream release gets a published
  verification status.
- **An intake procedure.** A written procedure takes a new upstream release
  through diffing, re-proving changed functions, and rerunning the test
  suites. Time to re-verify is tracked.
- **Specification changes are behavior changes.** A release either states that
  the specification is unchanged or lists what changed.

### Non-goals

- Compression-ratio side channels, which are inherent to compression.
- Code outside the library proper, including `contrib`.
- Other zlib-compatible implementations, although the specification layer
  should be reusable for them.
- A guarantee about binaries from unverified compilers beyond what freedom
  from undefined behavior under ISO C provides.

## Known risks and limits

- **Termination and cost.** Mainstream separation logic tools for C prove
  partial correctness only. Our approach is tick instrumentation, described
  under Decisions. It gives proven cost bounds for code with a counter
  added. The theorem that carries a bound to the code as shipped is not
  proven, so no function has a termination theorem yet.
- **A library has no theorem about executions of its own.** VST's soundness
  theorem speaks of a whole program. A statement that a zlib function
  never goes wrong is therefore made for a client program. It rests on two
  hypotheses about external calls, and on more axioms than the proofs of
  the contracts do.
- **Hard limits.** Inline assembly, variadic formatted output in the file
  layer, and operating system I/O can at best be handled through small
  axiomatized models. The headline claim must name them.
- **Provability patches.** If upstream never accepts them, the result is a
  demonstration about a patched zlib. We accept that as the first target.
- **Scale.** The full objective set is large. The incremental approach above
  is the mitigation.

## Decisions

### Primary toolchain: VST with CompCert

Decided 2026-11-23.

The primary proofs are written in the Verified Software Toolchain (VST), in
the Rocq prover, against CompCert's Clight semantics. We use the stable VST
2.x line. The 3.x line, built on Iris, is still in beta and will be revisited
when it is released. Exact versions are given under "Toolchain versions"
below.

Why:

- The proofs are foundational. VST's program logic is itself proven sound
  against CompCert's operational semantics, and CompCert's correctness theorem
  extends the result to machine code.
- VST has been used to verify deployed C code of a similar character, with
  byte buffers, bit manipulation, and tight loops.
- Its function contracts can be imported by downstream verification projects.
- No alternative offers the same combination. In particular, no Lean tool for
  C verification is mature, and Lean has no verified C compiler.

Consequences we accept, each confirmed against the installed VST and the
upstream source:

- **No goto.** VST can prove a goto statement only when it is unreachable.
  Upstream `inflate`, the fast inflate loop, and `inflateBack` use goto. See
  the decision on provability transformations below.
- **Partial correctness only.** Termination and cost bounds need a
  supplementary method.
- **One target's choices per proof.** CompCert fixes every
  implementation-defined choice for a given target, and Clight fixes one
  evaluation order. See the policy below.
- **No inline assembly.** The ARM CRC path cannot be proven at the C level.
- **Target coverage.** CompCert targets are LP64 or ILP32. The 64-bit Windows
  data model is out of reach for the primary proofs.
- **Licensing.** CompCert is licensed for non-commercial use, with commercial
  licenses sold by AbsInt. The parts VST depends on are also available under
  the LGPL, so the proofs can be reproduced freely. Most dependents will build
  with other compilers, so the ISO C argument below is the main route by which
  the proofs deliver value to them.

### Toolchain versions

Decided 2026-11-24.

| Tool | Version |
|---|---|
| Rocq | 9.2.0 |
| CompCert | 3.18 |
| VST | 2.17 |
| OCaml | 4.14.3 |

All are installed from opam, using the default repository and the
`coq-released` repository. The same versions are used on every machine. In
the toolchain container both repositories are fixed at one commit each.
`env/packages.lock` pins every opam package in the switch, 23 in all, and
`tools/check_env.py` compares an installation with it.

Why these:

- This is the newest set that works together. Rocq 9.3.0 exists, but the
  CompCert 3.18 package does not accept it yet.
- CompCert 3.18 changed its formal semantics. Loads and stores carry an
  explicit check on address offsets, the memory model handles alignment per
  target, and the semantics of `free` is stricter. VST 2.17 adapts to this.
  Proofs written against an older release would rest on an older definition
  of the language.
- CompCert 3.17 and 3.18 fixed front-end bugs, including one in how switch
  statements are elaborated, and 3.18 fixed a jump table instruction on
  x86-64.

Known quirk: the CompCert 3.18 release reports itself as version 3.17. Its
`VERSION` file was not updated upstream. The installed sources do contain the
3.18 semantic changes. We therefore identify CompCert by its opam package
version and source hash, never by the output of `ccomp -version`.

Checked on the x86-64 Linux target with these versions: every proof for
`adler32.c` passes, and each rests on VST's standard axioms only. The
CompCert front end translates all fifteen library source files of zlib 1.4,
under the flags in `proofs/zlib.mk`, with no warnings and nothing disabled.

### Policy on undefined, implementation-defined, and unspecified behavior

Decided 2026-11-23.

- **Undefined behavior.** We identify every instance we can find in zlib and
  patch it where that is reasonable. VST already rules out signed overflow,
  out-of-range shift amounts, division errors, invalid pointer use, and use of
  uninitialized values. The residue, which includes shifts of negative values
  and violations of the aliasing rules, is handled as described under
  "Closing the undefined behavior gap, and secondary tools" below.
- **Implementation-defined and unspecified behavior.** We accept reliance on
  it only where we can show that every behavior permitted by the C standard
  meets our specification. In practice that means one of two things: showing
  that the code never exercises the behavior, or, for parameters such as type
  widths and byte order, re-checking the proofs for each supported target and
  declaring the result per matrix cell.
- **Evaluation order.** A check establishes that no expression's value depends
  on the order in which its operands are evaluated. This check needs a
  secondary tool, so it is low priority and stays open until then.
- **The resulting claim.** "Holds for any conforming compiler" is not a single
  VST theorem. It is a VST theorem together with a checked argument that zlib
  stays inside the fragment of C where CompCert's semantics and the standard
  agree.

### Provability transformations, starting with goto

Decided 2026-11-23.

Where VST cannot express a construct that upstream uses, we do not patch the C
source by hand. We transform the program in the Clight syntax tree that the
proofs are written against, and we leave the upstream source untouched.

- **Mechanical and minimal.** Each transformation is computed by a small,
  auditable Rocq function. It is never a free-form rewrite.
- **Equivalence is an explicit obligation.** Each transformation has a ledger
  entry stating that it preserves behavior. The entry is either proven, by one
  theorem covering every function the transformation applies to, or listed as
  an assumption in the headline claim. Work may proceed while an entry is
  unproven.
- **Source patches are the fallback.** If a transformation cannot be made to
  work, we fall back to a provability patch on the C source, knowingly, with
  its own equivalence argument. Such a patch joins the patch sequence.

Why:

- The shipped code stays the original, so theorems apply to what dependents
  actually run, there is no performance question, and nothing depends on
  upstream accepting a patch.
- A transformation reapplies to each new upstream release with no rebasing and
  no new equivalence proof.
- Keeping restructuring out of the source diff lets the findings ledger say
  "zlib is correct except for these named defects".
- Goto is the first case of a category. This rule covers the later cases.

What we measured, on the 1.4 release tag with the default configuration: goto
appears only in `inflate.c`, `infback.c`, and `inffast.c`. The other twelve
library source files contain none.

| File | Goto statements written | After macro expansion | Pattern |
|---|---|---|---|
| `inflate.c` | 15 | 37 | Forward jump to one cleanup label at the end of the function |
| `infback.c` | 5 | 21 | Forward jump to one cleanup label at the end of the function |
| `inffast.c` | 2 | 2 | Backward jumps that form loops |

Planned treatment:

- **Forward jumps to the cleanup label.** Replace each jump with a copy of the
  code at the label. This is valid because the label is at the end of the
  function and the code after it always returns. It is also the shape with the
  simplest behavior-preservation proof.
- **Backward jumps in the fast loop.** These need separate treatment, since
  copying the target does not work for a jump backward. Not yet designed.
  A [spike](spikes/backwardjumps/README.md) of 2026-12-15 wrote one
  candidate: the code at each label becomes a loop. It is not adopted, and
  whether to adopt it is open decision 6.

What the contract transfer spike found. It is described in
[spikes/transfer/README.md](spikes/transfer/README.md).

- **A contract cannot be carried back as a VST contract.** VST itself proves
  that a goto can only be verified from a contradictory precondition. A
  function with a reachable goto therefore has no VST contract at all.
- **A statement about executions can be carried back.** VST's soundness
  theorem turns a verified program into the statement that it never gets
  stuck, in terms of CompCert's semantics. A behavior-preservation theorem
  for the transformation carries that statement to the original program.
- **Downstream verifiers still get contracts.** They import the contracts of
  the transformed functions and apply the behavior-preservation theorem to
  their final whole-program result.
- **The proof-side workflow works.** A toy function with a forward goto was
  transformed, and a VST contract for the result was proven.
- **Only three files are affected.** The twelve library files without goto,
  including `adler32.c`, have their functional contracts proven directly on
  the real code.
- **That last point does not hold for `inftrees.c`.** A
  [spike](spikes/forwardjumps/README.md) of 2026-12-15 found that VST
  refuses `inflate_table`, which has no goto, because four of its
  statements copy a structure. It refuses `inflate` and `inflateBack` for
  the same reason, with seven such statements each, whether their gotos
  are removed or not. No other function of the library has one. What to
  do about them is open decision 5.

**Decided 2026-11-24, provisionally:** for the three files with goto, our
claims take the form of statements about executions. Upstream source stays
verbatim. The alternative, source patches that remove the gotos, is set
aside. The decision may be revisited once the form of these statements is
better understood.

What a statement about executions is, in plain terms:

- A VST contract is a claim attached to the text of one function. It says
  that if the function is called with its precondition met, it behaves
  safely and returns with its postcondition met. Other proofs can build on
  it, function by function.
- A statement about executions is a claim about a whole program running. It
  says that the program, started from its initial state, never reaches a
  state where the C semantics has no next step. Out-of-bounds accesses,
  null dereferences, and the other undefined behaviors are all states of
  that kind, so "never gets stuck" rules them out.
- VST's soundness theorem converts the first kind into the second. Once
  every function of a program has a proven contract, the theorem concludes
  that the whole program never gets stuck.

How the pieces fit for a file with goto:

1. We transform the function, removing its gotos, and prove VST contracts
   for the transformed version.
2. Anyone using the library proves their own code against those contracts.
   VST's soundness theorem then says their program, linked with the
   transformed library, never gets stuck.
3. Our behavior-preservation theorem says the transformed program and the
   original take corresponding steps. So the original program, the one with
   the gotos, never gets stuck either.

The guarantee reaches the real code, but only at step 3 and only for a whole
program. There is never a contract attached to the text of the original
function. For the twelve files without goto none of this is needed, and
contracts attach to the real code directly.

Where the transformations stand:

| Transformation | Ledger entry | Behavior preservation |
|---|---|---|
| Removing forward gotos | [T0001](ledger/T0001-goto-elimination.md) | Proven on 2026-12-21, in both directions, for a removal that covers `inflate` and `inflateBack`. Used for one small program, and on 2026-12-22 for one small client of `inflate`. |
| Adding a tick counter | [T0002](ledger/T0002-tick-instrumentation.md) | Two theorems, both proven. The second on 2026-12-24, for programs with no jump, with three side conditions more than it was first stated with. Used for one program, the client of `adler32.c`. The owner took its statement as read on 2026-12-24. |
| Adding arithmetic guards | [T0003](ledger/T0003-arithmetic-guards.md) | Proven, in the direction the claim for `adler32.c` needs |
| Splitting structure copies | [T0004](ledger/T0004-structure-copies.md) | Proven on 2026-12-22, in both directions, for copies with a variable of the function on one side, which all eighteen of zlib's are, and under a premise that memory is within the reach of a pointer. Used for one small program, and on 2026-12-22 for one small client of `inflate`. |

A statement about executions has been made for one whole program so far, a
client of `adler32.c`. See
[proofs/adler32_client](proofs/adler32_client/README.md). Arithmetic guards
are described under
[Closing the undefined behavior gap](#closing-the-undefined-behavior-gap-and-secondary-tools).

### First target

Decided 2026-11-23.

| Part | Choice |
|---|---|
| Release | zlib 1.4, tag `v1.4`, commit `99623ef7097352da7993ba614161fd6a311e046e`, dated 4 November 2026 |
| Build options | Upstream `./configure` defaults with no extra defines |
| Platform | x86-64 Linux |
| Data model | LP64, little-endian |

This is the first cell of the configuration matrix. Planned later cells, in
order:

1. **ARM Linux, same options.** A baseline ARM Linux build does not enable
   the inline assembly CRC path, so it should compile the same zlib code.
   Expected to be nearly free.
2. **Debian and Ubuntu on x86.** Their packaging adds `-DUNALIGNED_OK`, which
   makes the deflate match finder read 16-bit values through cast pointers.
   It affects deflate only and is a likely finding under the undefined
   behavior policy.
3. **macOS on ARM.** Apple's compiler enables the inline assembly CRC path,
   which needs an instruction-level model.

Why:

- 1.4 is the most recent release and is already shipped by Alpine, Arch, and
  Homebrew. Debian and Ubuntu were still on 1.3.x when we checked.
- 1.4 is a security release. Its changelog lists about a dozen memory-safety
  fixes across inflate, deflate, and the file layer. Each one is a ready-made
  case for mutation testing.
- The upstream defaults are what Alpine, Arch, and Homebrew build, and they
  are the baseline every other distribution modifies.
- x86-64 Linux is the most widely deployed platform for upstream zlib, and no
  code path on it uses assembly.
- CompCert's front end translates all fifteen library source files of 1.4
  in this configuration, on the target, with nothing disabled.

Consequences:

- **The work is done on x86-64 Linux,** in a container. The Clight syntax
  trees are generated against the container's system headers. See
  [The build environment](#the-build-environment-a-container).
- **"Proven equals built" has real work to do.** CompCert reports the 1999
  standard version and current gcc reports a later one. zlib tests that value
  in three headers. In the default configuration the affected code appears
  inactive, and a mechanical check has to confirm it for each file. The
  check is `tools/check_build.py`. It has confirmed it for `adler32.c`.
- **Fedora is not covered.** It ships zlib-ng in compatibility mode, which is
  a different codebase.
- **Optimization level is not part of the cell.** The proofs concern the
  source. Distributions vary between `-O2` and `-O3`.

### Termination and cost: tick instrumentation

Decided 2026-11-23.

VST proves that a program never gets stuck, for any number of steps. A program
that loops forever satisfies that, so VST alone says nothing about
termination. We therefore treat termination as a safety property.

- **Instrument.** A small Rocq function adds a counter to the Clight syntax
  tree. The counter is decremented at every loop iteration, every backward
  jump, and every function entry. If it would go below zero, the program takes
  a step that VST can only prove unreachable.
- **Prove safety.** Each function contract gains a cost clause. The caller
  supplies a counter at least as large as a stated bound, and the function
  returns what is left. An ordinary VST proof shows the counter never runs
  out.
- **Conclude termination.** One generic theorem says a program whose ticks are
  bounded must terminate. A second says that removing the counter does not
  change behavior.

This is a provability transformation under the rule above. It adds two ledger
entries, bounded ticks imply termination and erasure preserves behavior, and
it shares the open risk about carrying a contract back to the original code.

**The cost unit** is the number of loop iterations and function calls of the
source program. It is a property of the source, so it means the same thing
under any compiler. It bounds machine steps up to a constant, because only a
bounded amount of straight-line code separates two ticks.

How contracts state cost:

- **Bounds are amortized.** Some work is deferred between calls. Deflate, for
  example, slides its window occasionally and carries pending output. A
  per-call bound has a potential term on the stream's abstract state, plus
  terms linear in input consumed and output produced.
- **Library calls are charged by size.** A copy of a given length costs that
  many ticks, added mechanically before the call.
- **Caller-supplied allocators are assumed to terminate.** The assumption is
  named in the headline claim, and each call is charged one tick.
- **Deflate's bound is a function of the level**, since the match search is
  limited by the chain length in the level table.

Alternatives rejected:

- Counters in loop invariants only, without instrumentation. This gives
  bounds on paper, but nothing machine-checked says the program terminates.
- A second tool with loop variants. It would not be foundational, and its
  bounds would not compose with the VST contracts.
- Waiting for native total correctness in VST. None is available.

Where this stands, for `adler32.c`:

- **A cost bound is proven for each of the five functions with ticks
  added,** together with memory safety and the value returned, for every
  call. For `adler32_z` with a buffer of `len` bytes the bound is
  `len/5552 + len/16 + 19` ticks. See
  [proofs/adler32/README.md](proofs/adler32/README.md#cost-the-form-with-ticks).
- **Erasing the ticks gives back the original function bodies exactly,**
  for all five functions.
- **The counter is a global variable.** The alternatives considered do not
  avoid a change to the program's memory, so the erasure theorem must
  relate two programs whose memories differ by one block. See
  [spikes/termination/README.md](spikes/termination/README.md).
- **A caller can refill the counter.** A client that sets the counter to
  the callee's bound before each call needs no budget of its own. This is
  an experiment, kept in the termination spike.
- **Both generic theorems are proven.** That bounded ticks bound the
  steps is in `proofs/lib/TickBound.v`. That erasure preserves behavior
  is in `proofs/lib/EraseSound.v`, since 2026-12-24. It is a simulation
  across memories that differ by one block. It asks more of the program
  than was first stated: as first stated it was false. Both are ledger
  entry [T0002](ledger/T0002-tick-instrumentation.md).
- **There is a termination theorem for one program,** since 2026-12-24.
  The client of `adler32.c`, as clightgen gives it, ends, in at most
  59,945 steps of CompCert's semantics of Clight. See
  [proofs/adler32_client/README.md](proofs/adler32_client/README.md#the-client-as-written-ends).
  There is none for a function taken alone, for another input, or for
  any program with a jump.

Risks:

- **Proof overhead.** Every loop invariant gains a term relating the counter
  to progress. For `adler32_z` this was one clause per invariant and one
  tactic call per tick.
- **Shared risk with goto.** If contracts cannot be carried back to the
  original code, the fallback for termination is a whole-program statement,
  which VST's top-level soundness theorem already supports.
- **Counter width.** Bounds must fit in a machine word. The checksum
  functions, which take a full-width length, need checking.

### C standard editions

Decided 2026-11-23.

We judge behavior against every edition of the C standard from 1990 through
2023. A construct is a finding if any of those editions leaves it undefined.
Reliance on implementation-defined or unspecified behavior is judged the same
way, under the policy above.

- **Findings record the editions affected.** A construct undefined under only
  one edition is still a finding, and may be ranked below one that is
  undefined under all.
- **Reference text.** We cite the 2017 edition as the primary text, since it
  is the 2011 edition with defects corrected. We keep a short table of where
  the 1990, 1999, and 2023 editions differ from it.
- **CompCert's place.** CompCert's semantics is closest to the 1999 edition.
  The table of differences between CompCert and the standard, which the
  undefined behavior policy requires, is checked against each edition.
- **Edition as a matrix dimension.** Where the edition changes the code that
  is compiled, it is a dimension of the configuration matrix. For the first
  target that affects only the files listed below.

Why:

- zlib commits to no single edition. Its documentation names none, and its
  own continuous integration builds under every edition from 1989 through
  2017 plus a draft of 2023.
- Current gcc and clang default to the 2017 or 2023 dialect, so neither the
  1989 edition zlib is written to nor the 1999 edition CompCert follows
  describes what dependents compile.
- Our policy requires correctness for any conforming compiler, and compilers
  conform to different editions.
- The editions disagree in only a few places, so the list can be audited by
  hand. Known examples are rounding in signed division with negative
  operands, left shifts of negative values, and zero-length copies involving
  null pointers.

What we measured, on the first target, in the toolchain container, with
gcc 15.2 and glibc 2.43. `tools/measure_editions.py` preprocesses each of
the fifteen library files with the upstream build's own command, under five
ISO editions and gcc's five GNU dialects, and compares the tokens that come
from zlib's own files. It is a measurement and not a check, and `make full`
does not run it.

Eleven files are the same under all ten, including all of inflate, deflate,
and both checksums. Four differ:

| File | What changes |
|---|---|
| `zutil.c` | One bit in the value returned by `zlibCompileFlags`, under 1989 only |
| `gzlib.c` | Unbounded string formatting under 1989, bounded formatting from 1999 on. It also depends on the dialect. Under gcc's GNU dialects, which are its default, the code for the `e` mode flag of `gzopen` is compiled. Under the strict ISO dialects it is not, because the C library then hides `O_CLOEXEC`. |
| `gzwrite.c` | The formatted-output code is built differently under 1989. Under 2023, `va_start` expands to a different compiler built-in. |
| `gzread.c` | Under 2023, the C library defines `memchr` as a macro that selects on the type of its argument. The one call, in `gzgets`, expands to a `_Generic` expression. |

The result depends on the system. An earlier run on an ARM Mac found
`gzread.c` the same under every edition.

Consequences:

- One proof covers each of the eleven identical files under every edition.
- **The default build of `gzread.c` on the first target contains a
  `_Generic` expression that the verifier never sees.** gcc 15 compiles
  under the 2023 edition by default, and CompCert preprocesses under 1999.
  The build check will report the difference when `gzread.c` is verified,
  and it must be resolved then.
- The 1989 build of the file layer uses unbounded formatting. It is a
  distinct and weaker configuration, to be placed in a late matrix cell or
  excluded with a stated reason.

### Specification architecture

Decided 2026-11-24.

Specifications and proofs are organized in four layers with strict dependency
rules. Only the first three need to be read to know what has been proven.

| Layer | Contents | May depend on | Changes when |
|---|---|---|---|
| 1. Format | What the RFCs define: the Deflate, zlib, and gzip formats and both checksums, as mathematics over byte sequences | The Rocq standard library only | Almost never |
| 2. API behavior | What the zlib manual promises: an abstract stream state and, for each function, the allowed results, return codes, and flush behavior | Layer 1 | The manual changes |
| 3. C contracts | VST function contracts tying C memory to the abstract state, plus the cost clause | Layers 1 and 2, VST, the target's type layout | The ABI or target changes |
| 4. Proofs | Internal invariants, concrete memory layouts, transformed syntax trees, and the proofs themselves | Everything | Any source release |

Layers 1 and 2 contain no C and no VST, which keeps them reusable for other
Deflate libraries and keeps the trusted reading small. A build check enforces
the dependency rules.

Design choices:

- **We write layer 1 ourselves.** Existing formal specifications are listed
  under [Related work](#related-work). They are not our starting point. We may
  later use them as further evidence that our specification is correct.
- **Each format gets a relation and an executable decoder.** The relation says
  which bytes encode which data and is what a reviewer compares against the
  RFC. The executable version is run on test vectors and fuzzed against zlib.
  A theorem ties the two together.
- **Inflate gets two acceptance sets.** One is the set of streams the RFC
  allows. The other is the set zlib accepts, with its documented leniencies.
  A theorem states exactly how they differ.
- **Contracts are relational, not a second implementation.** The contract for
  deflate says the output is a valid stream that decodes to the input. It
  does not reproduce the match-finding algorithm. Exact functional models are
  used only where they are cheap, as with the checksums.
- **Chunking independence is proven in layer 2**, once, without touching C.
- **The stream structure is split.** Fields a caller reads and writes are
  visible in the contract. Internal state sits behind an opaque predicate.
- **Cost bounds live in layer 3.** The manual and the RFCs say nothing about
  cost, so a bound is a property of this implementation and release.

Supporting mechanisms:

- **Traceability is a data file.** Each normative sentence of the manual and
  the RFCs has an entry with its location, a hash of its text, and the theorem
  or test that covers it. CI checks that every entry resolves. On a new
  release, a changed hash flags the sentences upstream edited.
- **Claims sit on top.** The headline theorem and the verified client are
  stated using only layers 1 to 3.
- **Readability.** Each definition in the first three layers is paired with a
  prose statement and the sentence it formalizes, and rendered as a browsable
  document. The rendering is not built yet.
- **A size budget.** The line count of the first three layers is tracked as
  the size of what must be trusted. For Adler-32 it is about 350 lines. No
  tool tracks it yet.

What depends on the format layer:

| Claim | Depends on layer 1? |
|---|---|
| Memory safety, no undefined behavior, termination, cost bounds | No |
| Decompressing compressed data returns the original | No. It needs only internal consistency. |
| Conformance with the RFCs, and interoperability with other tools | Yes |

A reader who distrusts our format layer still gets every security guarantee.
They lose only the interoperability claim. Since we wrote that layer, its
correctness rests on its small size, its traceability to the RFCs, testing
against zlib, and external review.

Alternative rejected: a single exact functional model of zlib's behavior with
the C proven equal to it. It duplicates the algorithms in Rocq and ties the
specification to one release.

### Closing the undefined behavior gap, and secondary tools

Decided 2026-11-24.

VST leaves a known set of constructs unchecked. We close as much of that gap
as we can inside the primary proofs. Secondary tools fill what remains, and
that work is our lowest priority.

**In the primary proofs.** A small function over the Clight syntax tree lists
every left shift of a signed value, right shift of a signed value, signed
division or remainder, and conversion into a signed type that may not fit.
Each listed construct becomes an extra obligation in the VST proof, showing
the value is in range, or is discharged by its types alone. These guarantees
stay foundational and depend on no second tool.

**By hand.** Pointer casts between non-character types are audited one by one
for violations of the aliasing rules, with a ledger entry each.

**Secondary tools, lowest priority.** These are not part of Milestone 1 and
are taken up only after higher-priority work.

- **Frama-C Eva** is the chosen independent tool. It is a sound static
  analyzer for run-time errors, with its own C semantics and trusted base. It
  can also detect accesses whose result depends on evaluation order, which
  CompCert's translation erases before the proofs see the code.
- **Sanitizer fuzzing** is the dynamic tier: the pinned source built with
  clang and gcc under the undefined behavior, address, and memory sanitizers,
  for each C edition.
- **Clang's type sanitizer** may cross-check the pointer cast audit. Its
  documentation calls it experimental.

Until a secondary tool has been run, the gaps only it can close are listed as
open in the headline claim. The main one is dependence on evaluation order.

Where this stands. It is described in
[proofs/lib/README.md](proofs/lib/README.md).

- **The census exists.** It is a Rocq function that lists every construct of
  the four kinds in a function, with a status for each: closed by its
  constants, closed by its types, or open.
- **Open items become proof obligations through guards.** A second function
  puts a test for the bad operand values in front of each open item, with a
  jump to a missing label if the test succeeds. VST can only prove such a
  jump unreachable, so proving the guarded function shows the bad values
  never arise. Guards exist for division, remainder, and right shifts. Left
  shifts and conversions are still to do.
- **What a proof about the guarded function says of the original is
  proven.** If the guarded program never goes wrong, no guard's condition
  ever holds in the program without the guards. It is ledger entry
  [T0003](ledger/T0003-arithmetic-guards.md).
- **`adler32.c` is done.** Its census has two items. One is closed by its
  constants. The other, a signed remainder in the combine function, is
  closed by a proof of the guarded function, and that is carried to the
  function as shipped for one whole program.
- **The whole core has about 100 open items,** in a preview run over the
  eleven core files of pristine zlib 1.4. The syntax trees for that run
  were generated on an ARM Mac, so the counts are exploratory.

| Construct | Found | Still open |
|---|---|---|
| Left shift of a signed value | 86 | 69 |
| Right shift of a signed value | 62 | 5 |
| Signed division or remainder | 3 | 2 |
| Conversion into a signed type that may not fit | 24 | 24 |

Most of the signed shifts come from small unsigned types that C promotes to
a signed integer before shifting. The tree code alone has 56 of the left
shifts.

A separate count, made with a script, found 24 pointer casts between
non-character types. Those are for the audit by hand, which has not begun.

Not chosen: CBMC, which is bounded only and remains a reasonable later
addition. Cerberus and CN, which are closest to the standard's text but
describe themselves as a reference semantics for small programs and as
experimental. TrustInSoft Analyzer, which is commercial. Eva has not been run
on zlib, and its cost to reach zero alarms is unknown.

### Carrying source patches: the patch sequence

Decided 2026-11-24.

Upstream stays pristine, and every deviation from it is one file in an
ordered patch sequence.

- **Pristine upstream.** The zlib repository is a submodule pinned to the
  release commit. Nobody edits it.
- **One patch per finding.** Each patch is a single logical change in its own
  file, tied to one ledger entry. A sequence file fixes the order.
- **Generated tree.** The build applies the sequence to a copy of upstream.
  That copy is what gets preprocessed, translated, and proven. It is never
  edited by hand.
- **A short sequence is the goal.** An empty sequence would mean zlib is
  proven verbatim. The length of the sequence is a headline metric.

The full pipeline is: upstream, then the patch sequence, then preprocessing,
then CompCert's translation, then our Clight transformations, then the
proofs. Patches change what ships. Transformations do not.

What each patch carries:

- **A header** stating its class, its ledger entry, the C editions affected,
  and its upstream status. The classes are defect fix, hardening,
  provability fallback, and documentation.
- **A witness, for a defect fix.** A test that fails on unpatched upstream and
  passes with the patch. It supports the statement that zlib is correct
  except for named defects, and it becomes the regression test.

What the build checks:

- **The sequence applies cleanly**, in order, to the pinned commit.
- **Each witness** fails on the pristine tree and passes on the patched
  one.

Decided and not yet built:

- **"Proven as is" is derived, not asserted.** For each function, the build
  compares the syntax tree from pristine upstream with the one from the
  patched tree. Identical trees mean the theorem applies to upstream
  verbatim. Different trees mean the function is listed as proven after the
  patches that touch it. For now the state of each function is written in
  the claim's list of references, and the build checks that a function
  listed as proven after a patch names a patch of the sequence.
- **The release archive matches the repository.** Distributions build from
  the release archive, not from the git tag. The build is to confirm that
  the library sources are byte-identical in both, and pin both hashes.

Points to be aware of:

- **The license requires marking.** zlib's license says altered source
  versions must be plainly marked and not misrepresented as the original. The
  generated tree is marked with a notice file. The version string is left
  alone, because changing it would alter the return value of `zlibVersion`,
  a behavior change we would then have to explain.
- **Configure edits one header.** The upstream configure script rewrites
  `zconf.h`. That step runs before translation, and its result is what gets
  checked.
- **New releases.** Intake moves the submodule to the new tag and reapplies
  the sequence. A patch that upstream has fixed drops out and is recorded as
  fixed. A patch that conflicts is refreshed.

Alternatives rejected: a fork with our commits on a branch, which shows
deviations only through a diff and needs a second repository. A modified copy
of the source checked into this repository, which hides every deviation and
makes each release a manual merge. The patch sequence can be turned into a
branch of commits mechanically when we decide to submit upstream.

### Layer 3 contracts

Decided 2026-11-24, for the Adler-32 functions, as the pattern for later
ones. The design note, with the contracts as first drafted, is
[docs/design/layer3-adler32.md](docs/design/layer3-adler32.md). The
contracts as built are in `proofs/adler32`.

- **The manual-level contract is the primary one.** The postcondition says
  the result satisfies the Layer 2 specification. Arguments are not
  constrained in value. A stronger contract giving the exact result for
  every input would need a precondition on the checksum argument.
- **Cost is an upper bound, not an exact count.** An exact count would tie
  callers to one release's loop structure.
- **A non-null buffer is a run of bytes inside a non-empty array the caller
  owns.** This makes the pointer valid even for a length of 0, which the code
  needs because it compares the pointer with null. A simpler corollary
  contract covers a plain non-empty buffer. Only the run has to hold
  initialized bytes, and only a run that is not empty has to be readable.
- **Each contract has two forms from one definition.** With ticks, which is
  what VST proves about the instrumented code. Without ticks, which is what a
  downstream verifier imports for the real code. The plain contract is the
  one definition, and a function, `with_ticks`, makes the form with ticks
  from its precondition and postcondition.
- **Memory is untouched.** Buffers come back as given, under the same share.

Why the buffer is described this way: VST's ordinary contract form rejects a
parameter that is itself a separation-logic predicate, so the caller cannot
simply pass evidence of pointer validity.

Consequences:

- The 32-bit range of results is promised unconditionally for `adler32` and
  `adler32_z`. For the combine functions it is promised only for valid
  checksum arguments. On an LP64 target they can return a 33-bit value when
  given arguments that are not valid checksums. The manual promises nothing
  for such arguments, so this is recorded as an observation, not a finding.
- The form with ticks is a contract for the function with a tick counter
  added. What it says of the function as shipped depends on the two
  theorems about ticks, of which one is proven.

### The build environment: a container

Decided 2026-11-25. Built and used the same day, on two machines.

Every check and proof for the first target runs inside a container. One
file, `env/Containerfile`, defines the image. One script,
`tools/in-container.sh`, builds the image when needed and runs a command in
it. The repository is mounted into the container, not copied, so the image
holds the toolchain only.

What the image is made from:

| Part | Pinned by |
|---|---|
| Base system, Ubuntu 26.04 | The digest of the base image |
| System packages: gcc, the C library headers, GMP, opam, and the rest | The date of one snapshot of the Ubuntu archive |
| The build recipe of each opam package | One commit of each of the two opam repositories |
| The version of each opam package | `env/packages.lock`, as before |

Why:

- **Others can replicate the result.** Anyone with Podman gets the same
  toolchain with one command. Nothing else is installed on their machine.
- **System packages are now pinned.** The verifier reads source that the
  system C compiler has preprocessed against the system headers. Until now
  those were whatever the machine had.
- **Build recipes are now pinned.** Until now a package's recipe could
  change under the same version number.
- **The image can become the archived environment** that the
  reproducibility objective asks for.

Consequences:

- **The base image is part of the first target.** The upstream `./configure`
  runs against the image's compiler and headers. In Ubuntu 26.04 that is gcc
  15 and glibc 2.43. gcc 15 compiles under the 2023 edition of C by default,
  so the source "as built" in this cell is the 2023 edition's. CompCert
  preprocesses under the 1999 edition. `adler32.c` is the same under every
  edition. `gzread.c` and `gzwrite.c` each have one call that differs under
  the 2023 edition, as measured under
  [C standard editions](#c-standard-editions). The build check is expected
  to report each when its file is verified.
- **Results for the first target are those from the container.** A toolchain
  that `tools/bootstrap.sh` installs directly on a machine still works. Its
  system packages and build recipes are not pinned, so its results are a
  convenience, not the record.
- **Podman without root is the supported runtime.** The image file is a
  standard one that Docker should also build, but the script is written for
  Podman and nothing has been tried with Docker.

Limits:

- **Building the image depends on outside services**: the image registry,
  the Ubuntu snapshot service, GitHub, and the sites that opam downloads
  source archives from. opam checks each archive against a checksum.
- **Two builds give the same versions, not the same bytes.** Compilers
  record times and paths in their output.
- **The image has been built twice, on the same day.** The two builds were
  on different machines and gave the same package versions and the same
  results. That does not yet show the image can still be built once the
  outside services have moved on.
- **opam itself is version 2.5.0, from the Ubuntu snapshot.** It prints a
  notice that versions from 2.5.2 include security fixes. We have not
  looked into what they fix.
- **The built image is not published.** A published copy, named by digest,
  would remove both limits above. It would also redistribute CompCert, so
  the terms of CompCert's license must be checked first.

Alternatives rejected: installing the toolchain directly on the Linux
machine, which was the plan until now. It pins less, and it ties the result
to one laptop. Nix or Guix, which pin more strictly. They would be a second
packaging of a toolchain that opam already packages, and fewer people can
run them.

## Milestones

### Milestone 1: Adler-32, end to end

Decided 2026-11-23. Closed 2026-11-26. Four follow-up items were done on
2026-11-27.

Take one whole source file, `adler32.c`, through every stage of the method.
The file has five short functions, loops over a byte buffer, and no goto.

Why this first:

- It tests every decision above at small scale: the toolchain, cost
  contracts, tick instrumentation, and the "proven equals built" check.
- It answers the question behind both goto and termination, which is whether
  a contract proven for transformed code can be carried back to the original.
  That answer is needed before we invest in inflate.
- It moves one file to a final state in the status table, with a claim
  someone can check.

The trade-off is that Adler-32 is not the attack surface. This milestone
delivers a proven method more than direct security value. Everything after it
depends on the method working.

Where to read about it:

| For | Read |
|---|---|
| What is claimed | [claims/adler32.md](claims/adler32.md) |
| The proofs | [proofs/adler32/README.md](proofs/adler32/README.md) |
| What was done on which day | [docs/history/milestone-1.md](docs/history/milestone-1.md) |
| What went well and badly, and the lessons | [docs/retrospectives/milestone-1.md](docs/retrospectives/milestone-1.md) |

#### Exit criteria, and how each came out

| Criterion | As set | State |
|---|---|---|
| 1. Reproducible environment | The pinned versions of Rocq, VST, and CompCert on the x86-64 Linux machine, with zlib 1.4 pinned by hash, rebuilt by one command | Met. One file defines the container, and `make full` passes in it on two machines. |
| 2. Proven equals built | A mechanical check that the source given to the verifier matches what the upstream build compiles, for this file | Met for `adler32.c` |
| 3. Reference model | Adler-32 as defined in RFC 1950, validated against test vectors and differentially against zlib | Met. Test vectors pass, and the model is compared with the pinned zlib in every full build. |
| 4. Contracts | Every function in the file has a contract covering memory safety, the functional result, and a cost bound, with each precondition reviewed | Met. Each of the five functions has one contract, a reviewed precondition, and a form with a cost bound. The cost bound is for the function with a tick counter added. |
| 5. Proofs | VST proofs with no admitted lemmas and the assumption list printed | Met. No admitted lemma. Every result prints what it depends on, and the build fails if a proof of a contract depends on more than six named axioms. |
| 6. Transformation theorems | The tick instrumentation exists as a Rocq function. Both generic theorems are stated, and each is either proven or has a recorded status. | Met as worded. The first tick theorem is proven. The second is stated and has a recorded status, which is unproven. |
| 7. Contract transfer answered | Either the contract is carried back to the original code, or we record why not and adopt the fallback. A toy function with a forward goto is included so the answer covers both transformations. | Answered. A VST contract cannot be carried back to a function with a goto, and a statement about executions can. That form is adopted provisionally. |
| 8. Validation | Mutants of the file each break a proof, and the manual's sentences about Adler-32 are mapped to theorems | Met. Of 525 mutants, 521 break a proof and 4 are explained. All 31 sentences are mapped. One was pending when the milestone ended, and was mapped on 2026-12-04. |
| 9. Ledger and claim | The findings ledger has its first entries, and the headline claim is written out for this one file | Met. The ledger has four entries, and the claim is written out and checked against the repository. |

Secondary tools were not part of this milestone. The listing of unchecked
arithmetic constructs and the extra VST obligations were, since they belong
to the primary proofs. Dependence on evaluation order is stated as an open
gap in the claim.

Each criterion is met as it was worded. Several are met with limits, and
closing the milestone did not remove them.

#### What it set out to learn

- **The method works on one whole file.** Specification, contracts, proofs,
  the build check, and validation were all carried through for
  `adler32.c`, on the target, by one command.
- **Whether a contract can be carried back to the original code is answered
  in part.** The answer has the form of a statement about executions of a
  whole program. For arithmetic guards it is proven and has been used: for
  one client program there is a theorem about a function as shipped. For
  ticks, one of two theorems is proven, and there is no termination
  theorem. For goto it is answered in a toy only.

#### Open items

Carried forward from this milestone.

1. **No termination theorem for the code as shipped.** It needs the second
   tick theorem, the unproven half of
   [T0002](ledger/T0002-tick-instrumentation.md), and the contracts with a
   cost bound taken through VST's soundness theorem. The claim does not
   cover termination. **Done for the claim's client on 2026-12-24,** in
   question 7 of Milestone 3: both are proven, and that program ends. The
   owner decided the same day that the claim's file is to say so:
   "Correct the two sentences but also say the client ends." Its three
   sentences are unchanged, and still do not cover termination of every
   call.
2. **[T0001](ledger/T0001-goto-elimination.md) is unproven.** The claim
   does not rely on it, since `adler32.c` has no goto. The three files
   with goto will. It was proven on 2026-12-21, in Milestone 3.
3. **Statements about executions are made for one client program.** They
   hold under two hypotheses about external calls, rest on five axioms
   beyond the six, and say that the program does not get stuck. The values
   returned do not appear in them.
4. **[T0003](ledger/T0003-arithmetic-guards.md) is proven in one
   direction.** It carries facts from the program with guards to the one
   without. That the one without never goes wrong does not follow from it.
   For `adler32.c` that is proven separately.
5. **Two kinds of zero-length call are outside the contracts.** They are
   limits of the tools and are recorded in the review of preconditions.
6. **The proofs with ticks and with guards repeat the plain proofs by
   hand.** When they were written we had no way to run one proof script
   against several forms of a function. A
   [spike](spikes/onescript/README.md) of 2026-12-11 found one, for
   ticks and guards. The proofs here are as they were, and still repeat.
7. **One traceability sentence was pending.** It belonged to the stream
   format. Closed on 2026-12-04: the zlib stream is defined, and the
   sentence is mapped to that definition.
8. **No outside review.** The specification has been read only by its
   author. A review by the project's owner is planned, with
   [a guide](docs/reviews/adler32-specification-guide.md). That is not the
   review by a zlib expert and a verification expert that the objectives
   ask for.

Items 1, 2 and 6 matter more for inflate than they did here. When to take
them up is among the [open decisions](#open-decisions).

### Milestone 2: the inflate reference model

Specified and begun on 2026-12-02. Closed on 2026-12-19, by the owner's
decision. The specification is
[docs/design/milestone-2.md](docs/design/milestone-2.md), and this is a
summary of it. What has been done so far is in
[docs/history/milestone-2.md](docs/history/milestone-2.md). What went
well and badly, and the lessons, are in
[docs/retrospectives/milestone-2.md](docs/retrospectives/milestone-2.md),
written on 2026-12-07 for the decision to close.

**The question it answers:** for every sequence of bytes, what should
decompressing it give? The answer has to be exact, has to come from the
documents and not from zlib, and has to be compared with what zlib 1.4
does on enough inputs that a disagreement would have shown.

Nothing in it proves anything about C. It produces the specification that
the C proofs of inflate will later be proven against, and evidence about
whether zlib meets it.

| In | Out |
|---|---|
| The Deflate format, RFC 1951 | The gzip wrapper and CRC-32 |
| The zlib wrapper, RFC 1950 | Calling `inflate` piece by piece |
| Decoding a whole input in one go | Preset dictionaries, beyond saying one is needed |
| zlib 1.4 on the first target, with a window of 32K | Smaller windows, compression, and any C proof |

Exit criteria. The specification says for each how it is checked and what
would count as not met.

1. **The format as a relation,** for Deflate and the zlib wrapper, in
   Layer 1.
2. **An executable decoder** with four outcomes: decoded, invalid,
   incomplete, and needs a dictionary.
3. **A theorem that ties the two,** in both directions. One direction
   alone counts as half met.
4. **The acceptance set of zlib 1.4,** and a theorem stating exactly how
   it differs from the RFC's.
5. **A specification of `uncompress` and `uncompress2`,** in Layer 2.
6. **Traceability** for the detailed specification of RFC 1951, section 2
   of RFC 1950, and the manual's text for the two functions.
7. **A differential test in every full build:** a fixed set of inputs, run
   on three builds of zlib and on the reference decoder `puff`, with no
   disagreement that is not in the table of differences.
8. **A campaign of at least ten million inputs** through the decoder
   extracted to OCaml. Extraction is trusted for evidence only.
9. **Two checks on the test itself:** coverage of zlib's inflate code, and
   mutants of the model that the fixed set must catch.
10. **Every disagreement found, classified** in the ledger.
11. **A review guide** for the new specification text.

One rule comes with it. This is the first milestone that sets out to find
defects in a released zlib. **A change that reveals a possible
vulnerability is not pushed to the remote, unless the remote has been
made private first.** A doubtful case is held back.

#### Where each exit criterion stands

Written on 2026-12-07, and brought up to date on 2026-12-19, when the
owner closed the milestone. Work has been done on all eleven criteria.
Eleven are met as worded, three by the owner's word: criteria 7, 8 and 9
were for the owner to say, and on 2026-12-19 the owner said that each is
met. Criteria 4, 6 and 10
were not met when this was first written, and were met later the same
day.

| Criterion | As set | State |
|---|---|---|
| 1. The format as a relation | The relation for Deflate and for the zlib wrapper, in Layer 1, as definitions only, with its size recorded. Not met if it depends on anything but the standard library and the Adler-32 definitions. | Met. `Deflate.v` is 485 lines and `ZlibStream.v` is 189, and the layer check passes. Beside the standard library they rest on the definitions of a byte and of Adler-32 from Milestone 1. `ZlibStream.v` also rests on the 77 lines of `DeflateZlib.v`, for the stream as zlib reads it. |
| 2. An executable decoder | A decoder with four outcomes: decoded, invalid, incomplete, and needs a dictionary. Test vectors computed at build time. Not met if any outcome is left unspecified for some input. | Met. There is a decoder for each of the two readings, of raw Deflate and of the zlib stream. Each is a function that answers for every input, with three outcomes for raw Deflate and the fourth for the zlib stream, and the build computes test vectors for each. What the answers mean is proven: decoded as under criterion 3, invalid only if no stream begins with the bytes, incomplete for every beginning of a stream, and a dictionary exactly when the input is bytes that begin with a header that names one and the four bytes of its identifier. For bytes that begin no stream and end early, the decoder alone fixes whether the answer is invalid or incomplete. |
| 3. A theorem that ties the two | In both directions, depending on no axiom. One direction alone is half met. | Met. `inflate_exactly_all`, `zlib_inflate_exactly_all`, `decode_zlib_exactly_all` and `decode_zlib_1_4_exactly_all`, one for each decoder. Each is an equivalence: the decoder answers decoded, with all the bytes used, exactly when the relation says the bytes are a stream for that data. The assumption audit finds no axiom under any of them. |
| 4. The acceptance set of zlib 1.4 | The set, and a theorem stating exactly how it differs from the RFC's. Checked by the assumption audit, and by the table of differences with a ledger entry for each difference the manual does not document. Not met if a known difference is described in prose only. | Met. The set is a definition, zlib's reading in `DeflateZlib.v`. Four lemmas say exactly how its four fields differ from the RFC's, and for each there are bytes proven to be a stream under one reading and not under the other. The manual documents none of the four, and each has a ledger entry: [D0001](ledger/D0001-inflate-literal-code-of-end-of-block-only.md), [D0002](ledger/D0002-inflate-distance-code-lengths-all-zero.md), [D0003](ledger/D0003-inflate-more-than-30-distance-codes.md) and [D0004](ledger/D0004-inflate-length-code-284-as-258.md). What the words do not show: that zlib accepts exactly this set is evidence from the tests and not a proof. `common_is_both`, which says what streams the two readings share, was proven in one direction only until 2026-12-09, when `both_is_common` proved the other. |
| 5. A specification of `uncompress` and `uncompress2` | Relations in Layer 2, with theorems that the specification can be met and that it fixes the result. | Met. `Uncompress.v`, 152 lines, has a relation for each function. `uncompress2_reference_meets_spec` and `uncompress_reference_meets_spec` show that each can be met. `uncompress2_spec_deterministic` shows that for a source that begins with a stream, a memory error aside, a call of `uncompress2` gives back one thing, as far as the specification speaks of it. The audit finds no axiom. For a source that begins with no stream the relation allows either of two errors. Two choices in it, reading notes Z3 and Z4, were put to the owner on 2026-12-19, who confirmed both as they are written. |
| 6. Traceability | An entry for every sentence of section 3 of RFC 1951, section 2 of RFC 1950, and the manual's text for the two functions. No entry pending except for a stated later milestone. | Met. Every sentence has an entry, which the check enforces: 101 for RFC 1951, and 60 for RFC 1950 and the manual. Thirteen are pending, each for a later milestone that its note states: compression, or the streaming model with its preset dictionaries. Twelve of the 60 were added on 2026-12-09, beyond what the criterion asks: sections 1.4 and 1.5 of RFC 1950, and three passages of the manual that the specification leans on. Section 1 of RFC 1950 had been left out for a reason that was not true, and its sentence that a decompressor must take every stream that conforms had no entry. The last two that were pending for this milestone are done: the RFC's definition of a prefix code by a binary tree is written down in `PrefixTree.v`, the theorem `full_code_is_a_tree` ties it to the codes of the relation, and the RFC's example is a test vector. The theorem was proven in one direction then, from a full list of lengths to a tree. The other, `tree_lengths_are_full`, was proven on 2026-12-09. Since later that day each pending entry names what it waits for, and the check fails if that work is marked closed in `trace/waits.toml`. |
| 7. A differential test in every full build | The fixed set, and the harness that runs it on three builds of zlib and on `puff`. No disagreement outside the table of differences, and no report from the checkers. | Met. The owner said so on 2026-12-19, "while recording it as a potential weakness to follow up on project completion". By its words it is met: the set has inputs from each of the four sources named, 1859 of raw Deflate and 1129 of the zlib stream, and no decoder disagrees outside the table. What the words do not show, which is that weakness: the streams of raw Deflate that zlib made are seventeen, the generator follows the rules as we read them, and no input is large. The largest is about 33,000 bytes. Since 2026-12-10 the extracted program also decodes a stored block of 65,535 bytes in every full build, which it could not do before its stack limit was raised. That input is outside the fixed set: Rocq's own decoder did not finish it in ten minutes, so nothing in Rocq is tied to it. |
| 8. A campaign of at least ten million inputs | A recorded run: the count, the sources, the time, and every disagreement. Not met if the run is shorter, or a disagreement is unexplained. | Met. The owner said on 2026-12-19 that repeats count. Ten million inputs were run, no input stopped a program of zlib's side, and no disagreement is unexplained. But 7,971,108 of them have different bytes, and the criterion does not say whether a repeat counts. The same inputs were run again on 2026-12-08, after the decoder's table of codes was changed, and gave the same counts. |
| 9. Two checks on the test itself | Coverage of zlib's inflate code and the surviving mutants of the model, with a check that fails if a line is neither reached nor listed with a reason, or a survivor is unlisted. | Met. The owner said so on 2026-12-19. By its words it is met: of 1026 lines 709 are reached and 317 are listed, and all 101 surviving mutants are listed. What the words do not show: the reasons, and the arguments that 96 survivors are the same decoders, are our reading. And the check of the mutants is outside `make full`, since it takes about 45 minutes. Since 2026-12-09 a workflow runs it once a week, and its first run passed. |
| 10. Every disagreement found, classified | Checked by the ledger. | Met. What was found is four places where zlib departs from the RFC as we read it, and each is a row of the table of differences and an entry of the ledger, D0001 to D0004. What the RFCs and the manual leave open is in the reading notes. No defect in zlib was found, so the ledger has no new finding. The entries record differences. They do not say whether zlib or the RFC is at fault, and nothing has been reported upstream. On 2026-12-19 the owner decided that whether to report them is taken up after the specification is reviewed. |
| 11. A review guide | It exists before the milestone closes. | Met. [The guide](docs/reviews/deflate-specification-guide.md) exists. No one has made the review. |

#### How far its question is answered

- **What decompressing should give is defined, for a whole input given
  at once.** There is a relation to read beside the RFCs, and a decoder
  proven to decode exactly what the relation allows. No one but the
  author has read either.
- **zlib 1.4 was compared with it** on the fixed set in every full
  build, and on ten million more inputs outside it. Four places were
  found where zlib accepts more or less than the RFC as we read it. With
  those four written into a second definition, zlib and that definition
  differed on no input.
- **No defect in zlib was found.** That is evidence about the inputs
  tried. It is not a proof about zlib's C, which this milestone does not
  attempt.

#### Open items

The first three were decisions for the owner, who made them on
2026-12-19 and then closed the milestone. The others are carried
forward.

1. **Criteria 7, 8 and 9 were for the owner to say.** Closed on
   2026-12-19: the owner said that each is met, and for 8 that repeats
   count. Criterion 7 is met "while recording it as a potential
   weakness to follow up on project completion". The weakness is what
   the words of the criterion do not show: seventeen streams of raw
   Deflate made by zlib, a generator that follows the rules as we read
   them, and no large input. It is carried forward to the completion of
   the project.
2. **Two choices in the specification of `uncompress` waited for the
   owner:** reading notes Z3 and Z4. Closed on 2026-12-19: the owner
   confirmed both as they are written, with nothing added. The other
   points that Z3 lists stay open in the reading note.
3. **Whether to report the four differences to zlib's maintainers.**
   Decided on 2026-12-19: it is taken up after the specification is
   reviewed. The ledger entries D0001 to D0004 say that nothing has
   been sent.
   - **A note, by the owner's decision of 2026-12-25, after the
     review: follow up with the maintainers, and wait on it for
     nothing.** The reviewer would begin with R2, as a question: the
     blocks that declare 30, 31 and 32 distance codes, of which zlib
     takes the first and refuses the other two though no reserved
     symbol is used. It would present R1 and R4 as matters of how the
     RFC is read. The bytes are in
     [the first review](docs/reviews/deflate-specification-review.md)
     and are fixed tests. Nothing has been sent, and nothing is sent
     without the owner's text.
4. **Two theorems had no converse.** Closed on 2026-12-09, for both.
   The converse of `full_code_is_a_tree` is `tree_lengths_are_full`: the
   lengths of the codes of every tree are full. The converse of
   `common_is_both` is `both_is_common`: bytes that are a stream under
   both readings are a stream under the common reading, with the same
   data under both.
5. **The check of the mutants is not in `make full`.** A change to the
   decoders or to the fixed set can leave its list stale until someone
   runs it. Since 2026-12-09 a workflow runs it once a week on GitHub,
   with the check of the mutants of `adler32.c`. Its first run, started
   by hand that day, passed in every part. So a stale list would show
   within a week, as a failed run, and would not stop a push.
6. **No review.** The 903 lines of trusted reading have been read only
   by their author. On 2026-12-09 three models that had not seen the
   work read them against their sources. They found no definition that
   takes or refuses a stream otherwise than its source, and eighteen
   smaller things, which are
   [recorded](docs/reviews/deflate-specification-model-reading.md).
   Three more then read the statements of the theorems, the reasons
   given for the surviving mutants, and the trace and the ledger. They
   found no statement that says too little and no mutant wrongly
   excused. They found prose that said more than was proven, in this
   README too, and two wrong excuses in the trace. A seventh, on
   2026-12-10, read the reasons for the lines of zlib that the test
   does not reach, and found none of them reachable. The same record
   has all of it. These are readings by the kind of model that wrote
   the text. They are not the review, and this item stays open. On
   2026-12-19, closing the milestone, the owner set the review as due
   before the specification of the next milestone is fixed. Later that
   day, adopting Milestone 3, the owner moved that: the review is due
   before the specification of the streaming model is fixed. Milestone 3
   is not proven against the specification, and the streaming model is.
7. **The first campaign ran at half the speed of its pilot on the same
   inputs,** and that is not explained. The second, on 2026-12-08, kept
   the pace of its pilot and took 4 hours and 37 minutes where the
   first took 13. It ran the program with the faster table, and eight
   processes where the first ran sixteen. Those two account for a
   factor of about 1.4 of the 2.8.
8. **Nothing in a build ran the inputs kept from the campaigns.** Closed
   on 2026-12-09: every full build gives the 3974 inputs in
   `tests/campaign` to zlib and to the decoders again, and fails unless
   each is answered as the record says and the same known difference
   accounts for it. Only the inputs on which the two differ are kept, so
   this says nothing of the others. And the kept inputs kill none of the
   101 mutants of the model that the fixed set lets live.

No criterion is unmet as it is worded, and the owner closed the
milestone on 2026-12-19. Items 1, 2 and 3 were decisions, and are made.
Items 5, 6 and 7 are carried forward, with the weakness under criterion
7 and the question of item 3.

### Milestone 3: the foundations of the proofs of inflate

Proposed and adopted on 2026-12-19, and begun the same day. The
specification is
[docs/design/milestone-3.md](docs/design/milestone-3.md), and this is a
summary of it. What was done on which day is in
[docs/history/milestone-3.md](docs/history/milestone-3.md).

It was written under the owner's rule of that day: to plan by seeking
out the most unclear and risky steps and doing them first. It sets out
what has been done, what stood in the way, and the risks that remain,
and takes four of them as questions, in this order. Each has a length of
time, and when that is spent without an answer the work stops and the
owner decides.

| | Question | Days |
|---|---|---|
| 1 | Can the proof of a function as large as `inflate` be checked in pieces? | 2 |
| 2 | What does the rest of the library hold that the verifier refuses? | 2 |
| 3 | Can a result be carried back to the function that zlib compiles? In three parts: the theorem for forward jumps, the theorem for structure copies, and one contract taken through to a statement about executions | 15 |
| 7 | Can termination be said of the code as shipped? | 10 |

- **An answer of no is a result.** A question is answered by a theorem,
  or by a recorded obstruction with the smallest example that shows it.
- **Nothing in it decodes more than the spikes do.** It finds out
  whether the proofs that follow can stand.
- **The order of what follows is changed.** The earlier plan put the
  streaming model next. Now the foundations come first, then the
  streaming model, then the parts of the decoder: the decoding tables,
  the window and its allocation, and the fast loop. Those are questions
  4, 5 and 6 of the specification.
- **Open decisions 2, 3 and 5 below are taken up in question 3,** and
  decision 1 after question 7.
- **The review of the specification of Milestone 2 is due before the
  specification of the streaming model is fixed.** Done on 2026-12-25,
  by the owner's word: the corrected account in plain words, with the
  collaborator's two readings of the text, is taken as the owner's
  review. The owner did not read the Rocq text.

**Where it stands.**

- **Question 1 is answered yes.** The answer was found on 2026-12-19,
  and the owner judged it on 2026-12-20.
  [spikes/pieces](spikes/pieces/README.md) proves the contract for
  several stored blocks again from lemmas that are each checked alone.
  - **No check holds more than 2.4 GB,** against the 5.5 GB that was
    set.
  - **The largest check does not grow when the error path is added,**
    and a proof that joins the pieces does not grow with the places of
    the loop, where each place is a lemma of its own. With the places
    inside the joining proof it does grow.
  - **The error path was added as a second contract, not into the
    first proof.** The owner accepted that: the second criterion is
    met by the owner's word.
  - **It covers nine easy cases of 33, and two paths through the
    largest.** A lemma for each of the two paths is checked in under a
    minute and holds 1.1 GB and 1.5 GB. What a proof of the whole
    of a large case holds is not known.
  - **The machine in continuous integration stays as it is,** by the
    owner's decision of 2026-12-20. Every check of the spike ran there
    at under 2.4 GB.
  - **The work stays in `spikes/`.** The owner reads the contract that
    question 3 carries through, and the assumed contract for `memcpy`,
    before part three of that question starts. (Since then: they were
    put to the owner on 2026-12-22, for a client that calls zlib's own
    init, and the owner said they stand. See the point on the reading
    below. On 2026-12-23 the owner said that all the contracts of the
    spikes are to be considered read. They have not been read, and
    nothing has been moved: see
    [the history](docs/history/milestone-3.md).)
- **Question 2 has an answer, found on 2026-12-21.**
  [audit/survey](audit/survey/README.md) gives every function of the
  fourteen source files without a proof to VST's start, and counts
  what a proof of each would meet. `make full` holds its table to what
  is found.
  - **151 of 155 functions start.** The four refused are the three
    with a statement that copies a structure, and `gzprintf`. Nothing
    new is refused at the start.
  - **Three things would stop a proof at a step:** a pointer made
    into a number and masked, and bytes read as a word, both in
    `crc32_z`; and two pointers compared that are not in one object,
    in `inflateCopy`.
  - **The first two are not in the code that decodes a zlib stream.**
    `inflate_fast` does compare and subtract pointers, and a proof has
    to show at each place that they are in one buffer.
  - **A union read by a member other than the one written does not
    stop a proof.** It was first recorded as doing so. The compressor's
    trees read their two fixed tables that way in 17 places. A rule is
    proven for zlib's own unions, whose members are of one type: the
    value written by one member is the same memory as the value
    written by the other.
  - **That a function starts does not show that it can be proven,**
    and only what was thought of is counted.
  - **The owner took the question as answered on 2026-12-21,** after
    having the count of the unions followed up, which is the point
    above.
- **Part one of question 3 has an answer, found on 2026-12-21: the
  removal of forward jumps is proven to keep behaviour.**
  [T0001](ledger/T0001-goto-elimination.md) is stated in Rocq and
  proven, in [proofs/lib](proofs/lib/README.md).
  [spikes/jumpsproven](spikes/jumpsproven/README.md) has the account.
  - **The theorem.** If the program without jumps never goes wrong,
    the program as written never goes wrong, and whatever it does the
    other does. It is about any program, in CompCert's semantics.
  - **It covers `inflate`.** The check on the code at the label is the
    weaker one of 2026-12-15, and the removal that is proven gives the
    functions the spikes use, for `inflate` and `inflateBack`.
  - **The removal checks two things more than it did,** which the
    proof needed. Neither changes what it computes.
  - **CompCert does not prove Clight determinate, and the theorem
    needs it.** That is proven too.
  - **One small program has gone the whole way:** verified in VST
    without its jumps, and shown never to go wrong as written.
  - **No program with `inflate` in it has.** And the functions the
    spikes prove contracts for have also had their structure copies
    split, of which nothing is proven.
    (Since then: one small client of `inflate` has, on 2026-12-22.
    See the point on part three below.)
  - **The owner has not read the statement,** which the milestone asks
    of a foundation. It was put to the owner on 2026-12-22. The owner
    takes it as correct for now, owes the reading by the end of the
    project, and accepts the risk of that, which
    [the ledger entry](ledger/T0001-goto-elimination.md) sets out.
    (Since then: taken as read on 2026-12-24, from an account in plain
    English and not from the text of `Jumps.v`.)
- **A spike of 2026-12-22 looked at the least clear step of part
  three before part two:** whether a contract that is only assumed,
  for a function from outside the program, can be carried to a
  statement about executions. `inflate` calls `memcpy`, and every
  contract proven for it takes one for `memcpy` as given.
  [spikes/outsidecall](spikes/outsidecall/README.md) has the account.
  - **The way used so far cannot do it.** A program verified as the
    client of `adler32.c` was reaches no call of an outside function.
    That is proven.
  - **Another way can.** VST makes a specification of outside
    functions from contracts, and a second theorem beside
    `proofs/lib/Soundness.v` takes a program verified against it to
    executions. It is shown on one small program of ours.
  - **The assumption then stands in the statement,** as a hypothesis
    that the outside functions meet their contracts. It is in VST's
    words, about VST's model of memory, and not a claim about bytes.
  - **The owner decided on 2026-12-22 to keep that hypothesis.** The
    other ways were to prove the contract from a claim about bytes,
    which was not tried, or to build zlib with its own `zmemcpy`, which
    is not the default build. The claim about bytes is put down as
    owed, before any claim about `inflate` is made outside the project.
- **Part two of question 3 was begun on 2026-12-22 at its least clear
  step, and the theorem it asks for is not true as stated.**
  [spikes/splitoverlap](spikes/splitoverlap/README.md) has the account.
  - **The split has steps where the copy has none:** where source and
    destination overlap in part. The smallest example is proven, and
    CompCert's interpreter says the same of a whole program.
  - **All eighteen of zlib's copies have a variable of the function on
    one side,** and with such a side an overlap in part cannot arise
    where the split runs. One lemma of that argument is proven. The
    theorem is not.
  - **Of three ways on, the owner chose the theorem,** on 2026-12-22.
    The others were a test in front of each split copy, and the patch.
- **The theorem of part two is proven, found on 2026-12-22: the split
  of structure copies keeps behaviour,** for copies of zlib's shape and
  under a premise about memory.
  [T0004](ledger/T0004-structure-copies.md) is the ledger entry, the
  theorem is in [proofs/lib](proofs/lib/README.md), and
  [spikes/copiesproven](spikes/copiesproven/README.md) has the
  account. It was done while the owner was away.
  - **The theorem.** If the split program never goes wrong, and every
    memory it reaches is within the reach of a pointer, the program as
    written never goes wrong, and whatever it does the split program
    does.
  - **The premise was not foreseen.** The address of a field wraps
    round at 2^64, and a copy of the whole structure reads straight on.
    Without the premise the theorem is false, and the example is
    proven. (That was of the split as it then was, which took a copy
    between two pointers. The split in `proofs/lib` refuses those, and
    that its theorem fails without the premise is not shown: finding
    F17 of the review of 2026-12-25.)
  - **The premise can be had** from a computed check and one new
    hypothesis: that no outside function makes a block larger than a
    pointer can reach. Whether to accept that hypothesis is the
    owner's, and is not decided.
  - **The split that is proven gives the functions the spikes use,**
    for `inflate`, `inflateBack` and `inflate_table`. Both
    transformations apply in turn to the whole of `inflate.c`.
  - **One small program has gone the whole way.** No program with
    `inflate` in it has. (Since then: one small client of `inflate`
    has, on 2026-12-22. See the point on part three below.)
  - **The other half of part two is tested and not proven:** whether
    zlib only copies entries that were written. See the next point.
  - **The owner has not read the statements.** (Since then: taken as
    read on 2026-12-24, from an account in plain English.)
- **Whether zlib copies only entries that were written was tested on
  2026-12-22, and on every stream tried it does.** It is a test in
  CompCert's interpreter and not a proof.
  [spikes/writtenentries](spikes/writtenentries/README.md) has the
  account. It was done while the owner was away.
  - **The test.** The decoder with each of its eighteen copies written
    field by field, run on 31 valid streams and 607 damaged ones, four
    ways each. The interpreter stops where a value never written is
    stored. It did not stop.
  - **`inflate` cannot copy a field never written, whatever
    `inflate_table` does.** `inflateInit2_` sets its whole state to
    zero, and the tables are in the state. That was not in the record,
    and was found because damaged decoders were not caught there.
  - **`inflateBack` has no such help.** Its state is not set to zero.
    A proof about it must say which entries `inflate_table` wrote, and
    no contract here does.
  - **With the help taken away `inflate` passes too.** The tables made
    undefined again after init, and the same streams.
  - **Five damaged decoders of six are caught.** The sixth leaves
    nothing unwritten.
  - **No finding came,** where the plan said one might.
  - **`make full` repeats it on 31 valid streams and 207 damaged.**
- **A first pass at part three closed the whole path, on 2026-12-22:
  one small client of `inflate` never goes wrong as zlib compiles
  `inflate.c`.** The owner chose neither the client nor the contract,
  and has read neither. It was done before the contracts were put to
  the owner, which the owner had decided on 2026-12-20 would come
  first; whether it stays is the owner's.
  [spikes/inflateclient](spikes/inflateclient/README.md) has the
  account. It was done while the owner was away, begun as a look in
  scratch at the least clear step.
  - **The client** is `inflate.c` with a `main` after it. The `main`
    makes the stream and the state by hand, and calls `inflate` once on
    one stored block of two bytes. It does not call `inflateInit`.
  - **Its `inflate` is zlib's,** term for term, and the two
    transformations turn it into the function the contracts are about.
    Both are computed.
  - **The proof of `inflate` is the one of `spikes/pieces`,** used as
    it is. The other nineteen functions of `inflate.c` are given a
    contract that can never be used, which needs no proof, and VST's
    statement then says the program never calls them.
  - **The statement** is `client_never_goes_wrong`. Its four hypotheses
    are in it: the two about external calls, that the outside functions
    meet their contracts, which is where `memcpy` is assumed, and that
    no outside function makes a block larger than a pointer can reach.
  - **What stood in the way** was the size of zlib's state. VST did not
    end in 50 minutes when asked to take a variable of 7176 bytes apart
    into its fields. The state is held as its bytes, with the nine
    fields the contract names carved out.
  - **Eight wrong versions of the client fail.**
  - **It says the program does not get stuck.** What `inflate` wrote is
    in VST's postcondition and not in the statement about executions.
  - **The owner had it pushed with the rest,** and asked whether a
    client that calls `inflateInit` would not be more realistic: see the
    next point. Whether this client stays beside that one, and whether
    "does not get stuck" is the statement wanted, are the owner's.
- **The contracts for a client that lets zlib make its state were
  drafted and put to the owner, on 2026-12-22, and the owner said:
  "They stand." Nothing of it is proven.**
  [spikes/initclient](spikes/initclient/README.md) has the drafts and
  the reading guide. It is the reading the owner decided on 2026-12-20
  would come before part three.
  - **The client** leaves the stream's memory functions null, calls
    `inflateInit2` for a raw stream, then `inflate` on the same stored
    block, then `inflateEnd`.
  - **Four contracts would be assumed,** where the first pass assumed
    one: `memcpy`, `memset`, and zlib's own `zcalloc` and `zcfree`,
    which are outside functions in a one-file program.
  - **Seven would be proven:** `inflateStateCheck`, `inflateResetKeep`,
    `inflateReset`, `inflateReset2`, `inflateInit2_`, `inflate` and
    `inflateEnd`. And `main`.
  - **The proven contract for `inflate` does not fit zlib's own init.**
    It asks for the mode `TYPE`, and init leaves `HEAD`. It also holds
    the stream and the state with one share. The first client hid both
    by making the state by hand. So the proof of `inflate` has to be
    made again, against a contract that is wider in those two ways.
  - **Checked:** that each statement is well formed, that the client's
    `inflate` is zlib's, and that the two transformations apply to it.
    The client, built by gcc, returns 1.
  - **Not checked:** that any of the contracts can be proven.
  - **Open:** whether the first client stays, and whether "does not get
    stuck" is the statement wanted. Both decided on 2026-12-25: see the
    close of the milestone below.
- **A program that gets its memory from an outside function can be
  taken to executions, and the contracts drafted for `zcalloc` and
  `zcfree` can be met. Shown on 2026-12-22, for a small program and a
  model of the two functions.**
  [spikes/outsidealloc](spikes/outsidealloc/README.md) has the account.
  It was done before any proof of part three, at the owner's word,
  because its answer could have changed the drafts.
  - **The small program** asks for a block through a function pointer
    in a structure, as zlib does, sets it to zero with `memset`, and
    gives it back. It is verified against the drafted contracts and
    never goes wrong, whatever the token is, under the hypothesis that
    the outside functions meet their contracts.
  - **The model.** `zcalloc` answers null, or makes a block as
    CompCert's `Mem.alloc` does. `zcfree` frees it as `Mem.free` does.
    The token is what is left of the block's share. Two theorems say
    the model meets the two contracts, as the hypothesis asks.
  - **Why it mattered.** The hypothesis cannot be proven: it is about
    CompCert's relation for an outside function, which has no
    definition. Had no function been able to meet the contracts, the
    statement of part three would have been about nothing.
  - **It is a model.** Not the C library's `malloc` and `free`, and not
    CompCert's `malloc`, which keeps a header. Nothing is shown for
    `memset` or `memcpy`.
  - **A correction.** The record said the hypothesis asks that an
    outside call "changes no permission". It asks for a change VST
    allows, which a function that makes or frees memory can meet. Two
    places are corrected. The definition was never wrong.
- **The init side of the new client is proven, on the night of
  2026-12-22, while the owner was away.**
  [spikes/initclient](spikes/initclient/README.md) has the account.
  - **The state is its fields and its gaps.** A block of 7176 bytes,
    placed where a state may be, is the 37 fields of zlib's state and
    three gaps, and any list of fields can be taken out of it. The
    drafts had listed this as not written. It is checked in 3 seconds.
  - **`inflateInit2_` is proven, for both outcomes:** a state as the
    drafted contract says, or no memory. So are `inflateResetKeep`,
    `inflateReset`, `inflateReset2`, and `inflateStateCheck` with two
    shares.
  - **VST had no trouble with the 7176 bytes this time.** The state is
    never taken apart as a whole: it is bytes after `memset`, then
    fields that each hold anything, then written field by field.
  - **Three contracts are assumed in it:** `zcalloc`, `memset` and
    `zcfree`. The axioms are the six allowed ones and no other.
  - **Eight wrong versions of the contracts fail.**
  - **Not proven:** `inflate` from the mode init leaves, `inflateEnd`,
    `main`, the whole program, and the statement. (Since then: proven.
    See the next point.)
- **The client that lets zlib make its state never goes wrong: proven
  in the night of 2026-12-22 to 23, while the owner was away.**
  `client_never_goes_wrong`, in
  [spikes/initclient](spikes/initclient/README.md), is the statement
  the drafts set down. The owner has not seen it proven.
  - **The client** calls `inflateInit2` for a raw stream, `inflate` on
    one stored block of two bytes, and `inflateEnd`, with zlib's own
    memory functions.
  - **`inflate` is proven from the mode init leaves,** for the contract
    with two shares that the owner read. From `TYPE` it is the proof by
    pieces with a second share: thirteen files copied with that one
    change. From `HEAD` the loop goes round once more, by two short
    lemmas.
  - **`inflateEnd` and `main` are proven,** and the whole program is
    verified in VST for any token.
  - **The statement** has four hypotheses, all in it: the two about
    external calls; that `memcpy`, `memset`, `zcalloc` and `zcfree`
    meet their contracts, for some token; and that no outside function
    makes a block larger than a pointer can reach.
  - **Nine wrong versions fail,** of the client, of the contract for
    `inflateEnd`, and of the lemma for the case `HEAD`; and the eight
    of the init side before them.
  - **It says the program does not get stuck.** What `main` returns is
    in VST's postcondition and not in the statement. And `main`'s
    contract says nothing of what is left in memory.
  - **It makes the full check longer:** the spike takes 17 minutes on
    the laptop.
  - **Whether part three of question 3 is answered by it is the
    owner's to say.**
- **The older contract of `inflate` is a case of the one proven for
  this client: proven,** `old_from_new` in
  [spikes/initclient](spikes/initclient/README.md). The older proof
  is not replaced by it. It is a fact for the owner's decision on the
  thirteen copied files.
- **The client's four outside functions are assumed of bytes alone:
  proven the same night, and not put to the owner beforehand.**
  [spikes/outsidebytes](spikes/outsidebytes/README.md) has the
  account.
  - **`client_never_goes_wrong_bytes`:** the client never goes wrong
    under the two hypotheses about external calls, the reach
    hypothesis, and four hypotheses in CompCert's words: that
    CompCert's relation for `memcpy`, for `memset`, for `zcalloc` and
    for `zcfree` does what a model does with the bytes of memory.
  - **`client_never_goes_wrong_from_bytes`,** proven after it: the
    same, with the reach hypothesis, and the hypothesis that an
    inline call has one result, asked only of thirty-six builtins
    that the program declares, by name. Neither then speaks of the
    four functions.
  - **It stands beside `client_never_goes_wrong`,** which is as it
    was. The owner decided on 2026-12-22 to keep the hypothesis in
    VST's words, and that is not changed.
  - **It is the claim about bytes that was owed for `memcpy`,** made
    for all four. Whether it pays what was owed is the owner's to
    say.
  - **The model of the two memory functions had to change.** The one
    of 2026-12-22 freed as many bytes as the token says, and that
    cannot be said of bytes. The one here keeps the size before the
    block, and is CompCert's own `malloc` and `free`.
  - **The hypotheses can hold.** For each model a relation with all
    ten properties that CompCert assumes of an outside function does
    what the model does, and one choice of what all outside functions
    do meets every hypothesis about them.
  - **Twenty-two wrong versions fail.**
  - **They are still hypotheses.** Nothing shows that the C library
    does what the models do. And with no bytes to copy or to set, the
    contracts allow pointers that own no memory, so the models have a
    result there, where C asks for valid pointers.
  - **The reach hypothesis is less than it was.** It spoke of every
    outside function and every call. For a program VST has verified
    that has no builtin statement, it is enough to ask it of the
    builtins the program declares and of the outside calls whose
    precondition holds: `verified_within_reach`. For this client the
    second follows from the four models. What is left, about the
    builtins, is still a hypothesis.
  - **The older hypothesis that an inline call has one result says
    more than was seen.** CompCert gives a builtin of a name it does
    not know the same relation as an outside function of that name.
    So the hypothesis says of every outside function that a call has
    one result: `inline_det_iff`. That is not so of a function whose
    answer depends on the outside world. It is in the claim for
    `adler32.c` and in every other statement about executions, and
    nothing is changed in those. For this client it is cut down as
    the reach hypothesis is: `verified_program_never_goes_wrong_declared`.
    VST's own hypothesis speaks of outside functions in the same way,
    and stays.
  - **The claim for `adler32.c` could do without it.** The two of its
    results that are about its program are proven again with one
    result asked only of the thirty-six builtins:
    `client_never_goes_wrong_declared` and
    `remainder_operand_not_negative_declared`. The claim is not
    changed. Whether it should be is the owner's.
  - **VST's own hypothesis was then looked at.** It asks of every
    outside function that a call that can be made can be made with
    more permission, to the same result, and that a list of memory
    events VST takes from an axiom is the same for both. The first is
    so of the four relations that do what the models do:
    `four_more_permission_same`. There is nothing to prove the second
    from, so it is not shown that the hypothesis can hold.
  - **A first form of this part said what was not so,** that reach
    was asked only "of a builtin CompCert does not know". That is
    every outside function again. It was found while the full check
    was running on it. The check was stopped, and nothing of that
    form was committed.
  - **Four lemmas read the models back,** in terms of what can be
    read from memory after a call.
- **A statement about executions can say what a program computed:
  shown on one small program of ours, the same night.**
  [spikes/outsidereport](spikes/outsidereport/README.md) has the
  account.
  - **VST's theorem for a whole program cannot carry what `main`
    returns,** but it carries the precondition of every call of an
    outside function.
  - **So a program that hands its output to an outside function has
    a statement about that output.** `reported_bytes`: in every
    execution of the small program, at every call of `report`,
    CompCert's memory holds sixteen zero bytes at the pointer it is
    handed. The conclusion has nothing of VST in it.
  - **And a statement about what is seen from outside.**
    `seen_in_behaviours`: in every behaviour of the small program,
    every event that names `report` carries sixteen zero bytes, under
    hypotheses about what the four outside functions emit, and the
    builtins the program declares.
  - **Two hypotheses of earlier forms asked the impossible,** and the
    theorem under them would have said nothing. Both were found by
    asking whether the hypotheses can hold, and neither was
    committed. One is now shown to hold of a function with all that
    CompCert assumes of one. That all can hold together is not
    shown.
  - **It is not done for a client of zlib.** That needs a new client
    and a new contract, which are for the owner to read first.
  - **Neither says that the function is called.**
- **The run in continuous integration on the push of 2026-12-22 took
  134 minutes, and passed.** The run on the push after it took 123.5
  minutes, and passed. The owner decided on 2026-12-20 that a run
  passing two hours goes back to the owner. It has not been put right:
  it is the owner's.
- **The contracts of the spikes are taken as read, by the owner's word
  of 2026-12-23:** "Okay, consider all of the contracts read." Of
  sixty-three that `spikes/` declares, eight had been read, twelve are
  the text of those or made from one, five say nothing, and
  thirty-eight were unread. The count put to the owner was fifty-six:
  seven were found later that day, none of them among the unread.
  So the rule that work stays in `spikes/` until its contract has been
  read keeps none of it there. The thirty-eight have not been read.
  Nothing has been moved, and what moves is not decided. The owner's
  word does not speak of the hypotheses about bytes, of the statements
  of the two theorems in `proofs/lib`, or of the review of the
  specification. The owner then asked for a list to review them by,
  written for a reader who has not seen the project:
  [docs/reviews/spike-contracts-review-list.md](docs/reviews/spike-contracts-review-list.md).
  A review by it was brought back the same day: thirty-six issues,
  all of which hold, and none a fault in zlib. The texts that said
  more than the contracts are corrected. No contract is changed, and
  eight decisions are with the owner. The weightiest: nothing says
  that an allocator's token stands for a live block, and the statement
  from bytes asks for CompCert's model of `malloc` and `free` exactly.
- **A client of zlib is carried to executions with nothing assumed of
  an allocator: 2026-12-24.**
  [spikes/poolclient](spikes/poolclient/README.md) has the account.
  - **The owner took nine decisions on 2026-12-24,** adopting the
    recommendations of a collaborator who reviewed a draft and its
    guide. They are in the spike's account and in
    [the history](docs/history/milestone-3.md).
  - **The allocator is part of the program.** The program is zlib's
    `inflate.c` and `zutil.c` unchanged, a pool of ours beneath
    `malloc` and `free`, and a `main` that hands its result to an
    outside function, `report`.
  - **`client_declared`: the client as clightgen gives it never goes
    wrong.** No contract of `zcalloc`, `zcfree`, `malloc` or `free` is
    assumed, in any words. `memcpy`, `memset` and `report` are assumed
    of the bytes of memory alone, with hypotheses about the builtins
    the program declares, and VST's own.
  - **`client_reports_the_output`: at every call of `report`,** the
    answer is 1, CompCert's memory holds the two bytes of the stored
    block at the pointer, and the pool's own count of blocks out holds
    0. It is about the program with its jumps removed and its copies
    split.
  - **`inflateInit2_`, `inflateEnd`, `zcalloc` and `zcfree` are proven
    for any allocator of one interface,** and do not read the pool's
    definition. The interface is adopted provisionally.
  - **It is a harness for CompCert and is not ISO C.** The program
    defines `malloc` and `free`, and the pool's cells are read through
    types other than their own. It is outside what is claimed of ISO
    C.
  - **It is about zlib over this pool.** zlib over the C library's
    allocator is as it was.
  - **No leak at the program's end is not shown.** What is shown is
    that no block is out at the call that hands the result out.
  - **The contracts of `report` and `main` were changed after the
    owner read the guide,** to report a failure to get memory as the
    owner decided, and no one has read them as they are.
- **Question 3 is answered, by the owner's word of 2026-12-24:**
  "Question 3 is answered, and you can promote what later proofs stand
  on into proofs/lib." The answer is yes, with limits. It was begun on
  2026-12-21, and fifteen days were set for it.
  - **What the third criterion asks exists.** The theorem for forward
    jumps and the theorem for structure copies are proven and in
    `proofs/lib`. A contract is carried to a statement about the code
    as clightgen gives it, for three clients of `inflate`, the last
    with nothing assumed of an allocator.
  - **The limits that stand.**
    - **Every statement about executions rests on
      `more_permission_same_call`,** VST's own hypothesis, which cannot
      be shown to hold. The claim for `adler32.c` rests on it too.
    - **The hypotheses about the builtins a program declares are not
      shown to be able to hold.**
    - **Only "never goes wrong" is carried to the program as written.**
      What a program hands to an outside function is shown of the
      program with its jumps removed and its copies split.
    - **`memcpy` and `memset` are assumed,** of the bytes of memory.
    - **The contracts carried are for one path:** one stored block of
      two bytes. No one but their author has read most of them.
    - **That zlib copies only table entries that were written is
      tested and not proven.**
  - **Four files were moved from the spikes into `proofs/lib` that
    day,** as what later proofs stand on: `OutsideSound.v`,
    `Declared.v`, `DeclaredSound.v` and `ReachSound.v`. They are the
    theorems that take a verified program which calls functions from
    outside it to "never goes wrong". Their statements are set out in
    [proofs/lib/README.md](proofs/lib/README.md#functions-from-outside-the-program).
    **The owner has not read them,** nor `Jumps.v` and the statements
    of the theorems for jumps and for structure copies. So the seventh
    criterion of the milestone is not met. (Since then: the owner took
    all of them as read that night. See the last point on question 7.)
  - **What was not moved.** The lemmas by which a model in bytes is
    shown to meet a contract, the models of `memcpy` and `memset`, and
    the interface for allocators. Their form waits on decisions that
    are open.
  - **Open decisions 2, 3 and 5 below.** 2 is settled for the jumps and
    5 for the copies. 3, what client each file gets, is not decided:
    `inflate.c` has three in the spikes.
- **The spikes are not built on every push, from 2026-12-24,** by the
  owner's word: "Stop rebuilding the spikes on every push." `make
  mainline` is everything but the spikes, and continuous integration
  runs it on a push. `make full` is as it was, and runs once a week
  there. A spike can now be broken by a change to `proofs/lib` and
  nothing fails for a week, unless `make full` is run by hand.
- **Question 7 is begun, on 2026-12-24.** Its first step is done: the
  contracts with a cost bound of `adler32.c` are taken through VST's
  soundness theorem, for the claim's client with ticks and a counter that
  starts at 86. That program never goes wrong
  (`ticked_client_never_goes_wrong` in
  `proofs/adler32_client/ClientTicked.v`).
  - **`proofs/lib/Soundness.v` is changed for it.** Its test of `main`
    admits a jump, since a tick holds one. The hypothesis is weaker than
    the one the owner read. (Since then: taken as read that night.)
- **Question 7's theorems are proven, the same day.** They are in
  `proofs/lib`, and are ledger entry
  [T0002](ledger/T0002-tick-instrumentation.md).
  - **Erasing the ticks keeps behavior:** `erasure_preserves_behavior`
    in `EraseSound.v`. This is the question's first result.
  - **The counter counts:** `counter_counts` in `TickCount.v`. An
    execution spends no more ticks than its budget.
  - **The program as written takes no more steps than the program with
    ticks:** `erased_steps_within` in `EraseSteps.v`.
  - **The statement of the first, as it stood, was false.** It had one
    side condition and now has four. `EraseNeedsData.v` proves the old
    one false. Nothing relied on it.
  - **For the claim's client:** as clightgen gives it, it ends
    (`client_terminates`), in at most 59,945 steps (`client_bounded`).
    Both are in `proofs/adler32_client/ClientEnds.v`, under the two
    hypotheses about outside calls.
  - **The limits.** One program, with buffers of 9 bytes at most.
    Steps of CompCert's semantics of Clight. No program with a jump or
    a label, so nothing yet for `inflate_fast`, whose two jumps go
    backward. Nothing for a function taken alone.
  - **The owner took every statement then owed a reading as read, that
    night,** in two parts. First the four of this question: "Okay, then
    I accept the four statements as read." Then the changed hypothesis
    of `Soundness.v`, `Jumps.v` with its theorems, the theorems for
    structure copies, and the four statements about outside functions:
    "Take them as read".
    - **What was put to the owner was an account in plain English,**
      with where each could mislead. It was not the text in Rocq.
    - **It does not say the unproven hypotheses are acceptable.**
      `more_permission_same_call`, `outside_functions_meet`, the
      hypotheses about builtins and the one about memory out of a
      pointer's reach stay as they were.
    - **Whether this meets the seventh criterion of the milestone** is
      for its close.
  - **The claim's file says that the client ends, from that night,** by
    the owner's decision: "Correct the two sentences but also say the
    client ends." Its three sentences are unchanged. A section beside
    them names `client_terminates` and `client_bounded`, with the
    limits. The claim relies on T0002 for it, as proven. Its table
    lists 11 results about executions where it listed 4.
  - **Open decision 1.** The owner answered that night: "We do not need
    to prove each function once." It can be read in more than one way,
    and is put to the owner again before anything is changed for it.
    See [the history](docs/history/milestone-3.md).
- **The owner closed the milestone on 2026-12-25.** The assistant had
  drafted
  [the retrospective](docs/retrospectives/milestone-3.md) in the night
  before, and put six decisions to the owner with a recommendation for
  each. The owner said: "I accept your recommendations for the rest of
  the questions as my own decisions."
  - **Open decision 1: no rule.** "We do not need to prove each
    function once." is taken as: each function is proven plain, with
    ticks, or both, as its claim needs.
  - **Criteria 4, 5 and 7 are met.** For the fourth, what was carried
    is said as it is: the erasure theorem is general, and the bound
    carried is one client's. For the seventh a check is added: a
    collaborator is to check the assistant's accounts of the
    statements against the text in Rocq.
  - **That check was made the same day, and found the accounts wrong
    in six places.** Each is about what a theorem asks, and none about
    what one concludes. No theorem is wrong.
    [The findings](docs/reviews/foundation-accounts-review-findings.md)
    are 24, and all stand.
    [The corrected accounts](docs/reviews/foundation-accounts-review-response.md)
    are for the owner to read, and whether the seventh criterion is
    still met waits on that. **Decided later on 2026-12-25:** asked
    whether the statements are still taken as read after the
    corrections, the owner answered "Yes, taken as read.". So the
    seventh criterion is met. The owner read accounts and corrections
    in plain words, and not the text in Rocq.
    - **The heaviest:** the owner was told that
      `verified_within_reach` asks "one result" only of what a program
      declares. It asks it of every function. A theorem that does as
      the account said, `verified_within_reach_declared`, is added to
      `proofs/lib`. The owner has not read its statement. Asked whether
      it stays, the owner answered the same day: "Yes. It stays."
  - **Left open by name:** `more_permission_same_call` and the
    hypothesis that each declared builtin has one result, both
    unresolved, the second with partial support (reworded on
    2026-12-25 by the owner's decision, from "neither of which has a
    witness": a choice of outside functions with one result at every
    name exists, and it is not shown of CompCert's own relation); the
    two backward jumps of `inflate_fast`; and
    the follow-ups of the collaborator's review of the allocator.
  - **A client that takes its input from outside is in the tree,**
    [spikes/inputclient](spikes/inputclient/README.md): every behavior
    of it is a run that returns, for every input of up to 4096 bytes
    that its outside function can give. The owner has not yet read its
    client and contract.
    - **Accepted by the owner on 2026-12-25,** on
      [a collaborator's review](docs/reviews/inputclient-review.md) that
      found no defect: "Yes, adopt all five". The client, the contract
      for `next` and its model stand as written for this spike, and
      this is the approach for later clients that take bounded input
      from outside.
    - **"Every input" is qualified.** What is shown is that every
      execution the assumed `next` allows ends within the bound, and
      that a `next` allowing every byte at each call can exist. That
      every sequence of bytes is read by some execution is not shown:
      a `next` that always answers "no more" meets the hypothesis too.
    - **A later claim of functional correctness has to relate the
      input received to the output produced.** It is under
      [The claim](#the-claim).
  - **The claim's sentence about how long the check takes is
    corrected** to measured times.
  - **The owner's review of the specification of Milestone 2 comes
    next,** before the plan for the streaming model is fixed.
    [An account of the specification in plain words](docs/reviews/milestone-2-specification-account.md)
    is written for it. It is by the author of the specification, as
    the accounts above were by the author of the proofs, so a second
    reader is asked to check it too.
  - **The collaborator made that check the same day.** It recommends
    keeping the four differences and found no fifth, and nothing in the
    four files is found wrong. It found the account wrong or thin in
    twelve places, which are corrected in it. And it found four places
    where the specification is unclear or weak for what comes next:
    - **The window.** With a window as small as a header names, the
      same build of zlib takes a stream of 14 bytes or refuses it
      according to where the caller pauses. With the window of 32K it
      always takes it. The assistant ran it again and got the same.
    - **Two lengths.** `uncompress2` given one variable for both
      lengths loses one of them.
    - **What a failed call promises,** which is nothing of the lengths
      and little of the destination.
    - **Memory.** "Memory error" may be answered for any call.
    - [What stands, and nine decisions for the
      owner](docs/reviews/milestone-2-specification-review-response.md).
      No file of the specification was changed.
  - **The owner decided five of the nine the same day.** The four
    files stay as they are. The first claim about `inflate` is for the
    window of 32K, and the streaming model keeps the header's window,
    the window asked for, the history kept and the present call's
    output apart from its start. A second, stronger relation is to be
    written for the claim about the C, beside `uncompress_spec`: what
    a failed call reports, and "memory error" only where an allocation
    failed. The review's inputs are fixed tests, 20 new cases. And a
    note is made to follow up with zlib's maintainers, without waiting
    on it.
  - **The owner's review of the specification is done,** by the
    owner's word of 2026-12-25. Asked "Do you take the corrected
    account, with your collaborator's two reviews, as your review of
    the Milestone 2 specification?", the owner answered: "Yes, take
    it". The owner read the account and decided what the reviews
    raised, and did not read the Rocq text. So the plan for the
    streaming model can now be fixed. It was drafted the same
    evening: see [Milestone 4](#milestone-4-the-streaming-model).
  - **The two points left open on 2026-12-22 are decided,** on
    2026-12-25. The owner adopted both recommendations of
    [a collaborator's review](docs/reviews/initclient-points-review.md):
    "Yes, adopt both".
    - **The first client stays in the repository and is no longer
      checked.** `spikes/inflateclient` is named in `SPIKES_KEPT` of
      the Makefile, and `make full` does not build it. It was built
      and audited in every full check until that day.
      `spikes/initclient` still copies its `Whole.v` and checks the
      copy.
    - **"Does not get stuck" was enough for Milestone 3, and is not
      the eventual claim.** That claim is to give four guarantees
      apart: safety, termination, functional correctness and resource
      correctness. They are under [The claim](#the-claim). Milestone 3
      is not reopened.

### Milestone 4: the streaming model

**Approved by the owner on 2026-12-25 "following revision", and fixed
by the owner on 2026-12-26.** The design is
[docs/design/milestone-4.md](docs/design/milestone-4.md). The owner
decided that it is fixed after a short revision of five edits; the
collaborator found the five present, and the owner took that answer.
**The obligations it speaks of are still a draft.** What was done on
which day is in
[docs/history/milestone-4.md](docs/history/milestone-4.md).

**The question:** what `inflate` does when it is called piece by piece.
Milestone 2 said what a whole stream decodes to, and not what one call
does with part of a stream and part of the room.

- **Written under the owner's rule of the least clear steps first.**
  Before the plan was written, the assistant tried against pristine
  zlib whether the way of calling changes the end. On the fixed inputs,
  with the 32K window, it does not.
- **Two layers, as in Milestone 2.** A short trusted text of
  obligations, saying what a caller may rely on; and an exact function
  for one call, tested against zlib call by call and proven to meet the
  obligations.
- **The first draft was reviewed by the owner's collaborator,** who
  found three of its five rules false or too loose:
  [the review](docs/reviews/milestone-4-plan-review.md). The owner
  adopted the review's recommendations on the ten decisions.
- **The order of the work:** the obligations and the second relation
  for `uncompress`, to be agreed; one proof of two calls of `inflate`
  against the draft state, held to three days; the function; the test
  call by call; the theorems, with streaming progress as one of them;
  `inflateSetDictionary`; traceability and close.
- **Step 2 is written, reviewed four times and revised four times,
  and not read by the owner.**
  [spikes/streamobligations](spikes/streamobligations/README.md) holds
  the obligations of a caller of `inflate` and a second relation for
  `uncompress2`, as drafts in Rocq: three files of text to be trusted,
  267 lines that are not comment.
  - **The collaborator proved that the first text let five kinds of
    wrong decoder through:**
    [the review](docs/reviews/milestone-4-obligations-review.md). The
    owner took its decisions as the owner's own. The text was revised,
    and each of the five is now a run proven to fail.
  - **Proven from the obligations, with no decoder in hand:** a
    caller's loop over a stream of `N` bytes with `M` bytes of data
    makes at most `N + M + 1` calls and ends with exactly the data; and
    the loop of `uncompr.c` meets the second relation, which is at
    least the relation of Milestone 2.
  - **On test, not proven:** that zlib's calls meet the obligations.
    Every rule that is not the manual's own words was run against
    pristine zlib before it went into the text.
  - **The collaborator reviewed the revised text on 2026-12-26, with
    the rest of the branch, and found two more gaps:**
    [the review](docs/reviews/milestone-4-branch-review.md), and
    [what was done with it](docs/reviews/milestone-4-branch-review-response.md).
    A header that names a dictionary, given in pieces, could be refused
    for good by a decoder that met every obligation. A new obligation,
    20, closes that, and it is now proven that such a header is named
    at its sixth byte however it is cut. **The other is closed on the
    owner's decision of that day:** a whole wrong check, with room for
    the data, is bad data, with all the data written and the check
    used and no more. It is obligation 21 and a clause of the second
    relation, tried against zlib before it was written. The review's
    two runs now fail, and the loop of `uncompr.c` is proven to give
    the clause. A narrower gap was kept then: the same with the check
    cut short and room for exactly the data.
  - **The collaborator answered the four points then open, later on
    2026-12-26,** and the owner took the answers as the owner's own:
    [the review](docs/reviews/milestone-4-open-questions-review.md),
    and
    [what was done with it](docs/reviews/milestone-4-open-questions-review-response.md).
    **A check that is cut short, with room for the data, is waited
    for:** obligation 22, with its return value, and a clause of the
    second relation. **The review found one more gap:** a plain header
    with no room could be left unread, and `uncompress2` would answer
    "buffer error" with nothing used, where zlib answers "bad data"
    with two used. Obligation 23 closes it. Both rules were tried
    against zlib before they were written, and the loop of `uncompr.c`
    is proven to give zlib's answer in both places.
  - **The collaborator answered the points open after that, in the
    night of 2026-12-26,** and the owner took the answers as the
    owner's own:
    [the review](docs/reviews/milestone-4-decisions-review.md), and
    [what was done with it](docs/reviews/milestone-4-decisions-review-response.md).
    **The assistant had found one more gap,** a decoder that takes the
    header and stops at the next byte when there is no room, and had
    tried a wider rule for it. **The review showed that the wider rule
    let two more wrong runs by,** and gave a stronger one: a call that
    goes on with input left has settled the next byte of the data. It
    is obligation 24, in the text to be tried. The three runs now
    fail, and four runs of zlib that leave input unread are proven to
    meet the text, two of them with facts proven in
    [spikes/shortread](spikes/shortread/README.md). **The second
    relation has a clause for a short source,** with the
    collaborator's proof that the loop of `uncompr.c` gives it. **And
    since 2026-12-27 a clause that "buffer error" is said only where
    more room is needed,** in the words of that day's review: every
    zlib stream that begins with the bytes used has more data than
    the room. It is proven for the loop of `uncompr.c` from obligation
    24, and a stand-in for it held of zlib at 8,593 calls.
  - **Not accepted.** The owner has read none of the text. The fourth
    review read 20 to 23 as Rocq and found no change needed, and the
    owner took them as written. The review of 2026-12-27 read
    obligation 24 and the clause for a short source as they stand in
    the text, and kept both.
    Each of four reviews found a wrong decoder that met every
    obligation, and the fifth found a wrong result of `uncompress2`
    that still meets the draft. 24 is on test by a stand-in only.
    That the function of step 4 meets it at every call is proven in
    `spikes/shortread/CallSettles.v`, and the review of 2026-12-27
    accepted the proof. One bound the text names, 1,032
    bytes written for each byte used, is not established.
- **The trials that the design reports from before step 2** were run by
  programs that are not in the repository.
- **Step 3, the proof of two calls of `inflate`, is done for the slice
  the design names, and for a little more.** It was done on 2026-12-26
  while the owner was away, on the branch `milestone-4-steps-2-3`.
  The collaborator reviewed the branch, it was changed on the review,
  and it was merged on the owner's word the same day:
  [spikes/twocalls](spikes/twocalls/README.md).
  - **One predicate says what zlib holds between two calls,** as a
    function of the bytes read so far, for the first five bytes of a
    stored block. One contract for `inflate` serves every call: it asks
    for that state of the bytes read, and gives it of those and the
    bytes just given.
  - **Two callers written in C are proven against that contract.** One
    calls `inflate` twice, from two input buffers and with two rooms
    for output, and writes over the first input buffer between the
    calls. The other calls it once for each byte.
  - **So the four things the design asked of the proof hold:** what the
    first call leaves is what the second asks for; the second call has
    buffers of its own; the state is carried and not rebuilt from the
    input; and the counters are right after each call. **The second
    held of the input only until the review of 2026-12-26,** which
    found that both calls had the same room for output. With no byte
    written in this slice, the second room shows that the state keeps
    nothing of the first, and no more.
  - **Pristine zlib holds what the predicate says,** on test: 92,160
    calls, none differs.
  - **A slice.** No call writes output, so the window is not reached.
    `Z_FINISH`, a length of 0, a length that does not agree with its
    complement, and a call given no byte are left out.
  - **The predicate and the contract are the assistant's.** The
    collaborator has read them and accepted the result for input. The
    owner has not. **The collaborator read them again on 2026-12-26
    and accepted the contract for its slice,** and by the owner's
    decision of that day the second exit criterion stays met.
- **The risk that step 4 names was explored the same night,** on the
  same branch:
  [spikes/shortread](spikes/shortread/README.md). No text to be
  trusted is in it, and nothing about zlib's C.
  - **Proven:** a decoder built from the Milestone 2 readers, reading
    one item at a time, can stop at a short read and go on, and however
    its input is cut it ends as the Milestone 2 decoder answers for the
    input whole. Nothing is asked of a short read but that the item is
    read again.
  - **On test against pristine zlib, call by call:** with room for all
    the output it differs from zlib in four places, all about which
    call refuses input that is no stream. **The trial found two. The
    review of 2026-12-26 found the third,** on four bytes, **and the
    review of the branch `milestone-4-step-4` the fourth,** on twelve:
    inputs that the trial had nothing like. Both are put in, and such
    inputs are now kept in the trial. After the fourth, every place
    where zlib reads was gone through by reading, and two fuzzes in
    scratch found no fifth: reading and test, not proof. With room
    given call by call, four more
    things are said of zlib, and a function that says them agrees with
    zlib on 1,091,778 calls: the answer and the bytes written at every
    call, and the bytes used at every call that does not refuse.
  - **Four things are proven of that function:** when it says a stream
    has ended, the data written is the stream's; whatever it has
    written of a stream is the start of that stream's data; given a
    stream, whole or in pieces by a caller's loop that is written
    down, with room for at least a byte at every call, it ends the
    stream within as many calls as there are pieces and bytes of data;
    and it does not refuse the start of a stream. The rest is on test
    only. **The loop proven about is not the caller the trial runs, and
    neither is the caller of the design's obligation 14.**
  - **A fault of its shape, which step 4 is not to copy:** its state
    keeps whole bytes that a call did not take, where zlib leaves them
    with the caller.
  - **The shape the owner decided is laid over it,** the same day: the
    state keeps only bits of bytes already taken, a call says how many
    bytes it took, and the caller keeps the rest. It is proven to lose
    nothing where a call does not refuse. On test it agrees with zlib
    at each of 1,536,316 calls, 12,228 of them refusing, in the bytes
    each took: what a refusing call takes had not been compared before.
    **That is of the trial's inputs.** On a block with no distance code
    the function took a byte fewer than zlib: the fourth place above.
    The tie from what it keeps to zlib's C state is not written.
  - **The zlib stream is put around that, in the same shape:** the
    header, a dictionary's identifier, the data and the check value. On
    test it agrees with zlib at each of 1,766,482 calls: on the
    inputs of the differential test for a zlib stream as given and
    spoiled, at the check value where zlib ends a stream, and on every
    header of two bytes. **Of those 1,127 inputs zlib ends 202,** and
    the spike had called them all zlib streams and a changed last byte
    a wrong check value: the review of the branch found that, and the
    trial now changes the check value where zlib finds it. **Proven, for a
    stream given whole:** if the first call says the stream has ended,
    the bytes it took and the data written are in `zlib_1_4_stream` of
    the trusted text. **And for a stream in pieces,** whatever bytes
    and room the caller gives at each call. That took one fact which
    Milestone 2 does not state, and which is proven in the spike: a
    reader that says "short", and reads an item when more bits come,
    needs more bits than it was given.
  - **A refusal is proven sound,** for any calls: when a call refuses,
    no zlib stream starts with the bytes taken in all. When the calls
    refuse is not proven. **And a request for a dictionary names
    one,** with the identifier asked for.
  - **A zlib stream comes to its end, in this shape, within the
    design's bound:** by a caller's loop that is written down, which
    keeps the bytes a call did not take and gives at least a byte and
    room for at least a byte at every call. For a stream of `N` bytes
    with `M` bytes of data, with any bytes after it, within `N + M + 1`
    calls. The data written is the stream's, and the bytes left with
    the caller are exactly those after the stream. That is the first
    half of the design's obligation 14, of a function.
  - **For any input the calls are bounded:** a call that stops for
    want of room, given room, has written a byte, and a call that wants
    input has taken every byte it was given. So a caller's loop makes
    at most as many calls as the bytes taken, and the bytes written,
    and one. That is the obligation's second half, of a function, for
    the obligation's caller written down. It stops for a call that
    could do nothing only when it has nothing left to give.
  - **Both halves are now of that one caller,** by the collaborator's
    proof, and a call always answers: the count the function runs down
    does not run out. **A bound on the calls of a list is not that a
    loop ends,** and the caller as written does not tell a caller that
    stopped from a list that ran out.
  - **The collaborator reviewed the branch on 2026-12-26 and asked for
    changes before it merges:**
    [the review](docs/reviews/milestone-4-step-4-review.md), and
    [what was done with it](docs/reviews/milestone-4-step-4-review-response.md).
    The changes were made. **The rule the review recommends for a
    check value cut short is now obligation 22,** by the owner's
    decision of 2026-12-26.
  - **These were on the branch `milestone-4-step-4`,** which the owner
    had merged into `main` the same day, after the review's changes.
    The owner has not read the proofs' statements.
  - **The trial is now of a zlib built with the address and
    undefined-behaviour checkers.** Before the review it was not,
    though the spike said so.
  - **Raw streams, and zlib streams with no dictionary set; the 32K
    window and `Z_NO_FLUSH` only.**
  - **One thing it found against the design's own limit, and a way
    past it:** written out and run, this decoder takes over six minutes
    on the fixed inputs, nearly all of it on the four longest. The
    design allows a minute. Most of the time is the Milestone 2 reader
    of a number, which measures all the bits left each time it reads.
    A variant that does not, and keeps its data newest first, is proven
    to compute the same and takes six seconds. The function with room
    is made fast the same way.
- **Smaller windows were explored in the night of 2026-12-26,** on
  the branch `milestone-4-windows`:
  [spikes/windows](spikes/windows/README.md). The collaborator
  reviewed it on 2026-12-27 and took it as an exploration. Its trial
  and its account of the first switch were corrected on that review.
  - **What zlib does was found, from its source and on test:** with
    room, a copy may reach back over all that the present call has
    written and then into the window; with no room left it is not
    looked at until the next call; and a copy that the room cut is
    looked at again by the next call, against the window alone. So
    the same stream at the same window comes to its end in one way
    of calling and is refused in another.
  - **The function with room is given a window, and agrees with
    pristine zlib at each of 324,464 calls,** at every window from
    256 bytes to 32K and the header's own, on streams made for it.
    Wrong versions of it are told from zlib.
  - **Proven:** with 32K it is the function of `spikes/shortread`;
    and with any window, what it has written is the start of the
    stream's data. Nothing else is proven of smaller windows, and the
    design asks no theorem for them.
- **The whole call was explored on 2026-12-27,** on the branch
  `milestone-4-whole-call`:
  [spikes/wholecall](spikes/wholecall/README.md). The collaborator
  reviewed it on 2026-12-27 and held it for one correction: the
  function gave back the state before the window, and zlib gives back
  the window first. That is corrected.
  - **The function of step 4 is given the flush value, the window's
    memory and zlib's counters,** and answers in the obligations' own
    record. It agrees with pristine zlib at each of 3,567,808
    calls, with `Z_NO_FLUSH`, `Z_SYNC_FLUSH` and `Z_FINISH`, and with
    the window granted and refused. Wrong versions of it are told
    from zlib.
  - **Every run of it on a zlib stream is proven to meet the draft
    obligations,** whatever calls are made: the obligations' own
    `meets`, which is the fourteen obligations of "what is never
    done" and the eight of "what is always done". On no axiom.
  - **And the rest of what step 6 asks, for a zlib stream:** no
    more than 1,032 bytes are written for each byte used, which was
    "to be established"; a caller's loop, written as a program over
    the function, stops, and two callers that cut the input
    differently end the same; the life of a stream is one the draft
    accepts; and `uncompress2`, as a program over the function in
    the pattern of `uncompr.c`, meets the second relation and with
    it Milestone 2's. That program gives what zlib's `uncompress2`
    gives, to the byte, in each of 217,388 cases tried, with the
    requests for memory and what is given back compared as well, and
    the first or the second request refused in some.
  - **Of a raw Deflate stream all of that but `uncompress2` is
    proven as well:** every run meets the draft obligations and
    the bound of 1,032, the caller's loop stops, and the life of a
    stream is one the draft accepts.
  - **Not shown:** that the function is zlib's, which is on test
    only. The texts met are drafts still, and the owner has not
    read them. So every item of step 6 has a proof in the spike,
    for a zlib stream and for a raw one. The review of 2026-12-27
    saw it as it was before the correction.
- **A dictionary was explored on 2026-12-27,** on the branch
  `milestone-4-dictionary`:
  [spikes/dictionary](spikes/dictionary/README.md). The collaborator
  reviewed it on 2026-12-27 and held it for corrections: its two
  trials took wrong answers, and the function left out more than was
  said. Those are made. It is for step 7.
  - **The rules for `inflateSetDictionary` were read from the manual
    and zlib's code, and each held of pristine zlib** in 5,132
    scripts of calls, 3,125,566 calls.
  - **The whole call is written again so that it takes a
    dictionary,** and gives zlib's answer at each of 428,397 calls
    compared. 124 scripts are compared only up to a call
    where the function answers nothing. With no dictionary set it is proven to be the whole call,
    call for call, so what was proven of that stands.
  - **The data of a stream with a dictionary is proven to be what
    the trusted relation for a series of blocks gives with the
    dictionary before them,** at the end of a stream, of the function
    for the data. And of the whole call's answers, with every
    request for memory granted: the bytes the calls used are a
    whole zlib stream with its dictionary, which is the header, the
    identifier, that data and the check value of the data alone;
    and the data is what the calls after the dictionary wrote. The
    two relations these are stated with are drafts that the owner
    has not read.
  - **Not done then:** obligations for a dictionary; the counters, a
    refusal and memory refused, with a dictionary; and a dictionary
    given to a live raw stream that has data waiting, which the
    function leaves out.
  - **Added in the night to 2026-12-28,** on the branch
    `milestone-4-step-7`, while the owner was away. No review has
    seen it.
    - **A dictionary is proven to be stored blocks, to the
      function.** Blocks that hold the dictionary, read from the start
      of a raw stream, leave the function exactly where
      `inflateSetDictionary` does. So what steps 4 and 6 prove of a
      stream is carried to a stream with a dictionary, of any length.
    - **Proven so, of the whole call's answers after a dictionary,**
      on no axiom: what is written begins the data; a refusal is only
      of bytes that begin no stream; and a whole stream given with
      room comes to `Z_STREAM_END` with all used and the data
      written. For a zlib stream after its dictionary, and for a raw
      stream given one first.
    - **A first draft of the obligations for a dictionary,** for a
      zlib stream, with where a stream stands said outright. Eight
      runs that break a rule are each proven refused by it. The owner
      has not read it.
    - **The function is proven to meet the draft,** on no axiom:
      whatever is done to a zlib stream, calls of `inflate` and of
      `inflateSetDictionary` in any order, what the function answers
      is a run the draft permits. And the function always answers.
      For it the bounds of a call after a dictionary were proven,
      which were not before. **This does not show that the draft says
      enough,** and nothing here is of zlib's C.
    - **The draft was then found wanting, and made stronger.** The
      assistant read it for wrong decoders that meet it and found five
      kinds: one that goes on after the end or after a refusal; one
      that refuses a right stream for a byte after it; one that writes
      other data when the check is wrong; and ones that return `Z_OK`
      wrongly or stop with input and room left. Each is refused by the
      obligations without a dictionary, and the draft had not said so
      again. It now does. Each added rule held of zlib in 13,314
      scripts, 401,829 calls, and the function is proven to meet the
      stronger draft. Eleven more runs are proven refused. **The one
      who wrote the draft did this reading: no review has looked.**
    - **A draft for a raw stream,** as the owner decided on
      2026-12-27: the promise is of one dictionary given before the
      first call of `inflate`, and after a dictionary given at any
      other time nothing is promised. Its rules for the data are those
      of the stronger draft, without the check. Each held of zlib in
      27,756 scripts, 759,915 calls. **The function is proven to meet
      it,** on no axiom, and thirteen runs are proven refused. The
      owner has not read it and no review has seen it.
    - **The counters were added to both drafts,** as obligation 10
      has them without a dictionary. After the dictionary `total_in`
      counts the header's six bytes and what has been used since,
      `total_out` what has been written, and `adler` is of what has
      been written: the dictionary is not counted. Each rule held of
      zlib at every call, and the function is proven to meet both
      drafts with them.
    - **A reader with no part in the drafts then found wrong decoders
      that met them:** six findings of one cause. Three rules of what
      is always done were not said again after a dictionary, so a
      decoder could keep output back, let a wrong check by, or refuse
      a check at its first byte. The three are now in the drafts.
      Each held of zlib, in 50,350 scripts and 1,374,401 calls
      with the rules before them, and the function is proven to meet
      both drafts as they stand. **The reader was started by the
      assistant: it is not the collaborator's review.**
    - **A draft for the life of a stream with a dictionary,** the
      reader's last finding. Nothing said that `inflateEnd` gives back
      the window that `inflateSetDictionary` asked for: the text
      without a dictionary counts only windows granted to `inflate`.
      The draft counts both. It held of zlib in 164,228 scripts, ended
      wherever a stream stands, and the function is proven to meet it
      for both kinds of stream. With no dictionary given it is proven
      to say what the text without one says.
    - **What a call leaves unread, obligation 24, in both drafts.**
      The drafts had left it out, so a decoder could meet them and
      stop short of zlib after a dictionary. The rule is the one of
      the text without a dictionary, said of the streams after the
      dictionary. It held of zlib at every call that went on with
      input unread, for both kinds of stream, with zlib streams of
      stored blocks added for it; and the function is proven to meet
      both drafts with it. What the drafts still leave out of that
      text is a bound on a caller's loop.
    - **A second reader found one thing more, and it is not closed.**
      A decoder may use all of a stream up to a sync flush, write none
      of its data with room for all of it, and then do nothing. Both
      drafts are proven to let it by. **So are the obligations without
      a dictionary, which the owner has decided:** nothing says that a
      call which has used whole blocks writes their data when there is
      room. A rule that would refuse it held of zlib 214,065 times on
      test; it is in no text, and is the owner's to decide. The reader
      was started by the assistant and is not the collaborator.
    - **The collaborator reviewed steps 5 and 7 on 2026-12-28,** and
      the owner took its recommendations as the owner's own:
      [the review](docs/reviews/milestone-4-steps-5-7-review.md) and
      [what was done](docs/reviews/milestone-4-steps-5-7-review-response.md).
      - **Data kept back is decided:** a call that goes on has
        written the data of the whole blocks it has used, as far as
        there was room. The review found a second such decoder, which
        keeps back the bytes of a stored block, and gave a second rule
        for it. Both are drafts in Rocq, with and without a
        dictionary, and each run that was let by is proven refused.
        They held of zlib 841,669 and 705,212 times.
        The function was not proven to meet them then, and they are
        not yet among the obligations a run must meet.
      - **Output that waits is written with `Z_FINISH` too:** now in
        the obligations and both drafts, and the function is proven
        to meet them so.
      - **The window is granted once at most,** in the draft for the
        life of a stream. The review proved that the draft had let a
        raw stream be granted two.
      - **A raw stream given a dictionary at another time than the
        start** keeps its bounds, its counters and its memory; its
        data is still not promised. The function is proven to meet
        the draft with that.
      - **The trials took wrong answers.** The review changed zlib's
        answers in six ways that passed. Each is now refused, with
        five more, at every build.
      - **Still open then:** the proof that the function meets the
        two new rules; a bound on a caller's loop after a dictionary;
        and the owner's reading of the drafts.
    - **The function is proven to meet the two rules, since the
      night of 2026-12-28.** Done on the branch
      `milestone-4-delivers`, while the owner was away. The
      collaborator reviewed it on 2026-12-29: see below.
      - **Whatever calls are made, of a zlib stream or a raw one,
        with a dictionary or without, the function keeps back no data
        that 25 and 26 say it must write:**
        `spikes/wholecall/WholeDelivers.v` and
        `spikes/dictionary/DDelivers.v`, on no axiom.
      - **The proof found rule 25 false of zlib as the assistant
        first wrote it.** It took every byte after the first two of a
        zlib stream for Deflate data. After a header that asks for a
        dictionary the next four are the identifier, and three of
        those can be a whole block. zlib writes nothing there and is
        right to. The rule is corrected, a run of zlib that shows the
        fault is kept and proven refused by the first wording, and
        the trial makes that run at every build.
      - **The two rules after a dictionary now say, as the drafts
        do, that the stream was given bytes.**
      - **Still open then:** the two rules were not clauses of what
        a run must meet; and the owner had not read them or the
        correction.
    - **A caller's loop with a dictionary is proven to end, since the
      early hours of 2026-12-29,** on the same branch, while the
      owner was away. The collaborator reviewed it that day: see
      below.
      - **From the two drafts alone, with no decoder:** on input
        that begins with a stream of `N` bytes for `M` bytes of data,
        a zlib stream's first loop stops at the request within six
        calls, the dictionary is taken, and the loop after it stops
        with `Z_STREAM_END`, exactly the data written and exactly the
        stream used, in `N + M + 1` calls of `inflate` at most. The
        same of a raw stream given its dictionary at the start. **No
        clause had to be added to a draft.**
      - **Of the function, as a program:** the caller never meets a
        call that answers nothing; it stops on any finite input,
        each loop allowed more than `1033 * n` calls of `inflate`;
        and on
        a stream it ends with the data, so two callers that cut
        differently end the same.
      - **On zlib:** the same loop, cut five ways, held of pristine
        zlib in 564 loops and 164,386 calls, and the function
        answered each call as zlib did. Five rules made wrong and
        seven answers made wrong are each refused.
      - **Limits:** one caller, with the dictionary in hand and the
        window granted, and no `Z_FINISH`. For input that is no
        stream the drafts give no bound. The function's bound after
        a dictionary had 1,031 bytes in it that were the proof's,
        until the review of 2026-12-29 proved them away.
    - **The collaborator reviewed the branch on 2026-12-29,** and the
      owner took its recommendations as the owner's own:
      [the review](docs/reviews/milestone-4-delivers-review.md) and
      [what was done](docs/reviews/milestone-4-delivers-review-response.md).
      - **Three faults in the tests held the merge, and are
        corrected.** The trial of the caller's loop passed with no
        answers from the function. Eight kept runs that are granted
        a window had no refusal like them. And the check of the
        window's size read a header that the caller had since
        changed. No difference between the function and zlib was
        found by the review or by the corrected tests.
    - **The collaborator reviewed `main` and the two branches of
      2026-12-30 that day,** the eighth review, and the owner took
      its recommendations as the owner's own:
      [the review](docs/reviews/milestone-4-branches-review.md) and
      [what was done](docs/reviews/milestone-4-branches-review-response.md).
      - **Two faults in the tests held the merges, and are
        corrected.** The test of the tables passed with every result
        taken out of its decode rows. The trial of obligation 27
        after a dictionary had a rule made wrong that no answer
        could meet, and took a row cut short. No difference between
        the model or the function and zlib was found by the review
        or by the corrected tests.
      - **A life with every obligation is `lives_obliged`,** and
        the function is proven to have it. `lives` says the first
        rules only.
      - **The bound of 1,032 does not follow from the obligations:**
        an example is kept. It is proven of the function and stays
        apart.
      - **Rules 25 and 26 are joined to the obligations and to both
        drafts for a dictionary,** and the correction to 25 stands.
        What a run must meet is one statement of each, and the
        function is proven to meet each.
      - **One obligation more, 27:** a first block of the type the
        format keeps back is refused by the call that has its first
        byte, with nothing written and no memory asked for. The
        review found a decoder that reports such a block rightly and
        writes bytes of its own in the same call, and met everything
        written till then. 27 held of zlib on 135,936 schedules, at
        every window, before it was written; it refuses that decoder
        and the two the assistant had written out; and the function
        is proven to keep it. **When other bad Deflate data is
        reported is still the function's to say.**
      - **zlib's 30 kept runs are checked against the obligations
        whole:** each is a run of the function, call for call, by
        computation.
      - **The bound after a dictionary is the one without:** 1,032
        bytes for each byte used. The proof is the review's.
      - **Refusals of memory stay a test beside set 1,** and the
        decisions on exit criteria 3 and 4 stand.
      - **Still open:** the owner's readings.
- **Step 5, the test call by call, was done in the night of
  2026-12-27,** while the owner was away, on the branch
  `milestone-4-step-5`:
  [spikes/callbycall](spikes/callbycall/README.md). The collaborator
  reviewed it on 2026-12-28 and it is merged. The owner has not read
  it.
  - **The function is now one function:** the whole call put around
    the function with a window. Zlib streams and raw ones, every
    window from 256 bytes to 32K and the header's own, three flush
    values, and an allocator that can refuse. Asked for 32K it is
    proven to be the whole call of `spikes/wholecall`, call for call,
    on no axiom: so what step 6 proves is of the function this test
    runs.
  - **It gives what zlib gives at every call of set 1:**
    327,566 cases, 2,784,461 calls. Compared at each call: the
    return value, the bytes used and written, what is asked of the
    allocator, the counters and `adler`; and for each case the data
    and what `inflateEnd` gives back. A difference planted in each of
    the nine fields is reported and nothing else is, and
    13 wrong versions of the function are each told from
    zlib.
  - **Each case of set 1 whose answers were drawn as granted or as a
    mix was run again with every request for memory refused,** on 2026-12-29, on the
    branch `milestone-4-delivers`: 245,608 cases and
    2,087,555 calls, none different. The sixth review asked
    for it. It is beside set 1, not part of it. **The seventh review
    kept it so,** and since then the 16 kept runs go with it twice,
    as they are and with every request refused.
  - **Given each fixed input whole it takes 10.7
    seconds for all 2,988,** timed once. The design's limit is a
    minute. The inputs made for the set are not among them.
  - **"The same place", as the design words it, does not decide what
    follows.** Tried against zlib at 93,736 places:
    at 594 the later calls differ, all of one kind. One
    run was refused, and the other passed over a copy from too far
    back for want of room. With a refused run taken as a place of its
    own, none differs. **By the owner's decision of 2026-12-28 this
    stays a trial of zlib, and the milestone asks for no theorem of
    it.**
  - **Decided by the owner on 2026-12-28,** on the review: exit
    criteria 3 and 4 are met for set 1; the set is kept as what makes
    it, with its hashes; and "the same place" is worded for what was
    tried. **For the owner still:** the reading of the function.
- **Decided by the owner on 2026-12-26,** taking the review's
  recommendations: a whole wrong check with room is bad data; step 3 is
  accepted as a result about input; the function of step 4 keeps only
  bits of bytes already taken, and a call answers how many bytes it
  took; and step 4 goes on with the first exit criterion open.
- **Step 8 is begun: the manual's text is read sentence by sentence,**
  since the night of 2026-12-28, while the owner was away, on the
  branch `milestone-4-delivers`. The collaborator read the entries on
  2026-12-29, found no passage missing, and found three notes that
  said too much, which are corrected.
  - **An entry for all 97 sentences of the manual's text** for
    `inflateInit`, `inflate`, `inflateEnd`, `inflateInit2` and
    `inflateSetDictionary`: [trace/inflate.toml](trace/inflate.toml).
  - **None is covered yet.** What speaks to a sentence is a draft in a
    spike, so each entry is pending, with the draft obligation named
    and what it leaves out, or is not covered, with the reason: advice
    to the application, or gzip, `Z_BLOCK`, `Z_TREES`, `data_type` and
    `msg`, of which the milestone promises nothing.
  - **The reading found two runs of bad Deflate data that the drafts
    let by,** which are written out and proven. The owner decided on
    2026-12-29: obligation 27 refuses both. See the obligations
    spike.
  - **It found five places where the manual says less, or other, than
    zlib does.** In each the drafts say what zlib does, or leave it
    to the function. They are in the notes of the entries, and in the
    design under step 8.
- **Next:** the owner's reading of the drafts; then what is left of
  step 7, and the rest of step 8. Steps 4 and 6 have a function and
  proofs in the spikes above, and step 5 its test. **After the
  streaming work,** by the owner's decision of 2026-12-29: the tables
  of codes that `inflate` builds, as a spike of their own, with the
  room a table needs proven first.
- **Open, for the owner:** what is promised for a check that is cut
  short when the room is exactly the data, where a rule was tried
  against zlib on 2026-12-26 and holds; whether the design is fixed;
  the reading of the obligations, 20 and 21 among them; and the reading
  of the state between calls and the contract of step 3.

## Related work

Existing work of potential interest. None of it is a starting point for our
specifications. We may later compare our format layer against some of it, by
proof or by testing, as further evidence that ours is correct.

- **An Implementation of Deflate in Coq.** Christoph-Simon Senjak and Martin
  Hofmann, LMU Munich. Peer reviewed in 2016 and the basis of Senjak's 2018
  doctoral thesis. A relational specification of the Deflate bit format with
  a verified compressor and decompressor.
  [Paper](https://arxiv.org/abs/1609.01220),
  [thesis](https://www.cse.chalmers.se/~abela/PhD-Christoph-Senjak-2018.pdf),
  [code](https://github.com/dasuxullebt/DampFnudeL). It covers raw Deflate
  only, was last updated in 2017, and has no license for the project itself.
- **lean-zip.** A Deflate, zlib, and gzip implementation in Lean 4 with a
  machine-checked round-trip theorem and specifications for both checksums.
  [Repository](https://github.com/kim-em/lean-zip), Apache-2.0. Its README
  states that the code and proofs were written by loosely supervised AI
  agents. An independent fuzzing study is described in
  [this write-up](https://kirancodes.me/posts/log-who-watches-the-watchers.html).
- **`puff.c`.** A simple decoder by Mark Adler, shipped in zlib's `contrib`
  directory. Its header says it was written to specify the Deflate format
  unambiguously. It is not formal, but it is the most authoritative
  executable statement of the format.
- **RFCs 1950, 1951, and 1952.** The prose definitions of the zlib, Deflate,
  and gzip formats.

A survey of 2026-11-23 found no formal specification of CRC-32 or Adler-32
from an established group, and no Deflate formalization in Isabelle, HOL4, or
F*.

## Open decisions

Listed roughly in order of consequence. The first three were raised by the
[retrospective of Milestone 1](docs/retrospectives/milestone-1.md). All
three must be settled before the first C proof of an inflate function.
None blocks Milestone 2. Milestone 3, adopted on 2026-12-19, takes up 2,
3 and 5 in its third question, and leaves 1 until after its last.

1. **How to stop writing each proof two or three times.** The proof of a
   function with ticks repeats the proof without, and the proof with
   guards repeats it again. A [spike](spikes/onescript/README.md) of
   2026-12-11 ran one script against each form, for three functions of
   `adler32.c`, and got the statements that were proven by hand. It then
   wrote one proof that way from the start, for `syncsearch` of
   `inflate.c`, plain and with ticks. That proof is a spike's, with a
   contract no one has read, and is not the first C proof of an inflate
   function that these decisions must come before. Nothing was tried on
   a function with a `goto`, a `switch` or a guard of its own. The
   decision is not made. **What question 7 of Milestone 3 adds, on
   2026-12-24:** a proof of the form with ticks now gives, for the
   program as written, both "never goes wrong" and "ends", for a program
   with no jump. So one proof, with ticks, could stand for both. That is
   a finding, and the decision is still the owner's. **Settled on
   2026-12-25: no rule.** The owner had said "We do not need to prove
   each function once.", and on 2026-12-25 took it as: a function is
   proven plain, with ticks, or both, as its claim needs. The plan for
   each function says which.
2. **When to take up the two unproven transformation theorems,** T0001 for
   goto and the second half of T0002 for ticks. A
   [spike](spikes/forwardjumps/README.md) of 2026-12-15 ran the removal
   of T0001 on the real functions. It applies to `inflateBack`. It
   refuses `inflate`, whose cleanup code begins with a macro written
   `do { ... } while (0)`, until its side condition is weakened. So the
   theorem to prove is not quite the one T0001 states. **Settled for
   T0001 on 2026-12-21:** it was taken up in Milestone 3 and proven
   with the weaker condition. The half about ticks is question 7 of
   that milestone. **Settled for T0002 on 2026-12-24:** it was taken up
   there and proven, with three side conditions more.
3. **What client each file gets.** A statement about executions needs a
   whole program. For `adler32.c` it is one small client. Whether later
   files get one each, or one general client, is not decided. For
   `inflate.c` a small client was made on 2026-12-22, to see whether
   the path to executions closes:
   [spikes/inflateclient](spikes/inflateclient/README.md). It makes the
   state by hand and does not call `inflateInit`. The owner asked on
   2026-12-22 for one that does. Its contracts were drafted, the owner
   said they stand, and it is proven to the same kind of statement:
   [spikes/initclient](spikes/initclient/README.md). Whether the first
   stays beside it is not decided. **Settled on 2026-12-25: per claim,
   and not once.** The client is written when the file's contracts are
   stated against the model. It takes its input from outside the
   program, a value at a time, so that its statement covers every
   input up to a stated size.
   [spikes/inputclient](spikes/inputclient/README.md) is such a client
   for `adler32_z`.
4. **Repository layout and CI.** The layout under
   [What is in the repository](#what-is-in-the-repository) is in use.
   **Declared final by the owner on 2026-12-25,** with no more spikes
   taken out of the weekly run for now. One had left it that day,
   `spikes/inflateclient`. Of the 29 still built, 13 are read by no
   other spike, and they are about a fifth of the time the spikes
   take; the costly ones are read by the clients built on them. A
   spike that is not built is checked nowhere. They are to leave when
   proofs against the streaming model take their place. Continuous
   integration is
   `.github/workflows/mainline.yml`. On every push to `main` and every
   pull request it builds the toolchain container, or takes it from a
   cache, and runs `make mainline` in it: everything but the spikes.
   Until 2026-12-24 it ran `make full`, which `full.yml` now runs once a
   week. Mutation testing is not part of it.
   `.github/workflows/mutants.yml` runs the two mutant checks once a
   week, and when started by hand.
5. **What to do about statements that copy a structure.** VST does not
   support them, and refuses a function that has one before a proof can
   start. The [spike](spikes/forwardjumps/README.md) of 2026-12-15 found
   18: seven in `inflate`, seven in `inflateBack` and four in
   `inflate_table`. Each copies an entry of a decoding table, four bytes.
   The rule for such a construct is a transformation on the Clight with a
   ledger entry, and a patch to the source as the fallback. A second
   [spike](spikes/structcopies/README.md) of the same day wrote such a
   transformation: each copy becomes loads and stores of the three
   fields. VST accepts the three functions once split, and one contract
   is proven through two split copies, for `inflate_table` on a code
   whose lengths are all zero. Two things stand against it. That it
   keeps behaviour is not proven, and no ledger entry is written. And
   the split function gets stuck where it copies a field that was never
   written, which the copy does not, so a proof must show more. The
   patch was not tried, and the latest VST refuses these copies as the
   pinned one does. This must be settled before a C proof of any of the
   three functions. It was found late and is listed late for that reason
   only. **Settled on 2026-12-22:** the owner chose the theorem, and it
   was proven that day for copies with a variable of the function on
   one side, which all eighteen are. It is ledger entry
   [T0004](ledger/T0004-structure-copies.md). That the split function
   gets stuck on a field never written stands as it was. Whether zlib
   only copies entries that were written was tested the same day, on
   638 streams, and on each it does: see
   [spikes/writtenentries](spikes/writtenentries/README.md). It is not
   proven.
6. **What to do about the two backward jumps of `inflate_fast`.** A VST
   proof cannot pass a jump, and the removal of T0001 does not apply to
   one that goes backward. A [spike](spikes/backwardjumps/README.md) of
   2026-12-15 wrote a transformation: the code at each label becomes a
   loop, a jump becomes `continue`, and a `break` in that code sets a
   flag that is tested after the loop. Its side conditions hold for
   `inflate_fast` and are checked. VST accepts the result, and one
   contract is proven for it, on a path that goes round the loop made at
   `dolen` once. No catch like that of the split was found: nothing the
   transformation adds can get stuck. That is argued and not proven,
   and no ledger entry is written. The loop made at `dodist` is not
   passed by any proof. A patch that writes the two loops in the C
   source was not tried. This must be settled before a C proof of
   `inflate_fast`.

## Spikes

Small experiments that inform the decisions above.

| Spike | State | Result |
|---|---|---|
| Contract transfer | Run. See [spikes/transfer/README.md](spikes/transfer/README.md). | A VST contract cannot be carried back to a function with a goto. A statement about executions can. The goto transformation and a toy function are kept there. |
| Termination | Run. See [spikes/termination/README.md](spikes/termination/README.md). | A cost contract can be proven for real zlib code with ticks added. The main proofs have taken this over. One experiment is kept there: a client that refills the counter. |
| One script | Run. See [spikes/onescript/README.md](spikes/onescript/README.md). | One proof script can be run against a function as it is, with ticks, with guards, and with both, where the forms differ by statements put in. Eight lemmas from three scripts, for functions of `adler32.c`, each with the statement proven by hand. Two more from a script written from the start, for `syncsearch` of `inflate.c`. `goto` was not tried. |
| Forward jumps | Run. See [spikes/forwardjumps/README.md](spikes/forwardjumps/README.md). | The removal of forward gotos was run on the real functions, with no proof. It applies to `inflateBack` as it is, and to `inflate` once its side condition is weakened. VST then refuses both, and `inflate_table`, for statements that copy a structure: 18 in all, and none elsewhere in the library. With those taken out, as a probe, VST starts on `inflate`. |
| Structure copies | Run. See [spikes/structcopies/README.md](spikes/structcopies/README.md). | A transformation that copies a structure field by field takes the 18 copies out, and VST then starts on `inflate`, `inflateBack` and `inflate_table`. One contract is proven through it, for `inflate_table` on a code whose lengths are all zero. Nothing is proven about what the transformation keeps, and it gets stuck on a field that was never written where the copy does not. |
| Backward jumps | Run. See [spikes/backwardjumps/README.md](spikes/backwardjumps/README.md). | A transformation that makes the code at a label into a loop takes the two backward jumps out of `inflate_fast`, with a flag for the breaks that the new loop would catch. VST accepts the result. One contract is proven for it, through one round of the loop made at `dolen`. On the function as it is the same script stops at the label, and then at the jump. Nothing is proven about what the transformation keeps. |
| First steps inside inflate | Run. See [spikes/inflatestep/README.md](spikes/inflatestep/README.md). | Two contracts are proven for `inflate` with its jumps removed and its structure copies split, in corners where nothing is decoded: called at its end state, and called after the last block of a raw stream. The proofs pass the `switch` of 33 cases, two places where a case runs on into the next, the loop of the function going round, and one copy of the cleanup code to its return. A contract for `inflateStateCheck` is proven on the function as it is. The contracts are a spike's and unread, and these are not the first C proofs of an inflate function that the open decisions must come before. |
| Reading input inside inflate | Run. See [spikes/needbits/README.md](spikes/needbits/README.md). | Two more contracts are proven for the same form of `inflate`, on paths through the macro `NEEDBITS`. With no input it answers `Z_BUF_ERROR`. With one byte, the header of a stored block, it reads the byte, sets the mode and answers `Z_OK`. The rule for a loop that runs once is made to cover a body that returns. No loop needed an invariant: each was unrolled. VST's tactic does not take a `switch` on a computed value, and its rule was applied by hand. Nothing is written to the output, and the byte is fixed. |
| Any header of a stored block | Run. See [spikes/headerbits/README.md](spikes/headerbits/README.md). | The contract for one byte of input is proven for all 64 bytes that are headers of a stored block, where the spike before fixed the byte at 0. Six small facts about bits take the place of computing. The inner `switch` is given its value with a proof from the precondition. The test of the last-block flag has two branches that can be taken, and both are. Still one byte and one type of block, nothing is written to the output, and the contract is not stated by the specification. |
| The header of a stored block, in the specification's words | Run. See [spikes/speclink/README.md](spikes/speclink/README.md). | The contract of the spike before is restated by definitions of the specification: the byte's bits, as `bits_of_byte` gives them, are a first bit, then `number_bits 2 0`, then a pad, and afterwards the last-block flag is that first bit. The two wordings are proven to say the same of a byte, by a check of all 256. The restated contract follows from the one already proven, by VST's rule for a weaker contract, and the function is not gone through again. It is the first statement about `inflate` that uses a definition of the specification. It joins two statements about one byte, and does not say that `inflate` decodes what the specification says a stream stands for. |
| The lengths of a stored block | Run. See [spikes/lengths/README.md](spikes/lengths/README.md). | A contract is proven for a call with five bytes: any header of a stored block, a length that is not 0, and its complement. `inflate` reads them, checks the lengths, stores the length, sets the mode to COPY and answers `Z_OK`. The loop that pulls the four bytes has an invariant, the first inside `inflate`. It is not written down: a tactic takes it from the state as it stands. The facts about the bytes in the loop are proven by cases on the four places. No data is copied, a length of 0 and a wrong complement are left out, and the contract is in its own words. |
| A stored block, copied to the output | Run. See [spikes/storedcopy/README.md](spikes/storedcopy/README.md). | A contract is proven for one call that decodes a whole stream: a raw stream that is one stored block, the last, with `flush` as `Z_FINISH`. `inflate` reads it, writes the data to the output, sets the mode to DONE and answers `Z_STREAM_END`. It is the first contract that says what `inflate` writes. The copy is a call of `memcpy`, and the result rests on a contract for `memcpy` that is assumed: nothing proves it, and the axiom check does not show it. A call that writes output and leaves before the last block is finished, or without `Z_FINISH`, goes on to `updatewindow`, which has no contract, unless it met an error. The loop of the function is unrolled five times, and the contract is in its own words. A contract that says nothing of the output is proven by the same script. |
| A whole stream, in the specification's words | Run. See [spikes/specstream/README.md](spikes/specstream/README.md). | The contract for the copy is restated with the specification's `deflate_as`: for a Deflate stream that stands for some data, whose first block is stored and is the last and whose data is not empty, `inflate` writes that data and answers `Z_STREAM_END`. It holds under any reading. It is the first statement here that joins what the specification says a stream stands for to what `inflate` writes. A fact in pure Rocq joins the two wordings in both directions, and the contract follows from the one already proven, without going through the function again. It is for one kind of stream, in one call, and it rests on the assumed contract for `memcpy` and on the two transformations, of which nothing is proven. |
| The loop of `inflate`, given an invariant | Run. See [spikes/loopinvariant/README.md](spikes/loopinvariant/README.md). | The contract for the copy is proven again, by an invariant for the loop of the function in place of unrolling it. On that path the loop comes back to its head at five places, and the invariant says the state is that of one of them: ten things differ from place to place, each given by cases, and the temporaries of the cases are left out. The body is proven once, by cases on the place. It went through at the first trial and takes about five minutes against six and a half. Nothing new is proven about `inflate`. The invariant is for this one path: it does not relate the state to a place in a stream, and the five places are a chain. |
| A stream of several stored blocks | Run. See [spikes/storedblocks/README.md](spikes/storedblocks/README.md). | A contract is proven for one call that decodes a raw stream of any number of stored blocks, each not empty, with `flush` as `Z_FINISH`: `inflate` writes the data of all the blocks, in order, and answers `Z_STREAM_END`. The loop of the function goes round a number of times that depends on the stream, and its invariant says the stream is split around one block, with the blocks before it done. One case goes back: after a block that is not the last, the next header is read and the loop is at the lengths again. A byte is read at a place that is not fixed, and each array is split in three for the copy. The contract is in its own words, a list of blocks, and nothing relates it to the specification. It rests on the assumed contract for `memcpy` and on the two transformations, of which nothing is proven. |
| A stream of stored blocks, in the specification's words | Run. See [spikes/specblocks/README.md](spikes/specblocks/README.md). | The contract for several stored blocks is restated with the specification's `deflate`: for a Deflate stream that stands for some data, under the reading of RFC 1951 or under zlib's, and that is the bytes of a list of stored blocks, `inflate` writes that data and answers `Z_STREAM_END`. A fact along the list shows that the bytes of such a list are a Deflate stream, under any reading, and stand for the data of the blocks; that they stand for nothing else is by the record's uniqueness theorems, used here for the first time in a contract about `inflate`. The contract follows from the one already proven. That the stream is one of stored blocks is still said by the contract's own list, since the specification has no word for it, and only one direction is shown. It rests on the assumed contract for `memcpy` and on the two transformations, of which nothing is proven. |
| A stored block whose lengths do not agree | Run. See [spikes/badlengths/README.md](spikes/badlengths/README.md). | A contract is proven for a call that `inflate` rejects: the header of a stored block, last or not, and four bytes whose two numbers do not add up to 65535. `inflate` reads the five bytes, stores a pointer to the program's message, sets the mode to BAD and answers `Z_DATA_ERROR`, for any `flush`. It is the first error path gone through, and the first contract that names a global of the program. A fact in pure Rocq shows that such bytes are no Deflate stream of the specification, under any reading, whatever follows them, and one contract says both. It is one error and one kind of bytes: it does not say that `inflate` rejects all that the specification rejects. It rests on the two transformations, of which nothing is proven, and not on the assumed contract for `memcpy`. |
| The proof of `inflate`, checked in pieces | Run. See [spikes/pieces/README.md](spikes/pieces/README.md). | Question 1 of Milestone 3. The cases of the `switch` of `inflate` and its cleanup code are taken out of the function by Rocq, and a lemma is proven for each of nine cases and for the cleanup code, each checked alone. The contract for several stored blocks is proven again from them, by a check of 69 seconds and 1.6 GB, against 445 seconds and 9.7 GB as one proof. No check holds more than 2.4 GB. A second contract, for lengths that do not agree, is proven from the same pieces and one new lemma, and the largest check stays the same. A proof that joins the pieces grows with the places of the loop it joins, unless each place is a lemma too: then five places hold 5 MB more than one. The error path was added as a second contract, not into the first proof. Nine easy cases of 33 are done. The largest case, which reads the code lengths and has almost three times the statements of the largest of the nine, is entered on two paths: a lemma for each is checked in under a minute and holds 1.1 GB and 1.5 GB. They are used in no contract, and what a proof of the whole of that case holds is not known. It rests on the assumed contract for `memcpy` and on two transformations. Nothing was proven of either then. The removal of jumps was proven on 2026-12-21, and the split of structure copies on 2026-12-22, under a premise about memory. |
| The removal of forward jumps, proven | Run. See [spikes/jumpsproven/README.md](spikes/jumpsproven/README.md). | Part one of question 3 of Milestone 3. The theorem is in `proofs/lib` and is ledger entry T0001: if a program with the jumps of some functions removed never goes wrong, the program as written never goes wrong, and whatever it does the other does. Here a small program of ours, two of whose functions leave a loop by a jump, is verified in VST without its jumps, and is shown by the theorem never to go wrong as clightgen translates it. The removal that is proven computes, for `inflate` and `inflateBack`, the functions the earlier spikes use. It checks two things more than the earlier removal, which the proof needed. Ten wrong versions of the removal were tried against the proof: nine fail, and one passes, which shows one check to be stricter than it need be. No program with `inflate` in it has been taken through the theorem, backward jumps are not covered, and the owner has not read the statement. |
| A call of a function from outside, and an assumed contract | Run. See [spikes/outsidecall/README.md](spikes/outsidecall/README.md). | Done before part two of question 3 of Milestone 3, as the least clear step of part three. `inflate` calls `memcpy`, and every contract proven for it takes one for `memcpy` as given. A program verified as the client of `adler32.c` was, with VST's empty specification of outside functions, reaches no call of an outside function: that is proven, so that way cannot carry such a contract. VST makes a specification of outside functions from contracts. A small program of ours that calls `memcpy` is verified against it, and a second theorem beside `proofs/lib/Soundness.v` takes it to the statement that it never goes wrong, under a hypothesis that the outside functions meet their contracts. The hypothesis is in VST's words, about VST's model of memory, and is not a claim about bytes: that would take a proof that was not tried. A function no path reaches is given a contract with a false precondition, proven without a step in its body. No contract of `inflate` is carried, the hypothesis is asked of every outside function and not of `memcpy` alone, and that any `memcpy` meets it is not shown. |
| The split of a structure copy, and a copy that overlaps | Run. See [spikes/splitoverlap/README.md](spikes/splitoverlap/README.md). | The first step of part two of question 3 of Milestone 3. The theorem that part asks for, that the split keeps behaviour where the split function does not get stuck, is not true as stated. In CompCert's semantics a copy of a structure has a step only if source and destination are in different blocks, at the same place, or apart, and the split has steps whatever the overlap. From one state, with the destination two bytes after the source, the copy is proven to have no step and its split to run to the end. CompCert's interpreter calls the same copy undefined in a whole program and runs its split. All eighteen copies of zlib have a variable of the function on one side, whole, and its block is four bytes: where the split's loads have values, the other side is then in another block or at the same place. That is proven for one memory. That a variable's block keeps to its own bytes while the function runs was not proven there, nor the theorem: both were later the same day. A second example, of fields that wrap round the end of the address space, was added then. Whether zlib only copies entries that were written is not looked at. |
| The split of structure copies, proven | Run. See [spikes/copiesproven/README.md](spikes/copiesproven/README.md). | Part two of question 3 of Milestone 3, but for one half. The theorem is in `proofs/lib` and is ledger entry T0004: if a program with the copies of some functions split never goes wrong, and every memory it reaches is within the reach of a pointer, the program as written never goes wrong, and whatever it does the other does. It is for copies with a variable of the function on one side, which all eighteen of zlib's are. The premise about memory was not foreseen: the address of a field wraps round at 2^64 and a copy of the whole does not, and without the premise the theorem is false. It can be had from a computed check and a new hypothesis about outside functions, which the owner has not accepted. Here a small program of ours with the three kinds of copy zlib has is verified in VST with its copies split, and shown by the theorem never to go wrong as written. The split that is proven computes, for `inflate`, `inflateBack` and `inflate_table`, the functions the earlier spikes use, and both transformations apply in turn to the whole of `inflate.c`. Nineteen wrong versions fail. No program with `inflate` in it has been taken through the theorem, whether zlib only copies entries that were written is not looked at here, and the owner has not read the statement. |
| Whether zlib copies only table entries that were written | Run. See [spikes/writtenentries/README.md](spikes/writtenentries/README.md). | The other half of part two of question 3 of Milestone 3. A test and not a proof, and nothing in it is Rocq. The decoder, with each of its eighteen copies of a table entry written field by field as the split writes it, is run in CompCert's interpreter, which stops where a value never written is stored. On 31 valid streams and 607 damaged ones, each decoded by `inflate` and by `inflateBack`, fed whole and a byte at a time, it did not stop, and every result was that of the same program built by gcc. `inflateInit2_` sets the whole state of `inflate` to zero, so `inflate` cannot copy a field never written whatever `inflate_table` wrote; `inflateBackInit_` does not, and there the entries copied must be ones `inflate_table` wrote. With the tables of `inflate` made undefined again after init, the same streams pass. Of six damaged decoders five are caught, and the sixth leaves nothing unwritten. `make full` repeats the stricter run on 31 valid streams and 207 damaged. No finding came. That zlib copies only entries that were written is proven for no input. |
| A client of `inflate`, carried to executions | Run, and kept: from 2026-12-25 it is no longer built by `make full`, by the owner's decision. See [spikes/inflateclient/README.md](spikes/inflateclient/README.md). | A first pass at part three of question 3 of Milestone 3, with a client and a contract the owner has not chosen or read. `client.c` is `inflate.c` with a `main` after it that makes a stream and a state by hand and calls `inflate` once on one stored block of two bytes. Its `inflate` is, term for term, the function clightgen gives for `inflate.c`, and the removal of jumps and the split of copies turn it into the function the stored-block contract is proven for: both computed. The whole program so transformed is verified in VST: `inflate` by the proof of `spikes/pieces` as it is, `main` by a new proof, and the other nineteen functions of `inflate.c` by a contract that can never be used, so that VST's statement says the program never calls them. From there the theorem of `spikes/outsidecall` and the two theorems of `proofs/lib` give `client_never_goes_wrong`: the program as written never goes wrong, under the two hypotheses about external calls, the hypothesis that outside functions meet their contracts, which is where `memcpy` is assumed, and the hypothesis that no outside function makes a block larger than a pointer can reach. VST did not end in 50 minutes on a variable of the 7176 bytes of zlib's state, so the state is held as its bytes with nine fields carved out. Eight wrong versions of the client fail. The statement is that the program does not get stuck: what `inflate` wrote is not in it. One client, one stream, the state made by hand, one file and not a linked program. |
| A client that lets zlib make its state, carried to executions | Run. See [spikes/initclient/README.md](spikes/initclient/README.md). | The reading before part three of question 3 of Milestone 3, which the owner decided on 2026-12-20 would come first. When the owner read it nothing was proven. `client.c` is `inflate.c` with a `main` after it that leaves the stream's memory functions null, calls `inflateInit2` for a raw stream, `inflate` on one stored block of two bytes, and `inflateEnd`. The drafts are contracts for `inflateInit2_`, the three reset functions it calls, `inflate` and `inflateEnd`, to be proven, and for `memset`, `zcalloc` and `zcfree`, to be assumed as the one for `memcpy` is. The contract for `inflate` is the proven one of `spikes/storedblocks` made wider in two ways, since that one asks for a mode that zlib's init does not leave and for one share over the stream and the state; so the proof of `inflate` has to be made again. Rocq checks that each statement is well formed, and computes that the client's `inflate` is zlib's and that the two transformations apply. The owner was given the drafts with a reading guide on 2026-12-22 and said they stand. Since then the init side is proven against the contracts as the owner read them: that a block of 7176 bytes is the 37 fields of the state and three gaps; `inflateStateCheck` with two shares; the three reset functions; and `inflateInit2_` for both outcomes, a state or no memory. Eight wrong versions of the contracts fail. Then the rest: `inflate` from `HEAD` or `TYPE` with two shares, from thirteen pieces copied from `spikes/pieces` and two new lemmas; `inflateEnd`; `main`; the whole program in VST; and `client_never_goes_wrong`, that the client as clightgen gives it never goes wrong, for any token, under four hypotheses. Nine more wrong versions fail. The statement says the program does not get stuck and no more, and four contracts of outside functions are assumed in it. The owner has not seen it proven. |
| Memory from an outside function, and whether its contract can be met | Run. See [spikes/outsidealloc/README.md](spikes/outsidealloc/README.md). | Done before any proof of part three of question 3 of Milestone 3, because its answer could have changed the drafted contracts. `alloc.c` gets a block through a function pointer in a structure from `zcalloc`, sets it to zero with `memset`, and gives it back to `zcfree`; all three are outside functions with the contracts drafted in `spikes/initclient`, word for word. `main` is proven, the whole program is verified in VST for any token, and `alloc_program_never_goes_wrong` says it never goes wrong under the three hypotheses of `spikes/outsidecall`. Then a model: `zcalloc` answers null or makes a block as CompCert's `Mem.alloc` does, `zcfree` frees it as `Mem.free` does, and the token is what is left of the block's share. `model_zcalloc_meets` and `model_zcfree_meets` say the model meets the two contracts in the way the hypothesis asks, by a proof in the lowest layer of VST. Four wrong versions of the model fail. So the hypothesis is not about nothing for these two functions. It is a model and not the C library, nothing is shown for `memset` or `memcpy`, and the hypothesis itself stays a hypothesis. The spike also corrects the record: the hypothesis does not ask that an outside call changes no permission. |
| The client's outside functions, assumed of bytes alone | Run. See [spikes/outsidebytes/README.md](spikes/outsidebytes/README.md). | Done in the night of 2026-12-22 to 23 while the owner was away, and not put to the owner beforehand. The client of `spikes/initclient` never goes wrong under a hypothesis in VST's words that `memcpy`, `memset`, `zcalloc` and `zcfree` meet their contracts. Here that hypothesis follows from four in CompCert's words, one for each function: CompCert's relation for the function does what a model does with the bytes of memory. `client_never_goes_wrong_bytes` is the client's statement with them. The model of `memcpy` loads and stores bytes where the ranges do not overlap, the model of `memset` stores a byte, and the model of `zcalloc` and `zcfree` is CompCert's own `malloc` and `free`, which keep the size of a block in the eight bytes before it: the model of `spikes/outsidealloc` could not be said of bytes. Each model meets its contract in any program. For each there is a relation with all ten properties that CompCert assumes of an outside function that does what the model does, and one choice of what all outside functions do meets every hypothesis about them, so the hypotheses do not ask the impossible. Then the reach hypothesis: a program with no builtin statement calls only functions it declares, and `verified_within_reach` shows, for such a program that VST has verified, that memory stays within a pointer's reach if the builtins it declares keep it there and the outside calls whose precondition holds do, by walking the steps as `proofs/lib/Reach.v` does with VST's safety beside it. For this client the second follows from the four models, so `client_never_goes_wrong_from_bytes` asks reach only of thirty-six builtins by name, none of them one of the four functions. The older hypothesis that an inline call has one result is found to say more than was seen: CompCert gives a builtin of a name it does not know the relation of the outside function of that name, so it says of every outside function that a call has one result (`inline_det_iff`), which is not so of a function whose answer depends on the outside world. For this client it is cut down the same way, to the thirty-six builtins (`verified_program_never_goes_wrong_declared`); the older statements and the claim for `adler32.c` keep it. VST's own hypothesis about external calls stays: what can be proven of what it asks of an outside function is so of the four relations (`four_more_permission_same`), and there is nothing to prove the rest from, which compares two outputs of an axiom of VST's. The two results of the claim for `adler32.c` that are about its program are proven again with one result asked only of the thirty-six builtins (`AdlerDeclared.v`), and the claim is not changed. A first form of this part, which asked reach "of a builtin CompCert does not know", was the old hypothesis in other words; it was caught before it was committed. Four lemmas read the models back. Twenty-two wrong versions fail. The four are still hypotheses: nothing shows that the C library does what the models do. The hypothesis in VST's words, which the owner decided to keep, is as it was. |
| What a program hands to an outside function, in CompCert's words | Run. See [spikes/outsidereport/README.md](spikes/outsidereport/README.md). | Done in the night of 2026-12-22 to 23 while the owner was away, and not put to the owner beforehand. About a small program of ours, not zlib's client. The statements about executions for a client of zlib say that the program does not go wrong and no more, and VST's theorem for a whole program cannot carry what `main` returns. It does carry the precondition of every call of an outside function. `report.c` is the program of `spikes/outsidealloc` with one call more: it hands its block of sixteen zero bytes to `report`, an outside function whose contract says what it is handed. `reported_bytes` says that in every execution, at every call of `report`, the first argument is a pointer and CompCert's memory holds sixteen zero bytes there, under the hypothesis that the outside functions meet their contracts. `seen_in_behaviours` says the same of what is seen from outside: in every behaviour of the program, every event that names `report` carries sixteen zero bytes, under more hypotheses: that `report` puts the bytes it is handed in an event, and that the three other outside functions, and the builtins the program declares, emit no event of that name. Two hypotheses of earlier forms asked the impossible and were put right before anything was committed; that the first could not hold together with what `report` emits is itself proven. The hypothesis about `report`'s event holds of a function with all ten properties CompCert assumes. That all the hypotheses hold together is not shown. Eight wrong versions fail. Neither theorem says that `report` is called. A client of zlib that did the same needs a new client and contract, which are for the owner to read first. |
| A client of zlib over an allocator that is part of the program | Run. See [spikes/poolclient/README.md](spikes/poolclient/README.md). | Built on 2026-12-24 by nine decisions of the owner's of that day, which adopt a collaborator's review of a draft. The client of `spikes/initclient` never goes wrong if `zcalloc` and `zcfree` meet assumed contracts, and a review found that nothing ties their token to a live block. Here nothing is assumed of an allocator. `client.c` is zlib's `inflate.c` and `zutil.c` as zlib ships them, a pool of ours, and a `main`; the program defines `malloc` and `free` itself as calls of the pool, so zlib's own `zcalloc` and `zcfree` are in the program and proven. `main` inflates one stored block and hands the answer, the output and its length to `report`, an outside function, or the answer and a length of 0 if `inflateInit2` cannot get memory. An interface for allocators says what a caller may know of one; the pool is proven to meet it, and `inflateInit2_`, `inflateEnd`, `zcalloc` and `zcfree` are proven for any allocator of it. The whole program is verified in VST with no hypothesis. `client_declared` says the client as clightgen gives it never goes wrong, with `memcpy`, `memset` and `report` assumed of bytes alone, the thirty-six builtins assumed to have one result and to keep memory within reach, and VST's own hypothesis. `client_reports_the_output` says that at every call of `report` the answer is 1, CompCert's memory holds the bytes 72 and 105, and the pool's count of blocks out holds 0. With a pool too small for zlib's state the same proofs give the answer -4 and no bytes; that, a larger pool, and a wrong client that does not call `inflateEnd` are built by hand and not by `make full`. The program is not ISO C: it defines names the standard keeps for the library, and reads the pool's cells through types other than their own. Not shown: that `report` is called, that nothing is left allocated when the program ends, anything of a caller's own allocator with an `opaque`, or anything of zlib over the C library's allocator. |
| A client that takes its input from outside the program | Run. See [spikes/inputclient/README.md](spikes/inputclient/README.md). | Tried outside the tree in the night of 2026-12-24 to 25 while the owner was away, and brought in on 2026-12-25 by the owner's decision. About a small program of ours that calls `adler32_z`. It reads up to 4096 bytes from an outside function, a byte a call, and every behavior of it is a run that returns, in at most 3,014,377 steps, with no tick in the program. What is assumed of the outside function is about the bytes of memory, and a relation with CompCert's ten properties that reads meets it. One call of an outside function can bring in one value and no more, which is proven, and is why the client reads a byte a call. The bound is for the room and not for what was read. Two of its three hypotheses have no witness. The owner has not read the client or its contract. |
| What a caller of `inflate` may rely on, as drafts in Rocq | Run. See [spikes/streamobligations/README.md](spikes/streamobligations/README.md). | Written on 2026-12-25 as step 2 of Milestone 4, and kept as a spike by the owner's decision of that day. No VST, and nothing about zlib's C. Three files are drafts of text to be trusted, and none is accepted: the obligations of a caller of `inflate`, call by call and over the life of a stream; a second, stronger relation for `uncompress2`; and `uncompress2` as calls of `inflate`. A collaborator's review proved that the first text let five kinds of wrong decoder through, and the text was revised. A second review, on 2026-12-26, found two more gaps, and both are closed: one by a new obligation, 20, about part of a header in hand, and the other by obligation 21 and a clause of the second relation, on the owner's decision of that day, that a whole wrong check with room for the data is bad data. A third review, the same day, answered the questions left open, and the owner took its answers: a check that is cut short, with room for the data, is waited for, which is obligation 22 and a clause of the second relation; and a plain header is taken even when there is no room, which is obligation 23. A fourth review, that night, found that a wider rule the assistant had tried let two more wrong runs by, both with room for nothing, and gave a stronger one, which the owner took to be tried here: a call that goes on with input left has settled the next byte of the data, which is obligation 24. On the same decision the second relation has a clause for a source too short to hold a header and more. A fifth review, on 2026-12-27, of the night's branches, kept 24 and that clause as they stand and asked for one more clause of the second relation, which is in: "buffer error" is said only where every stream that begins with the bytes used has more data than the room. It also found a run that still meets the draft, in which all of a body is taken with no room, and that run is kept. From the obligations alone, a caller's loop over a stream of `N` bytes with `M` bytes of data makes at most `N + M + 1` calls and ends with exactly the data, and the loop of `uncompr.c` meets the second relation. It is also proven from the obligations that a header that names a dictionary is answered `Z_NEED_DICT` at its sixth byte however it is cut, and, by the collaborator, what `uncompress2` answers with less room than the data, and of a short source. Twenty-six runs of pristine zlib, written out by a program, are proven to meet the obligations, with the lives of their streams; two of them rest on facts about every stream that begins with given bytes, which the short-read spike proves. Twenty-four runs that are wrong on purpose are proven to fail, the first review's five, three of the second's, one of the third's and two of the fourth's among them. Every rule that is not the manual's own words is run as a check against pristine zlib, built here with the address and undefined-behaviour checkers: 9,693,075 checks on the inputs of the differential test, none broken. A sixth review, on 2026-12-28, found that nothing makes a call write the data of blocks it has used, with room for it, and gave two rules, of whole blocks and of a stored block so far; the owner took them, and they are a draft in a file beside the text, with the review's run proven refused. On the same decision obligation 13, output that waits, is of `Z_FINISH` too. In the night of 2026-12-28 the rule of whole blocks was found false of zlib after a header that asks for a dictionary, and corrected; a run of zlib that shows it is kept. The same night two runs of bad Deflate data were written out that the text lets by, as the owner's decisions of 2026-12-25 have it: a decoder that never reports the bad data, and one that writes bytes of its own after it; the owner has not seen the runs. A run of zlib is kept that goes on after four bytes that no stream begins with, which is proven, so no rule that a call that goes on has used the beginning of a stream can be true of zlib. 178 results are audited and rest on no axiom. By the owner's decisions on the seventh review, of 2026-12-29, the two rules, with the correction, and a third, obligation 27 for a first block of the reserved type, are part of what a run must meet, as `obliged`. On the eighth review, of 2026-12-30: the life of a stream with every obligation is `lives_obliged`, where `lives` says the first rules only; and the bound of 1,032 bytes written for each byte used is shown not to follow from the obligations, by one call made by hand that refuses four bytes and writes 4,129. The newest clause of the second relation has not been reviewed as it stands here, 24 and that clause are on test by stand-ins only, the owner has not read the text, and the bound is proven of the function and not of zlib's C. |
| Two calls of `inflate`, and the state between them | Run. See [spikes/twocalls/README.md](spikes/twocalls/README.md). | Step 3 of Milestone 4, run on 2026-12-26 while the owner was away, reviewed by the collaborator the same day and changed on the review. Every proof about `inflate` before it is of one call. One predicate, `between`, says what zlib's state holds between two calls as a function of the bytes read so far, for the first five bytes of a stored block: the header byte, the length and its complement. One contract for `inflate` serves every call: it asks for `between` of the bytes read, and gives `between` of those and the bytes just given, with every byte given counted as used. Two callers written in C are proven against it. One calls `inflate` twice, from two input buffers and with two rooms for output, and writes over the first input buffer between the calls; the other calls it once for each byte, through one buffer of one byte. So the state is carried by zlib and is not rebuilt from the input, and however the five bytes are cut the end is the same. The second room for output was added on the review, which found that both calls had the same one; with nothing written in this slice it shows only that the state keeps nothing of the first. Seventeen wrong versions of the callers, the state and the contract each fail at a named place. A program runs pristine zlib on all sixteen ways of cutting the five bytes and compares its fields with `between` after each call: 92,160 calls, none differs. 27 results are audited: the three proofs of contracts and one rule they use rest on the six allowed axioms, the other 23 on none. No call writes output, so the window is not reached. `Z_FINISH`, a length of 0, a length that does not agree with its complement and a call given no byte are left out. `between` is not tied to a model or to the obligations, and does not say every field of zlib's state. It holds 7.5 GB and adds about eleven minutes to the full check. The predicate and the contract are the assistant's; the collaborator has read them, and the owner has not. |
| The tables of `inflate_table`: a model, what a lookup in it gives, and the room it needs | Run. See [spikes/tables/README.md](spikes/tables/README.md). | An exploration for question 4 of Milestone 3, done in scratch from 2026-12-28 while the owner was away, and put on the branch `tables-of-codes` on 2026-12-30. The owner's decision of 2026-12-29 is that the tables become a spike of their own, with the room proven first. No VST, nothing proven of zlib's C, and no text to be trusted. The collaborator's eighth review, of 2026-12-30, rebuilt the proofs, found the argument for the room convincing, and found that the test could pass with every result taken out of its decode rows; the test is corrected, and the review's three small proofs are taken in. The owner has read none of it. A model in Rocq follows `inftrees.c`. Proven of the model, for lengths up to 15: a lookup in the table of a complete code gives exactly what the specification's reader reads; every answer of the model is accounted for; and with the numbers of symbols and the roots that `inflate` passes, 852 and 592 entries are enough, by a search of the spike's own that is proven to cover every complete code and is run inside Rocq. zlib's `enough.c` is not used. On test the model gives pristine zlib's table on each of 21,018 lists, and on 105,018 in the longer run, with zlib built with the address and undefined-behaviour checkers; 26 wrong versions are told from zlib, 8 answers made wrong are refused, and 22 answers spoiled, with a row missing, twice, cut short or relabelled, are refused as no answers. A table the model returns is proven to fit the room, and two together the 1,444 entries of zlib's area. 62 wrong versions of the proofs fail, each in a named proof. 79 results are audited and rest on no axiom. That `inflate_table` builds the model's table, the third part of the question, is taken up in the next row; in this spike nothing ties zlib's C to the model but the test. |
| `inflate_table`, proven of zlib's C against the model of the tables | Run. See [spikes/tableproven/README.md](spikes/tableproven/README.md). | The third part of question 4 of Milestone 3, done in scratch in the night of 2026-12-30 while the owner was away, and put on the branch `inflate-table-proven` on 2026-12-31. The contract is the assistant's, and nothing here is text to be trusted. **The collaborator reviewed the branch on 2027-01-01,** rebuilt both spikes, read the contract and found no flaw in the results; the owner has not read the contract or accepted it. The review asked for a stricter audit, for the three results to be told apart, and for the size of a table built to be said by the contract; all three are done. **There are three results, of three kinds.** **First, in VST, of zlib's `inflate_table` with its four structure copies split,** for the code of the code lengths and for literal and length codes, with no other function's contract: it returns 0 with the model's table written, `*table` moved on, `*bits` set to the model's root, and the table no longer than the room given; -1 with the table, the pointer and the root as they were where the model refuses; and 1, with the pointer and the root as they were and the table's contents not said, where the table would pass the builder's fixed limit of 852 or 592 entries. The work area's contents are not said in any case. The model is that of `spikes/tables`. The caller gives the room, and lemmas show where it is had: 852 and 592 by zlib's own check, and 128 for the code of the code lengths at a root of 7; for a table that is built the room is exactly that the table fits. **Distance codes are not proven of zlib's function.** Its `switch` ends in a case that runs off the end with no `break`, and VST's rule for a `switch` gives no way out of such a case. **Second, in VST, of that function with a `break` added there,** the same proof text goes through for all three kinds. That function is not zlib's; it is computed to be what the transformation of the next row makes of zlib's. **Third, of one whole program as written:** `inftrees.c` as zlib compiles it, in one file with a `main` of ours that asks once for a distance table. Under three hypotheses about outside calls, two of `proofs/lib/Soundness.v` and one of `proofs/lib/Reach.v`, every behaviour of it is one that does not go wrong and is a behaviour of the program VST verified: `client_never_goes_wrong`, `client_behaves_as_ended`. It is verified with its copies split and its `switch` ended, and carried back by the theorem of the next row and by T0004; its `main` gives every premise of the contract. That statement does not say the client ends or what it returns, and is no proof in VST of zlib's function as written for distances. After a call that built a table, every entry a decoder reads is in the contract's memory as the model has it; no caller's loads are proven. The collaborator recommends taking the transformation and leaving zlib unchanged; whether to is for the owner. All 176 results are audited: 172 are held to the six allowed axioms, every proof in VST among them, with 148 on no axiom; the 4 about the client's executions may also rest on the five allowed to such results. 34 wrong versions of the contract, the `switch`, the room, the constant tables, the client and what is read back each stop a named proof. No caller in zlib is proven to keep the contract; the client is one small program, with one list of two lengths, and reads nothing back. |
| A `break` at the end of a `switch`, proven to keep a program's behaviour | Run. See [spikes/switchended/README.md](spikes/switchended/README.md). | Done in the night of 2026-12-30 while the owner was away, on the branch `inflate-table-proven`, for the `switch` of `inflate_table` that VST cannot take. The theorem's statement is the assistant's, and nothing here is text to be trusted. **The collaborator reviewed it on 2027-01-01,** rebuilt the spike and found no flaw in the proof or in the direction of the simulation; the owner has not read the theorem or accepted it. A transformation of Clight gives the last case of a `switch` a `break`, in the functions named, where that case does not already end by leaving. If the program so changed never goes wrong, then every behaviour of the program as written is a behaviour of the changed program, and the program as written never goes wrong: `switches_ended_behaviour`, `switches_ended`. That is one direction, the one that carries safety back. Under the same premise the two have the same behaviours: `same_behaviours_if_ended_safe`, which the collaborator proved. The proof has the shape of the two transformations in `proofs/lib`. It makes, from zlib's `inflate_table` with its copies split, the function that the row above proves for every kind of code. **In 9 of zlib's 12 `switch`es the last case does not end by leaving,** by a count of the text over all fifteen translated files; `inflate`, `inflateBack` and `inflate_table` have one each. The count does not say a run reaches the end of any: the four of `zlibCompileFlags` cannot be reached on this target. A small whole program of ours, with a `switch` of that shape, is verified in VST with the `switch` ended and carried by the theorem to the program as written: `written_never_goes_wrong`. All 58 results are audited: 48 are held to the six allowed axioms, with 41 on no axiom; the 10 about executions may also rest on the five allowed to such results. 10 wrong versions each stop a named proof. It is in a spike, not in `proofs/lib`, and has no ledger entry. A second whole program is taken through it in the row above, with `inflate_table` in it; none with `inflate`. A `switch` with no `default`, taken for a value no case names, is not helped. The collaborator recommends taking it into `proofs/lib`, with a ledger entry, after the owner has read it; whether to is for the owner. |
| A caller reads back what `inflate_table` wrote | Run. See [spikes/tableread/README.md](spikes/tableread/README.md). | Done on 2027-01-01 while the owner was away, on the branch `inflate-table-client`, which stands on `inflate-table-proven`. It is the next step the collaborator's review of that day recommended. The two clients and the contract of each `main` are the assistant's, and nothing here is text to be trusted. **The collaborator reviewed it on 2027-01-01** and found no problem with the proofs; the owner has not read the two contracts. **Two clients, each `inftrees.c` as zlib compiles it with a `main` after it.** The first asks for a distance table and reads back what was returned, the root, where the pointer stands, and both entries. The second holds one array of 1,444 entries, asks for a literal and length table at its start and a distance table where the first ended, as `inflate` does, and reads back both roots, where each table ends, a link in the first table, the two entries the link leads to, and both distance entries. Each `main` returns the number of the first check that fails, and 0 if none does. **In VST each `main` is proven to return 0,** from the postcondition of the call and the model's answer by computation. The second call's room is by the collaborator's `enough_after_lens`. So the contract of `inflate_table` says enough for a caller to use the table, and to give a second call what the first left. **Of each client as written: it never goes wrong,** under the three hypotheses of the table spike's client. That `main` returns 0 is in VST's postcondition and is not in that statement. **Compiled and run against zlib, both return 0,** with the address and undefined-behaviour sanitizers, and each of 8 clients with a check made wrong returns that check's number. 15 wrong versions each stop the proof named, 9 of them a client that expects something that is not so. 41 results are audited: 33 on the six allowed axioms or none, and the 8 about executions, which may also rest on the five of `audit/execution-axioms.txt`. For these fixed codes the size of the first table and what is left after it come from the model by computation; the contract's inequality for the size is not used here. **Limits:** two clients with their codes fixed in their text; small tables; not `inflate`; the code lengths in two arrays and not one; the second client's first code has 11 symbols, which is not a code `inflate` can pass; no caller with codes from its input. |
| The test of step 5: one function for every window, run against zlib call by call on a numbered set | Run. See [spikes/callbycall/README.md](spikes/callbycall/README.md). | Step 5 of Milestone 4, done in the night of 2026-12-27 while the owner was away, on the branch `milestone-4-step-5`. The collaborator reviewed it on 2026-12-28, and it is merged. No VST, nothing about zlib's C, and no text to be trusted. The whole call of `spikes/wholecall` is put around the function with a window of `spikes/windows`, changing neither: one function for zlib streams and raw ones, every window from 256 bytes to 32K and the header's own, three flush values and an allocator that can refuse. Proven on no axiom: asked for 32K it is the whole call of `spikes/wholecall`, call for call, so the theorems about that are about the function tested. On test it gives what pristine zlib gives at every call of set 1: 327,566 cases, 2,784,461 calls, of 4,209 inputs, compared in the return value, the bytes used and written, the bytes asked of the allocator, `total_in`, `total_out`, `adler`, the data and what `inflateEnd` gives back. `data_type` and `msg` are recorded and are the same in two builds of zlib. A difference planted in each of the nine fields is reported and nothing else; 13 wrong versions of the function are each told from zlib; 11 wrong versions of the proofs fail, each in a named proof. Given each of the 2,988 fixed inputs whole, both of no bytes among them, the function takes 10.7 seconds, timed once; the inputs made for the set are not timed. "The same place" of the design was tried against zlib, and by the owner's decision of 2026-12-28 is kept as that trial and asked for as no theorem: as worded, the later calls differ at 594 of 93,736 groups of runs, all where one run was refused and another passed over a copy from too far back for want of room; with a refused run a place of its own, at none. Since 2026-12-30 the window settings zlib takes are a predicate in Rocq, and with a setting that is taken the function's window is proven to be one zlib makes. 26 results are audited and rest on no axiom. No dictionary is set, and `inflateInit2` is always granted its state. |
| A dictionary: the whole call with `inflateSetDictionary`, and the rules for it tried against zlib | Run. See [spikes/dictionary/README.md](spikes/dictionary/README.md). | An exploration for step 7 of Milestone 4, run on 2026-12-27 while the owner was away, on the branch `milestone-4-dictionary`. The collaborator reviewed it on 2026-12-27 and held it for corrections to its two trials and to what it says the function leaves out. Those are made. No VST, nothing about zlib's C, and no trusted text. The rules for `inflateSetDictionary`, read from the manual and from `inflate.c`, are checked against pristine zlib built with the checkers: each held in 5,132 scripts of calls, 3,125,566 calls, at every window from 256 bytes to 32K, and four rules made wrong each break the check. The whole call of `spikes/wholecall` is written again over a state that can hold a dictionary. On test it gives what zlib gives at every call compared of 7,639 scripts, 428,397 calls, with dictionaries right and wrong, given once and twice and at any time, and with memory refused; thirteen wrong versions of it are each told from zlib. 124 scripts are compared only up to a call where it answers nothing: a raw stream that is still live, given a dictionary while a byte or a copy waits for room or a copy from too far back waits. Proven on no axiom: with no dictionary set it is the whole call, call for call, so every such run meets the draft obligations and the bound of 1,032; each rule that holds by the function's text; when the function for the data, started with a dictionary before it, says the stream has ended, the bytes taken are a series of blocks with the dictionary before them by the trusted relation, giving the data written after it; and of the whole call's answers, with every request for memory granted, the bytes used from the start are a header that names the dictionary, its identifier, that data, and the Adler-32 of the data alone, and the data is what the calls after the dictionary wrote. Added in the night to 2026-12-28 on the branch `milestone-4-step-7`, seen by no review: a dictionary is proven to be stored blocks to the function, and from that, of the whole call's answers after a dictionary, what is written begins the data, a refusal is only of bytes that begin no stream, and a whole stream given with room comes to its end; and a first draft of the obligations for a dictionary, for a zlib stream, which the function is proven to meet. The assistant then found five kinds of wrong decoder that met the draft, made it stronger with rules that each held of zlib in 13,314 scripts, 401,829 calls, and proved that the function meets the stronger draft. A draft for a raw stream given one dictionary before the first call followed, its rules held of zlib in 27,756 scripts, 759,915 calls, and the function is proven to meet it. The counters were then added to both drafts; and a reader started by the assistant, with no part in the drafts, found wrong decoders that met them, for want of three rules of what is always done, which were added. Each rule held of zlib in 50,350 scripts, 1,374,401 calls, and the function is proven to meet both drafts as they stand. A draft for the life of a stream with a dictionary followed: `inflateEnd` gives back the window whichever function asked for it. It held of zlib in 164,228 scripts and the function is proven to meet it. What a call leaves unread, obligation 24, was then added to both drafts and proven of the function. A run that keeps data back in the middle of a stream, with room, is proven to meet both drafts and the obligations without a dictionary. The collaborator reviewed the spike on 2026-12-28, and the owner took its recommendations: two rules for data that must have been written refuse that run, and are drafts here and in the obligations spike, held of zlib at 841,669 and 705,212 checks. The function is proven to meet them, with a dictionary and without, since the night of 2026-12-28, on a branch that no review has seen. On the same review the window is granted once at most in the life of a stream, a raw stream keeps its bounds, counters and memory after a later dictionary, output that waits is written with `Z_FINISH` too, and the trials, which had passed six answers made wrong, now refuse those and five more at every build. A caller's loop with a dictionary is proven to end since the early hours of 2026-12-29, on the same branch: for a stream from the two drafts alone, in `N + M + 1` calls with exactly the data, and of the function for any input; the loop held of zlib in 564 loops, 164,386 calls. 120 wrong versions of the proofs fail, each in a named proof. 462 results are audited. From 2026-12-30 obligation 27 is said after a dictionary, as a third part of each draft: a first block of the reserved type is refused at once. It held on zlib in 47,988 scripts, half of them with two calls that give no input between the dictionary and the data, and is proven of the function. The collaborator's eighth review, of that day, kept it and found two faults in its trial, which are corrected: the rule made wrong about memory could be met by no answer, and a row cut short was taken. From the same review, a life with every rule of the drafts is `dlives_obliged` and `rlives_obliged`, proven of the function. The function is of the 32K window. The two relations for a stream with a dictionary are drafts. |
| The whole call: the function of step 4 with the flush value, the window's memory and zlib's counters | Run. See [spikes/wholecall/README.md](spikes/wholecall/README.md). | An exploration for steps 4 and 6 of Milestone 4, run on 2026-12-27 while the owner was away, on the branch `milestone-4-whole-call`. The collaborator reviewed it on 2026-12-27 and held it for one correction, the order in which memory is given back. That is corrected, with the trial changed to tell it. No VST, nothing about zlib's C, and no text to be trusted. The function of `spikes/shortread` is given what a call of `inflate` answers besides: the return value by flush value, whether the window is asked for and what follows a refusal, `total_in`, `total_out` and `adler`. It answers in the record of `spikes/streamobligations`. On test it agrees with pristine zlib, built with the checkers, at each of 3,567,808 calls in 437,120 cases on 2,989 inputs, raw streams and zlib streams, with three flush values and a mix, and with the window granted and refused. 9 wrong versions of the function are each told from zlib. Proven on no axiom: whatever calls are made of a zlib stream, the function answers each, and the run meets the draft obligations, by `meets` of `spikes/streamobligations` unchanged: all of "what is never done" and all of "what is always done". Also proven, for a zlib stream: no more than 1,032 bytes are written for each byte used, the draft's `expands_within`; a caller's loop as a program over the function never fails inside, stops within `1033 × n + 1` calls on any input of `n` bytes, and on input that begins with a stream stops with `Z_STREAM_END`, the data and the stream, however the input is cut; any calls of the function, ended, are a life the draft's `lives` accepts; and `uncompress2` as a program over the function meets `uncompress2_calls`, the second relation and Milestone 2's `uncompress2_spec`. On test that program gives the result, lengths and destination bytes of zlib's `uncompress2` in each of 217,388 cases on 2,988 inputs, with zlib's allocator watched and the first or the second request refused in some, and six wrong versions of it are each told from zlib. Proven for a raw Deflate stream as well: every run meets the draft obligations and the bound of 1,032, the caller's loop stops, and the life of a stream is one the draft accepts. Proven in the night of 2026-12-28, on a branch that no review has seen: every run, of a zlib stream or a raw one, keeps back no data that the two draft rules for data that must have been written name. Since 2026-12-29 every run is proven to meet the obligations whole, with obligation 27, and zlib's 30 kept runs are checked as runs of the function; since 2026-12-30, on the eighth review, any calls of the function, ended, are a life with every obligation, `lives_obliged`, with the bound beside it. 42 wrong versions of the proofs fail, each in a named proof. 243 results are audited. One window, no dictionary set, and the allocator is one answer for a call. |
| The function of step 4 with a smaller window, run against zlib at every window | Run. See [spikes/windows/README.md](spikes/windows/README.md). | An exploration for step 4 of Milestone 4, run on 2026-12-27 while the owner was away, on the branch `milestone-4-windows`. The collaborator reviewed it on 2026-12-27 and took it as an exploration; its trial and its README were corrected on that review. No VST, nothing about zlib's C, and no text to be trusted. The function with room of `spikes/shortread` is given a window from 256 bytes to 32K. What zlib does with a copy was taken from its source and from runs: with room, a copy may reach over what the present call has written and then into the window; with no room it is looked at by the next call; a copy that the room cut is looked at again, against the window alone. So at a window smaller than a distance in the stream, whether zlib refuses depends on how the output is cut. Proven: with 32K the function is that of `spikes/shortread`, in the decided shape and with the zlib stream around it; a fast form computes the same; and with any window what the calls have written is the start of the stream's data. On test it agrees with pristine zlib at each of 324,464 calls in 61,446 cases, raw streams and zlib streams, at every window and the header's own; of 4,842 inputs each at a window, zlib brings 954 to the end in one way of calling and refuses them in another. Wrong versions of the function are told from zlib; one switch of two, turned off alone, is not told by the trial: that it changes nothing is not proven, and both switches are kept. Nine wrong versions of the proofs fail, each in a named proof. 31 results are audited and rest on no axiom. No dictionary, `Z_NO_FLUSH` only, and no allocation. |
| Taking up a short read, and a decoder run against zlib call by call | Run. See [spikes/shortread/README.md](spikes/shortread/README.md). | An exploration for step 4 of Milestone 4, run on 2026-12-26 while the owner was away, reviewed by the collaborator the same day and changed on the review. No VST, nothing about zlib's C, and no text to be trusted. The design names one risk of its own in step 4: the readers of Milestone 2 are proven to keep an "ok" and a "bad" when more bits come, and nothing is said of "short". Proven, of any decoder that reads one item at a time: it can stop at a short read, keep its bits, and read the item again when more come; and however the bits are cut into pieces of whole bytes, the end is the same. Nothing more is asked of the readers than Milestone 2 proved. Proven, for raw Deflate under both readings: the Milestone 2 readers put together an item at a time are such a decoder, and on input cut into any pieces it ends as the Milestone 2 decoder answers for the input whole. On test against pristine zlib, call by call, with room for all the output: on 38,412 ways of cutting 1,854 inputs, 439,784 calls, it differs on 282 ways, all on input that is no stream and all of two kinds, about which call refuses. With those two put in it differs on none of them. The review found a third kind, on an input the trial did not have: a code for the code lengths with no code in it, where zlib reads on a bit at a time before it refuses. It is put in, and five inputs from the review are kept in every trial. With room given call by call, a function says four more things that zlib does, and agrees with zlib on 1,091,778 calls: the same answer and bytes written at every call, and the same bytes used at every call that does not refuse. With any one of three of those things turned off it differs. Four things are proven of that function: when it says a stream has ended, the data written is the stream's; whatever it has written of a stream is the start of that stream's data; given a stream, whole or in pieces by a caller's loop that is written down, with room for at least a byte at every call, it ends the stream within as many calls as there are pieces and bytes of data; and it does not refuse the start of a stream. What each call uses, and that input which is no stream is refused, are on test only. The loop that is proven about, the caller that the trial runs and the caller of the design's obligation 14 are three different callers, so that obligation is not proven of the function. The function's state keeps whole bytes that a call did not take, which zlib leaves with the caller: a fault of the shape, recorded for step 4. After the owner's decision of 2026-12-26 the shape decided for step 4 is laid over that function: the state keeps only bits of bytes already taken, a call says how many bytes it took, and the caller keeps the rest. It is proven to lose nothing where a call does not refuse, and it agrees with zlib at each of 1,535,995 calls, 12,202 of them refusing, in the answer, the bytes written and the bytes taken; a refusing call takes the fewest bytes on which its item is refused, which is on test only. The zlib stream is put around that function in the same shape, with the header, a dictionary's identifier and the check value: it agrees with zlib at each of 1,555,519 calls on zlib streams, whole and spoiled, and on every header of two bytes; and for a stream given whole it is proven that when the first call says the stream has ended, the bytes it took and the data written are in `zlib_1_4_stream` of the trusted text. The same is proven for a stream given in pieces, with whatever bytes and room at each call; it took one fact that Milestone 2 does not state, proven in the spike: a reader that says "short" needs more bits than it was given. A refusal is proven sound: when the calls refuse, no zlib stream starts with the bytes taken. A request for a dictionary names one, by the trusted text. A zlib stream of `N` bytes with `M` bytes of data, given by a caller's loop with at least a byte and room for at least a byte at every call, comes to its end within `N + M + 1` calls, with the bytes after it left with the caller: the first half of the design's obligation 14, of a function. For any input, the design's caller makes at most as many calls as the bytes taken, and the bytes written, and one: the obligation's second half, of a function. When the calls refuse is not proven. Written out as a program the decoder is slow: six minutes and forty-four seconds on the fixed inputs given whole, where the design allows the function of step 4 a minute. Most of that is the Milestone 2 reader of a number, which measures all the bits left each time it reads; the rest is the data, kept with its newest byte last. A variant with both changed is proven to compute exactly the same, takes six seconds, and agrees with zlib on every input. The function with room is made fast the same way, proven to compute the same, and agrees with zlib on every way of cutting and of giving room. Two facts about every stream that begins with given bytes are proven with the function, for two runs of zlib in the obligations spike, which this spike reads. Fifty-seven wrong versions fail, each in a named proof. 264 results are audited and rest on no axiom. The trial is of a zlib built here with the address and undefined-behaviour checkers. Raw streams, and zlib streams with no dictionary set; the 32K window and `Z_NO_FLUSH` only; no allocation. Each build runs the trial on one input in four, and that of zlib streams on one in eight. The collaborator has read it, and the owner has not. |
