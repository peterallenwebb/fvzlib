# Milestone 1: the record, day by day

Milestone 1 took one source file of zlib, `adler32.c`, through every stage
of the method. It was decided on 2026-11-23 and closed on 2026-11-26. Four
follow-up items were done on 2026-11-27.

This file is the log of that work. Each entry was written on the day it
describes, in the README, and was moved here on 2026-12-02. The text is
unchanged apart from the headings and the links.

Read it as a record of what was known on each day, not as a description of
the repository now. An entry may name a file that has since moved, or call
something open that a later entry closes. For the present state see the
[README](../../README.md#milestone-1-adler-32-end-to-end), the
[claim](../../claims/adler32.md), and the
[retrospective](../retrospectives/milestone-1.md).

The exit criteria the entries refer to by number are listed in the README,
under Milestone 1.

## 2026-11-24

- **Criterion 3, partly done.** Layer 1 defines Adler-32 twice, from the
  prose of RFC 1950 and from its sample code, and proves the two equal.
  Test vectors pass. They were compared with the system zlib on the
  development machine, not yet with the pinned release.
- **Layer 2 written.** Specifications for `adler32`, `adler32_z`, and
  `adler32_combine`, with proofs that each can be met, that each fixes the
  result where the manual makes a promise, and that the manual's usage
  example computes the checksum of all the data however it is split.
- **Criterion 8, partly done.** All 31 sentences of the relevant passages in
  RFC 1950 and `zlib.h` are in the traceability file. Mutation testing has
  not started.
- **Criterion 9, started.** The ledger has its first entry,
  [F0001](../../ledger/F0001-adler32-null-buffer-length-one.md). `adler32` with a
  null buffer and a length of 1 dereferenced the null pointer, against the
  manual. It is resolved by a hardening patch with a witness test. As a
  result `adler32_z` will be listed as proven after a patch, not as is.
- **Criterion 4, designed.** The Layer 3 contracts are drafted and the
  design is adopted. They are not yet built or proven.
- **Criterion 7, answered.** A VST contract cannot be carried back to a
  function with a goto. A statement about executions can. The toy with a
  forward goto is included. For the three files with goto, statements about
  executions are adopted provisionally as the form of our claims.
- **Criterion 6, partly done.** The goto transformation and the tick
  instrumentation exist as Rocq functions in the spikes. The instrumentation
  is applied to the real Adler-32 functions, and cost contracts are proven
  for `adler32_z` and `adler32`. The two generic theorems are stated in prose
  and not proven.
- **Criteria 4 and 5, done for the main cases of every function.** See
  [proofs/adler32/README.md](../../proofs/adler32/README.md). All five functions
  of `adler32.c` are proven, with no instrumentation, to be memory safe and
  to return values that satisfy the Layer 2 specification. For `adler32_z`
  and `adler32` that covers a null buffer of any length, a non-null,
  non-empty buffer, and a non-null buffer of length zero, each with any
  64-bit checksum argument. For the combine
  functions it covers all arguments. The proofs rest on VST's standard
  axioms only and were checked on the development machine. Cost bounds for
  `adler32_z` and `adler32` are proven separately, for instrumented code.
  The zero-length case uses the buffer description from the Layer 3
  decision: a position in a non-empty array the caller owns. Still to do:
  one combined contract per function, and cost bounds for the combine
  functions. Both were done on 2026-11-25. See below.
- **The arithmetic VST does not check, done for this file.** The census for
  `adler32.c` lists two items. One is closed by its constants and the other
  by a proof of the guarded function.
- **Ledger.** It now also records the three transformation obligations that
  remain unproven: goto elimination, tick instrumentation, and arithmetic
  guards.
- **Criterion 8, first evidence.** The null-buffer proof fails against
  pristine zlib 1.4 and passes against the patched source.
- **Criterion 1, prepared.** `tools/bootstrap.sh` installs the pinned
  toolchain into an opam switch, and `make full` checks the installation
  against the lock file and then runs every check and proof. Tested on the
  development machine from a fresh clone. Not yet run on the Linux machine.
- **Criterion 2, prepared.** `tools/check_build.py` runs the upstream
  `./configure`, takes the compile commands from the upstream makefile, and
  compares the preprocessed source with what the verifier reads, token by
  token, for the static and the shared library. On the development machine
  the two agree for `adler32.c` over 2617 tokens, apart from one symbol
  visibility attribute that CompCert removes on macOS. The comparison does
  not cover declarations from system headers. The run that counts is the
  one on the Linux machine, where `./configure` makes different choices.

## 2026-11-25: the move to the first target

- **Criterion 1, met on two machines.** The toolchain container builds from
  `env/Containerfile`, and `tools/in-container.sh make full` passes in it
  from a clean tree, in about three and a half minutes. The container pins
  the system packages and the opam build recipes as well as the opam
  package versions. It was built on the development laptop, with Podman
  5.7, and again from nothing on a hosted runner with 4 processors and
  Podman 4.9.3, where the build took 31 minutes and `make full` took five
  and a half. Both runs report the same pins, the same 2655 tokens in the
  build check, and the same axioms.
- **Continuous integration runs.** `.github/workflows/full.yml` passed at
  its first run, on the commit that added it. That run built the image and
  put it in the cache. The second run took the image from the cache and
  passed in seven minutes.
- **Criterion 2, met for `adler32.c`.** The flags in `proofs/zlib.mk`
  predicted the choices of `./configure` on Linux correctly. The source as
  built and the source as verified agree over 2655 tokens, for the static
  and the shared library, apart from one accepted difference. The accepted
  difference is the symbol visibility attribute on two declarations.
  CompCert undefines `__GNUC__` when it preprocesses, and the C library
  then defines `__attribute__` away. The entry is in
  `env/build-check-allow.toml` with its reason. As before, the comparison
  does not cover declarations from system headers.
- **Criterion 5, carried over.** Every proof for `adler32.c` passes on the
  target. Each prints the same six axioms, which are VST's standard set. No
  proof script changed.
- **One repair to files that pin a syntax tree.** The guarded combine proof
  and the ticked spike each listed CompCert's built-in functions by name,
  and three of those exist only on ARM. The lists now name only the
  identifiers of the source file, so they no longer depend on the target.
  The computed syntax trees did not need regenerating.
- **Both spikes pass on the target.**
- **The F0001 witness is repeated on the target.** Built with gcc 15.2, it
  is killed by signal 11 on the pristine tree and exits with status 0 on
  the patched one.
- **Still measured only on the development machine:** the census counts
  for the whole core, and the timings in the F0001 ledger entry. The
  comparison of the test vectors with a real zlib was also on this list. It
  now runs against the pinned release in every full build. See criterion 3
  below.
- **The assumption list is now checked, not only printed.** Each directory
  of C proofs has a file, `AxiomAudit.v`, that prints what every proven
  result depends on. `tools/check_axioms.py` fails the build if a result
  depends on an axiom outside the six in `audit/allowed-axioms.txt`, which
  also catches an admitted lemma, or if a proof of a C contract is missing
  from the file. Writing the check showed that two of the Adler-32 proofs
  and one in a spike had never had their assumptions printed. All three
  rest on the same six axioms.
- **Criterion 4, one contract per function.** `adler32_z` and `adler32`
  each have a single contract, in `proofs/adler32/Contract.v`, covering a
  null buffer and a run of bytes of any length inside an array the caller
  owns. It is derived from the three contracts already proven for the C
  code, not proven against the code again. It also covers a non-empty run
  inside a larger array, which none of the three covered. Each of the three
  is proven to follow from it, so nothing was lost. These contracts have no
  cost clause.
- **Criterion 4, cost bounds for the combine functions.** Proven in the
  termination spike, for instrumented code: at most 1 tick for the internal
  function and at most 2 for `adler32_combine` and `adler32_combine64`,
  for any arguments. Every function of `adler32.c` now has a proven cost
  bound for its instrumented form. The bounds for `adler32_z` and `adler32`
  still cover only a non-null, non-empty buffer.
- **Still open under criterion 4:** the form with ticks of each contract,
  generated from the same definition as the form without, and the review
  of each precondition.
- **Criterion 8, mutation testing done for `adler32.c`.**
  `tools/check_mutants.py` makes 624 small changes to the patched file, one
  at a time: an operator, a constant, a removed statement, a negated
  condition, one variable used for another, a returned value, and the file
  as upstream released it. 99 are dropped: 33 that do not compile, and 66
  in the code for processors without division, which this configuration
  does not build. Of the 525 that remain, 521 make a proof fail, and 4 pass
  every proof. Each of the 4 is listed with its reason in
  `audit/mutants-adler32.toml`. Two are the same program: they use `len2`
  where the code uses its copy `rem`. Two change the value returned for a
  negative length, where the manual promises nothing and so the contract
  promises nothing. No survivor shows a contract that says too little
  against the manual. `make mutants` runs the check. Two runs on the same
  16 processors gave the same result for every mutant, and took 24 and 50
  minutes. It is not part of `make full`, and continuous integration
  does not run it. See
  [proofs/adler32/README.md](../../proofs/adler32/README.md#mutation-testing)
  for the limits. The main one: a failed proof shows that the proofs follow
  the code closely, not that the changed program is wrong.
- **Criterion 3, met.** `make full` now runs a differential test of the
  reference model against zlib, `tools/check_differential.py`. It builds
  the zlib library with the upstream `./configure` and makefile three
  times: pristine, patched, and patched with gcc's address and
  undefined-behavior checkers. A C program calls `adler32`, `adler32_z`,
  `adler32_combine`, and `adler32_combine64` 6298 times and records 5098
  cases, each an input and what zlib returned. Rocq then evaluates the
  model on every input, and the generated file compiles only if every
  value agrees. All 5098 agree, the three builds return the same values,
  and the checkers report nothing. Compared with zlib are the prose
  definition of RFC 1950, its sample code, and the Layer 2 formula for
  combining. The 11 test vectors of `Adler32Tests.v` are among the cases,
  and the pinned zlib returns the value written there for each. The test
  takes 40 seconds. The limits:
  - **It is evidence on these inputs, not proof.** The proofs are what
    cover every input. The test adds what they do not give: it runs the
    library as gcc compiles it and not as CompCert reads it, and it runs
    pristine zlib.
  - **Only calls the manual gives a meaning.** With a buffer, every
    running checksum passed in is the initial value or an earlier result.
    The values combined have the form of a checksum, and no length is
    negative. A null buffer with a length of 1 is left out, since pristine
    zlib fails there. That is finding F0001, and its witness covers it.
  - **Inputs of up to 200,000 bytes.** No buffer is longer than 4 GB, so
    the top bits of the length of `adler32_z` are not exercised. Lengths
    given to the combine functions go up to the largest value of their
    signed 64-bit type.
  - **The static library only,** at the optimization level `./configure`
    chooses. The shared library is built from the same source with the
    same flags and is not run.
  - **The checkers have little to check in this file.** Its arithmetic is
    unsigned, where C defines every result. They watch the reads from the
    buffer, and each input sits in a block of exactly its own length.
  - **The Rocq side trusts more than the proofs do.** It is evaluated by
    Rocq's virtual machine, and reads its inputs from primitive strings.
    The specifications use neither.
- **Criterion 6, met.** Both theorems about the tick instrumentation are
  stated in Rocq, in `spikes/transfer/TickStatements.v`, against
  CompCert's semantics of Clight. Each is a definition of a proposition,
  so stating it assumes nothing. Their status is in ledger entry
  [T0002](../../ledger/T0002-tick-instrumentation.md).
  - **Bounded ticks bound the steps: proven.** In a program whose
    functions are all instrumented, with bodies of size at most `K`, an
    execution that has spent `c` ticks has taken at most `K * (c + 1) + 2`
    steps. The proof is `spikes/transfer/TickBound.v`. For a program made
    of the five instrumented functions of `adler32.c`, `K` is 689.
  - **Erasing the ticks preserves behavior: stated, not proven.** No proof
    has been attempted, so the statement has not been tested by one.
  - **What the proven theorem does not give.** It counts steps of
    CompCert's semantics, where a call to an external function is one
    step. It needs every function instrumented and free of jumps. And it
    is not yet joined to the cost contracts: those bound the ticks in
    VST's logic, and the join needs VST's soundness theorem. So there is
    still no theorem that a call to `adler32_z` terminates, for
    instrumented or original code.
  - **The axiom check learned a distinction.** The proven theorem speaks
    of executions, so `Print Assumptions` lists two names that CompCert
    declares without defining: what an external function does, and what
    inline assembly does. They are parameters, not assumptions, and a
    theorem that names them holds whatever they are. They are listed
    apart, in `audit/semantics-parameters.txt`. The six allowed axioms are
    unchanged. The statement alone already mentions everything the proven
    theorem does, so the proof adds no axiom.
  - **Not done under this criterion:** the corresponding theorem for goto
    removal, T0001, and for arithmetic guards, T0003, are still stated
    only in prose. Neither is one of the two this criterion names.

## 2026-11-26

- **Criterion 4, every precondition reviewed.** The review is
  `audit/preconditions-adler32.toml`. It lists each clause of the
  precondition of each of the five contracts, and of the definitions they
  use, 51 clauses in all, with a verdict and a reason. Three questions were
  asked of each: is it needed, can the caller meet it and know that it has,
  and does it constrain the content of the data. `make check` now runs
  `tools/check_preconditions.py`, which reads the contracts from their
  source and fails if a clause is missing from the review or a quoted
  definition has changed. It does not judge the reasons. See
  [proofs/adler32/README.md](../../proofs/adler32/README.md#review-of-preconditions).
  - **Result.** 27 clauses only give an argument its type or say which
    value is passed. 5 are needed, all about the buffer of `adler32_z` and
    `adler32`: the bytes lie in an array the caller holds, the array is
    live, the bytes are readable if there are any, the array is lent for
    the call, and the bytes are initialized. 4 are conditions on the
    promised result and not on the call. 2 are limits of the tools. The
    combine functions have no precondition beyond the types of their
    arguments. No clause constrains the content of the data.
  - **The review found two demands that nothing needed, and both are
    removed.** The contracts asked that the caller's whole array hold
    initialized bytes and be readable, though only the run of bytes passed
    is read. That excluded a call that real code makes: a read loop whose
    first read finds no data passes a buffer that has never been written,
    with a length of zero. The contracts now ask for initialized bytes in
    the run only, and for the right to read only when the run is not
    empty. The proofs were adjusted and the six narrower contracts still
    follow from the two single ones.
  - **Three results were proven for the review.** Changing one byte of a
    sequence changes its checksum, so any function that returns the
    checksum must read every byte: `adler32_one_byte_changed`, Layer 1. A
    value is the checksum of some data exactly when it fits in 32 bits and
    both halves are below 65521, so a caller can test a checksum it did
    not compute: `checksum_form_iff`, Layer 2. And an array that has never
    been written is accepted with a length of zero:
    `fresh_array_accepted`, in `proofs/adler32/ContractReview.v`.
  - **A second limit of the tools is recorded.** With a length of zero,
    the contracts exclude a pointer that is not null and points to no
    object, such as Rust uses for an empty vector, as they already
    excluded a pointer to an allocation of size zero. C allows both calls
    on this target. No claim of ours covers them.
  - **Limits.** That a clause is needed is argued in prose, not proven,
    apart from the result about one changed byte. The cost contracts in
    the termination spike are not reviewed. Mutation testing was not run
    again in full: see below.
- **Mutation testing after the change.** Three proof files changed, so
  93 of the 624 mutants were checked again: the 4 that survived, the file
  without our patch, and every mutant in the first part of `adler32_z`. The
  same 4 survive, and the other 83 that compile are killed, as before. The
  full run was not repeated. The files that killed every mutant on
  2026-11-25 are unchanged, and a mutant is killed by the first file that
  fails.
- **Still open under criterion 4:** the form with ticks of each contract,
  generated from the same definition as the form without.

- **Criterion 9, met.** The claim for `adler32.c` is written out in
  [claims/adler32.md](../../claims/adler32.md). The ledger has four entries: one
  finding and three unproven obligations.
  - **The claim is three sentences** that name the release, the patch,
    the configuration, what is proven, and the three largest limits. The
    rest of the file says what each word stands for, lists the seven
    things the claim rests on, and lists ten things it does not cover.
  - **One theorem now covers the file.** `adler32_c_verified`, in
    `proofs/adler32/WholeFile.v`, says that every function the translated
    file defines has a contract in one list of five, and that its body
    meets that contract when the functions it calls meet theirs from the
    same list. It replaces five results that each assumed a different
    list. It quantifies over the functions of the file, so a function
    added without a proof makes it fail. It rests on the same six axioms.
  - **What the theorem is not.** It is a statement in VST's logic. It is
    not joined to VST's soundness theorem, so the step to "no execution
    goes wrong" rests on that theorem as VST states it. The claim says
    so.
  - **The claim's references are checked.** `claims/adler32.toml` lists
    the commit, the patch sequence, the verifier's flags, the toolchain
    versions, the theorem, the axioms, the five functions with the state
    of each, and how the claim stands to each ledger entry.
    `tools/check_claim.py` checks each against the repository, and checks
    that the text of the claim names each. `make full` runs it after the
    proofs. It does not judge the wording.
  - **Each function has its final state.** `adler32_z` is proven after
    patch 0001. The other four are proven as is.
  - **The claim relies on one unproven obligation,** T0003, for one of the
    two places where the file uses arithmetic that VST does not check.
  - **The objective asks for one sentence.** The claim takes three, so
    that the limits are in the part a dependent would quote.

- **Criterion 4, met: every contract has its form with ticks.** The five
  contracts with a cost bound are in `proofs/adler32/CostContract.v`, and
  the functions with a tick counter added are proven to meet them. See
  [proofs/adler32/README.md](../../proofs/adler32/README.md#cost-the-form-with-ticks).
  - **One proof now gives all three parts.** For each function with ticks,
    one contract covers memory safety, the value returned, and the number
    of ticks spent. Until now the cost bounds were proven apart, in the
    termination spike, with no claim about the value.
  - **Every call is covered.** The spike's bounds held for a buffer that
    is not null and not empty. The contracts now cover a null buffer, at 1
    tick, a buffer of length zero, and a run of bytes inside a larger
    array. The bound for a buffer of `len` bytes is unchanged:
    `len/5552 + len/16 + 19`.
  - **Two forms from one definition.** `with_ticks`, in
    `proofs/lib/TickLogic.v`, makes the form with ticks from the
    precondition and postcondition of a plain contract. For each function,
    a lemma states that its plain contract and its generated contract are
    made of the same two. Each form with ticks is also written out, since
    VST's tactics need that, and is proven to follow from the generated
    one and to imply it.
  - **Proving both directions caught an error.** A first version of
    `with_ticks` dropped the arguments of the call, so its contracts could
    never be met. Every written contract implied them trivially. The
    converse failed.
  - **One theorem for the file.** `adler32_c_verified_with_ticks` says
    that for every function the translated file defines, the instrumented
    function meets its contract with a cost bound.
  - **The instrumentation is now a library file.** `Ticks.v` moved from
    the transfer spike to `proofs/lib`. The spikes use it from there.
  - **The review of preconditions covers the new contracts.** A form with
    ticks is tied to its reviewed plain contract by three lemmas, which
    the tool requires. What `with_ticks` adds is reviewed once, in 4
    clauses, 3 of them about the counter. The review now has 55 clauses.
  - **Mutation testing was repeated in part.** The same 93 mutants as
    earlier in the day were checked against the enlarged set of proofs.
    The same 4 survive and the other 83 that compile are killed.
  - **Limits.** These are contracts for instrumented code. Carrying the
    bound to the functions as shipped needs the unproven half of T0002 and
    the join to VST's soundness theorem, so there is still no theorem that
    a call terminates. The proofs with ticks repeat the plain proofs step
    by step, since we cannot yet run one script against both forms. And
    the claim for `adler32.c` still says nothing about cost.
- **Mutation testing repeated in full.** Later the same day all 624
  mutants were run twice against every proof, the ones with ticks
  included. Each mutant came out as on 2026-11-25: 521 killed, by the same
  file and lemma, and the same 4 survivors, which pass the proofs with
  ticks too. The first run took 157 minutes. `WholeFile.v` names every
  function, which defeated the order the tool builds the proof files in.
  The order was corrected in `tools/check_mutants.py`, and the second run
  took 46 minutes. The proofs with ticks killed no mutant, since a plain
  proof fails first for every one that is killed.
- **With that, nothing is left on the list of work agreed for this
  milestone.** What stays open inside the criteria is listed in the claim
  and in the entries above: the second tick theorem, the join to VST's
  soundness theorem, and the two transformation obligations T0001 and
  T0003.

## Closed on 2026-11-26

The milestone is closed. Each exit criterion is met as it was worded.
Several are met with limits, and closing the milestone does not remove
them. The claim that results is in
[claims/adler32.md](../../claims/adler32.md), and it is a claim about one file.

| Criterion | State at closing |
|---|---|
| 1. Reproducible environment | Met. One file defines the container, and `make full` passes in it on two machines. |
| 2. Proven equals built | Met for `adler32.c`. |
| 3. Reference model | Met. Test vectors pass, and the model is compared with the pinned zlib in every full build. |
| 4. Contracts | Met. Each of the five functions has one contract, a reviewed precondition, and a form with a cost bound. The cost bound is for the function with a tick counter added. |
| 5. Proofs | Met. No admitted lemma. Every result prints what it depends on, and the build fails if that is more than six named axioms. |
| 6. Transformation theorems | Met as worded. The first tick theorem is proven. The second is stated and has a recorded status, which is unproven. |
| 7. Contract transfer answered | Answered. A VST contract cannot be carried back to a function with a goto, and a statement about executions can. That form is adopted provisionally. |
| 8. Validation | Met. Of 525 mutants, 521 break a proof and 4 are explained. All 31 sentences are mapped, 3 of them as pending. |
| 9. Ledger and claim | Met. The ledger has four entries, and the claim is written out and checked against the repository. |

What the milestone set out to learn, and what was learned:

- **The method works on one whole file.** Specification, contracts, proofs,
  the build check, and validation were all carried through for
  `adler32.c`, on the target, by one command.
- **Whether a contract can be carried back to the original code is answered
  only in part.** For goto it is answered in a toy. For ticks one of two
  theorems is proven. Neither answer has been used to state a theorem
  about a function as shipped.

Left open, and carried forward:

1. **No termination theorem for the code as shipped.** It needs the second
   tick theorem, the unproven half of
   [T0002](../../ledger/T0002-tick-instrumentation.md), and the join to VST's
   soundness theorem. The claim does not cover termination.
2. **[T0003](../../ledger/T0003-arithmetic-guards.md) is unproven, and the claim
   relies on it.** It is the one unproven obligation the claim rests on.
3. **[T0001](../../ledger/T0001-goto-elimination.md) is unproven.** The claim
   does not rely on it, since `adler32.c` has no goto. The three files
   with goto will.
4. **Three traceability sentences are pending.** One belongs to the stream
   format. Two are established by the C proofs, and the traceability file
   cannot yet point into those.
5. **Two kinds of zero-length call are outside the contracts.** They are
   limits of the tools and are recorded in the review of preconditions.
6. **The proofs with ticks repeat the plain proofs by hand.** We cannot
   yet run one proof script against both forms.

Items 1 to 3 matter more for inflate than they did here. A decision on
when to take them up belongs with the plan for the next milestone.

## After closing: 2026-11-27

A retrospective was written on 2026-11-26:
[docs/retrospectives/milestone-1.md](../retrospectives/milestone-1.md).
Its first two suggested improvements were carried out on 2026-11-27.

- **A statement about executions for `adler32.c`.**
  [proofs/adler32_client](../../proofs/adler32_client/README.md) holds a whole
  program whose `main` calls the four public functions, and through them
  the internal one. It is verified in VST against the contracts already
  proven, and then taken through VST's soundness theorem:
  `client_never_goes_wrong` says that no behavior of the program, in
  CompCert's semantics of Clight, is a wrong one.
  - **The general theorem is in `proofs/lib/Soundness.v`.** It is about
    any program VST has verified, and is what later files will use.
  - **VST's theorem did not give this as it stands.** It takes a
    hypothesis about external calls that VST does not prove. It says that
    some execution is safe, where CompCert asks it of every execution, so
    we add a second hypothesis, that the external calls VST executes as
    steps have one result. It counts a program as finished when `main`
    returns anything, where CompCert requires an integer, so we prove that
    `main` returns one, for a `main` of a simple shape. And the judgment
    VST's tactics establish is not the one its theorem takes: VST's own
    bridge between them is used.
  - **It rests on more axioms.** Five beyond the six: two of CompCert's
    about external calls, CompCert's proof irrelevance, the standard
    library's for equality proofs, and one of VST's about the memory
    effects of inline calls. They are in `audit/execution-axioms.txt`,
    and only results about executions are checked against it. The proofs
    of the contracts still rest on the six.
  - **Limits.** One program and seven calls. One translation unit, so
    nothing about linking. The statement is that the program does not get
    stuck: the values returned do not appear in it. The contracts with a
    cost bound are not carried over, so there is still no termination
    theorem.
- **T0003 is proven.** `guards_removed`, in `proofs/lib/GuardSound.v`: if
  a program with guards never goes wrong, then every state the program
  without them passes through is matched by the guarded program, and in it
  no guard's condition holds. For the client this gives
  `remainder_operand_not_negative`: whenever the client as written is
  about to run `len2 %= BASE` in the internal combine function, `len2` is
  not negative. The claim for `adler32.c` now rests on no unproven
  obligation of ours.
  - **Not proven:** that the program without guards never goes wrong, from
    the guarded one alone. That needs the simulation in the other
    direction. For `adler32.c` the functions without guards are verified
    directly, so it is not needed.
- **Two more sentences of the sources are traced.** This was the
  retrospective's third suggestion. `tools/check_trace.py` now accepts
  the name of a result in the C proofs, and requires a note on any entry
  that uses one, since such a result holds for one configuration. Of the
  three sentences that were pending, two are now mapped and one remains,
  which belongs to the stream format.
  - **"The modulo ... can be delayed for 5552 bytes."** The C proof only
    needed the accumulators to stay below 2^64. What the RFC means is
    about 32 bits, so it is now proven in Layer 1, with no axiom:
    `delay_5552` says that from reduced sums, 5552 more bytes leave both
    sums below 2^32 and reducing then gives the same pair, and
    `delay_5553_does_not_fit` says 5553 can be too many. The entry also
    names the proof of zlib's loop. The second half of the sentence, that
    the time is negligible, is not covered.
  - **"The z_off_t type ... is a signed integer."** Mapped to the contract
    of `adler32_combine` and its proof, for this configuration, where the
    type is `long`.
- **Nothing the record cites is in a spike any more.** This was the
  retrospective's fourth suggestion.
  - **The two tick theorems moved to `proofs/lib`.** `TickStatements.v`
    states both, and `TickBound.v` proves the first. They were in the
    transfer spike and were the evidence for criterion 6.
  - **The step bound for `adler32.c` moved to
    `proofs/adler32/StepBound.v`,** rebased on the functions with ticks of
    the main proofs. It was in the termination spike.
  - **The termination spike's cost proofs were removed.** The main proofs
    superseded them on 2026-11-26. They remain in the history.
  - **One experiment was kept.** A client that sets the counter itself
    before each of two calls, and so asks its caller for no budget. It
    exists nowhere else, so it stays in the spike, as `Twice.v`, and is
    now proven against the main contract of `adler32_z` with ticks.
  - **The axiom check still covers the moved results.** They are now
    printed in the audit file of `proofs/adler32`, and are held to the
    six axioms as before. The two theorems about steps rest on four of
    the six, which CompCert's semantics brings into their statements, and
    name its two parameters.
- **The claim was revised**, in what it rests on and not in its three
  sentences. `tools/check_claim.py` now also checks the results about
  executions it names.
- **Open items after this.** Of the six listed at closing: items 2 and 4
  are done. Item 1 is still open, since the join to VST's soundness
  theorem is made for the contracts without a cost bound and the second
  tick theorem is unproven. Items 3, 5 and 6 are unchanged.
- **One thing learned about the tools.** VST's tactic for a call did not
  finish, in several minutes, on a call whose result went to a local
  variable named `joined64`. With the variable renamed it takes a fraction
  of a second. We have not found the cause. It cost more time than either
  proof.
