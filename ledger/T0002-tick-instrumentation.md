# T0002: Bounded ticks bound the steps, and erasing the ticks preserves behavior

| Field | Value |
|---|---|
| Kind | Transformation obligation |
| Status | Proven, both statements. The first on 2026-11-25, as `bounded_ticks_bound_steps_holds` in proofs/lib/TickBound.v. The second on 2026-12-24, as `erasure_preserves_behavior` in proofs/lib/EraseSound.v, with three side conditions more than it was first stated with: as first stated it was false. The owner took the second statement and the two that go with it as read on 2026-12-24: see "The owner's reading". One program has been taken through them, the client of adler32.c. |
| Recorded | 2026-11-24 |
| Updated | 2026-11-25: both statements written in Rocq, the first proven. 2026-11-26: what relies on it. 2026-12-24: the cost contracts joined to VST's soundness theorem for one program; then the second statement proven, with two theorems beside it, and the first statement of it shown false |

## The transformation

Ticks.v in proofs/lib adds a counter that is spent on function entry and at the start of each loop iteration, with a jump to a missing label when it runs out.

## The obligation

Two statements, in terms of CompCert's semantics of Clight. The first is written out in proofs/lib/TickStatements.v as a definition of a proposition and proven in TickBound.v. The second is stated with its proof, in proofs/lib/EraseSound.v.

### First: bounded ticks bound the steps

`bounded_ticks_bound_steps`. Take a program in which every function is instrumented and has a body of size at most K. Start any of its functions with an empty continuation. An execution that has spent c ticks has taken at most K times (c + 1), plus 2, steps.

**Status: proven**, on 2026-11-25, in proofs/lib/TickBound.v, as `bounded_ticks_bound_steps_holds`. The file is 477 lines. The proof adds no axiom to the ones the statement already mentions through CompCert's semantics. It holds for either of CompCert's two rules for entering a function.

Its limits:

- A step is a step of CompCert's semantics of Clight, not a machine instruction. A call to an external function is one step, whatever that function does.
- Every function of the program must be instrumented, and none may contain a jump or a label. A function with a goto must have it removed first, which is obligation T0001.
- It counts ticks spent. It does not say how many ticks an execution spends. That comes from the cost contracts, which are statements in VST's logic about the value of the counter. Since 2026-12-24 those contracts are taken through VST's soundness theorem for one program, the client of adler32.c with ticks, in proofs/adler32_client/ClientTicked.v: it never goes wrong, so no tick of it finds the counter at zero. The bound on the ticks spent is `counter_counts`, below.
- It is about the instrumented program. The second statement, and `erased_steps_within` below, reach the program without ticks.

### Second: erasing the ticks preserves behavior

`erasure_preserves_behavior`. Take a program that can be instrumented, and instrument it with any budget. If the instrumented program never goes wrong, every behavior of the original program is a behavior of the instrumented one. A behavior is CompCert's: the trace of events, and whether the execution terminates, with which value, runs forever, or goes wrong. So the original never goes wrong either: `erased_never_goes_wrong`.

**Status: proven**, on 2026-12-24, in proofs/lib/EraseSound.v, on three files before it: EraseGlobals.v, EraseExprs.v and EraseFrames.v. The four are 1,856 lines. The semantics is the one VST's soundness theorem speaks of, in which parameters are temporaries.

"Can be instrumented" is `can_be_instrumented` of EraseGlobals.v. It has four parts:

- **`names_are_new`.** The program does not use the three names the instrumentation adds. This is the one condition the statement had from 2026-11-25.
- **The counter's name is not among the program's public names.** An outside function is given the public names, and CompCert's lemma for outside calls under an injection asks that the two programs have the same ones. clightgen lists only names a program defines, so its output meets this. The proof needs it. Whether the statement fails without it cannot be shown either way while CompCert leaves outside functions open.
- **`counter_not_in_data`.** No global variable's initial value holds the address of the counter's name. Without this the statement is false: see "The first statement was false".
- **`no_jumps`.** No function has a jump or a label. The first statement asks it already. The proof needs it. The statement is not known to fail for a program with jumps.

### Two theorems beside it

They are what turns a cost contract into a bound on the steps of the program as written. Both ask `can_be_instrumented`.

- **`counter_counts`, in proofs/lib/TickCount.v.** An execution of the instrumented program, from its start, spends no more ticks than its budget. The instrumented program is not asked to be safe. With the first statement this bounds its steps.
- **`erased_steps_within`, in proofs/lib/EraseSteps.v.** If the instrumented program never goes wrong, every sequence of steps of the original program, from its start, is matched by a sequence at least as long of the instrumented one, from its start. So a bound on the steps of the instrumented program is a bound on the steps of the original.

proofs/lib/StepCount.v has what they are counted in, and `bounded_program_terminates`: a program that never goes wrong and whose executions are bounded has only behaviors that end.

### The first statement was false

From 2026-11-25 to 2026-12-24 the second statement stood in TickStatements.v with `names_are_new` as its one side condition. No proof had been attempted. On 2026-12-24 the proof was, and it could not start: the two programs' start-up memories could not be related.

proofs/lib/EraseNeedsData.v proves that statement false, as `first_statement_is_false`. Its program has a variable that starts as the address of `fvz_ticks`, and a `main` that returns 0. It defines no `fvz_ticks`, so it meets `names_are_new`, and it has no start-up memory: its one behavior is to go wrong at the start. With ticks the name is defined, the program starts, spends a tick and returns, and never goes wrong. So a behavior of the original is not a behavior of the instrumented one.

Nothing relied on the statement. It was a definition, no theorem took it as a hypothesis, and the claim did not then rely on this entry. clightgen does not give such a program, since C refuses a name that is not declared.

## The owner's reading

By the owner's decision of 2026-12-19, a theorem of this kind enters proofs/lib with its statement put to the owner to read. On 2026-12-24 the four below were put to the owner in plain English: what each says, what it leaves out, and where it could mislead. The owner asked whether the approach is a standard one, was answered from a search of the literature, and then said: "Okay, then I accept the four statements as read." What was put was an account of the statements, not their text in Rocq. They are:

- `can_be_instrumented`, with `counter_not_in_data` and `no_jumps`, in proofs/lib/EraseGlobals.v, and `names_are_new` in TickStatements.v, which is not changed.
- `erasure_preserves_behavior` in proofs/lib/EraseSound.v.
- `counter_counts` in proofs/lib/TickCount.v.
- `erased_steps_within` in proofs/lib/EraseSteps.v, with `nsteps` in StepCount.v.

## What is not proven

- **Anything about a program with a jump or a label.** `inflate` and `inflateBack` have forward jumps, which T0001 removes first. `inflate_fast` has two backward jumps, which nothing proven removes.
- **A client that sets the counter again between calls.** `instrument_program` does not add such assignments.
- **Anything about a function taken alone.** The statements are about whole programs.
- **A count of anything but steps of CompCert's semantics of Clight.** CompCert's compiler theorem keeps behaviors, so it keeps "ends". It does not keep a count of steps.
- **That the side conditions about public names and about jumps are needed.**

## What it rests on

The second statement and the two beside it rest on two axioms of the real numbers, functional extensionality and the excluded middle, which are on the allowed list, and on CompCert's two axioms that outside functions and inline assembly have its ten properties, which are on the list for statements about executions. They take no hypothesis of the project's. `first_statement_is_false` rests on the same. proofs/adler32_client prints what each rests on.

## What relies on it

The cost bounds for all five functions of adler32.c. Since 2026-11-26 they are part of the contracts with ticks in proofs/adler32/CostContract.v, proven for the instrumented functions.

Since 2026-12-24, two results about the client of adler32.c as clightgen gives it, in proofs/adler32_client/ClientEnds.v, under the two hypotheses about outside calls: `client_terminates`, every behavior of it is a run that returns, and `client_bounded`, no sequence of its steps from the start is longer than 59,945.

The claim for adler32.c, in claims/adler32.md, relies on this entry from 2026-12-24, as proven, for one thing: what its file says beside the claim, that the client program ends within a bound on its steps. The owner decided that day that the file is to say so. The three sentences of the claim say nothing about termination or cost and do not rely on this entry.

## Evidence beside the theorems

Contracts that cover memory safety, the value returned, and the cost are proven in VST for the instrumented functions of adler32.c. Erasing the ticks gives back the original function bodies exactly, checked by computation. The five instrumented functions have the form the first statement asks for, checked in proofs/adler32/StepBound.v, and the largest has size 689.

## History

- **2026-11-24.** Recorded.
- **2026-11-25.** Both statements written in Rocq. The first proven.
- **2026-11-26.** The cost contracts of adler32.c came to rely on it.
- **2026-12-24.** The cost contracts joined to VST's soundness theorem for the client of adler32.c with ticks. The second statement proven, with three side conditions more, and the statement as it stood shown false. `counter_counts` and `erased_steps_within` proven. The client as written shown to end, within a bound. The owner took the four statements as read. The claim for adler32.c came to rely on this entry, for the statement that its client ends.
