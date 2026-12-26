# Analyses and transformations over the syntax tree

Rocq functions over Clight syntax trees that the proofs share, and the
general theorems about them. `Census.v`, `Guard.v`, `Ticks.v`, `TickLogic.v`,
`Jumps.v` and `Copies.v` compute and prove nothing by themselves. The others
state and prove theorems about any program.

| File | Contents |
|---|---|
| `Census.v` | Lists the arithmetic in a function that VST does not check |
| `Guard.v` | Inserts a test in front of each open census item, so that a VST proof has to show the bad operand values never arise |
| `Ticks.v` | Adds a counter that is spent on entry to a function and at the start of each loop iteration, and removes it again |
| `TickLogic.v` | How a VST contract speaks of that counter, and `with_ticks`, which makes the form with ticks of a contract. Needs VST and proves nothing about a program. |
| `Executions.v` | What it means for a program never to go wrong, in CompCert's terms. Two definitions and a lemma. |
| `TickStatements.v` | What the two theorems about ticks are stated in, against CompCert's semantics, and the statement of the first. Definitions only. |
| `TickBound.v` | The first of the two, proven: an execution that spends few ticks takes few steps. Needs CompCert only. |
| `Soundness.v` | `verified_program_never_goes_wrong`: a program VST has verified never goes wrong in CompCert's semantics. Applies VST's soundness theorem and adds what it does not give. |
| `GuardSound.v` | `guards_removed`: if a program with guards never goes wrong, then in the program without them no guard's condition ever holds. Ledger entry T0003. Needs CompCert only. |
| `ClightDeterminate.v` | `clight_determinate` and `clight_receptive`: from one state Clight takes one step, apart from what the outside world answers. CompCert proves neither for the semantics the project uses. Needs CompCert only. |
| `Jumps.v` | Removes the forward jumps to one label of a function, by putting a copy of the code at the label in place of each. Computes, and proves nothing. |
| `JumpsSound.v` | `jumps_removed`: if a program without its jumps never goes wrong, the program as written never goes wrong, and behaves as the other does. Ledger entry T0001. Needs CompCert only. |
| `Reach.v` | `within_reach`: no byte of a memory is at the last offset a pointer can hold. And `reachable_within_reach`: it holds of every memory a program reaches, given a computed check and a hypothesis about outside functions. Needs CompCert only. |
| `Copies.v` | Splits a copy of a structure of the shape of zlib's `code` into loads and stores of its three fields. Computes, and proves nothing. |
| `CopiesSound.v` | `copies_split`: if a program with its copies split never goes wrong, and its memory is within the reach of a pointer, the program as written never goes wrong, and behaves as the other does. Ledger entry T0004. Needs CompCert only. |
| `OutsideSound.v` | `verified_program_with_outside_calls_never_goes_wrong`: a program VST has verified, which calls functions from outside it, never goes wrong, if those functions meet the contracts the proof assumed of them. Needs VST's model. |
| `Declared.v` | `tidy_reachable`: a program with no builtin statement calls only functions it declares. Needs CompCert only. |
| `DeclaredSound.v` | `verified_program_never_goes_wrong_declared`: the theorem of `OutsideSound.v`, with "one result" asked only of the builtins the program declares. Needs VST's model. |
| `ReachSound.v` | `verified_within_reach`: every memory a verified program reaches is within the reach of a pointer, with that asked only of the builtins the program declares and of outside calls whose precondition holds. It takes `inline_calls_deterministic`, which speaks of every function. Needs VST's model. |
| `ReachDeclared.v` | `verified_within_reach_declared`: the same, with "one result" asked only of the functions the program declares. Needs VST's model. |
| `EraseGlobals.v` | The side conditions of the second theorem about ticks, `can_be_instrumented`. The program with ticks and the program as written: their global names, their start-up memories, and calls of outside functions. Needs CompCert only. |
| `EraseExprs.v` | Expressions, loads and stores of the two programs. Needs CompCert only. |
| `EraseFrames.v` | Statements with no jump, and entering and leaving a function, in the two programs. Needs CompCert only. |
| `EraseSound.v` | `erasure_preserves_behavior`: if a program with ticks never goes wrong, the program as written behaves as it does. Ledger entry T0002. Needs CompCert only. |
| `TickCount.v` | `counter_counts`: an execution of a program with ticks spends no more ticks than its budget. Needs CompCert only. |
| `StepCount.v` | Sequences of a given number of steps, and `bounded_program_terminates`: a program that never goes wrong and whose executions are bounded ends. Needs CompCert only. |
| `EraseSteps.v` | `erased_steps_within`: the program as written takes no more steps than the program with ticks. Needs CompCert only. |
| `EraseNeedsData.v` | `first_statement_is_false`: the second theorem about ticks as it was stated until 2026-12-24 does not hold. Needs CompCert only. |

## The census

VST checks much of what the C standard leaves undefined, but not all. The
census lists every construct of four kinds:

| Kind | Why it is listed |
|---|---|
| Left shift of a signed value | Undefined if the value is negative or the result does not fit |
| Right shift of a signed value | Implementation-defined if the value is negative |
| Division or remainder of signed values | Implementation-defined in the 1990 standard if either operand is negative |
| Conversion into a signed type that cannot hold every source value | Implementation-defined if the value does not fit |

Conversions include the implicit ones: at assignments to memory, at call
arguments, at returns, and between the operands of an arithmetic operator.

Each item gets a status.

| Status | Meaning |
|---|---|
| Closed by constants | The operands are constants for which the result is defined |
| Closed by types | The operand types rule out the bad values, for example a small unsigned type shifted by a small constant |
| Open | Something else has to show the bad values do not arise |

The list is complete for these four kinds by construction, since it visits
every expression. It is recomputed whenever the source changes, and each
file's listing is pinned as a checked statement, so a change in a new
release shows up as a build failure.

It does not cover other gaps: violations of the aliasing rules, pointer
arithmetic that leaves an object, and dependence on evaluation order.

## The guards

For an open item, `Guard.v` puts a test for the bad operand values in front
of the statement. If the test succeeds the program jumps to a label that
does not exist, which is a stuck state. VST can prove a jump only when it is
unreachable, so a VST proof of the guarded function shows the bad values
never arise.

Guards exist for signed division and remainder and for right shifts of
signed values. For left shifts and conversions the transformation refuses,
so an open item is never skipped silently. Those two kinds are still to do.

The transformation works in two steps. The first decides what to test, by
inspecting types and constants. The second inserts the tests, looking only
at the shape of the statements. Keeping them apart lets the result be
computed with the names in the function left folded, so it stays readable.

What a proof about the guarded program says of the program without the
guards is `guards_removed`, in `GuardSound.v`. It was recorded in the
ledger as the obligation T0003 and proven on 2026-11-27. If the guarded
program never goes wrong, the original passes through matching states, and
in each of them every test for the statement about to run evaluates to
false. It does not show that the original itself never goes wrong. See the
[ledger entry](../../ledger/T0003-arithmetic-guards.md).

## The removal of forward jumps

zlib's `inflate` and `inflateBack` leave their main loop by `goto` to a
label near the end of the function. VST has no rule for `goto`. `Jumps.v`
puts a copy of the code at the label in place of each jump, and takes
the label away.

It refuses a function unless four checks pass: the code at the label has
no jump, no label, and no `break` or `continue` that would leave it; that
code returns on every path; no statement before the label has a label of
the same name in it; and no jump is left afterwards.

What a proof about the program without jumps says of the program as
written is in `JumpsSound.v`. It was recorded in the ledger as the
obligation T0001 and proven on 2026-12-21.

- **`jumps_removed`.** If the program without jumps never goes wrong,
  the program as written never goes wrong.
- **`jumps_removed_behaviour`.** And every behaviour of the program as
  written is then a behaviour of the program without jumps.

Unlike `guards_removed`, this goes all the way: it shows that the program
as written cannot get stuck. That takes a simulation in each direction.
One is proven here. The other is had from it by a theorem of CompCert's,
which needs Clight to be determinate, and `ClightDeterminate.v` proves
that.

One small program has been taken through the theorem: see
[spikes/jumpsproven](../../spikes/jumpsproven/README.md). And, on
2026-12-22 and the night after, two small clients of `inflate`, and no
other program with `inflate` in it: see
[spikes/inflateclient](../../spikes/inflateclient/README.md),
[spikes/initclient](../../spikes/initclient/README.md), and the
[ledger entry](../../ledger/T0001-goto-elimination.md).

## The split of structure copies

VST refuses a statement that copies a whole structure. `inflate`,
`inflateBack` and `inflate_table` have eighteen, each a copy of an entry
of a decoding table. `Copies.v` writes such a copy as loads of the three
fields into three new temporaries, and then stores of them.

It is for that one shape of structure: three fields at offsets 0, 1 and
2, read as one, one and two bytes, in a structure of four bytes. The
check `shape_ok` is of that layout. It does not look at the types the
fields are declared with, nor at how many fields there are. It refuses a function unless the three
temporaries differ, none is a parameter, none is read by the function,
and every copy has a variable of the function on one side, named whole.
Where that side is the source, the destination has to be reached through
a pointer whose value does not depend on memory.

What a proof about the split program says of the program as written is
in `CopiesSound.v`. It was recorded in the ledger as the obligation T0004
and proven on 2026-12-22.

- **`copies_split`.** If the split program never goes wrong, and every
  memory it reaches is within the reach of a pointer, the program as
  written never goes wrong.
- **`copies_split_behaviour`.** And every behaviour of the program as
  written is then a behaviour of the split program.
- **`copies_split_checked`.** The same two, with the premise about
  memory had from `Reach.v`.

The split is not the copy, and a split with no checks and no premise
is not sound. A copy onto a place that overlaps its source in part
has no step in Clight, and its split runs. And the address of a field is
computed in the arithmetic of pointers, which wraps round, where a copy
of the whole reads straight on. Each has a proven example in
[spikes/splitoverlap](../../spikes/splitoverlap/README.md).
Both examples are of a split that took a copy between two pointers,
which this one refuses. That the theorem as it now stands fails
without its premise is not shown.

`Reach.v` is where the premise comes from. `within_reach` says that no
byte of a memory is at the last offset a pointer can hold, or past it.
It holds of every memory a program reaches if its variables are no
larger than that, which a computed check decides, and if no outside
function makes a block that is. The second is a hypothesis, about what
CompCert leaves open, and is not proven.

One small program has been taken through the theorem: see
[spikes/copiesproven](../../spikes/copiesproven/README.md). And, on
2026-12-22 and the night after, two small clients of `inflate`, and no
other program with `inflate` in it: see
[spikes/inflateclient](../../spikes/inflateclient/README.md),
[spikes/initclient](../../spikes/initclient/README.md), and the
[ledger entry](../../ledger/T0004-structure-copies.md).

## From VST's logic to executions

A VST proof is a statement in VST's logic. `Soundness.v` takes a whole
program that VST has verified to a statement in CompCert's own terms: no
behavior of the program is a wrong one. That is the premise of CompCert's
theorem about the code it compiles, and of our theorems about
transformations.

VST's soundness theorem does not give this as it stands. Four things are
added, and each shows in the statement or in what it depends on.

- **A hypothesis VST's theorem takes and does not prove.** An external
  call that may be expanded inline behaves the same on a memory that
  grants more permissions.
- **A hypothesis of ours.** Such a call has one result. VST's theorem says
  some execution is safe, CompCert asks it of every execution, and the two
  agree only where a step has one outcome.
- **That `main` returns an integer.** CompCert calls a program finished
  when `main` returns an integer. VST calls it finished when `main` returns
  anything. `main_returns_an_int` closes the difference for a `main` with
  no loop and no label, and with a `return` of a value on every path. It
  holds where pointers have 64 bits.
  - **A jump is admitted, from 2026-12-24.** With no label in `main` a
    jump has nowhere to go and takes no step (`plain_no_label`). A tick
    holds such a jump, and before this change no program with a tick in
    `main` could be taken through this theorem. The hypothesis about
    `main` is weaker than the one the owner read, so the theorem covers
    more programs and no fewer. The owner took the change as read on
    2026-12-24.
- **That VST's copy of the step relation agrees with CompCert's.**

VST's theorem also depends on two axioms beyond the six the contract
proofs use, and VST's own bridge from the proofs its tactics build adds a
third. They are in `audit/execution-axioms.txt`.

The result is about whole programs. A library has no `main`, so it is used
through a client: see [proofs/adler32_client](../adler32_client/README.md).

## Functions from outside the program

`Soundness.v` is for a program that calls nothing from outside itself.
zlib calls `memcpy` and `memset`, and a client hands its results to
something. Four files are for such programs. They were written in the
spikes of 2026-12-22 and 23, and were moved here on 2026-12-24 by the
owner's word, when question 3 of Milestone 3 was answered: later proofs
stand on them. **The owner took their statements as read on 2026-12-24,**
from an account of them in plain English. They are set out here.

- **`verified_program_with_outside_calls_never_goes_wrong`,** in
  `OutsideSound.v`. A whole program that VST has verified, against
  whatever contracts for the functions from outside, never goes wrong.
  - **It takes the two hypotheses of `Soundness.v`:**
    `more_permission_same_call` and `inline_calls_deterministic`.
  - **It takes one more, `outside_functions_meet`.** Wherever VST's
    precondition for a call of an outside function holds, CompCert's
    relation for the function has a result. And every result it has
    changes permissions only as VST allows, and meets VST's
    postcondition in every memory VST can build over the bytes it
    left. This is where an assumed contract shows. It is in VST's
    words, about VST's model of memory, and whoever uses the theorem
    has to discharge it or carry it.
  - **It takes three conditions on the specification of outside
    functions** that VST's own theorem takes and does not prove of an
    arbitrary one: `exit_allowed`, `exit_any` and `frame`. And one
    that a precondition gives its arguments their types: `pre_typed`.
  - **It asks of `main`** what `Soundness.v` asks.
- **`tidy_reachable`,** in `Declared.v`. In a program that passes the
  computed check `no_builtin_statement`, every call a reached state is
  at is of a function the program declares, its own functions
  included. It takes none of the hypotheses about outside calls.
- **`verified_program_never_goes_wrong_declared`,** in
  `DeclaredSound.v`. The first theorem, for a program that passes
  that check, with `inline_calls_deterministic` taken out. In its
  place: the functions the program declares whose calls VST runs as a
  step have one result, `declared_inline_one_result`.
  `declared_one_result_of_builtins` brings that down to the builtins
  the program declares, by name: `builtins_one_result`.
  - **Why it is here.** `inline_calls_deterministic` says more than it
    seems to. It says that every function outside the program has one
    result at every call, which is not so of one whose answer depends
    on the world. See
    [spikes/outsidebytes](../../spikes/outsidebytes/README.md).
- **`verified_within_reach`,** in `ReachSound.v`. Every memory such a
  program reaches is within the reach of a pointer, which is the
  premise of `copies_split`. `Reach.v` asks that of every outside
  function at every call. This asks it of the builtins the program
  declares, `builtins_within_reach` by way of
  `declared_reach_of_builtins`, and of the other outside functions
  only at calls whose precondition holds, `pre_reach`.
  It takes `inline_calls_deterministic` as well.
  `within_reach_of_sound` is the same without it, for whoever has by
  another way that the states are safe and tidy, as `DeclaredSound.v`
  does.
- **`verified_within_reach_declared`,** in `ReachDeclared.v`. The
  theorem above with `inline_calls_deterministic` taken out and
  `declared_inline_one_result` in its place. It joins
  `DeclaredSound.reachable_sound` to `within_reach_of_sound` and
  proves nothing new. Added on 2026-12-25: the account of
  `verified_within_reach` given to the owner the day before said
  this of it, and
  [a review](../../docs/reviews/foundation-accounts-review-findings.md)
  found that. The owner has not read its statement. The owner decided
  the same day that it stays: "Yes. It stays."

**What these do not give.**

- **`more_permission_same_call` stays in all of them but
  `tidy_reachable`.** It is VST's own. It is not shown to hold and
  not shown false: see
  [spikes/outsidebytes](../../spikes/outsidebytes/README.md).
- **That the hypotheses about builtins can hold is shown in part.**
  `spikes/outsidebytes/CanHold.v` has a choice of relations for
  outside functions with CompCert's ten properties and one result
  at every name. It is not shown of CompCert's own relation, which
  is a parameter.
- **The accounts in plain words that the owner was given of these
  statements were wrong in places.** The corrected accounts are in
  [docs/reviews/foundation-accounts-review-response.md](../../docs/reviews/foundation-accounts-review-response.md).
- **`outside_functions_meet` is about VST's memory.** To assume a
  function of the bytes of memory alone takes a model of it and a
  proof that the contract follows. That work is in the spikes and was
  not moved: its form waits on what is decided about `memcpy` and
  `memset`, and about the allocator.
- **They are about "never goes wrong".** What a program hands to an
  outside function is said in the spikes, of the program with its
  jumps removed and its copies split.

No program in `proofs/` uses them yet. The client of `adler32.c` calls
no outside function. Its audit prints what they rest on, so that `make
proofs` checks it. The spikes that use them are
[outsidecall](../../spikes/outsidecall/README.md),
[outsidealloc](../../spikes/outsidealloc/README.md),
[inflateclient](../../spikes/inflateclient/README.md),
[initclient](../../spikes/initclient/README.md),
[outsidebytes](../../spikes/outsidebytes/README.md),
[outsidereport](../../spikes/outsidereport/README.md) and
[poolclient](../../spikes/poolclient/README.md).

## The ticks

`Ticks.v` adds a counter to a function. One tick is spent on entry and one
at the start of every loop iteration. A tick with the counter at zero jumps
to a label that does not exist, which is a stuck state, so a VST proof about
the function with ticks shows that the counter never runs out. `erase_ticks`
removes the counter again.

`TickLogic.v` is the other half. `ticks gv t` says the counter holds `t`.
`with_ticks` takes the precondition and postcondition of a contract and a
cost, and gives the contract's form with ticks: the same precondition with a
counter holding at least the cost beside it, and the same postcondition with
the counter holding what was not spent. A contract and its form with ticks
therefore differ in the counter and in nothing else.

The instrumentation began in the contract transfer spike and moved here on
2026-11-26, when the Adler-32 proofs came to depend on it. What a proof
about a function with ticks implies for the function without them rests on
two theorems. They are ledger entry
[T0002](../../ledger/T0002-tick-instrumentation.md). Both are proven.

- **Bounded ticks bound the steps,** in `TickBound.v`. In a program whose
  functions are all instrumented, with bodies of size at most `K`, an
  execution that has spent `c` ticks has taken at most `K * (c + 1) + 2`
  steps. It is stated in `TickStatements.v`, as a definition of a
  proposition.
- **Erasing the ticks preserves behavior,** in `EraseSound.v`, since
  2026-12-24. Take a program that can be instrumented, and instrument it
  with any budget. If the program with ticks never goes wrong, every
  behavior of the program as written is a behavior of the program with
  ticks. So the program as written never goes wrong.

`TickStatements.v` and `TickBound.v` also began in the transfer spike,
and moved here on 2026-11-27. The record cites them, and a spike is not
the place for what the record cites.

### What the second theorem asks

`can_be_instrumented`, in `EraseGlobals.v`, has four parts.

| Part | What it says | Why |
|---|---|---|
| `names_are_new` | The program uses none of the three names the instrumentation adds. | It was the statement's one condition until 2026-12-24. |
| Not public | The counter's name is not among the program's public names. | Outside functions see public names. The proof needs it. |
| `counter_not_in_data` | No global variable starts out holding the address of the counter's name. | Without it the theorem is false. |
| `no_jumps` | No function has a jump or a label. | The proof needs it. The first theorem asks it already. |

Until 2026-12-24 the second theorem stood in `TickStatements.v` with the
first part only, and no proof had been tried. `EraseNeedsData.v` proves
that statement false. Its program has a variable that starts as the
address of a name it does not define, the counter's. As written it has
no start-up memory and goes wrong at once. With ticks it starts and
returns. Nothing relied on the statement. clightgen gives no such
program.

### Two theorems beside it

- **The counter counts,** `counter_counts` in `TickCount.v`. An execution
  of a program with ticks, from its start, spends no more ticks than its
  budget. With the first theorem this bounds its steps.
- **The program as written takes no more steps,** `erased_steps_within`
  in `EraseSteps.v`. If the program with ticks never goes wrong, every
  sequence of steps of the program as written, from its start, is matched
  by one at least as long of the program with ticks.

With `bounded_program_terminates` of `StepCount.v`, the four give: a
program whose form with ticks VST has verified ends, and takes no more
steps than `K * (budget + 1) + 2`.
[proofs/adler32_client](../adler32_client/README.md) does that for one
program.

### How the second theorem is proven

A simulation from the program with ticks to the program as written. The
two memories are related by an injection that leaves the counter's block
out. A step of the program with ticks is one step of the program as
written, or a step inside a tick, which the program as written does not
take. The steps left in a tick are the index of the simulation. A tick
that finds its counter at zero is at a jump to a label no function has,
and has no step. Clight is determinate, so CompCert's theorems turn the
simulation round, as for the jumps.

`TickCount.v` goes through the simulation again with what is known of
the counter. Outside a tick nothing writes a block the injection leaves
out. Inside one the temporary holds what was read, the test has shown it
is not zero, and the store writes one less.

### The limits

- **No jump and no label.** A function with forward jumps has them
  removed first, by `Jumps.v`. The two backward jumps of `inflate_fast`
  are not removed by anything proven.
- **Whole programs.** Nothing here is about a function taken alone.
- **A client that sets the counter again is not covered.**
- **Steps of CompCert's semantics of Clight.** Not instructions and not
  time.
- **The owner took the four statements as read on 2026-12-24,** from an
  account of them in plain English. The ledger entry lists them.
- **CompCert's rule in which parameters are temporaries,** the one VST's
  theorem speaks of.

## A preview for the whole library

The census run over the eleven core files of pristine zlib 1.4, on syntax
trees generated on the development machine. Exploratory. Each cell is the
number found, then the number still open.

| File | Left shift | Right shift | Division | Conversion |
|---|---|---|---|---|
| `adler32.c` | 0, 0 | 0, 0 | 2, 1 | 0, 0 |
| `crc32.c` | 11, 11 | 1, 1 | 0, 0 | 0, 0 |
| `compress.c` | 0, 0 | 0, 0 | 0, 0 | 1, 1 |
| `uncompr.c` | 0, 0 | 0, 0 | 0, 0 | 1, 1 |
| `zutil.c` | 9, 0 | 0, 0 | 0, 0 | 4, 4 |
| `inftrees.c` | 3, 3 | 0, 0 | 0, 0 | 0, 0 |
| `inffast.c` | 0, 0 | 0, 0 | 0, 0 | 0, 0 |
| `inflate.c` | 2, 1 | 2, 2 | 0, 0 | 11, 11 |
| `infback.c` | 0, 0 | 0, 0 | 0, 0 | 2, 2 |
| `trees.c` | 56, 49 | 51, 0 | 1, 1 | 2, 2 |
| `deflate.c` | 5, 5 | 8, 2 | 0, 0 | 3, 3 |
| Total | 86, 69 | 62, 5 | 3, 2 | 24, 24 |

So about 100 items are open across the core of the library. The automatic
rules close all 51 right shifts in `trees.c`, where a small unsigned type is
shifted, and all 9 left shifts in `zutil.c`, where constants are shifted.

An earlier count, made with a script, reported fewer right shifts. It looked
at the type of the result. The census looks at how C promotes the operand,
which is what decides whether the shift is a signed one.
