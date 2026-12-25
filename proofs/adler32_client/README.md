# A whole program that calls `adler32.c`

Written 2026-11-27.

The proofs in [proofs/adler32](../adler32/README.md) are statements in
VST's logic, one function at a time. This directory takes them to
statements about how a program runs, in CompCert's semantics. A library
does not run by itself, so it does that for one whole program.

Nothing here is a claim about zlib. `client.c` is ours.

## What is proven

For the program `client.c`, on the project's first target, x86-64 Linux:

1. **It never goes wrong.** `client_never_goes_wrong`, in `Client.v`. No
   behavior of the program, in CompCert's semantics of Clight, is a wrong
   one: it starts, and it never reaches a state that is stuck.
2. **The remainder in the internal combine function never sees a negative
   operand.** `remainder_operand_not_negative`, in `Guarded.v`. Whenever
   the program is about to run `len2 %= BASE`, `len2` holds a 64-bit
   integer that is not negative. This is about the function as zlib ships
   it, with no test added.

3. **The client with ticks never goes wrong.**
   `ticked_client_never_goes_wrong`, in `ClientTicked.v`, added
   2026-12-24. The program is the client with a tick on entry to every
   function and at every loop iteration, and a counter that starts at 86.
   A tick with the counter at zero is stuck. So no tick of it finds the
   counter at zero. This is about the program with ticks, not the program
   as written. See "The client with ticks".
4. **It ends.** `client_terminates`, in `ClientEnds.v`, added 2026-12-24.
   Every behavior of the program as clightgen gives it is a run that
   returns: it does not go wrong, and it does not run forever. See "The
   client as written ends".
5. **And within a bound.** `client_bounded`, in `ClientEnds.v`. No
   sequence of steps of the program, from its start, is longer than
   59,945. A step is a step of CompCert's semantics of Clight.

All five hold under two hypotheses about external calls, which are in
the statements. See "What they rest on".

## The program

`main` writes nine bytes into a local array and makes seven calls:

| Call | What it exercises |
|---|---|
| `adler32(0L, Z_NULL, 0)` | A null buffer |
| `adler32(start, data, 9)` | A whole buffer |
| `adler32_z(start, data, 9)` | The same, through the other function |
| `adler32(start, data, 4)` | The first four bytes of a larger array |
| `adler32(start, data + 4, 5)` | The last five, at a pointer into it |
| `adler32_combine(first, second, 5)` | The two checksums combined |
| `adler32_combine64(first, second, 5)` | The same, through the other function |

The two combine functions call the internal one, so all five functions of
`adler32.c` run.

`client.c` includes `adler32.c`. It does not link against it. That gives
one Clight program, which is what the theorems speak of. `Client.v` checks
that each of the five functions comes out of that translation as exactly
the syntax tree the contracts are proven for.

## How the result is reached

| File | Contents |
|---|---|
| `client.c` | The program |
| `Client.v` | The five functions are the same ones. `main` meets its contract. The whole program is verified in VST. It never goes wrong. |
| `Guarded.v` | The client with the guarded form of the internal combine function is verified and never goes wrong. So in the client as written no test's condition holds, and the remainder's operand is not negative. |
| `ClientTicked.v` | The client with ticks is what `instrument_program` makes of the client. `main` with ticks meets its contract. The whole program is verified in VST against the contracts with a cost bound. It never goes wrong. |
| `ClientSteps.v` | Every function of the client with ticks has the instrumented form. An execution that has spent `c` ticks has taken at most `689 * (c + 1) + 2` steps. |
| `ClientEnds.v` | The client meets the side conditions of the theorems about erasing ticks. Whatever it does, the client with ticks does. It ends, and no sequence of its steps is longer than 59,945. |
| `AxiomAudit.v` | Every result, with what it depends on printed for the axiom check |

The general theorems are in [proofs/lib](../lib/README.md):
`verified_program_never_goes_wrong` in `Soundness.v`, and `guards_removed`
in `GuardSound.v`. They are about any program. This directory applies
them.

The proof of `main` uses only the contracts of the functions it calls.
Each call has to meet its callee's precondition, so the proof is also a
check that a caller can meet the contracts as written: with a null buffer,
with a whole array, and with a run of bytes inside a larger array.

## The client with ticks

Added 2026-12-24, as the first step of question 7 of Milestone 3.

The contracts with a cost bound, in
[proofs/adler32](../adler32/README.md), were statements in VST's logic
only. `ClientTicked.v` takes them through VST's soundness theorem, for
one program.

- **The program** is `instrument_program (Int64.repr 86) prog`, where
  `prog` is the client as clightgen gives it. `ticked_prog_is` checks
  that by computation. Nothing of it is compiled or shipped.
- **The budget is what `main` may spend:**

  | Spent by | Ticks at most |
  |---|---|
  | `main`'s own tick | 1 |
  | `adler32(0L, Z_NULL, 0)` | 2 |
  | `adler32(start, data, 9)` | 20 |
  | `adler32_z(start, data, 9)` | 19 |
  | `adler32(start, data, 4)` | 20 |
  | `adler32(start, data + 4, 5)` | 20 |
  | `adler32_combine(first, second, 5)` | 2 |
  | `adler32_combine64(first, second, 5)` | 2 |
  | In all | 86 |

- **A budget of 85 is not enough for this proof.** Tried on 2026-12-24
  outside the tree: the last call cannot be shown to have its 2 ticks.
  The contracts give upper bounds, so this does not show that an
  execution spends 86.
- **The five functions of `adler32.c` are not proven again.** Their
  proofs come from `each_function_ticked` in
  `proofs/adler32/WholeFile.v`.

What it does not give by itself:

- **Nothing about the client as written,** and **no bound on steps.**
  `ClientSteps.v` bounds steps by ticks spent, and the contract of `main`
  does not speak of the counter at return. Both come from the theorems of
  the next section.
- **No loop over a full block.** The inputs are 9, 4 and 5 bytes, so the
  loop of `adler32_z` over blocks of 5552 bytes does not run.

## The client as written ends

Added 2026-12-24, as steps 3 to 5 of question 7 of Milestone 3.

Three general theorems, in [proofs/lib](../lib/README.md), carry what is
known of the client with ticks to the client as clightgen gives it. They
are ledger entry [T0002](../../ledger/T0002-tick-instrumentation.md).
`ClientEnds.v` applies them.

- **The client can be instrumented.** `client_can_be_instrumented`: it
  uses none of the three names, does not make the counter's name public,
  has no global variable at all, and has no jump or label. All four are
  checked by computation.
- **The client with ticks spends at most 86 ticks,** by `counter_counts`.
  So by `ClientSteps.v` it takes at most `689 * 87 + 2` steps, which is
  59,945. It never goes wrong, so it ends.
- **Whatever the client does, the client with ticks does,** by
  `erasure_preserves_behavior`. So the client ends: `client_terminates`.
- **The client takes no more steps than the client with ticks,** by
  `erased_steps_within`. So no sequence of its steps is longer than
  59,945: `client_bounded`.

What it does not give:

- **Nothing for another input.** The client's calls are fixed, on
  buffers of 9 bytes at most. The contracts with a cost bound hold for
  every length, and no theorem here carries that to executions.
- **Not a bound in instructions or in time.** CompCert's compiler theorem
  keeps behaviors, so the compiled client ends too. It does not keep a
  count of steps.
- **Not a tight bound.** 689 is the size of the largest function body
  and stands for the steps between two ticks. How many steps the client
  takes is not computed.
- **Nothing of what the functions return.** As in result 1.

## What they rest on

- **Two hypotheses about external calls.** `more_permission_same_call` is
  taken by VST's soundness theorem, and VST does not prove it.
  `inline_calls_deterministic` is ours: VST's theorem says that some
  execution is safe, CompCert asks it of every execution, and the two
  agree only where each step has one outcome. Both are about calls to
  built-in and external functions. This program makes none, but the
  theorems it uses are about all programs.
- **Eleven axioms.** The six the contract proofs use, and the five in
  [audit/execution-axioms.txt](../../audit/execution-axioms.txt), which
  come with VST's soundness theorem and CompCert's semantics. The build
  checks every result here against those two lists.
- **A `main` of a simple shape.** No loop, no label, and a `return` of a
  value on every path. It is what lets us show that `main` returns an
  integer, which CompCert requires of a finished program and VST's theorem
  does not give. `main` with ticks holds a jump, the one a tick makes
  when the counter is zero. `Soundness.v` admits it: with no label in
  `main`, a jump takes no step.
- **Pointers of 64 bits.** Used in the same place.

## Limits

- **One program.** Seven calls, nine bytes. Nothing here says what another
  caller does. For another caller the same general theorems apply, once
  that caller is verified.
- **Safety only.** The statement about executions is that the program does
  not get stuck. What the functions return is in their contracts, and the
  proof of `main` uses it, but no returned value appears in the final
  theorem. `main` returns 0 whatever the checksums are.
- **One translation unit.** Nothing here is about linking separately
  compiled files.
- **A bound on steps for this program only.** Since 2026-12-24 the
  program is shown to end, in at most 59,945 steps of CompCert's
  semantics of Clight. There is no theorem that a call of `adler32` from
  another caller terminates, and none that bounds time or instructions.
  See "The client as written ends".
- **CompCert's semantics of Clight.** Not ISO C, and not the code gcc
  produces.
- **Not shown from the guarded program alone: that the original is safe.**
  `guards_removed` carries facts from the guarded program to the original.
  That the original never goes wrong is proven separately, from the
  contracts of the functions without guards.

## One thing about the tools

A first version of `client.c` named two local variables `joined` and
`joined64`. VST's tactic for a function call did not finish, in several
minutes, on the call whose result went to `joined64`. Every stage of the
tactic that we timed separately was fast. With the variables renamed to
`both` and `wide` the same call takes a fraction of a second. We have not
found the cause. If a proof step that should be instant does not return,
try renaming the variable.

## Building

At the top of the repository, in the toolchain container, after
`make check` and `make -C proofs/adler32`:

```
make -C proofs/adler32_client
```

It takes under a minute. `make full` runs it.
