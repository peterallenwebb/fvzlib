# Spike: what a program hands to an outside function, in CompCert's words

Run on 2026-12-23 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

**Changed on 2026-12-24.** `OutsideSound.v`, `Declared.v` and
`ReachSound.v` are no longer copied here. They are now in
[`proofs/lib`](../../proofs/lib/README.md), by the owner's word of that
day. The rest of the spike is as it was, but for the lines that read
them.

Done on the night of 2026-12-22 to 23, while the owner was away, and
not put to the owner beforehand. **It is about a small program of ours,
and not about zlib's client.** A client of zlib that did the same would
have a new contract, and by the owner's decision of 2026-12-20 that is
put to the owner first.

## The question

The statements about executions that this project has for a client of
zlib say that the program does not go wrong, and no more. What a
function computed is in VST's postconditions, and is not carried.
Whether "does not get stuck" is the statement wanted is an open
question of the owner's.

**Can a statement about executions say what a program computed?**

Two facts about VST's theorem for a whole program were read off during
[the spike on bytes](../outsidebytes/README.md).

- **It cannot carry what `main` returns.** The condition it takes on
  the exit of the program is asked of every value `main` could return,
  with every memory. So it cannot tell one returned value from another.
- **It does carry the precondition of every call of an outside
  function.** A state the program reaches is safe, and a safe state at
  such a call is one where the precondition holds.

So the way open is: the program hands what it computed to an outside
function, and the contract of that function says what it is handed.

## The answer

**Yes, on one small program, in two forms.**

**1. Of the memory at the call.** `reported_bytes`, in `Carried.v`:

```
more_permission_same_call -> inline_calls_deterministic ->
outside_functions_meet prog ->
forall s, reachable prog s ->
forall targs tres cc args k m,
  s = Callstate (External report_ef targs tres cc) args k m ->
  exists b ofs,
    args = [Vptr b ofs; Vlong (Int64.repr 16)] /\
    Mem.loadbytes m b (Ptrofs.unsigned ofs) 16
    = Some (repeat (Byte Byte.zero) 16)
```

In every execution of the program, at every call of `report`, the first
argument is a pointer, the second is 16, and CompCert's memory holds
sixteen zero bytes at the pointer.

**2. Of what is seen from outside.** `seen_in_behaviours`, in `Seen.v`:

```
more_permission_same_call -> inline_calls_deterministic ->
outside_functions_meet prog ->
report_emits ->
quiet memset_ef -> quiet zcalloc_ef -> quiet zcfree_ef ->
builtins_quiet toy_builtins ->
forall beh, program_behaves (semantics2 prog) beh ->
forall t, behavior_prefix t beh -> Forall good t
```

In every behaviour of the program, every event that names `report`
carries sixteen zero bytes. `good e` says that of one event. A
behaviour is what CompCert's theorem about compilation keeps: the
events a program emits, to the end or without end, and how it ends.

**Neither conclusion has anything of VST in it.**

- **The program** is that of [spikes/outsidealloc](../outsidealloc/README.md)
  with one call more. It gets a block of sixteen bytes from `zcalloc`,
  sets it to zero with `memset`, hands it to `report`, reads a byte,
  and gives the block back to `zcfree`. All four functions are outside
  the program.
- **The contract of `report`** says that it is handed sixteen bytes
  that are zero, and gives them back as they were. It is where the
  program's output is said.
- **`report_program_never_goes_wrong`** is there too, as for the
  program before.

## How the first is had

Three steps, each one lemma that is about any program.

| Step | Lemma | What |
|---|---|---|
| Every state a verified program reaches is safe | `reachable_osafe`, in `ReachSound.v` of the spike on bytes | From VST's theorem and the hypothesis about outside functions |
| A safe state at a call of an outside function has the call's precondition | `osafe_cases`, in `OutsideSound.v`; `add_funspecs_ext_spec`, in `ExtSpec.v` | The precondition is the contract's, on a part of VST's memory |
| An array of bytes that VST's memory holds can be loaded from CompCert's | `array_in_memory`, in `ArrayLoaded.v` | By the lemmas about known bytes of the spike on bytes |

## What is seen from outside

CompCert says nothing of what a function outside the program emits. So
hypotheses about events are taken, in CompCert's words.

| Hypothesis | What it says |
|---|---|
| `report_emits` | A call of `report` with a pointer and 16 emits one event. The event names `report` and carries the sixteen bytes that memory holds at the pointer, and what the outside world answered |
| `quiet memset_ef`, `quiet zcalloc_ef`, `quiet zcfree_ef` | A call of that function emits no event that names `report` |
| `builtins_quiet toy_builtins` | The same of the builtins the program declares, by name. `report` is not one of them, nor is any of the three |

- **No other function is asked what it emits.** VST's proof says that an
  outside call the program makes is of one of the four: `pre_which`.
  The program has no builtin statement, so any other call is of a
  function it declares: `Declared.v`, of the spike on bytes. And of the
  declared functions whose calls VST runs as a step, CompCert defines
  what each emits, but for a builtin: `declared_inline_quiet`.
- **`seen_reports`** says it of every run from the start of the
  program. Each step of a run emits nothing, or is a call. A call of
  `report` is at a safe state, so the memory holds the sixteen zero
  bytes, and `report_emits` puts those in the event.
- **`seen_in_behaviours`** says it of every behaviour, and of a
  behaviour that never ends too: every finite start of its events is
  the start of the events of some run.

**Two hypotheses of earlier forms asked the impossible.** Both were
found by asking whether the hypotheses can hold, and neither was
committed.

- **The first form of `report_emits` fixed the answer in the event to
  zero.** CompCert assumes of every outside function that if it can
  emit an event with one answer from the outside world, it can emit it
  with any other answer of the same type. With the answer fixed, no
  function that returns could have met the hypothesis. The answer is
  now left open.
- **The first form of the hypothesis about builtins contradicted
  `report_emits`.** It said that no builtin CompCert does not know
  emits an event that names `report`. CompCert gives such a builtin the
  relation of the outside function of the same name, and `report` is
  such a name. So wherever `report` is called and returns, the two
  could not both hold: `first_form_contradicts`, in `SeenCanHold.v`.
  The theorem under them said nothing of any run in which `report` is
  called. The builtins are now named, and `report` is not among them:
  `four_are_not_builtins`.

The same mistake was in the spike on bytes, and is put right there.

**`report_emits` can hold.** `report_sem`, in `SeenCanHold.v`, reads
the bytes it is handed, emits them in one event with whatever integer
the world answers, and changes nothing. `report_sem_ok`: it has all ten
properties CompCert assumes of an outside function.
`report_sem_emits`: it does what `report_emits` asks.

## What was tried against it

**Eight wrong versions.** All fail.

| | What was changed | The proof |
|---|---|---|
| P1 | The program reports before it sets the bytes | The call of `report` is left to show that bytes of which nothing is known are zero |
| P2 | The contract of `report` says fifteen zero bytes and a one | The call of `report` is left to show that sixteen zero bytes are those |
| P3 | The first theorem says the bytes are ones | Fails where the bytes loaded have to be the bytes the contract says |
| P4 | The first theorem is about a call of `memset` | Fails: the precondition of `memset` says nothing of what the bytes hold |
| P5 | A relation for `report` that fixes what the world answers | Fails at the property that it takes any answer |
| P6 | The second theorem says the events carry ones | Fails where the event has to carry the bytes memory holds |
| P7 | Nothing is assumed of what `memset` emits | Is left to show that a call of `memset` emits no event that names `report` |
| P8 | No builtin is asked to be quiet | Is left to show that a builtin the program declares emits no event that names `report` |

- **For P1, P2, P7 and P8 what is left is false or cannot be shown, and
  is not proven false.**
- **P7 and P8 were run on the files as they are now.**
- **P5 first failed for a reason of no weight,** names in the script
  that no longer matched. The script was changed and it was run again,
  twice.
- **The wrong versions are not kept.**

## Limits

- **A small program of ours.** Nothing here is about zlib.
- **Neither theorem says that `report` is called,** nor how often. A
  program that never called it would have the same two theorems. VST
  proves nothing about whether a program ends.
- **It is not shown that all the hypotheses can hold together.** Two
  forms that could not were found by looking, which is no proof that
  this one can. `report_sem` changes nothing, which is what the
  contract of `report` asks, but that it meets the contract is not
  proven. The relations of the spike on bytes for the other three emit
  nothing and have one result, but they are not brought here. Of
  `more_permission_same_call`, what can be proven of what it asks is
  shown there of those three, and not of `report_sem`.
- **The hypothesis that an inline call has one result speaks of
  `report` too,** as of every outside function: see the spike on bytes.
  `report_sem` has one result, whatever the world answers.
- **The hypothesis about outside functions is in VST's words.** The
  models of the spike on bytes would do for three of the four, and
  `report` would need one. Not done here.
- **The output is said in the contract.** A reader has to read the
  contract of `report` to know what is claimed. The claim is then
  restated without VST in the two theorems.
- **The event carries each byte as a number.** A byte that is not a
  number, such as a part of a pointer, is carried as zero. The sixteen
  bytes here are numbers.
- **The program is not transformed.** It has no jumps to remove and no
  structure copies to split. For a client of zlib the first theorem
  would be about the program after the two transformations, whose
  theorems are about behaviours and say nothing of states. The second
  is about behaviours, and those theorems would carry it.
- **No one but its author has read it.**
- **One target.**

## For a client of zlib

Not begun. It would be the client of
[spikes/initclient](../initclient/README.md) with one call more,
`report(out, 2)` after `inflate`, and a contract for `report` that says
the two bytes are the data of the stored block. The proofs of zlib's
functions would stand as they are: only `main`, the whole program and
the last step are about the client.

**That contract and that client are for the owner to read first.** A
draft and a reading guide were prepared in scratch. They are not in the
repository.

## Files

| File | What it holds |
|---|---|
| `report.c` | The small program |
| `Contracts.v` | The four contracts, and the proof of `main` |
| `Assumed.v` | The whole program verified in VST, for any token |
| `ArrayLoaded.v` | From VST's array of bytes to CompCert's memory |
| `Carried.v` | That the program never goes wrong, and what memory holds at a call of `report` |
| `Seen.v` | What is seen from outside: the hypotheses about events, and the two theorems |
| `SeenCanHold.v` | A relation for `report` with CompCert's ten properties that emits as asked; and that the first form of the hypotheses contradicted itself |
| `AxiomAudit.v` | 21 results with what each rests on |

`report_clight.v` is made by clightgen. `OutsideSound.v` is a copy of
the file in `spikes/outsidecall`. `ExtSpec.v`, `ExtNames.v`,
`BytesAt.v`, `BytesData.v`, `MemBytes.v`, `SetGet.v`, `Declared.v` and
`ReachSound.v` are copies of the files in `spikes/outsidebytes`,
compiled here against this program's `OutsideSound.v`.

**Axioms.** The six of `audit/allowed-axioms.txt` and the five of
`audit/execution-axioms.txt`, and no other.

## Building

```
make -C spikes/outsidereport
```

It needs the pinned toolchain, including VST. It builds `proofs/lib`
first. Its own files take about a minute and a half.
