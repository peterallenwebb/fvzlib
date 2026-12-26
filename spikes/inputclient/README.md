# Spike: a client that takes its input from outside the program

Run on 2026-12-25 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

Tried outside the tree in the night of 2026-12-24 to 25, while the owner
was away, and brought into the tree on 2026-12-25 by the owner's
decision of that day. **It is about a small program of ours that calls
`adler32_z`, and not about a client of `inflate`.**

**The client, the contract for `next` and its model are accepted by
the owner, as written, for this spike.** Decided on 2026-12-25, on a
collaborator's review: see [The owner's answer](#the-owners-answer).
The section [For the owner to read](#for-the-owner-to-read) is the
guide as the reviewer had it.

## The owner's answer

**"Yes, adopt all five".** Said on 2026-12-25. The owner's
collaborator, a language model, had read the section for the owner
against the C, the definitions and the statements:
[its review](../../docs/reviews/inputclient-review.md). It found no
defect and made five recommendations. Asked whether they are adopted
as the owner's decisions, the owner answered as above. The five:

1. **The client, the contract and the model are accepted as written,
   for this spike.**
2. **This is the approach for later clients that take bounded input
   from outside:** a value a call, in a loop outside `main`, into a
   room of a stated size.
3. **"Every input" is qualified,** until there is a theorem that every
   sequence of bytes is read by some execution. See below.
4. **A later claim of functional correctness has to relate the input
   received to the output produced.** The contract of `take` here says
   only that some bytes of the returned length are in the room.
5. **The two unresolved hypotheses stay open, by name:**
   `more_permission_same_call`, and that each declared builtin has one
   result. The reviewer's word was "unwitnessed". By the owner's
   decision of the same day the record says "unresolved", the second
   with partial support.

**What "every input" does and does not mean here.** The review tells
three claims apart:

| Claim | Shown? |
|---|---|
| Every execution that the assumed `next` allows ends within the bound | Yes, under the three hypotheses |
| There is a relation for `next`, with CompCert's ten properties, that allows every byte and the end of input at each call | Yes: `a_semantics_exists` |
| For every sequence of up to 4096 bytes there is an execution that reads exactly that sequence | No. No theorem here says it |

A `next` that always answers -1 meets the model as well, and under it
the program reads nothing. The reviewer proved that in Rocq. The
assistant did not run that proof; it follows from the model, which
allows any answer from -1 to 255 and asks for none. So the answer
below, "yes, for every input up to a stated size", says too much as it
was first written, and is corrected.

**What the review notes and the owner was not asked to decide.**

- **The room of 4096 bytes never reaches the main loop of
  `adler32.c`,** which begins at 5552 bytes. The reviewer would in time
  make the room at least 11,105 bytes, for two whole rounds of that
  loop and a rest. The proof would change: it uses `n / 5552 = 0`.
- **-1 as the project's sign for the end of input.** The reviewer
  would say so outright, and have any adapter to a real input function
  turn its own signs for end and for error into it.

## The question

The claim for `adler32.c` says that one program ends: a client that
calls the five functions on buffers of nine bytes at most, which are
written into the program. On 2026-12-24 the owner asked whether the
theorems say that each function ends. They do not. They say it of a
whole program, because CompCert's executions start at `main`.

**Can one program stand for every input, by taking its input from
outside itself?**

## The answer

Yes, in this sense: whatever `next` answers within its contract, up to
a stated size, the program ends within one bound. (As first written
this said "Yes, for every input up to a stated size". Corrected on
2026-12-25 after a review: that every sequence of bytes is read by some
execution is not shown. See [The owner's answer](#the-owners-answer).)

- **The program** ([input.c](input.c)) reads up to 4096 bytes from an
  outside function `next`, a byte a call, and calls `adler32_z` on what
  it read.
- **Every behavior of it is a run that returns** (`fed_terminates`),
  **in at most 3,014,377 steps** (`fed_bounded`). The statements are
  about the program as clightgen gives it, with no tick in it.
- **What is assumed of `next` is about the bytes of memory:** it leaves
  memory as it was and answers a number from -1 to 255. Nothing says
  which.
- **That assumption can hold of a function that reads.** A relation
  with CompCert's ten properties meets it and gives every one of those
  answers from any memory (`a_semantics_exists`).
- **The proofs of `adler32.c` with ticks are used as they are.** No
  file of `proofs/lib` or `proofs/adler32` changed.

## Why a byte a call

The first trial had an outside function `fill(buf, cap)` that writes up
to `cap` bytes in one call. It was verified, and a relation with the
ten properties met what was assumed of it. But the relations found
either read nothing or read four bytes.

**One call of an outside function can bring in one value, and no
more** (`one_value_per_call`, in [OneValue.v](OneValue.v)). CompCert
asks ten properties of the relation of every outside function, and
asserts them of every such function by an axiom. Two of the ten are:

- the memory after a call is fixed by the call's trace, and
- a call's trace has one event at most.

So two results of the same call from the same memory that leave
different memories have traces of one event each, and the two events
differ only in the one value the event carries. That value is 64 bits
at most. A `fill` that brings in 4096 arbitrary bytes in one call has
no relation with the ten properties.

A client that takes arbitrary input therefore takes it a value at a
time. The loop is in a function of its own, `take`, because the theorem
of `proofs/lib/Soundness.v` asks a `main` with no loop.

## For the owner to read

Three things are new and are the owner's to read: the client, the
contract for `next`, and the model of `next` in bytes. They are 33
lines of C and two definitions in Rocq.

### 1. The client, `input.c`

```c
extern int next(void);

uInt take(Bytef *buf, uInt cap) {
    uInt i = 0;
    int c;
    while (i < cap) {
        c = next();
        if (c < 0) break;
        buf[i] = (Bytef)c;
        i++;
    }
    return i;
}

int main(void) {
    Bytef data[4096];
    uInt n;
    uLong sum;
    n = take(data, 4096);
    sum = adler32_z(1L, data, n);
    return 0;
}
```

- **`next`** is not defined. It stands for whatever gives the program
  its input.
- **`take`** asks `next` for a byte until the room is full or `next`
  answers a negative number.
- **`main`** computes the checksum of what was read and returns 0. The
  checksum is not handed to anything. This spike is about ending, and
  not about what is computed.

**What to ask of it.** Is this the shape a client that reads input
should have? A real client would call `read` or `fread` for a buffer at
a time. The section above says why this one cannot.

### 2. The contract for `next`, in VST's words

In [NextModel.v](NextModel.v):

```
Definition next_funspec : funspec :=
  WITH u : unit
  PRE [ ]
    PROP () PARAMS () SEP (has_ext tt)
  POST [ tint ]
    EX c : Z,
    PROP (-1 <= c <= 255) RETURN (Vint (Int.repr c)) SEP (has_ext tt).
```

In plain words: `next` takes no argument and needs no memory. It
returns some number from -1 to 255, and the caller learns nothing more
about which.

- **`has_ext tt`** is VST's token for the outside world. Here it says
  nothing. It is carried because the proof that the contract follows
  from the model needs it to rebuild VST's memory after the call.
- **The contract is not assumed.** It is proven from the model below
  (`model_next_meets`), under the hypothesis that the real `next` does
  what the model does.

**What to ask of it.** The client tests `c < 0` and stores `(Bytef)c`.
With the answer held to -1..255, the stored byte is the answer. A
`next` that could answer 300 would have it cut to 44, and one that
could answer -2 would be taken for the end. Is -1..255 the right
range, as `getchar` has it?

### 3. The model of `next`, in CompCert's words

```
Definition model_next (args : list val) (m : mem) (v : val) (m' : mem) : Prop :=
  args = nil /\ m' = m /\ exists c : Z, -1 <= c <= 255 /\ v = Vint (Int.repr c).
```

In plain words: called with no argument from a memory `m`, `next`
leaves the memory exactly as it was, and its result is the 32-bit
integer of some number from -1 to 255.

The hypothesis that the statements about executions take is
`behaves_as next_ef model_next`. It says of CompCert's relation for the
outside function named `next`:

- wherever the model has a result, which is every call with no
  argument, the real function has one, so `next` never gets stuck; and
- every result of the real function is one the model allows.

**What it leaves out.**

- **It does not say `next` returns the same thing twice,** nor that it
  does not. The witness below gives every answer from any memory.
- **It says nothing of the trace.** The events a call of `next` shows
  are whatever the real function shows.
- **It says nothing of how long `next` takes.** A call is one step.

**Where it is most likely to be wrong.** "Leaves memory exactly as it
was" is strong. A real input function keeps a position and usually a
buffer, in memory of its own. The model fits only if that memory is not
part of CompCert's memory for this program, as an operating system's
would not be. A `next` written in C and linked in would be part of the
program and would need to be verified, not assumed.

## What is proven, and under what

| Result | File | Says |
|---|---|---|
| `one_value_per_call` | `OneValue.v` | Stated above. Needs CompCert only |
| `model_next_meets` | `NextModel.v` | A function that does what the model does meets the contract |
| `ticked_body_take`, `ticked_body_main` | `InputTicked.v` | `take` and `main`, with ticks, meet their contracts. `take` on a room of `cap` reads `n` bytes and spends `n + 2` ticks |
| `fed_ticked_verified` | `InputProg.v` | The whole program with ticks is verified, with a counter that starts at 4374 |
| `fed_outside_from_bytes` | `InputBytes.v` | The hypothesis in CompCert's words gives the one in VST's words |
| `fed_terminates`, `fed_bounded` | `InputEnds.v` | Every behavior of the program as written is a run that returns, in at most 3,014,377 steps |
| `next_sem_ok`, `next_sem_behaves`, `next_sem_reads`, `a_semantics_exists` | `NextCanHold.v` | The hypothesis about `next` can hold, by a relation that reads |

**The budget.** 4374 ticks: 1 for `main`, 4098 for `take` on a room of
4096, and 275 for `adler32_z` on 4096 bytes at most. The bound on steps
is 689 × 4375 + 2, where 689 is the size of the largest function body.

**The three hypotheses** of `fed_terminates` and `fed_bounded`:

1. `more_permission_same_call`, which is VST's own. It is not shown to
   be one that can hold.
2. `declared_inline_one_result`: each builtin the program declares has
   one result from a given memory. It is unresolved, with partial
   support: a choice of outside functions with one result at every
   name exists (`spikes/outsidebytes/CanHold.v`), and it is not shown
   of CompCert's own relation. The older
   hypothesis, `inline_calls_deterministic`, asks one result of every
   function CompCert does not know, and so is false of a `next` that
   reads. A client that reads input needs this narrower one.
3. `behaves_as next_ef model_next`, described above. It has a witness.

**The witness.** `next_sem` answers the value that its one event
carries, or -1 if that value is 256 or more, and leaves memory as it
was. It has the ten properties. `a_semantics_exists` gives a relation
for every name and signature at once, with the ten properties at every
name, under which the hypothesis holds and `next` gives every answer
from -1 to 255 from any memory. At every other name it is the relation
with no result.

## Limits

- **The bound is for the room, not for what was read.** The budget is a
  constant of the program, so a run that reads nothing has the bound of
  one that reads 4096 bytes. A program that reads until its input ends
  has no such bound, and is not covered.
- **4096 bytes at most.** The room is an array in `main`. A larger room
  is a larger budget and the same proof, which is not tried.
- **It is said of this program,** and not of every caller of
  `adler32_z`. It covers every input of up to 4096 bytes that `next`
  can give, and a `next` that gives only some of them meets the
  hypothesis too. The cost of `adler32_z` as a function of the length is in
  its contract and is used here.
- **Two of the three hypotheses are unresolved,** the second with
  partial support, as said above.
- **The witness is one choice of relations.** It shows the hypothesis
  about `next` is not contradictory. It does not show that a real
  input function meets it.
- **Steps are CompCert's steps of Clight,** and a call of `next` is one
  step however long it takes.
- **Nothing is said of what the program computes.**
- **It reads built files of two other spikes,** `outsidebytes` and
  `poolclient`, for how VST's memory is rebuilt after a call that
  changes nothing. Those files are not in `proofs/lib`.
- **No one but the assistant has read the statements.**

## Wrong versions

`make` checks that each of three wrong versions fails, and where.

| Version | Change | Fails |
|---|---|---|
| `WrongBudget.v` | The counter starts at 4373 | At the cost of the call of `adler32_z` |
| `WrongTake.v` | `take`'s contract asks `cap + 1` ticks | At the tick of the loop |
| `WrongModel.v` | The model does not say memory is unchanged | Where memory after the call is rebuilt |

The first two are made by the Makefile from `InputTicked.v`, each by
one change. The third is kept.

## What was said beforehand

- **"The client with outside input is the shorter route" to a
  statement for every input.** So: two programs, in one night.
- **Not foreseen:** that one call brings in one value. The first
  program was written with a `fill`, and the first model of `fill`
  asked too much: it had a result on a pointer to nothing.

## Files

Nine Rocq files of 1,139 lines, the audit, and the client. The spike
builds in about two minutes and holds 2.3 GB at most. `AxiomAudit.v`
prints 18 results: 7 are closed, and 11 rest on axioms of the two
allowed lists and on no other.

| File | Lines | What |
|---|---|---|
| `input.c` | 33 | The client |
| `OneValue.v` | 37 | What one call can bring in |
| `NextModel.v` | 92 | The model, the contract, and that one gives the other |
| `InputTicked.v` | 309 | The program with ticks, the contracts, and the proofs of `take` and `main` |
| `InputProg.v` | 42 | The whole program with ticks, verified |
| `InputSafe.v` | 116 | The program with ticks never goes wrong |
| `InputBytes.v` | 108 | The hypothesis about `next` in CompCert's words |
| `InputEnds.v` | 217 | The program as written ends, within the bound |
| `NextCanHold.v` | 126 | The hypothesis about `next` can hold |
| `WrongModel.v` | 92 | A wrong model, which fails |

No zlib crash, out-of-bounds access, hang or interpreter report was
found.
