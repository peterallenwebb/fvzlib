# Spike: forward jumps, on the real functions

Run on 2026-12-15 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

The removal of forward jumps is in `GotoElim.v` of
[spikes/transfer](../transfer/README.md). It replaces each jump to a
cleanup label by a copy of the code at the label. It had been run on a toy
function only. The ledger entry
[T0001](../../ledger/T0001-goto-elimination.md) says it will be relied on
for `inflate.c`, `infback.c` and `inffast.c`.

The question was whether it applies to the real functions, what it gives,
and whether VST will then start on the result.

Nothing was proven about any function. T0001 is as unproven as before.

**Since then.** T0001 was proven on 2026-12-21, with the weaker side
condition of this spike: see
[spikes/jumpsproven](../jumpsproven/README.md). What follows is as it was
written on 2026-12-15.

## The answer

**The removal refuses `inflate` as it is written, and applies with a
weaker side condition.** VST then refuses the result anyway, for a reason
that has nothing to do with jumps: seven statements of `inflate` copy a
structure.

1. **The side condition is too strong for `inflate`.** It allows no
   `break` in the code at the label. In `inflate` that code begins with
   the macro `RESTORE()`, which is written `do { ... } while (0)`, and
   clightgen gives that as a loop that ends in a `break`.
2. **A weaker condition admits it.** A `break` or a `continue` is allowed
   where a loop or a `switch` of the copied code itself takes it. The
   result has no jump and no label, and is 3.2 times the size.
3. **`inflateBack` needs no change.** Its code at the label has no loop,
   and the removal applies as it is.
4. **VST refuses three functions for structure copies.** They are
   `inflate`, `inflateBack` and `inflate_table`, with 7, 7 and 4 such
   statements. This was not known. `inflate_table` has no jump, and is in
   a file the README counted among those that need no transformation.
5. **With the copies taken out, VST starts on `inflate`.** That is a
   probe, of a function that is no longer `inflate`. It shows that the
   start refuses nothing else.

## What was built

| File | Contents | Result |
|---|---|---|
| `Leave.v` | The weaker side condition, functions that count, and the probe | One lemma: code the old condition allows, the new one allows |
| `Made.v` | The removal run on `inflate` and `inflateBack`, and tried on `inflate_fast` | 16 statements that Rocq computes |
| `Census.v` | VST's first check, run on every function of the library | 12 statements that Rocq computes |
| `Start.v` | `start_function` tried four ways on `inflate` | Two refusals and two starts. Nothing is proven. |
| `AxiomAudit.v` | What 19 of the results rest on | All closed: no axiom |

The clightgen output for the library's fifteen source files is made at
build time and is not kept.

## The removal

| | `inflate` | `inflateBack` | `inflate_fast` |
|---|---|---|---|
| Statements | 1574 | 910 | 308 |
| Jumps | 37 | 21 | 2 |
| Labels | 1 | 1 | 2 |
| Statements at the label | 94 | 16 | |
| Removal of `spikes/transfer` | Refuses | Applies | Does not apply |
| With the weaker condition | Applies | The same function | Does not apply |
| Statements afterwards | 5014 | 1224 | |
| Jumps and labels afterwards | 0 | 0 | |

- **Statements are counted in the Clight that clightgen gives,** every
  statement but the sequence that joins two. They are not lines of C.
- **The size is what copying costs.** For `inflate`,
  1574 - 37 - 1 + 37 × 94 = 5014. For `inflateBack`,
  910 - 21 - 1 + 21 × 16 = 1224.
- **The made function is the one the removal gives.** It is computed so
  that the names in it stay names, which VST needs, and Rocq checks that
  it equals what the removal function returns.
- **`inflate_fast` was expected not to apply.** Its two labels are inside
  loops and its jumps go backward. That is for the planned spike on
  backward jumps. It was run later: see
  [spikes/backwardjumps](../backwardjumps/README.md).

## The weaker side condition

`straight` of `GotoElim.v` says the code at the label has no jump, no
label, no `break` and no `continue`. `closed` of `Leave.v` says it has no
jump and no label, and no `break` or `continue` that would leave it.

- **Why it should be enough.** The copy must not change what a `break`
  does by where it sits. A `break` that a loop of the copy takes does the
  same wherever the copy is.
- **That is an argument and not a proof.** T0001 would have to be stated
  with this condition, and proven with it.
- **Clight has one more case.** In a loop `Sloop a b`, a `continue` in
  `b` has no step. `closed` does not allow one there.
- **The old condition implies the new.** That is the one lemma here,
  `straight_closed`.

## What else the shape shows

These are counts. No proof was tried on them.

- **Loops that run once.** Of the 116 loops of `inflate`, 85 run their
  body once: `do { ... } while (0)`, as its macros are written. After
  the removal there are 122, and none has a `break` or `continue` of its
  own inside it. Each is its body, run in order. VST would still see a
  loop in each.
- **The `switch` over the state has 33 cases, and 23 can run on into the
  next.** VST's rule for a `switch` gives, for each case, that case and
  every case after it. That is read from VST's source and was not tried.
- **Copies of the code at the label.** The result has 38 of them. Whether
  one proof of that code can serve all 38 was not tried.

## Structure copies

VST's `start_function` begins with a check of the whole body. It refuses
a statement that copies a structure, with the words "internal
structure-copying, a feature of C not currently supported in Verifiable
C".

| Function | File | Copies | Lines of the C |
|---|---|---|---|
| `inflate` | `inflate.c` | 7 | 836, 934, 939, 941, 986, 991, 993 |
| `inflateBack` | `infback.c` | 7 | 338, 433, 438, 440, 487, 492, 494 |
| `inflate_table` | `inftrees.c` | 4 | 130, 131, 243, 304 |

- **Each copies a `code`,** the entry of a decoding table: two bytes and
  a short, four bytes in all. The statements are `here = table[i]`,
  `last = here`, and in `inflate_table` a store of `here` into a table.
- **No other function of the library has one.** The check was run on all
  160 functions that clightgen gives for the fifteen source files: 27 in
  the four files of inflate, 133 in the other eleven. Of the 160, only
  those three are refused by it, and only `inflate`, `inflateBack` and
  `inflate_fast` have a jump or a label.
- **`inflate_fast` has none.** It reads the table through a pointer.
- **One function is refused for another reason.** `gzprintf` takes a
  variable number of arguments, and VST does not allow such a function to
  be defined.
- **Removing the jumps does not help.** The result still has its seven
  copies.

## VST's start, on `inflate`

| Form | `start_function` |
|---|---|
| As clightgen gives it | Refused, for a structure copy |
| Jumps removed | Refused, for a structure copy |
| Jumps removed, copies taken out | Starts, in 3 seconds |
| Jumps left in, copies taken out | Starts, in 1 second |

- **The contract says nothing.** It has no memory in it. It is there so
  that the tactic has something to start from.
- **The start does not look for a jump.** VST's logic allows a jump only
  from a precondition that entails falsehood, as the transfer spike
  found. So a proof would stop at the first jump it reached. That was not
  tried here.
- **After the start, the three local variables whose address is taken are
  there by name:** `here`, `last` and `hbuf`.
- **No step was taken after the start.** The first statement of `inflate`
  is a call, and a step needs a contract for what is called.

## Limits

- **Nothing is proven about behaviour.** T0001 is unproven. The weaker
  condition is ours, and no proof uses it.
- **The probe is not `inflate`.** Taking seven statements out changes the
  function. The probe shows what the start refuses, and no more.
- **The start is the start.** That VST accepts a body there does not show
  that a proof can be carried through it. 5014 statements, 153 loops and
  a `switch` of 33 cases were not stepped through.
- **Nothing was tried for the structure copies.** No transformation that
  copies field by field was written, and no patch. A later spike wrote
  such a transformation: see [spikes/structcopies](../structcopies/README.md).
- **One target and one configuration.** The census is of what clightgen
  gives on x86-64 Linux with the flags of `proofs/zlib.mk`. Code that the
  preprocessor leaves out was not counted.
- **The census counts what one check refuses.** A function it accepts may
  still hold something VST cannot prove. Only `gzprintf` was looked for
  besides.
- **Statements were counted by functions written for this spike,** and no
  one has read them. The counts of jumps agree with those the README gave
  from the C: 37 and 21.

## What was said beforehand

- **That the removal might not handle the real shape, and that the
  theorem to prove would then be another one.** So. The jumps out of a
  `switch` inside a loop were handled. The code at the label was not.
- **That Rocq might be slow on so large a function.** Not so. The file
  that runs the removal compiles in 3 seconds, and the whole spike builds
  in about half a minute.
- **Nothing was said about structure copies.** They were not looked for.

## What it means for the decisions

- **T0001 as written does not cover `inflate`.** Its side conditions say
  the cleanup code has no `break`. Either the entry takes the weaker
  condition, or another transformation first takes the macros that run
  once out of the code. That is for the owner.
- **Structure copies are a second case of the same kind as `goto`.** The
  README's rule for a construct VST cannot express is a transformation on
  the Clight, with a ledger entry, and a patch to the source as the
  fallback. No entry exists for this one. Whether to write one, or to
  patch, or to change VST's check, is not decided.
- **`inftrees.c` is affected, and it has no jump.** The README says the
  twelve files without `goto` have contracts proven directly on the real
  code. For `inflate_table` that does not hold as things stand.
- **The size is not an obstacle to starting.** Whether it is one to
  proving is not known.

## Files

| File | Contents |
|---|---|
| `Leave.v` | The side condition `closed`, the counting functions, the probe |
| `Made.v` | The removal run on the real functions, and what it gives |
| `Census.v` | VST's check on every function of the library |
| `Start.v` | `start_function` on four forms of `inflate` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Translates the library, compiles the files, checks the axioms |

`GotoElim.v` is the one in `spikes/transfer`. It is not copied.

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/forwardjumps
```

It takes about half a minute.
