# Spike: one proof script for several forms of a function

Run on 2026-12-11 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18, and VST 2.17.
Exploratory. `make full` builds it. Nothing the record cites lives here,
and the proofs in `proofs/adler32` are as they were.

It was run in two parts on the same day. The first joined proofs that
existed. The second changed how a script is brought into a form's file,
and then wrote one proof this way from the start, for a function of
`inflate.c`. What the second part changed and found is under
[A proof written this way from the start](#a-proof-written-this-way-from-the-start).

## The question

A function of zlib is proven in more than one form: as it is, with ticks
added for the cost, and with guards added for the arithmetic that VST does
not check. For `adler32.c` each proof was written out by hand, and the
proof of one form repeats the proof of another. The README has this as the
first of its open decisions: how to stop writing each proof two or three
times.

Can one script be run against every form of a function?

## What the proofs written by hand differ in

They were compared line by line first.

| Proofs compared | Lines | What differs |
|---|---|---|
| `adler32_z` with a buffer, plain against ticked | 404 and 444 | 162 lines, of five kinds |
| Internal combine function, plain against ticked | 105 and 106 | 14 lines, of the same kinds |
| Internal combine function, plain against guarded | 105 and 129 | One block of 24 lines, added at the guard |

The five kinds, for the proof of `adler32_z` with ticks:

- **A step at each tick.** Six of them.
- **The counter in each invariant.** Each of 22 invariants and
  postconditions has one more local fact, the global variables, and one
  more clause of memory, the counter and what it holds.
- **One more witness** where a postcondition is proven, for the ticks
  used. Three places.
- **One more closing step** after an entailment, in eleven places.
- **Facts of arithmetic about the cost.** Seven are brought in.

No step of the plain proof is done otherwise in another form. The other
forms only add to it.

## What was tried

One file holds the script of a function. A small file for each form says
what the form is. The two are put together and compiled as one file.

- **`Forms.v`** has what a script needs. A form is two booleans, whether
  the function has ticks and whether it has guards.
  - `tick_form` and `guard_form` are the steps at a tick and at a guard.
    Where the form has none, they do nothing.
  - `locals` and `counter` add the counter to an invariant where the form
    has ticks. `if_ticks` does the same for a fact about the cost. Before
    VST sees an invariant they are computed away, so VST sees an ordinary
    invariant, with the counter or without.
  - `spent_form` gives the witness for the ticks used.
  - `cost_only_form` runs a step only where the form has ticks.
  - `call_form` and `result_form` are for a call of a function proven in
    the same form.
- **A script** is a lemma and its proof, with bullets and braces as in any
  proof. It names the function, the contract and the form by four or six
  short names that the form's file sets.
- **A form's file,** such as `ZPlain.form`, has what the script needs
  from other files, and sets those names.
- **`form.py` puts the two together.** It writes the form's file and then
  the script into one file, such as `made_ZPlain.v`, and compiles it.
  When Rocq reports a line of that file, `form.py` prints which line of
  the script or of the form's file it is. The files it makes are not kept
  in the repository.
- **The first part used Rocq's `Load`** in place of `form.py`. With
  `Load`, a failing step was reported at the line of the `Load`, and
  finding it meant putting the two files together by hand. The second
  part does that at every build.

## What was proven

Ten lemmas, from four scripts. Each rests on the six allowed axioms,
which `AxiomAudit.v` and the axiom check confirm. The first three scripts
are of the first part. The fourth is under
[A proof written this way from the start](#a-proof-written-this-way-from-the-start).

| Script | Lines | Forms | By hand, the same forms |
|---|---|---|---|
| `script_adler32_z_buffer.v` | 460 | Plain, ticked | 848 lines in two proofs |
| `script_combine_internal.v` | 138 | Plain, ticked, guarded, and guarded with ticks | 340 lines in three proofs, and no proof of the fourth form |
| `script_combine_exported.v` | 29 | Plain, ticked | 8 and 20 lines |
| `script_syncsearch.v` | 139 | Plain, ticked | No proof by hand |

- **The statements are those proven by hand, to the letter.** `Same.v`
  compares, for each of the seven forms that `proofs/adler32` has a proof
  of, the statement of the lemma from the script with the statement of the
  lemma written by hand. It does not compile unless they are the same
  term. It also shows that the comparison can fail.
- **A form that had no proof.** `CBothForm.v` makes the internal combine
  function with its guard and with ticks, by adding ticks to the guarded
  function. The script proves the contract with a cost bound for it, with
  no line added for that form. It is the form a function of inflate would
  be proven in, if one proof were to carry both the cost and the arithmetic
  that VST does not check.
- **A call.** `adler32_combine` calls the internal function. With ticks
  the witness of the call, what the call gives back, and the witness of
  the postcondition each have one part more. One script covers both forms.
- **The plain form does not rest on the cost.** In a copy of the script
  one invariant was given a wrong cost, `t - 1 - 2 * j` for `t - 1 - j`.
  The plain form was still proven. The ticked form failed at the next
  tick. The copy is not kept.
- **No slower.** One run each, on one machine:

  | Form of `adler32_z` | From the script | The file written by hand |
  |---|---|---|
  | Plain | 63 seconds | 65 seconds, `Verif.v` |
  | Ticked | 75 seconds | 80 seconds, `VerifTicked.v` |

  The files written by hand hold one or two small proofs more, so the
  times are not of the same work exactly. These times are of the first
  part, with `Load`. The whole spike, with both parts, builds in about
  three and a half minutes.

## How the scripts were made

Not by hand, for the most part, and not from nothing.

- **The script of `adler32_z` is the ticked proof of `VerifTicked.v`.** A
  small program rewrote its 22 invariants and renamed four tactics. Twelve
  steps were then changed one by one: the first step, three witnesses, one
  postcondition, and seven facts about the cost. It was proven in both
  forms on the first run that got past Rocq's parser.
- **The script of the internal combine function** was made the same way
  from `CombineTicked.v`, with the guard of `CombineGuarded.v` put in as
  one step.
- **The script with the call** was written by hand, from the two proofs
  in `Combine.v` and `CombineTicked.v`.

So what the first part showed is that proofs which exist can be joined.
The second part wrote one from the start.

## A proof written this way from the start

The function is `syncsearch` of `inflate.c`: 15 lines, one loop over a
buffer, a count kept through a pointer, and a branch of three ways. It
looks for the four bytes 0, 0, 255, 255, for `inflateSync`. Nothing of
`inflate.c` had been proven, so there was no proof to copy from.

**What was built for it**

- **`inflate.c` was given to clightgen,** for the first time. It is
  translated at every build with the flags of `proofs/zlib.mk`, to 12,989
  lines of Rocq, which compile in about a second.
- **`SyncModel.v` says what the function computes,** as a function in
  Rocq written from the C: the count after one byte, and the count and
  the number of bytes read after a buffer.
- **`SyncSpec.v` has the two contracts.** The plain one says that the
  call is memory safe, leaves the buffer as it was, stores the model's
  count and returns the model's number of bytes read. The one with ticks
  says the same and that at most the length plus 2 ticks are spent:
  that is a bound on the counter the program with ticks keeps, and not
  on steps of Clight, nor does it say the function ends. The
  function with ticks is computed by `instrument_function`.
- **`script_syncsearch.v` is the proof,** 139 lines, with six
  assertions: the loop's invariant, what holds after the loop, and one
  after each of four conditionals.

**What was proven**

- **Both forms, from the one script.** The plain form compiles in about
  4 seconds and the form with ticks in about 6.
- **The two contracts are two forms of one.** `SyncCheck.v` makes the
  contract with ticks from the plain one by `with_ticks`, as
  `CostContractProof.v` does for `adler32.c`, and proves that the written
  one and the made one each follow from the other.
- **The guard transformation adds nothing to this function.** Its
  arithmetic is unsigned. `SyncCheck.v` computes that the guarded
  function is the function as it is. So there is no third form to prove,
  and this part says nothing new about guards.

**What depends on the form in the script**

| What | Places |
|---|---|
| A step at a tick | 2 |
| The counter in an assertion | 6 |
| The witness for the ticks used | 1 |
| A closing step after an entailment, for the counter | 12 |
| A fact about the cost | 2 |

The other steps are the same for both forms.

**What writing it showed**

The proof took about seventeen compile runs, most of them of both forms. At
each run the goals that were printed were the same in the two forms but
for the counter. Three things went differently in the two forms.

- **A step that does nothing cannot stand as a sentence of its own**
  where the other form has left no goal. After an entailment the plain
  form is often done, and the form with ticks has the counter left. So
  the closing step is written `entailer!; count` and not as two
  sentences.
- **After the `return` the plain form has no goal left, and the form
  with ticks has one,** for the witness of the ticks used. The last line
  is written with `all:` so that it runs on whatever is left.
- **One fact is needed by the form with ticks only:** that no more
  bytes are read than the buffer has.

**A failing step is found.** Every failure of those runs was reported
with its line in the script. Where a step leaves something unproven,
Rocq reports the end of the bullet, and not the step.

**Wrong versions fail.** Four were tried in copies, which are not kept.

| What was made wrong | Plain | Ticked |
|---|---|---|
| The counter in the loop's invariant, `t - 1 - 2 * i` for `t - 1 - i` | Proven | Fails at the tick in the loop |
| The witness for the count after one more byte | Fails | Fails |
| The translated C, `3 - got` for `4 - got` | Fails at that branch | Fails at that branch |
| The model, `3 - got` for `4 - got` | Not reached | Not reached |

For the last, a lemma about the model in `SyncSpec.v` fails before any
script is run, so it says nothing of the script.

## Limits

- **Four small functions.** The largest has two loops, one inside the
  other, and 22 invariants. The one written from the start has 15 lines
  and one loop, with no call, no guard, no `switch` and no `goto`. The
  functions of inflate that matter are many times larger, and have
  `switch` and `goto`.
- **One proof was written from the start, by the author of `Forms.v`,**
  in one sitting. That says little about a function of 300 lines.
- **The contract of `syncsearch` is ours, and no one has read it.** The
  manual does not have the function. The model was written from the C.
  Two small facts tie it to the comment above the function: a count
  below 4 means the whole buffer was read, and a count that begins from
  0 to 4 ends from 0 to 4. That a count of 4 means the four bytes were
  found is not proven.
- **The contract asks for a pointer that is not null, even of length
  zero.** With no bytes it need not point at a byte that can be read:
  a pointer just past an array will do. `inflateSync` can call the
  function with no input left and a null pointer. The function reads
  nothing in such a call, but the contract does not cover it.
- **Only the two contracts are proven.** For `adler32.c` there is more
  than the contracts, among it a bound on the steps of a program by the
  ticks it spends, and a census of its arithmetic. Nothing of that kind
  was done for `syncsearch`. And the build check that compares what the
  verifier is given with what upstream compiles covers `adler32.c` only.
- **Not every proof of `adler32.c` was joined.** The null buffer, the
  buffer of length zero, `adler32` and `adler32_combine64` were left. Each
  is like one that was done.
- **It works where the forms differ by statements put in.** Ticks and
  guards are put in, and the rest of the function is as it was, so the
  steps of one proof line up with the steps of another. The
  transformation for `goto`, T0001 in the ledger, copies code and moves
  it. One script would not line up with both forms, and nothing here was
  tried on it.
- **The file that is compiled is made, and not written.** A reader of
  the repository sees a form's file and a script, and not the file Rocq
  checked. A change has to be made in the form's file or the script, and
  one made in a `made_` file is lost at the next build.
- **Stepping through a proof in an editor was not tried.** A `made_`
  file is an ordinary file, so it should be possible. The proof here was
  written by compiling and printing goals.
- **The plain proof carries names that mean nothing.** The script names
  the global variables and the counter's value in every invariant. The
  plain contract has neither. So the plain form is given a value for each
  that is never used, and every mention of them is computed away. The
  lemma is checked by Rocq's kernel and its statement is the one proven by
  hand. But a reader of the plain proof's goals sees two variables that
  stand for nothing, and three where there is a call.
- **The names are fixed.** The tactics name `gv`, `t`, `r` and `used`. A
  contract that binds other names would need other tactics, or tactics
  that are told the names.
- **Invariants are harder to read.** They are written with `LOCALx` and
  `SEPx` and the two functions, not with `LOCAL` and `SEP`.
- **One guard, of one kind.** A test for a negative operand of a
  remainder. Its refutation is given to the step as a tactic. Ltac runs a
  `match` given that way at once, and not when the step calls for it, so
  the tactic begins with `idtac`. That is easy to forget, and the error
  does not point at it.
- **One call, of one shape.** `call_form` expects that the call leaves one
  side goal, about the counter. That is so of this call and is not so of
  every call.
- **The axiom check goes by a lemma's short name.** It asks that each
  lemma named `body_...` in a directory is printed in `AxiomAudit.v`. Here
  one name is proven in several files. The check would not notice a form
  that is left out of the audit. All ten are printed. If this way of
  working is taken up, the check has to change. (Since 2027-01-01 it
  has: each of the ten made files has to be printed under its own
  name, and a script's lemma is looked for in a printed module whose
  file names the script.)
- **Each form is still proven, one after another.** The saving is in what
  is written and kept in step, not in the time a build takes.
- **Few wrong versions were tried.** One wrong cost on each of two
  scripts, and two changes to `syncsearch` that should break every form,
  and did. For the three scripts of the first part no change was tried
  that should break every form.

## What it means for the decision

The decision is the owner's. What the spike adds to it:

- **For ticks and guards, one script for every form is possible** with
  what Rocq and VST have, with no new theorem, and with the statements
  unchanged.
- **The form with both at once costs nothing more to prove.** So a
  function could be proven in two forms, as it is and with everything
  added, or in all four.
- **A new proof can be written this way,** for a small function with a
  loop. Writing it for two forms cost three small changes of habit over
  writing it for one.
- **A failing step can be found,** by putting the two files together at
  every build.
- **Two things are not settled by it:** whether the proofs of
  `adler32.c` should be replaced by scripts or left as they are, and what
  to do for `goto`.
- **This is not the first C proof of an inflate function** that the
  README says the three open decisions must come before. It is a spike,
  with a contract that no one has read, and nothing in the record cites
  it.

A next step that would say more: a function with a `switch` or a call
of another function of `inflate.c`, or the spike on backward jumps that
the README plans.

## Files

| File | Contents |
|---|---|
| `Forms.v` | The definitions and tactics that depend on the form |
| `script_adler32_z_buffer.v` | The script for `adler32_z` with a buffer that is not empty. Not compiled by itself |
| `ZPlain.form`, `ZTicked.form` | Its two forms |
| `script_combine_internal.v` | The script for the internal combine function. Not compiled by itself |
| `CPlain.form`, `CTicked.form`, `CGuarded.form`, `CBoth.form` | Its four forms |
| `CBothForm.v` | The internal combine function with its guard and with ticks, computed, and the checks that removing the ticks and then the guards gives back the original |
| `script_combine_exported.v` | The script for `adler32_combine`. Not compiled by itself |
| `EPlain.form`, `ETicked.form` | Its two forms |
| `form.py` | Puts a form's file and a script together as `made_NAME.v`, compiles it, and says where a reported line came from |
| `SyncModel.v` | What `syncsearch` computes, and facts about it |
| `SyncSpec.v` | `syncsearch` with ticks, its two contracts, and the lemmas the script uses |
| `script_syncsearch.v` | The script for `syncsearch`. Not compiled by itself |
| `SPlain.form`, `STicked.form` | Its two forms |
| `SyncCheck.v` | That the guard transformation adds nothing to `syncsearch`, and that its two contracts are two forms of one |
| `Same.v` | The check that the statements are those proven by hand |
| `AxiomAudit.v` | Every lemma, with what it depends on printed for the axiom check |

## Building

Run `make proofs` at the top of the repository first, then `make` here.
All of it is run by `make full`. `make` translates `inflate.c` to
`inflate_clight.v` and writes the `made_` files. Neither is kept in the
repository.
