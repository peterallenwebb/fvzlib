# Spike: one proof script for several forms of a function

Run on 2026-12-11 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18, and VST 2.17.
Exploratory. `make full` builds it. Nothing the record cites lives here,
and the proofs in `proofs/adler32` are as they were.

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
what the form is, and loads the script.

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
  short names that the loading file sets.
- **Rocq's `Load`** puts the script into each file. It cannot be used
  inside a proof that is open, so the statement is in the script too.

## What was proven

Eight lemmas, from three scripts. Each rests on the six allowed axioms,
which `AxiomAudit.v` and the axiom check confirm.

| Script | Lines | Forms | By hand, the same forms |
|---|---|---|---|
| `script_adler32_z_buffer.v` | 460 | Plain, ticked | 848 lines in two proofs |
| `script_combine_internal.v` | 138 | Plain, ticked, guarded, and guarded with ticks | 340 lines in three proofs, and no proof of the fourth form |
| `script_combine_exported.v` | 29 | Plain, ticked | 8 and 20 lines |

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
  times are not of the same work exactly. The whole spike builds in about
  three minutes.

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

So what was shown is that proofs which exist can be joined. That a new
proof can be written this way from the start was not tried.

## Limits

- **Three functions of one small file.** The largest has two loops, one
  inside the other, and 22 invariants. The functions of inflate are many
  times larger, and have `switch` and `goto`.
- **Not every proof of `adler32.c` was joined.** The null buffer, the
  buffer of length zero, `adler32` and `adler32_combine64` were left. Each
  is like one that was done.
- **It works where the forms differ by statements put in.** Ticks and
  guards are put in, and the rest of the function is as it was, so the
  steps of one proof line up with the steps of another. The
  transformation for `goto`, T0001 in the ledger, copies code and moves
  it. One script would not line up with both forms, and nothing here was
  tried on it.
- **An error does not say where in the script it is.** When a step of a
  loaded script fails, Rocq reports the line of the `Load` in the loading
  file. An error of syntax does name the script's line. To find a failing
  step, the loading file and the script were put together into one file
  and that was compiled. A proof cannot be stepped through inside a loaded
  file either. Making each form's file at build time by putting the two
  together would mend both, at the price of files that are made and not
  written.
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
  that is left out of the audit. All eight are printed. If this way of
  working is taken up, the check has to change.
- **Each form is still proven, one after another.** The saving is in what
  is written and kept in step, not in the time a build takes.
- **The plain form was not made to fail.** The check that a wrong cost
  breaks the ticked form and not the plain one was done once, on one
  invariant. No change was tried that should break every form.

## What it means for the decision

The decision is the owner's. What the spike adds to it:

- **For ticks and guards, one script for every form is possible** with
  what Rocq and VST have, with no new theorem, and with the statements
  unchanged.
- **The form with both at once costs nothing more to prove.** So a
  function could be proven in two forms, as it is and with everything
  added, or in all four.
- **Three things are not settled by it:** whether the proofs of
  `adler32.c` should be replaced by scripts or left as they are, how a
  failing step is to be found, and what to do for `goto`.

A next step that would say more: the first function of inflate that is
proven, or one function with a `switch`, written this way from the start.

## Files

| File | Contents |
|---|---|
| `Forms.v` | The definitions and tactics that depend on the form |
| `script_adler32_z_buffer.v` | The script for `adler32_z` with a buffer that is not empty. Not compiled by itself |
| `ZPlain.v`, `ZTicked.v` | Its two forms |
| `script_combine_internal.v` | The script for the internal combine function. Not compiled by itself |
| `CPlain.v`, `CTicked.v`, `CGuarded.v`, `CBoth.v` | Its four forms |
| `CBothForm.v` | The internal combine function with its guard and with ticks, computed, and the checks that removing the ticks and then the guards gives back the original |
| `script_combine_exported.v` | The script for `adler32_combine`. Not compiled by itself |
| `EPlain.v`, `ETicked.v` | Its two forms |
| `Same.v` | The check that the statements are those proven by hand |
| `AxiomAudit.v` | Every lemma, with what it depends on printed for the axiom check |

## Building

Run `make proofs` at the top of the repository first, then `make` here.
All of it is run by `make full`.
