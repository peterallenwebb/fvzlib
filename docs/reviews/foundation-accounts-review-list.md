# A list for checking the accounts of the foundation statements

Written 2026-12-25 by the assistant, for a reader with no knowledge of
this project, such as another AI model. It asks that reader to check
the assistant's plain-words accounts of the statements of `proofs/lib`
against the statements themselves, in Rocq.

**The review has been made,** on 2026-12-25. Its findings are in
[foundation-accounts-review-findings.md](foundation-accounts-review-findings.md),
and what was done with them, with the corrected accounts, in
[foundation-accounts-review-response.md](foundation-accounts-review-response.md).
This list is kept as the reviewer had it. The review found four things
wrong with the list itself:

- `copies_split_checked` is in both tables below, and the second
  account names it. Six statements were not named, and one was named
  in a line.
- The first account sends the reader to `Ticks.v` for
  `instrument_program`. It is in `TickStatements.v`, as the table
  says.
- The list should have asked for the type of each theorem as it is
  after its section closes. The line of a theorem alone hides the
  hypotheses of its section, which for `verified_within_reach` is
  nearly all of them.
- What changed in the past, what a proof uses, and what cannot be
  proven are not settled by reading statements, and should have been
  kept apart from the reading.

## What this is for

The project verifies zlib's C with VST and CompCert, in Rocq. The
directory `proofs/lib` holds its foundation theorems: the ones every
later proof stands on. The project's rule is that the owner reads the
statement of each.

On 2026-12-24 the owner did not read the Rocq text. The assistant gave
two accounts in plain words, which are copied below word for word, and
the owner took the statements as read from those. On 2026-12-25 the
owner decided that this meets the rule, **with one check added: that
someone checks the accounts against the text.** This list is for that
check.

**The risk it is against.** Every statement here is proven, and a
proof checker has confirmed it. What no checker confirms is that the
account says what the statement says. If an account is wrong, the owner
believes something of a theorem that the theorem does not say.

## What to do

For each statement in the table below:

1. **Read the statement in Rocq,** at the file and line given, with
   every definition it uses that is not CompCert's or VST's own. Read
   statements and definitions. Do not read proofs, which are between
   `Proof.` and `Qed.`
2. **Write down in your own words what it says,** before reading the
   account of it below.
3. **Compare with the account.** Report each place where the account
   - says something the statement does not say;
   - leaves out a hypothesis, a side condition or a quantifier that
     changes what the statement means;
   - states a hypothesis as weaker, or a conclusion as stronger, than
     it is;
   - is right but would mislead a reader who cannot see the Rocq.
4. **For the seven statements the accounts did not name,** in the
   second table: say what each says, and whether leaving it out of the
   accounts hid anything a reader should know.
5. **Say what you checked and found right,** in a line each.

Do not change any file. Do not take the history, the READMEs or the
ledger as evidence of what a statement says: only the Rocq text is.

## Where to find things

- The files are in `proofs/lib`. Their README is
  [proofs/lib/README.md](../../proofs/lib/README.md).
- CompCert 3.18 and VST 2.17 are in the toolchain container.
  `tools/in-container.sh rocq config` prints where. Reading them is
  needed only to see what a name of theirs means.
- To check that a name is what the file says, after
  `tools/in-container.sh make proofs`, a file with `Check name.` and
  `Print name.` can be compiled with the flags of
  `proofs/lib/Makefile`.

## The statements the accounts named

| Statement | Where | Account |
|---|---|---|
| `can_be_instrumented`, with `names_are_new` and `counter_not_in_data` | `EraseGlobals.v` 122 and 106, `TickStatements.v` 242 | First, 1 |
| `instrument_program`, `instrument_function` | `TickStatements.v` 185, `Ticks.v` 72 | First, 2 |
| `erasure_preserves_behavior` | `EraseSound.v` 586 | First, 2 |
| `counter_counts` | `TickCount.v` 427 | First, 3 |
| `erased_steps_within` | `EraseSteps.v` 145 | First, 4 |
| `bounded_ticks_bound_steps_holds`, "the first theorem of T0002" | `TickBound.v` 434 | First, "How they join" |
| `verified_program_never_goes_wrong`, with `more_permission_same_call` and `inline_calls_deterministic` | `Soundness.v` 419, 60 and 71 | Second, 1 |
| `remove_jumps` | `Jumps.v` 182, and the file's 242 lines | Second, 2 |
| `jumps_removed`, `jumps_removed_behaviour` | `JumpsSound.v` 1129 and 1116 | Second, 2 |
| `split_copies` | `Copies.v` 88 | Second, 3 |
| `copies_split`, `copies_split_behaviour`, `copies_split_checked` | `CopiesSound.v` 2386, 2345 and 2398 | Second, 3 |
| `within_reach` | `Reach.v` 37 | Second, 3 |
| `outside_functions_meet`, `verified_program_with_outside_calls_never_goes_wrong` | `OutsideSound.v` 167 and 310 | Second, 4 |
| `tidy_reachable` | `Declared.v` 198 | Second, 4 |
| `verified_program_never_goes_wrong_declared`, with `declared_inline_one_result` | `DeclaredSound.v` 239 and 49 | Second, 4 |
| `verified_within_reach` | `ReachSound.v` 215 | Second, 4 |

The line numbers are those of 2026-12-25. If a name is not at its line,
search the file for it.

## The statements the accounts did not name

Each is proven and is in `proofs/lib`. None is a hypothesis.

| Statement | Where |
|---|---|
| `first_statement_is_false` | `EraseNeedsData.v` 297 |
| `erased_never_goes_wrong` | `EraseSound.v` 599 |
| `bounded_program_terminates` | `StepCount.v` 96 |
| `clight_determinate` | `ClightDeterminate.v` 172 |
| `clight_receptive` | `ClightDeterminate.v` 184 |
| `reachable_within_reach` | `Reach.v` 236 |
| `copies_split_checked` | `CopiesSound.v` 2398. The second account names it in a line |

## The first account, as given to the owner on 2026-12-24

On `can_be_instrumented` and the three theorems of question 7. "I" is
the assistant and "you" the owner. Copied word for word, but for the
level of its headings.

#### 1. `can_be_instrumented p`: what is asked of the program as written

It has four parts, and all four can be checked by computation on a given program.

- **The names are new.** The program defines nothing called `fvz_ticks`. No function has `fvz_ticks`, `fvz_t` or `fvz_exhausted` among its parameters, local variables or temporaries, or anywhere in its body.
- **The counter's name is not public.** A Clight program carries a list of names that outside functions may see. `fvz_ticks` is not on it.
- **No data holds the counter's address.** No global variable's initial value contains "the address of `fvz_ticks`".
- **No jumps.** No function body has a `goto` or a label.

**What it leaves out.** It says nothing of what the program does, only of what it is made of. It does not ask that the program is safe, or that clightgen made it.

**Where it could mislead.** Only the third part is shown to be needed, by the program in `EraseNeedsData.v`. The second and fourth are there because the proof uses them. So the theorem may hold for more programs than it covers, in particular for programs with jumps.

#### 2. `erasure_preserves_behavior`

> For any budget and any program that can be instrumented: if the program with ticks never goes wrong, then every behavior of the program as written is a behavior of the program with ticks.

- **"The program with ticks"** is `instrument_program budget p`: the same program with one more global, the counter starting at `budget`, and a tick at the start of every function and of every turn of every loop.
- **"Behavior"** is CompCert's: the events the run shows the outside world, and how it ends (returns a value, runs forever, or goes wrong).
- **"Never goes wrong"** is a hypothesis here. It comes from VST's proof of the program with ticks, under the two hypotheses about outside calls.

**What it gives.** Anything shown of every behavior of the program with ticks holds of the program as written. "Never goes wrong" carries over, and so does "ends".

**What it leaves out.**
- **One direction only.** It does not say that every behavior of the program with ticks is one of the program as written. Nothing needs that.
- **It does not depend on where the ticks are.** If the instrumentation missed a loop, this theorem would still hold. The mistake would show in the first theorem of T0002, which bounds steps by ticks.
- **CompCert's rule in which parameters are temporaries,** as in every statement about executions here.

#### 3. `counter_counts`

> For any budget and any program that can be instrumented: in any execution of the program with ticks, from its start, the number of ticks spent is at most the budget.

- **"A tick spent"** is a step taken from a state whose next statement is the tick's own write, `fvz_ticks = fvz_t - 1`. No statement of the program as written can be that one, since the names are new.
- **It does not ask that the program is safe.** A program that goes wrong also spends at most its budget before it does.

**Where it could mislead.** It counts ticks, not steps. And "from its start" means from the program's initial state. It says nothing of a function started alone with the counter at some value.

#### 4. `erased_steps_within`

> For any budget and any program that can be instrumented, whose form with ticks never goes wrong: for every sequence of k steps of the program as written, from its start, there is a sequence of at least k steps of the program with ticks, from its start.

**What it gives.** If no execution of the program with ticks is longer than N steps, no execution of the program as written is either.

**What it leaves out.** It compares lengths only. It does not say the two sequences show the same events. Theorem 2 covers that.

#### How they join

1. VST, with the two hypotheses: the program with ticks never goes wrong.
2. `counter_counts`: it spends at most `budget` ticks.
3. The first theorem of T0002: so it takes at most `K × (budget + 1) + 2` steps, where `K` is the size of the largest function body.
4. A program that never goes wrong and cannot run past a bound ends.
5. `erasure_preserves_behavior`: so the program as written ends.
6. `erased_steps_within`: and within the same bound.

For the claim's client, `K` is 689 and the budget 86, which gives 59,945.

#### Where I would look hardest

- **The two hypotheses in step 1.** Everything rests on them, as before. Nothing today makes them weaker or stronger.
- **`instrument_program` itself, in `Ticks.v`.** The theorems are about what that function does. You read it in Milestone 1 and it has not changed.
- **What "ends" means.** The bound is in steps of CompCert's semantics of Clight, and an outside call is one step however long it takes. For this client that does not matter, since it makes no outside call.

## The second account, as given to the owner on 2026-12-24

On the changed hypothesis of `Soundness.v`, the removal of jumps, the
split of structure copies, and the four statements about outside
functions. Copied word for word, but for the level of its headings.

#### 1. The changed hypothesis in `Soundness.v`

**The theorem:** a whole program that VST has verified never goes wrong.

**What it asks of `main`:** no loop, no label, and a `return` of a value on every path. That is what lets us show `main` returns an integer, which CompCert requires of a finished program.

**What changed today:** `main` may now hold a `goto`. With no label in `main`, a jump has nowhere to go and takes no step, so it cannot be how `main` ends. A tick holds such a jump, which is why the change was needed.

**Where it could mislead:** nowhere new, I think. The theorem covers more programs than the one you read and no fewer.

#### 2. `Jumps.v` and its two theorems

**The transformation:** where a function says `goto L`, put a copy of the code at `L` there, and take the label away. It refuses a function unless the code at the label has no jump or label of its own, cannot leave by `break` or `continue`, and returns on every path.

**The theorems:**
- **`jumps_removed`:** if the program without jumps never goes wrong, the program as written never goes wrong.
- **`jumps_removed_behaviour`:** and everything the program as written does, the program without jumps does.

**What they leave out:** backward jumps, and code at a label that falls through.

**Where it could mislead:** a mistake in `Jumps.v` cannot make the theorems false. They hold of whatever the function returns. A mistake could only make it refuse a function it should take. So this reading matters less than it sounds: what you rely on is the theorem.

#### 3. The split of structure copies

**The transformation:** a statement that copies a whole table entry becomes three loads into temporaries and three stores. It is for one shape of structure only: fields of one, one and two bytes.

**The theorems:**
- **`copies_split`:** if the split program never goes wrong, and every memory it reaches is "within reach", the program as written never goes wrong.
- **`copies_split_behaviour`:** and everything the program as written does, the split program does.
- **`copies_split_checked`:** the same two, with "within reach" had from a computed check on the program's variables and a hypothesis about outside functions.

**"Within reach"** means no byte of memory sits at the largest offset a pointer can hold. Without it the theorem is false: the split computes field addresses in pointer arithmetic, which wraps round.

**Where it could mislead:** the hypothesis about outside functions. As `Reach.v` states it, no outside function ever makes such a block, at any call. Nothing proves that. Group 4 narrows it.

#### 4. The four statements about outside functions

- **`verified_program_with_outside_calls_never_goes_wrong`.** A verified program that calls functions it does not define never goes wrong, given `outside_functions_meet`: wherever VST's precondition for such a call holds, the real function has a result, and every result meets VST's postcondition.
- **`tidy_reachable`.** In a program with no built-in statement of its own, every outside call it makes is of a function it declares. It needs no hypothesis.
- **`verified_program_never_goes_wrong_declared`.** The first theorem with `inline_calls_deterministic` replaced by a narrower hypothesis: the built-ins the program declares, by name, have one result.
- **`verified_within_reach`.** Every memory such a program reaches is within reach, which is the premise group 3 needs. It asks it of the declared built-ins, and of other outside functions only at calls whose precondition holds.

**Where these could mislead. This is the group I would look hardest at.**
- **`outside_functions_meet` is where every assumed contract enters.** It is stated about VST's model of memory, not about bytes. To assume `memcpy` of bytes alone takes a model and a proof, and that work is still in the spikes.
- **`more_permission_same_call` stays in all of them.** It is VST's own hypothesis, and the spike found it cannot be shown to hold.
- **The hypotheses about built-ins have no witness.** They are narrower than what they replace, but nothing shows they can hold.
- **They give "never goes wrong" only.** What a program hands to an outside function is said in the spikes, of the transformed program.

#### Summary

| Reading | Rests on something unproven? |
|---|---|
| `Soundness.v`, changed | The two hypotheses about outside calls, as before |
| Jumps | Nothing of its own |
| Copies | A hypothesis about outside functions and memory |
| Outside functions | `outside_functions_meet`, `more_permission_same_call`, the built-ins |

**A correction the assistant made the same day, to group 2 of the
second account.** The account says a mistake in `Jumps.v` "cannot make
the theorems false", so that the reading matters less than it sounds.
That is right for statements about executions. It is not the whole
risk. A VST contract proven for a function without its jumps is about
the function the removal gives. If the removal did something
unintended, that contract would describe a different function. Check
the account with this correction.

## Places the assistant would look hardest

The author's list. The mistakes most worth finding are the ones not on
it.

- **Quantifiers over the budget and the program** in the three
  theorems of question 7, and whether "from its start" is what the
  Rocq says.
- **Which direction each "behavior" theorem goes,** from the program
  as written to the transformed one or the other way.
- **What "never goes wrong" is in each statement:** the definition in
  `Executions.v`, and which semantics of Clight it is over.
- **The hypotheses about outside functions,** in group 4: whether the
  account's "wherever VST's precondition for such a call holds, the
  real function has a result, and every result meets VST's
  postcondition" is what `outside_functions_meet` says.
- **`within_reach`,** and whether "no byte of memory sits at the
  largest offset a pointer can hold" is its definition.

## How to report

A list, one item for each finding: the statement, what the Rocq says,
what the account says, why the difference matters, and a kind. The
kinds: **wrong** (the account says what the statement does not),
**weak** (it leaves out something that matters), **misleading**, and
**right** for what was checked and found so.

If this list is itself wrong or unclear, that is a finding.
