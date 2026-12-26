# The review of the foundation accounts: what stands, and the corrected accounts

Written 2026-12-25 by the assistant, for the owner.

On 2026-12-24 the owner took the statements of `proofs/lib` as read
from two accounts in plain words that the assistant gave. On
2026-12-25 the owner added one check: that a collaborator compare the
accounts with the text in Rocq. The collaborator did so the same day.
Its review is in
[foundation-accounts-review-findings.md](foundation-accounts-review-findings.md),
word for word. The list it worked from is
[foundation-accounts-review-list.md](foundation-accounts-review-list.md),
which has the two accounts as they were given.

This document says what the assistant found on checking each finding,
and gives the corrected accounts for the owner to read.

## In short

- **The review has 24 findings: 6 wrong, 9 weak, 9 misleading. All 24
  stand.** The assistant checked each against the text in Rocq.
- **No theorem is wrong, and none says less than the record says.**
  What was wrong is what the owner was told of them.
- **The first account, of the ticks, has the theorems right.** One
  remark in it claims more than is proven and is withdrawn (F3).
- **The second account left out much of what the theorems ask,** most
  of all for outside functions. Its group 4 is replaced below.
- **The heaviest finding (F23):** the owner was told that
  `verified_within_reach` asks "one result" only of the builtins a
  program declares. It asks it of every function CompCert may expand
  inline, `inline_calls_deterministic`. That hypothesis is false of a
  function that reads input.
  - **`proofs/lib/README.md` had this right.** The account in plain
    words dropped it.
  - **The narrower theorem now exists:**
    `verified_within_reach_declared`, in the new file
    `proofs/lib/ReachDeclared.v`, three lines of proof that join two
    theorems already there. The owner has not read its statement. It
    is below.
- **So the owner's reading of 2026-12-24 was of accounts that were
  wrong in six places.** Whether the statements are taken as read is
  the owner's to say again, after the corrections below.

## The six things the owner was told that are not so

| | What the account said | What the Rocq says | What it changes |
|---|---|---|---|
| F3 | `erasure_preserves_behavior` "does not depend on where the ticks are. If the instrumentation missed a loop, this theorem would still hold." | The theorem is about `instrument_program` as it is defined, and about no other instrumentation. | The remark is withdrawn. It may be true. Nothing proves it. |
| F8 | `main` must have "no loop, no label, and a `return` of a value on every path". | Two checks on the text of `main`. `plain`: it is made only of assignments, calls, sequences, tests, returns of a value, and jumps. So also no `switch`, `break`, `continue` or `return` without a value. `returns`: a `return` of a value; or a sequence of which either part passes; or a test of which both branches pass. | `returns` does not show that `main` returns. `goto missing; return 0;` passes both checks and is stuck. What rules that out is VST's proof of `main`, not the checks. The lemma the checks serve says only: if `main` returns, it returns an integer. |
| F12 | The removal of jumps refuses code at a label that "falls through", and asks that it "returns on every path". | What is copied is the labelled statement together with all that follows it in its sequence, the tail. `always_returns` is a check on the text of the whole tail: a `return`, with a value or without; a sequence of which either part passes; a test of which both branches pass. | The labelled statement may fall into what follows it. The tail may hold a loop that never ends. Neither harms the theorems. |
| F16 | "Within reach" means "no byte of memory sits at the largest offset a pointer can hold". | Every offset at which the memory grants any permission, current or maximum, is strictly below that largest offset. | A block that has a byte above that offset and none at it fits the account's words and is not within reach. There is no bound from below. |
| F22 | `verified_program_never_goes_wrong_declared` is the theorem for outside functions "with `inline_calls_deterministic` replaced by a narrower hypothesis". | It also asks that no function of the program holds a builtin statement. Its hypothesis is `declared_inline_one_result`: of the functions the program declares. That the builtins it declares have one result, by name and at every signature, is a separate condition that is enough for it. "One result" is at most one: that a call has a result is not asked. | One more thing to check of a program, by computation. |
| F23 | `verified_within_reach` "asks it of the declared built-ins, and of other outside functions only at calls whose precondition holds". | It takes `inline_calls_deterministic` as well, which speaks of every function. And `pre_reach` speaks of every outside function whose precondition holds, not of "other" ones. | See "In short". The narrower theorem is now written. |

## Group 4 of the second account, written again: outside functions

### The three hypotheses

- **`more_permission_same_call`.** VST's own, word for word. It is
  about every call of an outside function that CompCert may expand
  inline.
  - **What it asks.** Take such a call that can be made on a memory,
    and a second memory with the same contents, as many blocks, and at
    least the same permissions. Then the call can be made on the
    second memory with the same events and the same result, and the
    two memories after are related as the two before. **And the list
    of memory events that VST picks for the one call is the very list
    it picks for the other.**
  - **Why the last part is the hard one.** VST picks that list by an
    axiom of its own, of which nothing is known but that the list,
    carried out, gives the memory after. So there is nothing to prove
    the equality from.
  - **Where it stands: unresolved.** It is not shown to hold and not
    shown false. `spikes/outsidebytes/MorePerm.v` shows the first part
    for four modelled functions, and a relation that fails it.
- **`inline_calls_deterministic`.** Ours. It is about every outside
  function that CompCert may expand inline and that VST's list marks
  deterministic, **whether the program declares it or not.**
  - **What it asks.** Any two calls of it with the same arguments on
    the same memory give the same value and the same memory after. It
    does not ask that a call can be made, and it does not ask that the
    two show the same events.
  - **It says more than its name.** A builtin of a name CompCert does
    not know gets the relation of the outside function of that name.
    So this asks one result of every outside function at every
    signature (`spikes/outsidebytes/InlineDet.v`). That is false of a
    function that reads input.
- **`declared_inline_one_result p`.** The same, asked only of the
  functions `p` declares.
  - **Where the two about "one result" stand: unresolved, with partial
    support.** `spikes/outsidebytes/CanHold.v` shows a choice of
    relations for outside functions that has CompCert's ten
    properties, one result at every name, and the four modelled
    contracts. It does not show the hypotheses of CompCert's own
    relation, which is a parameter. The accounts and the record said
    "no witness", which is less than is shown.

### `outside_functions_meet prog`

Where every assumed contract enters. For every outside function,
witness, arguments, state of the outside world, and memory of VST's
for which VST's precondition holds:

1. **CompCert's relation for the function has a result** on the bytes
   of that memory.
2. **Every result it has changes permissions only as VST allows:** a
   place may go from none to full or from full to none, and is
   otherwise as it was.
3. **For every memory of VST's that is rebuilt from the first over the
   bytes the call left,** VST's postcondition holds, with the same
   witness and the same state of the outside world.

- **What it does not say.** That such a rebuilt memory exists.
- **"The real function" was the wrong word.** It is CompCert's
  relation for an outside function, which CompCert leaves as a
  parameter. That a C library's function does as that relation does is
  said by no theorem here.

### The theorems, and what each takes

Every theorem below but `tidy_reachable` also takes: VST's proof of
the whole program; that the program's starting memory exists; and that
`main` is a function the program defines.

| Theorem | `more_permission_same_call` | One result, of every function | One result, of declared functions | No builtin statement | The three checks of `main` | The conditions on the specification |
|---|---|---|---|---|---|---|
| `verified_program_never_goes_wrong` | Yes | Yes | | | Yes | Only VST's specification with no outside function |
| `verified_program_with_outside_calls_never_goes_wrong` | Yes | Yes | | | Yes | Yes |
| `tidy_reachable` | | | | Yes | | |
| `verified_program_never_goes_wrong_declared` | Yes | | Yes | Yes | Yes | Yes |
| `verified_within_reach` | Yes | **Yes** | | Yes | | Yes, and two about reach |
| `verified_within_reach_declared`, new | Yes | | Yes | Yes | | Yes, and two about reach |

- **"The three checks of `main`":** its type is that of a function of
  no argument that returns an `int`, and `plain` and `returns`, as in
  F8 above.
- **"The conditions on the specification":** `outside_functions_meet`;
  that the specification allows the program to exit, at any state;
  VST's frame property of it; and that a precondition gives the
  arguments their types. None is proven by the theorem. Whoever uses
  it shows them.
- **"Two about reach":** the functions the program declares that VST
  runs as a step keep memory within reach; and so does every call of
  an outside function whose precondition holds. And a computed check
  that no variable of the program is too large.
- **`tidy_reachable` says more than the account did.** In a program
  with no builtin statement, every state it reaches that is at a call
  is at a call of a function the program declares, its own functions
  included, and no builtin statement is in what is left to run. It
  takes none of the hypotheses above. So "`more_permission_same_call`
  stays in all of them" was wrong for this one.

### The new statement: `verified_within_reach_declared`

> For a program that VST has verified, with outside functions that
> meet their contracts: if no function of it holds a builtin
> statement, no variable of it is too large, the functions it declares
> that VST runs as a step have one result and keep memory within
> reach, and every call of an outside function whose precondition
> holds keeps memory within reach, then every memory the program
> reaches is within reach.

- **It takes `more_permission_same_call`,** and not
  `inline_calls_deterministic`.
- **What it is for.** It is the premise of the theorem for the split
  of structure copies, for a client that reads input.
- **Nothing new is proven.** It joins
  `DeclaredSound.reachable_sound` to
  `ReachSound.within_reach_of_sound`. `spikes/outsidebytes` and
  `spikes/poolclient` already joined them by hand.

## Corrections to the other groups

### The first account: the ticks

- **`names_are_new` (F1).** A name is looked for as a variable, a
  temporary, the target of an assignment, a label and the target of a
  jump. It is not looked for as the name of a field. Only `fvz_ticks`
  must also be missing from the program's global names.
- **The instrumentation (F2).** It changes only the functions the
  program defines, and adds one temporary to each. **Running out of
  ticks is a jump to a label that is not there, so the program is
  stuck, which is going wrong.** That is why "the program with ticks
  never goes wrong" includes "it never runs out".
  - **A slip in the account:** `instrument_program` is in
    `TickStatements.v`, not `Ticks.v`.
- **`erased_steps_within` (F4).** It says a run of the program with
  ticks exists that is at least as long. It does not say that run
  shows the same events, and the behavior theorem does not add that:
  it is about whole behaviors.
- **The bound of steps by ticks (F5).** The account gave the
  inequality and little else. In full: for any program, any rule of
  function entry and any `K`, if every function is `instrumented` and
  its body, with its ticks, has size at most `K`, then a run of `n`
  steps that spends `c` ticks, from a call with nothing left to do
  after it, has `n ≤ K × (c + 1) + 2`.
  - **`K` bounds the bodies with their ticks,** by a weighted count of
    their statements.
  - **`instrumented`** asks where the ticks are, and restricts labels
    and jumps.
  - **It asks no safety and no budget,** and it holds for either rule
    of function entry. So "every statement about executions uses the
    rule in which parameters are temporaries" has this exception.
- **How they join (F6): good news the account missed.** "No execution
  of the client with ticks is longer than 59,945 steps" takes neither
  hypothesis about outside calls. Only "the client as written ends"
  and its bound take them.

### Group 1: `Soundness.v`

- **What the theorem takes (F7),** beside the two hypotheses: VST's
  proof of the whole program, **against the specification that has no
  outside function**; that the starting memory exists; that `main` is
  a function the program defines; that its type is exactly that of a
  function of no argument returning `int`; and the two checks of F8.

### Group 2: the removal of jumps

- **What the removal does (F11).** For a function and a label it is
  given, it finds the label along the outer sequence of the body. It
  replaces each jump to it by a copy of the tail, and drops the label.
  It refuses unless: the label is the first of that name; the tail has
  no jump or label and no `break` or `continue` that would leave it;
  the tail passes `always_returns`; and no jump is left in the result.
  - **The tail may hold loops and switches.**
  - **Other labels may be left in the result.** So a function without
    its jumps is not thereby one the ticks can be added to: the
    erasure theorem asks for no label at all. That matters for the
    order "remove the jumps, then add the ticks".
- **The theorems (F13)** are about a program that the removal
  returned, for the functions it was told to change. Every other
  function is as it was. "The program without jumps" may still have
  jumps in those.
- **The assistant's correction of the same day stands,** and the
  reviewer agrees with it: a VST contract proven of a function without
  its jumps is about the function the removal gave.

### Group 3: the split of structure copies

- **The shape (F14).** The account said "fields of one, one and two
  bytes". The check is of the layout: the three named fields are at
  offsets 0, 1 and 2 and are no bit fields; the structure is four
  bytes; and it is copied at an alignment of two. It does not check
  the types the fields are declared with, nor how many fields there
  are. A structure of two signed chars and a signed short passes. So
  does one of four unsigned chars aligned at two. The theorem holds of
  whatever passes.
- **What it asks of a function (F15).** Three temporaries that are
  distinct, are not parameters, and are not read in the body as
  written. Each copy has the structure's type on both sides. The
  destination is a variable of the function, or it is reached through
  a pointer whose value does not depend on memory and the source is a
  variable of the function. **A copy between two pointers is
  refused.**
- **"Without it the theorem is false" (F17) is not shown.** What is
  shown, in `spikes/splitoverlap/Wrap.v`, is a state from which a copy
  is stuck and a split runs, for an earlier split that took copies
  between two pointers. The present one refuses those. So: the present
  theorem uses the premise, and wrapping of pointer arithmetic is why
  it is there. That the present theorem fails without it is open.
- **The hypothesis of `Reach.v` about outside functions (F18).** Every
  outside function, declared or not, at every call that has a result,
  from a memory within reach, leaves a memory within reach.

## The seven statements the accounts did not name

The review's section 3 says what each states. In a line each:

- **`first_statement_is_false`:** the erasure statement as first
  recorded, which asked only new names and safety, is false. The
  example has a global whose starting value names the counter.
- **`erased_never_goes_wrong`:** a program that can be instrumented
  and whose form with ticks never goes wrong never goes wrong.
- **`bounded_program_terminates`:** if every run from the start is
  within one bound, and the program never goes wrong, every behavior
  of it is a run that returns.
- **`clight_determinate`:** two steps from one state show events that
  match, and with the same events go to the same state; a start is
  unique; a finished state has no step and one result.
- **`clight_receptive`:** where a step shows an event, a step exists
  for every event CompCert counts as matching it.
- **`reachable_within_reach`:** the computed check on variables, and
  the hypothesis of F18, give that every memory reached is within
  reach. It needs no proof by VST.
- **`copies_split_checked`:** the two theorems of the split with that
  in place of the premise. So this one takes the hypothesis of F18
  about every outside function.

## Every finding, and what was done

| | Kind | On | Stands | What was done |
|---|---|---|---|---|
| F1 | Misleading | `names_are_new` | Yes | Corrected above |
| F2 | Weak | The instrumentation | Yes | Corrected above |
| F3 | Wrong | `erasure_preserves_behavior` | Yes | The remark is withdrawn |
| F4 | Misleading | `erased_steps_within` | Yes | Corrected above |
| F5 | Weak | The bound of steps by ticks | Yes | Stated in full above |
| F6 | Misleading | How the theorems join | Yes | Corrected above. The type of `ticked_client_bounded` was printed again |
| F7 | Weak | `verified_program_never_goes_wrong` | Yes | Stated in full above |
| F8 | Wrong | `plain` and `returns` | Yes | Corrected above |
| F9 | Weak | `more_permission_same_call` | Yes | Given an account of its own |
| F10 | Weak | `inline_calls_deterministic` | Yes | Given an account of its own |
| F11 | Weak | `remove_jumps` | Yes | Corrected above. The labels left are a new limit for the order of the transformations |
| F12 | Wrong | `always_returns` | Yes | Corrected above |
| F13 | Misleading | The two theorems for jumps | Yes | Corrected above |
| F14 | Misleading | `shape_ok` | Yes | Corrected above, and in `proofs/lib/README.md` |
| F15 | Weak | `split_program` | Yes | Corrected above |
| F16 | Wrong | `within_reach` | Yes | Corrected above |
| F17 | Misleading | Whether the premise is needed | Yes | Said to be open |
| F18 | Misleading | `outside_calls_within_reach` | Yes | Corrected above |
| F19 | Weak | `outside_functions_meet` | Yes | Stated in full above |
| F20 | Weak | The theorem for outside calls | Yes | The table above |
| F21 | Misleading | `tidy_reachable` | Yes | Corrected above, and in `proofs/lib/README.md` |
| F22 | Wrong | The theorem for declared functions | Yes | Corrected above |
| F23 | Wrong | `verified_within_reach` | Yes | Corrected above. `verified_within_reach_declared` is written |
| F24 | Misleading | What is impossible, and witnesses | Yes | Both said to be unresolved, with what is shown |

**The review's four findings on the list itself** stand too, and a
note at the head of the list says so. The list is kept as the
reviewer had it.

## What the assistant checked, and what it did not

- **Read again, for every finding:** the definition or statement in
  `proofs/lib` that the finding is about.
- **Printed, after their sections close:** the types of
  `verified_within_reach`, `within_reach_of_sound`,
  `reachable_sound`, `ticked_client_bounded`, `client_terminates` and
  `client_bounded`.
- **Compiled:** `verified_within_reach_declared`. Its type begins with
  `more_permission_same_call` and has `declared_inline_one_result`,
  and not `inline_calls_deterministic`. It rests on the same axioms as
  `verified_within_reach`.
- **Not done again:** the five examples the reviewer computed, for F1,
  F8, F12, F14 and F16. Each follows from the definition as read.
- **Not looked for:** mistakes the review did not find. The reviewer
  says its first reading was not wholly blind, since the list showed
  the accounts beside the instructions.

## What this shows of the way of working

An account in plain words, by the one who wrote the proofs, was right
about what each theorem concludes and wrong or thin about what it
asks. The six wrong things are all about hypotheses and checks, and
none is about a conclusion. The account of the specification of
Milestone 2 is of the same kind and by the same author, so the same
check is asked for it, in
[milestone-2-specification-review-list.md](milestone-2-specification-review-list.md).

## For the owner to decide

1. **Whether the statements of `proofs/lib` are now taken as read,**
   from the two accounts with the corrections above. That is the
   seventh criterion of Milestone 3.
2. **Whether `verified_within_reach_declared` stays in `proofs/lib`.**
   The assistant recommends it does.
3. **Whether the record should say "unresolved, with partial support"**
   of the two hypotheses it has called "with no witness". The
   assistant recommends it does. The corrections here and in
   `proofs/lib/README.md` say so already. The retrospective and the
   main README still say it the old way.

**Decided by the owner, later on 2026-12-25.** Of the first: "Yes,
taken as read." Of the second: "Yes. It stays." The third was decided the same day,
"Yes": the retrospective and the main README now say "unresolved", with
what support there is.
