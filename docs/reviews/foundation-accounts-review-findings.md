# Review of the foundation statements

*The review of the owner's collaborator, a language model, of
2026-12-25, as the owner gave it to the assistant. Word for word, but
for its links: they named files by their place on the owner's machine
and now name them by their place in the repository. The list it worked
from is
[foundation-accounts-review-list.md](foundation-accounts-review-list.md),
and what was done with it is in
[foundation-accounts-review-response.md](foundation-accounts-review-response.md).*

**I recommend that the owner revisit both accounts before accepting them as a reading of the foundation statements.** The first account gets the principal mathematical implications right. The second omits several material hypotheses, particularly those concerning outside functions.

The most important finding is that `verified_within_reach` still requires the global `inline_calls_deterministic` hypothesis. There is a narrower route available in the library, but it uses a different combination of theorems.

## Scope and method

I reviewed the requested statements at revision `46df61afab671cd9feeb6d3059f47a5d5861791b`, including their project-defined dependencies. I checked the exported theorem types in Rocq, inspected relevant CompCert and VST definitions, and evaluated several examples in Rocq to test the boundaries of the definitions.

I did not read proof bodies or use the history, READMEs or ledger as evidence. No project files were changed.

One qualification applies to the requested method. The attachment displayed the accounts alongside the instructions when I first opened it. I subsequently recorded separate readings of the Rocq statements before making the detailed comparison, but I cannot claim a completely blind first reading.

# 1. Findings against the first account

### F1. `names_are_new` — misleading

[TickStatements.v, lines 200–247 (line 200)](../../proofs/lib/TickStatements.v)

The account says none of the three names may occur anywhere in a function body.

Rocq checks particular uses of identifiers, including variable references, temporary references, assignment destinations, labels and jump targets. It does not check every identifier appearing in an expression. In particular, `expr_uses` ignores the field identifier of an `Efield` expression.

I confirmed by computation that a field named `fvz_t` can pass this test.

Only `fvz_ticks` must also be absent from the names of global definitions.

This is a small overstatement of the freshness requirement.

### F2. `instrument_program` and `instrument_function` — weak

[TickStatements.v, lines 166–194 (line 166)](../../proofs/lib/TickStatements.v) · [Ticks.v, lines 41–76 (line 41)](../../proofs/lib/Ticks.v)

The account describes the additional counter and the placement of ticks correctly, subject to two omissions.

- Instrumentation changes internal functions only. It also adds a temporary to each of them.
- Exhaustion attempts a jump to a deliberately absent label. Execution becomes stuck.

The second omission matters particularly. Exhaustion is a case of going wrong, and the safety hypothesis is what excludes it. A reader should understand this when assessing the connection between safety and the budget.

### F3. `erasure_preserves_behavior` — wrong

[EraseSound.v, line 586 (line 586)](../../proofs/lib/EraseSound.v)

The account says that the theorem does not depend on where ticks are placed and would still hold if instrumentation missed a loop.

The theorem quantifies over budgets and programs. Its conclusion refers to the particular function `instrument_program` defined in this library.

It contains no quantification over alternative instrumentation functions or placements of ticks.

The proposed observation may be mathematically reasonable, but the theorem does not establish it. Changing the instrumentation changes the proposition being proved.

### F4. `erased_steps_within` — misleading

[EraseSteps.v, line 145 (line 145)](../../proofs/lib/EraseSteps.v)

The account correctly says the theorem compares lengths alone. It then says that theorem 2 covers equality of events.

The behavior theorem concerns complete behaviors. The step theorem establishes the existence of a sufficiently long instrumented execution prefix, without identifying its trace or relating its final state to the original prefix.

The two conclusions do not establish that the particular prefixes witnessing the length comparison exhibit identical events.

### F5. `bounded_ticks_bound_steps_holds` — weak

[TickBound.v, line 434 (line 434)](../../proofs/lib/TickBound.v) · [TickStatements.v, lines 61–159 (line 61)](../../proofs/lib/TickStatements.v)

The account gives the correct inequality but omits much of the theorem's actual scope.

Rocq says that, for any global environment, function-entry relation and natural number `K`, provided every internal function found in that environment satisfies `instrumented` and its body has `size ≤ K`, every finite run from a resolved function call with an empty continuation satisfies

\[
n \le K(c+1)+2.
\]

Here `n` counts steps and `c` counts spending steps.

Three qualifications matter.

- `K` bounds the **instrumented** bodies, using a specially defined weighted syntactic measure.
- `instrumented` imposes tick placement and restrictions on labels and jumps.
- The theorem permits arbitrary arguments, starting memory and function-entry relations. It has no safety or budget hypothesis of its own.

The account's statement that every execution theorem uses the convention in which parameters are temporaries therefore has an exception.

### F6. How the theorems join — misleading

[ClientEnds.v, lines 138–190 (line 138)](../../proofs/adler32_client/ClientEnds.v)

The account says everything rests on the two outside-call hypotheses.

Rocq confirms that the client's termination theorem and the bound on the original program require both hypotheses.

However, the exported type of `ticked_client_bounded` requires neither. The instrumented client's finite executions are bounded independently of those assumptions.

This is a useful distinction for the owner. Part of the cost result survives even if the outside-call assumptions remain unresolved.

# 2. Findings against the second account

## 2.1. Whole-program soundness

### F7. `verified_program_never_goes_wrong` — weak

[Soundness.v, lines 330–419 (line 330)](../../proofs/lib/Soundness.v)

The account describes the theorem as saying that a whole program verified by VST never goes wrong.

Its complete premises include all of the following.

- `more_permission_same_call`.
- `inline_calls_deterministic`.
- A VST `semax_prog` judgment using `NullExtension.Espec`.
- Successful initialization of CompCert memory.
- A definition of `main` as an internal function.
- The exact type `Tfunction nil tint cc_default`.
- Both syntactic checks on the body of `main`.

The account acknowledges some of these elsewhere. It does not adequately distinguish this theorem's restricted VST specification or its initialization and entry-point requirements.

These are material conditions on which programs can use the theorem.

### F8. `plain` and `returns` — wrong

[Soundness.v, lines 134–161 (line 134)](../../proofs/lib/Soundness.v)

The account says `main` must have no loop, no label, and a return of a value on every path.

The actual checks are syntactic.

`plain` also excludes switches, breaks, continues and returns without values. It permits gotos.

`returns` accepts a sequence if either component passes, and a conditional if both branches pass.

I evaluated the Clight equivalent of these examples in Rocq.

| Body of `main`                          | `plain` | `returns` |
| --------------------------------------- | ------- | --------- |
| `goto missing; return 0;`               | True    | True      |
| An empty switch followed by `return 0;` | False   | True      |

The first example gets stuck despite passing both checks. It illustrates the checks themselves and makes no claim that VST verifies that program.

The associated `main_returns_an_int` lemma says that **if execution reaches a top-level return state**, the returned value is an integer. It does not establish that every execution reaches such a state.

### F9. `more_permission_same_call` — weak

[Soundness.v, line 60 (line 60)](../../proofs/lib/Soundness.v)

This hypothesis deserves an account of its own.

For every inline external call that can take place, increasing the starting memory's permissions while retaining its contents and next block must allow a corresponding call with

- the same observable trace,
- the same returned value,
- correspondingly related resulting memories,
- exactly the same list of memory events obtained through VST's `inline_external_call_mem_events`.

The last condition is particularly important. Showing that two executions admit some common explanation in terms of memory events is a different proposition from showing equality of the particular event lists selected by VST.

I confirmed that VST's own sequential-safety theorem contains this hypothesis.

### F10. `inline_calls_deterministic` — weak

[Soundness.v, line 71 (line 71)](../../proofs/lib/Soundness.v)

The hypothesis applies globally to every external function satisfying both `ef_inline` and VST's `ef_deterministic`.

For fixed function, symbol environment, arguments and initial memory, any two successful calls must return identical values and identical memories, even when their traces differ.

It does not require a call to be possible, and it does not require equal traces.

There is an additional reason to explain this carefully. [InlineDet.v, lines 24–67 (line 24)](../../spikes/outsidebytes/InlineDet.v) establishes its equivalence to a condition on unknown built-in names and signatures, with consequences for ordinary external functions too.

An owner reading only the name of this hypothesis could substantially underestimate its scope.

## 2.2. Removal of jumps

### F11. `remove_jumps` — weak

[Jumps.v, lines 46–189 (line 46)](../../proofs/lib/Jumps.v)

The transformation is more restricted, and in one respect more permissive, than the account suggests.

It requires a chosen label discoverable along the outer sequence of statements. It copies the labeled statement **together with the remainder of that sequence**. It checks that the chosen occurrence is the first relevant occurrence, that the copied tail is closed, that it satisfies `always_returns`, and that the resulting function has no remaining goto.

The copied tail may contain loops and switches with appropriately contained breaks and continues.

The resulting function may still contain other labels.

Consequently, successful jump removal alone does not establish `no_jumps` for subsequent tick instrumentation.

### F12. `always_returns` and falling through — wrong

[Jumps.v, lines 90–116 (line 90)](../../proofs/lib/Jumps.v)

The account says the transformation excludes code at a label that falls through and requires a return on every path.

I confirmed by computation that it accepts the equivalent of

```
goto L;
L: ;
return;
```

It also accepts a labeled infinite loop followed syntactically by a return.

The first example falls through from the labeled statement into the remainder of the sequence. The second need never return.

`always_returns` is a structural check on the complete copied tail. It accepts returns both with and without values.

### F13. `jumps_removed` and `jumps_removed_behaviour` — misleading

[JumpsSound.v, lines 1116–1131 (line 1116)](../../proofs/lib/JumpsSound.v)

Both theorems explicitly require

```
remove_jumps_program which p = Some tp
```

The transformation applies to selected internal functions. Unselected functions remain unchanged.

Thus the phrase “the program without jumps” can mislead. The theorem does not establish that the resulting program is free of jumps throughout.

I agree with the subsequent correction concerning contracts. The execution theorems protect the stated whole-program implications. A separately established VST contract still describes the particular transformed function for which it was proved.

## 2.3. Splitting structure copies

### F14. `split_copies` and `shape_ok` — misleading

[Copies.v, lines 38–104 and 204–221 (line 38)](../../proofs/lib/Copies.v)

The account describes a structure consisting of fields one, one and two bytes wide.

Those are the accesses the transformation generates. The layout check itself establishes that the three selected field offsets are 0, 1 and 2, that they are full fields, that the structure occupies four bytes, and that its block-copy alignment is two.

It does not check the three declared field types or count the structure's members.

I constructed two composite environments in Rocq and evaluated `shape_ok`.

| Declared layout                                        | `shape_ok` |
| ------------------------------------------------------ | ---------- |
| Signed char, signed char, signed short                 | True       |
| Four unsigned chars, with two-byte structure alignment | True       |

This is a significant distinction between the intended use and the actual acceptance test. It does not establish an error in the soundness theorem.

### F15. `split_program` — weak

[Copies.v, lines 109–292 (line 109)](../../proofs/lib/Copies.v)

The account omits the restrictions imposed on the copies and their temporary variables.

For selected functions, the transformation requires three distinct temporary identifiers that are not parameters and are unread in the original body. Each selected copy must have the designated unqualified structure type on both sides.

Its destination must be a local variable, or a dereference of a suitably restricted expression with a local variable as its source.

In particular, an arbitrary copy between two dereferenced pointers is excluded.

These restrictions matter to anyone deciding which zlib functions the theorem can cover.

### F16. `within_reach` — wrong

[Reach.v, lines 37–38 (line 37)](../../proofs/lib/Reach.v)

The account says no byte of memory sits at the largest offset a pointer can hold.

The definition is

```
forall b ofs k p,
  Mem.perm m b ofs k p -> ofs < Ptrofs.max_unsigned.
```

Every offset carrying any permission, current or maximum, must be **strictly below** the largest unsigned pointer offset.

The difference is real. Let `M` be `Ptrofs.max_unsigned`. I evaluated a CompCert allocation covering `[M+1, M+2)`.

| Offset | Current permission |
| ------ | ------------------ |
| `M`    | None               |
| `M+1`  | Freeable           |

This memory satisfies the literal wording of the account and fails `within_reach`.

The definition also imposes no lower bound on offsets.

### F17. Necessity of `within_reach` — misleading

The account says the theorem is false without this condition.

The wrapping problem is genuine. [Wrap.v, lines 38–196 (line 38)](../../spikes/splitoverlap/Wrap.v) exhibits a memory in which an original copy is stuck while a split copy can run.

However, that example uses a different transformation and a copy between two dereferenced pointers. The current `Copies.v` rejects that form. The example also concerns particular execution states, whereas the foundation theorem concerns reachable states of whole programs.

The evidence establishes the importance of the wrapping problem. It does not, by itself, refute the present whole-program theorem with the reach hypothesis removed.

I would describe this hypothesis as required by the present theorem and motivated by pointer wraparound. Its logical necessity for the current restricted transformation needs separate evidence.

### F18. `outside_calls_within_reach` — misleading

[Reach.v, lines 47–66 (line 47)](../../proofs/lib/Reach.v)

The account says no outside function ever makes such a block, at any call.

Rocq requires preservation of the entire `within_reach` property whenever the starting memory already satisfies it. It quantifies over every external function, every symbol environment, every argument list and every successful result.

It contains no restriction to declared functions, reachable calls or calls satisfying VST preconditions.

The account understates the breadth of the quantification while overlooking the condition on the starting memory.

## 2.4. Outside functions

### F19. `outside_functions_meet` — weak

[OutsideSound.v, lines 58–66 and 167–176 (line 167)](../../proofs/lib/OutsideSound.v)

The account correctly identifies the combination of existence and universal compliance. It omits important details of what compliance means.

For every external function, specification witness, argument list, oracle state and VST memory satisfying the relevant precondition, Rocq requires

1. At least one CompCert `external_call` result on the underlying dry memory.
2. For every such result, satisfaction of `mem_evolve`.
3. For every VST memory satisfying the specified reconstruction relation and having exactly that resulting dry memory, satisfaction of the postcondition using the same specification witness and oracle state.

The postcondition obligation is conditional on such a reconstruction. This definition does not separately assert the existence of a reconstructed VST memory.

Also, “the real function” here means CompCert's external-call relation. Establishing that a particular library implementation realizes that relation remains a separate obligation.

This is one of the statements I would most strongly recommend the owner reread.

### F20. `verified_program_with_outside_calls_never_goes_wrong` — weak

[OutsideSound.v, lines 131–178 and 301–311 (line 131)](../../proofs/lib/OutsideSound.v)

The account makes `outside_functions_meet` sound like the only additional requirement.

The exported theorem also requires

- both global inline-call hypotheses,
- successful memory initialization,
- the internal definition, type and syntactic checks on `main`,
- an external specification that permits the required exits,
- universal acceptance of exit states,
- the external specification's frame property,
- argument typing implied by external preconditions.

These requirements affect which external specifications can actually be used. The theorem's statement does not establish them automatically.

### F21. `tidy_reachable` — misleading

[Declared.v, lines 126–147 and 198 (line 126)](../../proofs/lib/Declared.v)

The account says the theorem needs no hypothesis, having already mentioned the absence of built-in statements.

Its precise statement requires `no_builtin_statement p = true` and reachability of the state.

It establishes more than the account describes. Every reachable call state has a declared function definition, including internal calls. It also establishes the absence of built-in statements in the relevant executing statements, function bodies and continuations.

It needs no VST verification, determinism or permission hypothesis.

Consequently, the later statement that `more_permission_same_call` stays in all four theorems is incorrect.

### F22. `verified_program_never_goes_wrong_declared` — wrong

[DeclaredSound.v, lines 41–53, 94–117 and 239 (line 41)](../../proofs/lib/DeclaredSound.v)

The account describes this as the preceding safety theorem with a narrower determinism hypothesis.

There is also an additional program restriction. No internal function may contain an `Sbuiltin` statement.

Furthermore, the immediate premise is `declared_inline_one_result`, which ranges over declared external function definitions satisfying both inline and determinism flags.

The condition on built-in names is a separate sufficient condition established by `declared_one_result_of_builtins`. That condition quantifies over **every signature** for each listed name.

Finally, “have one result” means at most one returned-value-and-memory pair whenever successful calls occur. Existence is a separate matter.

### F23. `verified_within_reach` — wrong, and the most consequential finding

[ReachSound.v, lines 59–103 and 215 (line 59)](../../proofs/lib/ReachSound.v)

The account strongly suggests that this theorem continues the narrowing of the preceding declared-program theorem.

The actual exported type begins with

```
more_permission_same_call ->
inline_calls_deterministic ->
...
```

**The global determinism hypothesis remains.**

The theorem additionally requires the external-specification conditions, successful initialization, the internal definition of `main`, the variable-size check, absence of built-in statements, preservation of reach by declared qualifying inline functions, and preservation at every external call covered by the relevant VST precondition.

The latter condition quantifies over all external functions satisfying the precondition. It is not expressly restricted to “other” external functions.

Unlike the safety theorem, this theorem does not require the type, `plain` and `returns` checks on `main`.

There is good news here. The narrower result intended by the account is available by combining

- [DeclaredSound.reachable_sound (line 227)](../../proofs/lib/DeclaredSound.v), and
- [ReachSound.within_reach_of_sound (line 196)](../../proofs/lib/ReachSound.v).

I checked their exported types and the definition of `sound`. The former supplies exactly the reachable-state condition required by the latter.

I recommend giving that combination its own named foundation theorem, such as `verified_within_reach_declared`, and presenting its statement to the owner.

### F24. Claims about impossibility and witnesses — misleading

The account says the spike found that `more_permission_same_call` cannot be shown to hold, and that nothing shows the built-in hypotheses can hold.

The Rocq evidence requires more qualification.

[MorePerm.v, lines 45–191 (line 45)](../../spikes/outsidebytes/MorePerm.v) establishes a related permission property for the four modeled outside functions and exhibits a relation that fails that property.

[CanHold.v, lines 697–705 (line 697)](../../spikes/outsidebytes/CanHold.v) establishes the existence of a family of external-call relations satisfying CompCert's external-call properties, reach preservation, uniqueness and the four modeled contracts.

These results do not discharge the exact foundation hypotheses about CompCert's fixed external-call relation and VST's selected memory-event lists. They also do not establish that those hypotheses are impossible.

The appropriate status for the owner is **unresolved**, with partial supporting results.

# 3. The seven statements omitted or treated briefly

| Statement                                                                                       | What it establishes                                                                                                                                                                                                                        | Did omission hide anything?                                                                                                                                                                     |
| ----------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| [first_statement_is_false (line 297)](../../proofs/lib/EraseNeedsData.v) | The earlier erasure proposition requiring only fresh names and instrumented safety is false. The accompanying example has a global initializer referring to the otherwise undefined counter. Instrumentation makes initialization succeed. | **Yes.** The account mentions the example, but the formal refutation is important evidence for the data restriction.                                                                            |
| [erased_never_goes_wrong (line 599)](../../proofs/lib/EraseSound.v)      | Eligibility and instrumented safety imply original-program safety.                                                                                                                                                                         | No material omission. The account explicitly states this consequence.                                                                                                                           |
| [bounded_program_terminates (line 96)](../../proofs/lib/StepCount.v)      | A uniform bound on every finite initial run, together with safety, implies that every behavior is `Terminates t r` for some trace and integer.                                                                                             | **Somewhat.** The account gives the implication correctly but should name this independent theorem and its universal finite-run premise.                                                        |
| [clight_determinate (line 172)](../../proofs/lib/ClightDeterminate.v)    | For every Clight program, competing steps have matching traces, identical traces determine identical successors, initial states are unique, and final states cannot step and have unique results. Steps emit at most one event.            | **Yes.** CompCert determinacy permits different matching traces. This distinction helps explain why the separate inline determinism assumption remains necessary in the stated safety theorems. |
| [clight_receptive (line 184)](../../proofs/lib/ClightDeterminate.v)      | Whenever a step produces a trace, every CompCert-matching alternative trace is possible from that state, potentially with another successor. Steps emit at most one event.                                                                 | **Yes.** Readers should understand this aspect of external interaction when interpreting determinacy and behavior inclusion.                                                                    |
| [reachable_within_reach (line 236)](../../proofs/lib/Reach.v)            | The computed variable-size check and universal external-call reach preservation imply reach for every reachable memory. It requires no VST verification or program safety.                                                                 | **Yes.** This identifies precisely where the broad external-call hypothesis enters the checked copy result.                                                                                     |
| [copies_split_checked (line 2398)](../../proofs/lib/CopiesSound.v)      | Successful splitting, split-program safety, the split program's size check and universal external-call reach preservation imply both original safety and behavior inclusion.                                                               | Its substance was mentioned. Its exact hypotheses deserve explicit treatment.                                                                                                                   |

# 4. Statements and claims checked and found right

These are the positive findings, including the parts of statements whose qualifications are discussed above.

| Statement                                    | Finding                                                                                                                                                  |
| -------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `can_be_instrumented`                        | **Right.** Four structural conditions, with no safety or generation-provenance requirement.                                                              |
| `counter_not_in_data`                        | **Right.** Every global initializer is checked for counter-address references at every offset.                                                           |
| `no_jumps`                                   | **Right.** Every internal function body must be free of gotos and labels.                                                                                |
| `instrument_program`                         | **Right.** It prepends a mutable, nonvolatile, unsigned 64-bit counter initialized to the budget.                                                        |
| `instrument_function`                        | **Right.** It inserts an entry tick and a tick at the beginning of each loop iteration.                                                                  |
| `erasure_preserves_behavior`                 | **Right.** For every 64-bit budget and eligible program, instrumented safety gives original-to-instrumented behavior inclusion.                          |
| `counter_counts`                             | **Right.** Every finite instrumented run from an initial state spends at most the unsigned budget, independently of safety.                              |
| `spending`                                   | **Right.** Counted steps are taken from states executing the precise counter-write statement.                                                            |
| `erased_steps_within`                        | **Right.** Every original initial execution prefix of length `k` has an instrumented initial prefix of length at least `k`, under the stated conditions. |
| `bounded_ticks_bound_steps_holds`            | **Right.** The inequality is exactly `K × (c + 1) + 2`.                                                                                                  |
| Client arithmetic                            | **Right.** The largest instrumented weighted body size is 689, the budget is 86, and the resulting bound is 59,945 steps.                                |
| `never_goes_wrong`                           | **Right.** The safety conclusions use CompCert `semantics2` and exclude every `Goes_wrong` behavior, including failure to initialize.                    |
| `Soundness.plain`                            | **Right.** Gotos are permitted and labels are excluded, allowing the exhaustion test to be present.                                                      |
| `jumps_removed`                              | **Right.** Safety transfers from the successfully transformed program to the original.                                                                   |
| `jumps_removed_behaviour`                    | **Right.** Behavior inclusion runs from original to transformed, subject to transformed safety.                                                          |
| `split_copies`                               | **Right.** All three loads precede all three stores.                                                                                                     |
| `copies_split`                               | **Right.** Split-program safety and reach of every reachable split-program memory suffice, given successful transformation.                              |
| `copies_split_behaviour`                     | **Right.** Behavior inclusion again runs from original to transformed.                                                                                   |
| `outside_functions_meet`                     | **Right.** It requires existence and compliance of every possible external-call outcome under its precondition.                                          |
| `verified_program_never_goes_wrong_declared` | **Right.** It removes the global inline determinism premise from the safety theorem.                                                                     |
| `verified_within_reach`                      | **Right.** Its conclusion is exactly the reachable-memory condition required by the general copy theorems.                                               |

# 5. Findings about the review list itself

- **Wrong.** `copies_split_checked` appears in both tables and is explicitly named in the second account. There are six wholly unnamed statements and one briefly treated statement.
- **Misleading.** The first account directs the reader to `Ticks.v` for `instrument_program`. Its definition is in [TickStatements.v, line 185 (line 185)](../../proofs/lib/TickStatements.v).
- **Weak.** The instruction to read each theorem should explicitly require checking its exported Rocq type after the enclosing section closes. This is particularly important for `verified_within_reach`. Looking only at its declaration at line 215 conceals almost all its premises.
- **Unclear.** Claims about historical changes, what particular proofs use, and what cannot be proved cannot generally be settled by inspecting current theorem statements. They should be separated from the statement-reading exercise.

# 6. Recommendation to the owner

I would retain the first account as a useful explanation of the termination argument, subject to the corrections above. I would replace the second account's treatment of outside functions before accepting that part of the reading.

The following is the dependency summary I would put in front of the owner.

| Foundation result                                       | `more_permission_same_call` | Global inline determinism | Declared inline uniqueness |
| ------------------------------------------------------- | --------------------------- | ------------------------- | -------------------------- |
| `verified_program_never_goes_wrong`                     | Required                    | Required                  | —                          |
| `verified_program_with_outside_calls_never_goes_wrong`  | Required                    | Required                  | —                          |
| `tidy_reachable`                                        | —                           | —                         | —                          |
| `verified_program_never_goes_wrong_declared`            | Required                    | —                         | Required                   |
| `verified_within_reach`                                 | Required                    | **Required**              | —                          |
| `reachable_sound` combined with `within_reach_of_sound` | Required                    | —                         | Required                   |

This table isolates those three assumptions. The other specification, initialization, syntax and reach conditions still apply where indicated in the findings.

My priorities would be to establish and name the narrower reach theorem, give the owner an exact account of the two inline-call hypotheses, correct the definition of `within_reach`, and distinguish demonstrated counterexamples from conditions whose necessity remains open.

**I found no reversal of behavior inclusion, no error in the client's numerical step bound, and no discrepancy in the principal safety conclusions.** The substantive problem is how much the accounts leave implicit about the conditions under which those conclusions can be used.
