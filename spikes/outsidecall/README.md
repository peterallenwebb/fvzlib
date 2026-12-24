# Spike: a call of a function from outside, and an assumed contract

Run on 2026-12-22 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

**Moved on 2026-12-24.** `OutsideSound.v`, the general theorem, is now
[`proofs/lib/OutsideSound.v`](../../proofs/lib/OutsideSound.v), by the
owner's word of that day. Where this README names it, it is there. The
rest of the spike is as it was, but for the lines that read it.

This belongs to question 3 of
[Milestone 3](../../docs/design/milestone-3.md), and was done before
its part two. The owner's rule of 2026-12-19 puts the least clear step
first, and this was the least clear step of part three.

## The question

`inflate` calls `memcpy`, which is not in zlib. Every contract the
spikes prove for `inflate` takes a contract for `memcpy` as given:
"if `memcpy` does this, then `inflate` does that". Part three of
question 3 is to carry one such contract to a statement about
executions of a whole program.

The one program taken that far, the client of `adler32.c`, calls
nothing from outside. So it was not known whether an assumed contract
can be carried through VST's soundness theorem at all, nor what the
statement at the end would have to assume, and in what words.

## The answer

**Yes, by another way than the one the project has used, and the
assumption then stands in the statement, in VST's words and not as a
claim about bytes.**

1. **The way used so far cannot pass an outside call.**
   `proofs/lib/Soundness.v` uses VST's theorem with VST's empty
   specification of outside functions. A program verified that way
   reaches no call of an outside function, ever: `no_outside_call`, in
   `NoOutside.v`. VST's tactic refuses the contract of `memcpy` there,
   and the theorem says why no tactic could accept it.
2. **VST has a way to use such a contract.** A specification of outside
   functions is made from the list of contracts. Against it the whole
   of the small program is verified, `memcpy` with its contract and
   all: `assumed_verified`, in `Assumed.v`.
3. **A second theorem takes that to executions.**
   `verified_program_with_outside_calls_never_goes_wrong`, in
   `OutsideSound.v`, is the theorem of `Soundness.v` for any
   specification of outside functions. It has one hypothesis more:
   `outside_functions_meet`.
4. **For the small program:** `outside_program_never_goes_wrong`, in
   `Carried.v`. If the outside functions meet their contracts, the
   program as clightgen translates it never goes wrong.
5. **A function that no path reaches needs no proof of its body.** A
   contract with a false precondition is proven for a function that
   VST refuses to start on, in three lines. An outside function that is
   never called gets such a contract too.

## The hypothesis, in words

`outside_functions_meet` says, of every outside function and every call
of it at which VST's precondition holds:

- CompCert's relation for that function has a result; and
- every result it can have changes permissions on memory only as VST
  allows, and meets VST's postcondition in every memory VST can build
  over the bytes the call left.

(Corrected on 2026-12-22. This said "changes no permission on memory".
The definition never asked that: a place may go from no permission to
full permission, or from full to none. It was found when a function
that makes memory was taken this way, in
[spikes/outsidealloc](../outsidealloc/README.md).)

**It is a hypothesis of the theorem and not an axiom.** `Print
Assumptions` does not list it. It is in the statement, and whoever
states a result by this theorem states it too.

**It is in VST's words.** The precondition and the postcondition are
those of the contract, read in VST's model of memory, which has
permissions and shares beside the bytes. Nothing here says "the bytes at
`p` are then the bytes at `q`". So a reader cannot hold the hypothesis
against the C standard's account of `memcpy` without knowing VST's
model.

**Nothing checks the contract against what `memcpy` does.** A wrong
contract gives a theorem as well, with a hypothesis that no real
`memcpy` meets. That is what "assumed" means, and it is now in one
place.

## What a claim about bytes would take

VST's theorem asks for a second, "dry" specification that speaks of
CompCert's memory alone, and for a proof that VST's specification
follows from it. Here the dry specification is made to say exactly what
VST's says, so that proof is immediate, and the hypothesis is the one
above.

To have the hypothesis as a claim about bytes, the dry specification is
written by hand, "the call stores at `p` the bytes read at `q` and
changes nothing else", and VST's contract is then proven from it. That
is a proof inside VST's model of memory. VST's own examples do it for
functions that read and write a buffer, with a file of lemmas that is
not in the installed library. It was not tried. It is the price named
by this spike, and it is not known how large it is. (Since then: it was
done for a model of zlib's two memory functions, on 2026-12-22, in
about 640 lines: see [spikes/outsidealloc](../outsidealloc/README.md).
It is not done for `memcpy`. And since: it was done for `memcpy` and
`memset` on 2026-12-23, in about 860 lines: see
[spikes/outsidebytes](../outsidebytes/README.md).)

## Three ways to go on, for the owner

| | What | What it costs | What the claim then assumes |
|---|---|---|---|
| 1 | Keep the hypothesis as it is | Nothing more | That `memcpy` meets its contract, in VST's words |
| 2 | Prove the contract from a claim about bytes | A proof in VST's model of memory, of unknown size, likely with lemmas taken from VST's examples | That CompCert's `memcpy` copies the bytes and changes nothing else |
| 3 | Build zlib with `NO_MEMCPY`, so that it uses its own `zmemcpy` of `zutil.c`, and prove that function | A loop over bytes to prove. The build is then not the default one | Nothing about `memcpy`. But the program proven is not the one a default build links |

No choice is made here.

## What was tried against it

Seven wrong versions, each one change to a copy of the spike.

| | What was changed | What happens |
|---|---|---|
| W1 | The contract of `memcpy` says nothing of what it wrote | The proof of `main` fails where it reads the copied byte |
| W2 | The hypothesis does not say that the outside call has a result | The theorem fails: the program could be stuck at the call |
| W3 | The hypothesis does not say that a result meets the postcondition | Fails where safety has to go on after the call |
| W4 | The hypothesis does not say that permissions are kept | Fails at the same place |
| W5 | The dry postcondition does not say that permissions are kept | Fails: VST's theorem asks it of a dry specification |
| W6 | The postcondition is asked in every memory over the bytes left, not only in those VST builds | Fails, for a reason of the proof's wording. This version asks more, not less, and is not a wrong one |
| W7 | The outside function that is never called is given a contract that can be used | Fails in `Assumed.v`: VST asks that a postcondition say the result has its type, and this one says nothing |

- **W1 shows that the contract is used.** That the branch with the two
  other functions is not taken is known only from what `memcpy` wrote.
- **W2 to W5 show that each part of the hypothesis is needed** by the
  proof as it is written.
- **W6 and W7 show less than they were meant to.** W6 is a stronger
  hypothesis, and a proof worded for it would pass. W7 fails on a
  condition about types, so it does not show what a usable contract
  for a function that is never called would come to.
- **The wrong versions are not kept.**

## What was said beforehand

Said to the owner before the work began, on 2026-12-22.

- **That it would not go through as it stands.** So, and more than was
  said: it is proven that it cannot.
- **That VST would ask for an outside function's contract to be
  justified against something, and that the project had given it
  nothing.** So. The something is a specification of outside functions,
  and the project had used the empty one.
- **That there would be a way through at a price, most likely an
  assumption in the final theorem about what CompCert's `memcpy`
  does.** So. Not foreseen: that the assumption comes out in VST's
  words, and that a claim about bytes is a further step with a price of
  its own.
- **That `Soundness.v` might need reworking, by an amount that could
  not be said.** It is not changed. A second theorem stands beside it
  and uses its lemmas. The file is 352 lines.
- **That the function no path reaches would be easy.** So for the
  program's own function. For the outside one, VST's tactic did not end
  in 100 seconds, and the step was done by hand. Its contract needed a
  false postcondition as well as a false precondition.

## Limits

- **One small program of ours.** It calls `memcpy` once, with four
  bytes. No contract of `inflate` is carried anywhere.
- **The hypothesis is asked of every outside function,** not of `memcpy`
  alone. Of a function whose precondition never holds it asks nothing.
  That `memcpy` is the only outside function of the program with a
  contract of another kind is read from `Contracts.v` and from VST's
  list of built-in functions. It is not proven.
- **That any `memcpy` meets the hypothesis is not shown.** If none
  could, the theorem would say nothing. A proof from a claim about
  bytes, the second way above, is what would show it.
- **That `main` reaches the call of `memcpy` is by reading.** So that
  this program cannot be verified the first way is not itself a
  theorem. What is proven is that no program verified that way reaches
  such a call.
- **The statement is that the program does not get stuck.** The values
  it computes are not in it.
- **The two hypotheses of `Soundness.v` stay,** about calls that
  CompCert may expand inline.
- **One translation unit.** Nothing here is about linking.
- **The general theorem is in a spike.** No one has read its statement.
- **Calls through a pointer to a function are not looked at.** `inflate`
  makes none on the paths the spikes prove.

## Files

| File | What it holds |
|---|---|
| `outside.c` | The small program: a call of `memcpy`, an outside function that is never called, and a function of its own that is never called and that VST refuses to start on |
| `Contracts.v` | The contracts, and the proofs of `main` and of the refused function |
| `NoOutside.v` | `no_outside_call`: with VST's empty specification, a verified program reaches no outside call |
| `Null.v` | VST's tactic refusing the contract of `memcpy` under that specification |
| `Assumed.v` | The whole program verified against a specification made from the contracts |
| `OutsideSound.v` | The general theorem, with `outside_functions_meet` |
| `Carried.v` | `outside_program_never_goes_wrong` |
| `AxiomAudit.v` | 8 results with what each rests on |

## Building

```
make -C spikes/outsidecall
```

It needs the pinned toolchain, including VST. It builds `proofs/lib`
first.

**What it rests on.** The six axioms of `audit/allowed-axioms.txt` and
the five of `audit/execution-axioms.txt`, as the client of `adler32.c`
does. No axiom is added. The assumed contract is a hypothesis and is
not among them.
