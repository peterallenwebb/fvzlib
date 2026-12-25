# T0001: Removing forward gotos preserves behavior

| Field | Value |
|---|---|
| Kind | Transformation obligation |
| Status | Proven on 2026-12-21, as `jumps_removed` and `jumps_removed_behaviour` in proofs/lib/JumpsSound.v. The owner took the statement as read on 2026-12-24, from an account of it in plain English, without reading the text of Jumps.v: see "The reading that is owed". Two small clients of `inflate` have been taken through the theorem, on 2026-12-22 and the night after, and no other program with `inflate` in it: see "What is not proven". |
| Recorded | 2026-11-24 |

## The transformation

`remove_jumps` in proofs/lib/Jumps.v. It puts a copy of the code at a label in place of each jump to that label, and takes the label away. It is for a function that jumps forward to one label near its end, as `inflate` and `inflateBack` do.

It refuses a function unless four checks pass.

| Check | What it says | Since |
|---|---|---|
| `closed` | The code at the label has no jump and no label, and no `break` or `continue` that would leave it | 2026-12-15, in spikes/forwardjumps. Before that no `break` was allowed at all, and `inflate` was refused |
| `always_returns` | Every path through that code ends in a `return` | 2026-11-24 |
| `label_first` | No statement before the label has a label of the same name in it | 2026-12-21. The proof needed it |
| `goto_free` | No jump is left afterwards. So every jump of the function went to the one label | 2026-12-21. The proof needed it |

`remove_jumps_program` applies it to the functions of a program that a list names, each with its label, and leaves every other definition as it is.

The removal began as GotoElim.v in spikes/transfer, and its first check was weakened in spikes/forwardjumps. Those files are kept as they were. The function in proofs/lib computes the same body and checks more.

## The obligation

As recorded on 2026-11-24: if the transformed program never gets stuck, the original program takes corresponding steps and has the same observable behavior.

## The theorem

In proofs/lib/JumpsSound.v. It is stated in CompCert's semantics of Clight and is about any program. Let `tp` be what `remove_jumps_program` makes of the program `p`.

- **`jumps_removed`.** If `tp` never goes wrong, `p` never goes wrong.
- **`jumps_removed_behaviour`.** If `tp` never goes wrong, every behaviour of `p` is a behaviour of `tp`. A behaviour is CompCert's: the events of an execution, and how it ends, with the value `main` returns if it ends.

`tp` is the program VST can prove things about. `p` is the program that is compiled. So the two carry what a VST proof shows to the program as written.

The proof is a simulation, as was expected when the obligation was recorded. `p` follows each step of `tp`. Where `tp` runs a copy of the code at the label, `p` first jumps to the label and then runs the code there. From then on the two run the same code with different things waiting to be done after it. That makes no difference because the code returns on every path and never gets to what waits. This is what the first two checks are for, and it is an invariant of the simulation: `match_cont`, whose rule `mc_base` allows the two programs to differ in what waits only where the statement now running can be left by a `return` and in no other way.

The simulation goes from `tp` to `p`. The theorems need the other direction. CompCert gives it for a first program that is receptive and a second that is determinate. CompCert proves the first of Clight, for the other of its two semantics, and does not prove the second. proofs/lib/ClightDeterminate.v proves both, as `clight_receptive` and `clight_determinate`.

The three files are 1574 lines: 242 for the removal, 197 for determinacy and 1135 for the theorem. The estimate was several hundred.

## The reading that is owed

The milestone asks that the statement of a foundation be read by the owner. On 2026-12-22 the statement was put to the owner with a guide: the two theorems, and proofs/lib/Jumps.v, which is the one file of ours they depend on. The owner said:

> I have not read Jumps.v, and will have to do it at a later date. Assume for now that I agree it is correct and document it as something I will owe you by the end of the project, with a note about the risk implied, which I accept.

- **What is owed.** A reading of proofs/lib/Jumps.v, 242 lines with no proof in it, and of the two statements at the end of proofs/lib/JumpsSound.v. By the end of the project.
- **The risk.** Rocq checks the proof. No one but its author has checked that the statement says what is meant. If the removal does something other than what is meant, accepts a function it should refuse, or is not the removal the later proofs use, then every result about `inflate` that goes through this entry is about another function than the one believed, and nothing in the build would show it.
- **What stands against it, all by the same author as the statement.** Rocq computes that the removal gives the functions the spikes use. Ten wrong versions were tried. Four functions it must refuse are refused.
- **The owner accepts that risk** until the reading is done.

**2026-12-24: taken as read.** The removal and the two theorems were put to the owner in plain English, with the other readings then owed: what the removal does, what it refuses, what the theorems say and leave out. The owner said: "Take them as read". What was put was an account. The 242 lines of Jumps.v were not put, and the owner has not said they were read.

- **What the owner was told of the risk above.** A mistake in Jumps.v cannot make the two theorems false: they hold of whatever the removal returns, and their conclusion is about the program as written. That is so of "never goes wrong" and of behaviours. It is not so of a contract proven in VST for a function without its jumps: such a contract is about the function the removal gives.
- **The reading is no longer listed as owed.** Whether an account in place of the text meets what the milestone asks of a foundation is for the close of the milestone.

## What is not proven

- **Anything about a program with `inflate` in it, but for two small clients.** On 2026-12-22 a client that calls `inflate` once, on one stored block, was taken through this theorem and the one for structure copies, in spikes/inflateclient. That night a second, which calls `inflateInit2`, `inflate` and `inflateEnd`, was taken through both, in spikes/initclient. What follows was written before that, and holds of every other program. The removal that is proven gives, for `inflate` and for `inflateBack`, exactly the functions the spikes have used: that is computed, in spikes/jumpsproven. But the theorem is about a whole program with a `main`, and none that calls `inflate` has been taken through it. The functions the spikes prove contracts for have also had their structure copies split, by a second transformation, which is ledger entry T0004 and was proven on 2026-12-22.
- **The converse.** That every behaviour of `tp` that is not a wrong one is a behaviour of `p`. It follows from the simulation by a theorem of CompCert's whose proof takes an axiom of choice, `ClassicalEpsilon.constructive_indefinite_description`, which the project's audit does not allow. It is not stated.
- **Backward jumps.** `inflate_fast` has two, and the removal refuses it. The transformation for those has no theorem.
- **A function with jumps to more than one label.** The removal refuses it.

## What it rests on

Four of the six axioms the contract proofs use: excluded middle, functional extensionality, and the two behind the real numbers. And two axioms of CompCert about external functions and inline assembly, `Events.external_functions_properties` and `Events.inline_assembly_properties`, which are in audit/execution-axioms.txt. Excluded middle comes with CompCert's theory of behaviours. It does not use VST.

Its premise, that the transformed program never goes wrong, comes from VST through proofs/lib/Soundness.v, which adds two hypotheses about external calls. That path brings in three more axioms.

## What relies on it

One small program so far: `written_never_goes_wrong` in spikes/jumpsproven/Join.v. Two functions of that program leave a loop by a jump. The program without the jumps is verified in VST, and the theorem gives that the program as clightgen translates it never goes wrong.

It will be relied on for inflate.c and infback.c.

## Evidence beside the theorem

- **Ten wrong versions of the removal were tried against the proof,** on 2026-12-21. Each of the four checks was taken out in turn, and six changes were made to what `closed` and `always_returns` accept. The proof fails for nine, each at the place that needs what was taken away.
- **One passes, and it shows a check that is stricter than it need be.** `closed` does not allow a `continue` in the second part of a loop, where Clight has no step for it. The theorem holds without that: both programs are stuck there alike. The check is kept, so that the removal accepts no more than the one the spikes used.
- **Four small functions that the removal must refuse are refused,** each for one check and no other. They are in spikes/jumpsproven/Wrong.v. What would go wrong with each is said there and not proven.

## History

- **2026-11-24.** Recorded, in prose. The removal was applied to a toy function and a VST contract was proven for the result. Transfer.v in spikes/transfer proved, for that toy, that CompCert's semantics sends the jump to exactly the code the removal copies.
- **2026-12-15.** The removal was run on the real functions, in spikes/forwardjumps, with no proof. It applied to `inflateBack`. It refused `inflate`, whose code at the label begins with a macro written `do { ... } while (0)`: a loop that ends in a `break`. A weaker check admitted it: no `break` or `continue` leaves that code. That it was enough was "an argument and not a proof".
- **2026-12-21.** Proven, with the weaker check, as part one of question 3 of Milestone 3.
- **2026-12-22.** Used for one small client of `inflate`, in spikes/inflateclient: the client as written never goes wrong.
- **2026-12-23.** Used for a second client, which lets zlib make its state, in spikes/initclient.
- **2026-12-24.** The owner took the statement as read, from an account in plain English.
