# T0004: Splitting a structure copy into its fields preserves behavior

| Field | Value |
|---|---|
| Kind | Transformation obligation |
| Status | Proven on 2026-12-22, as `copies_split` and `copies_split_behaviour` in proofs/lib/CopiesSound.v, under a premise about memory. The owner took the statement as read on 2026-12-24, from an account of it in plain English. Two small clients of `inflate` have been taken through the theorem, on 2026-12-22 and the night after, and no other program with `inflate` in it: see "What is not proven". |
| Recorded | 2026-12-22. The split was written on 2026-12-15 with no entry |

## The transformation

`split_function` in proofs/lib/Copies.v. VST refuses a statement that copies a whole structure. The split writes such a copy as loads of the structure's three fields into three new temporaries, and then stores of them. All the loads come before all the stores. It is for a structure of the shape of zlib's `code`, an entry of a decoding table, and for no other: three fields at offsets 0, 1 and 2, of types `unsigned char`, `unsigned char` and `unsigned short`, four bytes in all.

`inflate`, `inflateBack` and `inflate_table` have eighteen such copies between them, and none is elsewhere in the library.

It refuses a function unless these checks pass.

| Check | What it says | Since |
|---|---|---|
| `shape_ok` | The structure has the shape above, and is copied at an alignment of two | 2026-12-15, as three side conditions of spikes/structcopies. The alignment is new |
| `carriers_distinct` | The three temporaries differ from each other | 2026-12-15 |
| `carriers_not_params` | None of the three is a parameter of the function | 2026-12-15, as part of a wider check |
| `carriers_unread` | No expression of the function reads one of the three | 2026-12-22. The proof needed it. The earlier check asked that the function declare none of them, which is not the same |
| `copy_ok` | One side of every copy is a variable of the function, named whole. If that side is the source, the destination is reached through a pointer whose value does not depend on memory | 2026-12-22. The proof needed it, and without it the theorem is false |

`split_program` applies it to the functions of a program that a list names, and leaves every other definition as it is.

The split began as Split.v in spikes/structcopies. That file is kept as it was. The function in proofs/lib computes the same body and checks more.

## The obligation

If the split program never goes wrong, the original program has the same observable behavior. It was first said, without an entry, on 2026-12-15: "the split function never gets stuck, so the original behaves the same".

## The theorem

In proofs/lib/CopiesSound.v. It is stated in CompCert's semantics of Clight and is about any program. Let `tp` be what `split_program` makes of the program `p`, and let every memory `tp` reaches be within the reach of a pointer.

- **`copies_split`.** If `tp` never goes wrong, `p` never goes wrong.
- **`copies_split_behaviour`.** If `tp` never goes wrong, every behaviour of `p` is a behaviour of `tp`.
- **`copies_split_checked`.** The same two, with the premise about memory replaced by a computed check on `tp` and a hypothesis about outside functions.

`tp` is the program VST can prove things about. `p` is the program that is compiled.

## The premise about memory

A pointer of the machine holds an offset below 2^64, and the address of a field is computed in that arithmetic, which wraps round. CompCert's memory has no such bound. Where a structure starts two bytes before 2^64, its third field is at offset 0. The split reads it there. The copy reads four bytes on from where the structure starts, and does not wrap.

`within_reach`, in proofs/lib/Reach.v, says that no byte of a memory is at the last offset a pointer can hold or past it. The theorem takes it of every memory the split program reaches.

`reachable_within_reach` in the same file shows where it can be had from. It holds of a program if

- every variable of every function and every global variable is no larger than a pointer can reach, which a computed check decides; and
- no call of an outside function makes a block that is: `outside_calls_within_reach`. This is a hypothesis about what CompCert leaves open, the behaviour of an outside function, and it is not proven.

## Why the checks are needed

The split is not the copy. Each of these is shown by an example that is proven, in spikes/splitoverlap, or was found while the theorem was being proven.

- **An overlap in part.** A copy of a structure onto a place that overlaps it in part has no step in Clight, and its split runs. `copy_ok` rules it out: the block of a variable is as large as the structure and no larger, so another place of that size in it is the same place.
- **A destination that moves.** The split finds the destination three times, once before each store, and the copy once. Where finding it reads memory that the first store has changed, the later stores go elsewhere. `copy_ok` rules it out: the destination is a variable, or is reached through a pointer whose value does not depend on memory. No example of this is proven.
- **Fields that wrap round.** As above. The premise about memory rules it out.
- **A field with no defined value.** The split is stuck on it and the copy is not. This needs no check: the theorem is about a split program that never goes wrong.

## What is not proven

- **Anything about a program with `inflate` in it, but for two small clients.** On 2026-12-22 a client that calls `inflate` once, on one stored block, was taken through this theorem and the one for jumps, in spikes/inflateclient. That night a second, which calls `inflateInit2`, `inflate` and `inflateEnd`, was taken through both, in spikes/initclient. What follows was written before that, and holds of every other program. The split that is proven gives, for `inflate`, `inflateBack` and `inflate_table`, exactly the functions the spikes have used, and all its checks pass on them: that is computed, in spikes/copiesproven. Both transformations, T0001 and this one, apply in turn to the whole of `inflate.c`. But the theorem is about a whole program with a `main`, and none that calls `inflate` has been taken through it.
- **That zlib only copies entries that were written.** The split is stuck on a field that was never written. Whether every entry zlib copies has been written is the other half of part two of question 3. It was tested on 2026-12-22, in spikes/writtenentries: on 638 streams, every entry copied had been written. That is a test and not a proof. For `inflate` the state is set to zero when it is made, so every entry holds a value whatever was written to it. For `inflateBack` it is not.
- **The hypothesis about outside functions.** It is in the statement of `copies_split_checked`.
- **Any structure but the one shape.**
- **The converse,** for the reason given under T0001.

## What it rests on

Four of the six axioms the contract proofs use, and three of CompCert's that are in audit/execution-axioms.txt: the two about external functions and inline assembly, and its proof irrelevance. It does not use VST.

Its premise, that the split program never goes wrong, comes from VST through proofs/lib/Soundness.v, which adds two hypotheses about external calls.

## What relies on it

One small program so far: `written_never_goes_wrong` in spikes/copiesproven/Join.v. A function of that program copies a structure in the three ways zlib does. The program with the copies split is verified in VST, and the theorem gives that the program as clightgen translates it never goes wrong.

It will be relied on for inflate.c, infback.c and inftrees.c.

## Evidence beside the theorem

- **Nineteen wrong versions were tried against the proof,** on 2026-12-22, and all fail. Twelve take a check away. Seven of those failed where the checks are taken apart, which shows little. For those seven a deeper version was made, in which the check is empty or a number of the shape is wrong everywhere, and each fails where the fact is used.
- **Two examples of the split and the copy differing are proven,** in spikes/splitoverlap.

## History

- **2026-12-15.** The split was written, in spikes/structcopies, with no proof and no entry. One way it differs from the copy was found then: a field never written.
- **2026-12-22.** Two more ways were found, an overlap in part and fields that wrap round, and a third while the proof was written, a destination that moves. The theorem was proven with checks and a premise that rule them out, as part two of question 3 of Milestone 3. Later that day the first way, a field never written, was tested for zlib's decoder in CompCert's interpreter, and not met on any stream tried. And the theorem was used for one small client of `inflate`, in spikes/inflateclient.
- **2026-12-23.** Used for a second client of `inflate`, which lets zlib make its state, in spikes/initclient.
- **2026-12-24.** The split, the three theorems and the premise about memory were put to the owner in plain English, with where they could mislead: the hypothesis that no outside function makes a block out of a pointer's reach, which nothing proves. The owner said: "Take them as read". What was put was an account, not the text in Rocq.
