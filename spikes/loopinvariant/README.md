# Spike: the loop of `inflate`, given an invariant

Run on 2026-12-17 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

Every proof of the spikes before goes round the loop of the function a
fixed number of times, by unrolling it: twice for the lengths of a
stored block, five times for the copy.

That does not grow. A stream of several blocks goes round a number of
times that is not fixed. `spikes/storedcopy` records it as a limit.

One loop inside `inflate` has an invariant, the loop of `NEEDBITS(32)`
in `spikes/lengths`. It was taken from the state as it stood, which
serves because that loop changes four variables. The loop of the
function changes nearly everything.

The question was whether the loop of the function can be given an
invariant that is written down, and its body proven once from it.

## The answer

**Yes. The contract of `spikes/storedcopy` is proven again, by an
invariant in the place of the unrolling.**

1. **The invariant is written down.** On this path the loop comes back
   to its head at five places. The invariant says the state is that of
   one of them.
2. **Ten things differ from place to place,** and each is given by
   cases on the place. The rest of the state is the same at all five.
3. **The temporaries of the cases are left out.** At the head of the
   loop they hold leftovers. Twelve variables are kept.
4. **The body is proven once, by cases on the place.** Each case ends
   by showing that the state is the invariant at the next place, and
   the last returns.
5. **It went through at the first trial,** and is quicker than the
   proof it stands beside: about five minutes against six and a half.

**Nothing new is proven about `inflate`.** The contract is the one
already proven. What is new is the method.

## What was built

| File | Contents | Result |
|---|---|---|
| `ByInvariant.v` | What differs from place to place, the invariant, and the contract of `spikes/storedcopy` proven by it | Proven, in about five minutes |
| `AxiomAudit.v` | What the result rests on | The six allowed axioms |

The function is `f_inflate_split` of `spikes/structcopies`. The
contract, the rules, the tactics and the facts of the spikes before are
used as they are. The steps inside each case are those of
`StoredCopy.v` for that time round, copied.

## The invariant

**The five places.** The loop comes back to its head when a case of the
`switch` ends in `break`.

| Place | What has happened | Mode |
|---|---|---|
| 0 | Nothing: a header is to be read | TYPEDO |
| 1 | The header is read: the lengths are to be | STORED |
| 2 | The data is copied | COPY |
| 3 | The block is done | TYPE |
| 4 | The last block is done | CHECK |

**What differs.** Each is a definition by cases on the place.

| | 0 | 1 | 2, 3 and 4 |
|---|---|---|---|
| Last-block flag | 0 | 1 | 1 |
| Bit buffer, and how many bits it holds | empty | the five bits left of the header byte | empty |
| Input left | `5 + n` | `4 + n` | 0 |
| Next input byte | the first | the second | past the end |
| Room left | `m` | `m` | `m - n` |
| Next output byte | the first | the first | after the data |
| Stored length | not written | not written | 0 |
| Output | nothing known | nothing known | the data |

The mode differs at every place, as in the table above.

**What is the same.** The fields of the stream, which are written only
as the function leaves; the other fields of the state; the three local
arrays; the input; and six variables: the two counts taken at the
start, the answer so far, the two pointers and `flush`.

**What is left out.** Every temporary that a case sets before it uses
it. VST lets a state be weakened by dropping variables, so each case
may end with its temporaries still set, and the invariant does not
name them.

**Five wrong versions fail.** They were tried by hand and are not kept.

- A wrong mode at place 2: the proof stops at the end of the case of
  place 1, where the state is to be the invariant at place 2.
- The bytes left at place 1 wrong: it stops at the end of the case of
  place 0.
- Place 4 left out of the invariant: it stops at the end of the case of
  place 3.
- The pointer to the next output byte left out: it stops in the case
  of place 1, at the call of `memcpy`, whose argument is then not
  known.
- An invariant that says nothing of the output once the data is
  copied: the loop keeps it, and the proof stops at the last step,
  where the contract asks what the output holds.

## What the proof needed

- **The ten definitions,** about thirty lines.
- **The invariant,** about forty-five lines: twelve variables, three
  local arrays and twenty-six pieces of memory.
- **Three small tactics:** one puts the values of a place in the place
  of the definitions, one starts a case, and one ends it.
- **The steps of `StoredCopy.v`,** unchanged between the start and the
  end of each case but for one line: at the end of the case of place 1
  the bit buffer is said to be empty in a plainer form, so that it is
  the invariant's.

The proof is 370 lines, against 349 for the unrolled one.

## Limits

- **Nothing new is proven about `inflate`.**
- **The invariant is for this path.** It names five places of one call
  on one kind of stream. It is not an invariant for every call of
  `inflate`: nothing in it relates the state to a place in a stream.
- **The places are a chain.** From each the loop goes to the next, so
  the body still has five cases for five times round. What is gained is
  the form: a case could go back to an earlier place. None does here.
- **An invariant for one block does not show that one for several is as
  easy.** That needs a count of the blocks done, and the input and the
  output said by it. A later spike does it: see
  [spikes/storedblocks](../storedblocks/README.md).
- **The steps are copied from `StoredCopy.v`, not shared.** There are
  now two scripts of some 300 lines that go the same way.
- **Why it is quicker was not looked into.** It may be that less state
  is carried, with the temporaries dropped. That is a guess.
- **It rests on the assumed contract for `memcpy`** of
  `spikes/storedcopy`, and on two transformations of which nothing is
  proven.
- **The contract is ours, and no one has read it.**
- **Nothing is said of termination.** The invariant has no measure
  that goes down.
- **It adds to the full check:** its file takes about five minutes.
- **One target and one configuration.**
- **Few wrong versions were tried:** five invariants.

## What was said beforehand

- **That it would most likely stop at the invariant's form.** Not so.
  It went through at the first trial.
- **That the temporaries would be dropped, and the place said by a
  number.** So, and both served.
- **That the cases would go through.** So.
- **That it would be about as long as the proof it replaces, and about
  as slow.** As long: 370 lines against 349. Not as slow: about five
  minutes against six and a half.

## What it means

- **The loop of the function can have an invariant,** at the cost of
  some seventy-five lines of statement.
- **The cost of a case does not depend on how often the loop comes to
  it.** That is what unrolling could not give.
- **Several stored blocks are the next step for this method:** place 3
  goes back to place 0 when the block was not the last, and the
  invariant counts the blocks done. As it turned out in
  `spikes/storedblocks`, it goes back to place 1: the next header is
  read in the same time round.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `ByInvariant.v` | The definitions by place, the tactics, and `body_inflate_stored_copy_by_invariant` |
| `AxiomAudit.v` | Prints what the result rests on |
| `Makefile` | Builds `spikes/storedcopy`, then this file, and checks the axioms |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/loopinvariant
```

It builds `spikes/storedcopy` first, and what that depends on, and takes
about twenty-seven minutes. `make full` builds each spike once: there
this one takes about five.
