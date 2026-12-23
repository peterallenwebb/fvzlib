# Spike: a stored block whose lengths do not agree

Run on 2026-12-19 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

Every contract of the spikes before is for a call that `inflate`
accepts. They say what it does with a stream. None says that it
refuses anything, and none that what it refuses is not a stream.

Two things had not been met.

- An error path. On an error `inflate` stores a pointer to a message in
  the stream, sets the mode to BAD, and the next time round answers
  `Z_DATA_ERROR`.
- A global of the program. The message is a string in the program, and
  no contract here had named one.

A stored block carries its length twice: once as it is, and once as
its one's complement. `inflate` checks one against the other.

The question was whether a proof can go the way of that check failing,
and whether the bytes it then refuses are bytes the specification
refuses.

## The answer

**Yes to both, for this one kind of bytes.**

1. **A contract for the call is proven.** With the header of a stored
   block and four bytes whose two numbers do not add up to 65535,
   `inflate` reads the five bytes, stores the message, sets the mode to
   BAD and answers `Z_DATA_ERROR`. It holds for any `flush`, and for a
   block that is the last or not.
2. **The contract names the message.** The stream's field `msg` points
   at the program's string "invalid stored block lengths". VST took
   that as it stands.
3. **A fact in pure Rocq: such bytes are no Deflate stream,** under any
   reading, whatever follows them.
4. **One contract says both.** It follows from the first, and adds the
   fact to what holds afterwards.

**It does not rest on the assumed contract for `memcpy`:** nothing is
copied. It rests, as before, on two transformations of which nothing
is proven.

## What was built

| File | Contents | Result |
|---|---|---|
| `WrongLengths.v` | `inflate` called with a stored block's header and lengths that do not agree | Proven, in about three and a half minutes |
| `NoStream.v` | Bytes that begin so are not a Deflate stream of the specification | Two facts proven, on no axioms |
| `Refused.v` | The contract restated, with the fact added | Proven, derived |
| `AxiomAudit.v` | What six of the results rest on | Three on no axioms, three on the six allowed |

The function is `f_inflate_split` of `spikes/structcopies`. The rules,
the tactics and the facts of the spikes before are used as they are.
The script up to the check of the lengths is that of `spikes/lengths`.

## The contract

**Before.** The mode is TYPE, the last block has not been seen, no bits
are held, and there is no window. Five bytes or more are available.

- The first, `b`, is any header of a stored block, last or not.
- The next two, `l0` and `l1`, are a number `l0 + 256 * l1`.
- The two after, `n0` and `n1`, are a number `n0 + 256 * n1`.
- The two numbers do not add up to 65535.

The argument `flush` is any. The stream may have a check or not.

**After.**

- The function answers `Z_DATA_ERROR`, which is -3.
- The stream's field `msg` points at the program's string
  "invalid stored block lengths".
- The mode is BAD.
- The five bytes are read and counted as used. What is after them is
  as it was.
- The last-block flag is bit 0 of `b`.
- The bit buffer holds the 32 bits of the four bytes.
- Nothing is written to the output.

**In `Refused.v`, also:** under no reading and for no data are these
bytes, with whatever follows them, a Deflate stream.

**Four wrong versions fail.** They were tried by hand and are not kept.

- A contract whose answer is `Z_OK`: the proof stops at the last step.
- A contract whose message is another string of the program: the same.
- A contract that lets the lengths agree as well: the proof stops at
  the check of the lengths.
- The fact without the condition that the lengths do not agree: its
  proof stops at its last step, where the contradiction is to come
  from.

## What the proof of the function needed

- **A contract with the program's globals in it.** VST gives a name,
  `gv`, for where the globals are, and the contract says the field
  holds `gv ___stringlit_13`. The store of the message needed nothing
  more than one step.
- **The check of the lengths read the other way.** `spikes/lengths`
  has: if the numbers add up to 65535 the check passes. Here: if the
  check passes they add up to 65535. The same four facts serve.
- **The case of BAD,** a new case of the function: 8 of 33 before,
  9 now.
- **The code that leaves, with `flush` not known.** Whether the answer
  is to be made a buffer error is asked of `flush` and of the answer.
  The answer is not `Z_OK`, so both ways of `flush` end the same, and
  both are gone through.
- **One variable fewer.** VST's notation for a contract takes 22
  variables, and the global made 23. The size of the input is now said
  by the bytes that follow the five, not by a variable of its own.

The proof is 281 lines, against 279 for the lengths that agree.

**It stopped three times, each on a small thing:** the 23 variables;
the form in which VST gives the check that passed, which is a test
that is true and not an equation; and a step of tidying at the end
that named a variable VST had already replaced.

## The fact

**`wrong_lengths_no_stream`.** If the bits of `b` are a first bit,
`number_bits 2 0` and a pad, and `l0`, `l1`, `n0`, `n1` are bytes whose
two numbers do not add up to 65535, then for no reading `r`, no `rest`
and no `data` does `deflate_as r (b :: l0 :: l1 :: n0 :: n1 :: rest)
data` hold.

**How it is proven.** Suppose it did.

- The first block of the stream is a stored block of the
  specification, whether BFINAL is set or not.
- What follows a stored block is whole bytes, so its pad has five
  bits, the same five as the pad of the header byte.
- So the bits of `l0` and `l1` are the length of the block's data as
  `number_bits 16`, and the bits of `n0` and `n1` are its complement.
- Then the two numbers add up to 65535.

The argument about the pad is that of `spikes/specstream`, now for a
block that need not be the last. Two facts of that spike are used as
they are. Its proof stopped once, on a name used twice.

## Limits

- **The contract does not keep what the output holds, and cannot say
  what is not read.** An output of a byte or more that can be written
  is asked for, and is given back with nothing said of its bytes. Of
  the input after the five bytes the contract says that it is as it
  was. That the C writes no output and reads no sixth byte is so of
  the C, and is not in what is proven. Found by the review of
  2026-12-23.
- **One error only,** of the many that `inflate` can answer.
- **One kind of bytes:** wrong lengths in the first block of the
  stream. Not an error after good blocks.
- **It says `inflate` rejects these bytes, which the specification
  rejects. It does not say `inflate` rejects all that the
  specification rejects,** nor that it accepts only what the
  specification accepts.
- **The fact is added to the contract, not drawn from the function.**
  It holds of the bytes whatever `inflate` does. One statement says
  both things; the proof of the function does not use the fact, nor
  the fact the function.
- **The header is said in the specification's words, the lengths are
  not.** That the two numbers do not add up to 65535 is said in the
  contract's own words.
- **It rests on two transformations of which nothing is proven:** the
  removal of jumps and the split of the structure copies.
- **The contract is ours, and no one has read it.** Nothing shows that
  the precondition can be met, beyond the wrong versions that were
  refused.
- **The specification has been read only by its author.**
- **What the message says is not checked.** The contract says which
  global the field points at. That the global holds those words is in
  the program as clightgen gives it, and nothing here reads it.
- **The loop of the function is unrolled,** three times, as in the
  spikes before `spikes/loopinvariant`.
- **The proof names temporaries by their numbers,** as before.
- **There is no window,** as before.
- **Nothing is said of termination.**
- **It adds to the full check:** its files take about four minutes, and
  hold 4.6 GB at most, the most of the spikes that are not counted as
  large.
- **One target and one configuration.**
- **Few wrong versions were tried:** three contracts and one fact.

## What was said beforehand

- **That it would most likely stop at the message.** Not so. The store
  of the message went through at the first trial. The contract's
  statement stopped once near it, on the number of variables.
- **That the rest of the function's side was near known ground.** So.
- **That the fact would need the argument about the padding again,
  about a hundred lines.** So: 99 lines with its notes.
- **That the proof would take about four minutes, and might hold
  enough memory to count among the large ones.** About three and a
  half minutes. It does not count among the large ones: 4.6 GB against
  a limit of 5.5.
- **That it would hold for any `flush`.** So.

## What it means

- **An error path costs no more than a path that succeeds.**
- **A global of the program is no obstacle** where the function only
  takes its address.
- **For this kind of bytes the two sides meet:** the specification
  takes them as no stream, and `inflate` answers an error. With
  `spikes/specstream`, which has the same block with lengths that
  agree, the check of the lengths is covered both ways.
- **The other errors of a stored block are few:** there is no other
  check in it. The errors of the other kinds of block are behind the
  code that reads those blocks.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `WrongLengths.v` | `lengths_equal`, the contract, and `body_inflate_bad_lengths` |
| `NoStream.v` | `blocks_first_stored` and `wrong_lengths_no_stream` |
| `Refused.v` | The contract with the fact, `refuses_sub` and `body_inflate_refuses` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/specstream`, and what that depends on, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the specification
and the patched zlib tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/badlengths
```

It builds `spikes/specstream` first, and what that depends on, and
takes about twenty-seven minutes. `make full` builds each spike once:
there this one takes about four.
