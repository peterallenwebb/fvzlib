# Spike: a stored block, copied to the output

Run on 2026-12-17 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

The proofs of the spikes before end where the copy of a stored block
begins. `inflate` has read the header and the lengths, the mode is COPY,
and no input is left.

Two things had not been met.

- A function that is called, other than `inflateStateCheck`. The copy
  is a call of `zmemcpy`, which in this build is `memcpy`, a function
  from outside zlib.
- A write to memory outside the stream and its state.

There is a third thing in the way. Once anything is written to the
output, `inflate` calls `updatewindow` as it leaves, which allocates
the window through a function pointer. It does not when the last block
is finished and `flush` is `Z_FINISH`, or when it has met an error.

The question was whether a proof can pass the call and the write, and
so reach a contract that says what `inflate` puts in the output.

## The answer

**Yes, on a contract for `memcpy` that is assumed. One contract is
proven, for one call that decodes a whole stream.**

1. **The call is passed.** VST took it at the first trial, once the two
   arrays were split so that `memcpy` is given a piece of each.
2. **The output holds the data.** That is the first contract here that
   says what `inflate` writes.
3. **The contract is for a whole stream,** from the mode TYPE to the
   mode DONE and the answer `Z_STREAM_END`. That is the first too.
4. **`updatewindow` is kept out by the choice of the call:** a last
   block, and `flush` is `Z_FINISH`.

**What is proven is conditional.** If `memcpy` does what its contract
here says, then `inflate` does what its contract says. Nothing proves
the first part, and the axiom check does not show it.

## What was built

| File | Contents | Result |
|---|---|---|
| `Memcpy.v` | A contract for `memcpy`, and the list of contracts the proof may use | Assumed. Nothing is proven of it |
| `Arrays.v` | An array of bytes split in two, and put together again; a pointer moved on by a number that is not fixed | Five facts proven |
| `StoredCopy.v` | `inflate` called once with a raw stream that is one stored block | Proven, in about six and a half minutes |
| `AxiomAudit.v` | What the six results rest on | Each on the six allowed axioms |

The function is `f_inflate_split` of `spikes/structcopies`. The rules,
the tactics and the facts of the spikes before are used as they are.
The script up to the case of COPY is that of `spikes/lengths`, with the
number of bytes left now a variable.

## The contract for `memcpy`

It has the shape of the contract that VST's examples give `memcpy`. It
was written here, and not compared with theirs.

- **Before.** `n` bytes at the source that can be read and are defined,
  and `n` bytes at the destination that can be written. `n` fits in 32
  bits. The two pieces are apart, since they are held separately.
- **After.** The destination holds the bytes of the source, the source
  is unchanged, and the answer is the destination.

It asks more than `memcpy` needs: a length of 64 bits would do, and the
source bytes need not be defined.

## The contract for `inflate`

**Before.** The mode is TYPE, the last block has not been seen, no bits
are held, there is no window, and the stream has no check: it is raw.
`5 + n` bytes are available.

- The first, `b`, is a header of a stored block whose bit 0 is set: it
  is the last block.
- The next two, `l0` and `l1`, are the length `n = l0 + 256 * l1`,
  which is not 0.
- The next two, `n0` and `n1`, are its complement: the two numbers add
  up to 65535.
- The last `n` bytes are the data.

There is room for `m` bytes of output, and `m` is at least `n`. The
argument `flush` is `Z_FINISH`.

**After.**

- The function answers `Z_STREAM_END`.
- The first `n` bytes of the output are the data. Nothing is said of
  the `m - n` bytes beyond.
- The `5 + n` bytes are read and counted as used, and `n` bytes are
  counted as written, in the stream and in the state.
- The mode is DONE, the last-block flag is set, the stored length is 0,
  and no bits are held.
- The input is unchanged.

**Six other versions were tried.** They were tried by hand and are not
kept. Five are refused.

- A contract that does not ask for room for the data: the script stops
  where `inflate` tests whether the length is more than the room.
- A contract with `flush` as `Z_NO_FLUSH`: the script stops at the
  test before `updatewindow`, which would then be called.
- A contract for a stream that may have a check: the script stops in
  the case of CHECK, at the test of whether there is one.
- A contract whose output is the data reversed: the script stops at the
  last step.
- A contract for `memcpy` that says nothing of what is written: the
  script stops where the output is put together again, since nothing
  says what its first piece holds.

**One is accepted, and it is not wrong.** A contract for `inflate` that
says nothing of what the output holds is proven by the same script. It
was meant as a wrong version, and it is only a weaker one: saying
nothing of the bytes is less than saying what they are. A contract here
can always be made to say less. Nothing in the proof shows that a
contract says enough.

## What the proof needed

- **The contract for `memcpy`.**
- **Three facts about arrays.** The input is one array of `5 + n`
  bytes, and `memcpy` reads the `n` after the first five. The output
  is one array of `m` bytes, and `memcpy` writes the first `n`. Each
  is split before the call. Afterwards the input is put together as it
  was, and the output with its first piece now known.
- **A pointer moved on by `n`,** where the proofs before moved it by
  one.
- **Five times round the loop of the function,** by VST's rule for
  unrolling, four times over. The states between are not written down:
  each is taken from where the time before ended.
- **Branches ruled out by arithmetic,** as in `spikes/lengths`, now for
  the number of bytes left, which has `n` in it.
- **The test before `updatewindow`, gone through for the first time on
  the side where output has been written.** The mode is DONE, which is
  not before CHECK, and `flush` is `Z_FINISH`.

The proof is 349 lines, against 279 for the lengths alone.

**It stopped once.** Before the loop of `NEEDBITS(32)` the number of
bytes left, `4 + n`, is written as `4 + n - k` where `k` is 0. With a
number in the place of `n` that was a change of form that Rocq checks
by computing. With `n` it needs arithmetic.

## Limits

- **The contract for `memcpy` is assumed.** It is not proven, no one
  has read it, and it is not an axiom that the audit prints. The result
  rests on it. This is the first result here that rests on a contract
  for a function that is not proven.
- **Only a whole stream in one call.** A last block, a raw stream,
  `flush` as `Z_FINISH`, all the input there and room for all the
  output. A call that writes output and leaves before the last block is
  finished, or without `Z_FINISH`, goes on to `updatewindow`, unless it
  met an error. A stream with a check goes on to the function for the
  check. Neither function has a contract.
- **A length of 0 and a wrong complement are left out,** as before.
- **The loop of the function is unrolled, five times.** That serves for
  one block. A stream of many blocks needs an invariant for that loop,
  and none is given here. A later spike gives one, and proves this
  contract again by it: see
  [spikes/loopinvariant](../loopinvariant/README.md).
- **The contract is in its own words.** The data is a list of numbers,
  each made a byte. Nothing here relates it to what the specification
  says this stream decodes to. A later spike does, and derives a
  contract in the specification's words: see
  [spikes/specstream](../specstream/README.md).
- **Nothing says each number of the data is under 256.** The memory
  that holds them says it, and the contract does not.
- **A contract that says nothing of the output is proven too.** See
  above.
- **The proof names temporaries by their numbers,** as before.
- **There is no window,** as before.
- **The proof rests on two transformations of which nothing is
  proven:** the removal of jumps and the split of the structure copies.
- **The contract is ours, and no one has read it.** Nothing shows that
  the precondition can be met, beyond the versions that were refused.
- **One more case of the function is entered:** TYPE, with its test of
  `flush`. That makes 8 of 33.
- **Nothing is said of termination.**
- **It adds to the full check:** its files take about six and a half
  minutes, the most of any spike.
- **One target and one configuration.**
- **Few other versions were tried:** five contracts for `inflate`, of
  which one was accepted, one contract for `memcpy`, and no wrong
  function.

## What was said beforehand

- **That it would most likely stop at the call.** Not so. VST took the
  call at the first trial, and found the memory for `memcpy` among the
  rest of the state by itself.
- **That a length that is a variable would cost little.** So, but for
  the one stop above.
- **That the way from the last block to the end is known ground.** So.
  The three more times round the loop, and the code that leaves, went
  through at the first trial.
- **That the proof would be the longest so far, about four minutes,**
  said with the note that the guesses of time had been too high twice.
  The longest, and six and a half minutes: too low this time.
- **Nothing was said of a wrong version that would be accepted.**

## What it means

- **A call of a function from outside costs a contract and a few
  lines.** The cost is in what is assumed, not in the proof.
- **There is now a contract for a whole stream to state in the
  specification's words:** that the output is what the specification
  says this stream decodes to. `spikes/speclink` did that for one fact
  about the header.
- **`updatewindow` stands before a call that writes output and leaves
  before the last block is finished.** It allocates, through a
  function pointer whose contract here can never be used.
- **Time grows with the times round the loop.** Two times round took
  three and a half minutes, and five take six and a half.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `Memcpy.v` | `memcpy_spec`, which is assumed, and `Gprog_copy` |
| `Arrays.v` | `input_split`, `output_split`, `output_joined`, `place_of` and `bytes_next` |
| `StoredCopy.v` | The contract and `body_inflate_stored_copy` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/lengths`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/storedcopy
```

It builds `spikes/lengths` first, and what that depends on, and takes
about twenty-two minutes. `make full` builds each spike once: there
this one takes about six and a half.
