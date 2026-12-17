# Spike: the header of a stored block, in the specification's words

Run on 2026-12-17 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17.
Exploratory. Not part of `make check`. It is run by `make full`.

## The question

The spike on [any header of a stored block](../headerbits/README.md)
proved a contract for `inflate` in its own words. It says what a header
of a stored block is by two operations on the byte as a number.

The specification of Milestone 2 says it otherwise. In
`spec/format/Deflate.v` a stream is a list of bits, `bits_of_byte` gives
the bits of a byte, and the rules of `blocks` begin a block with the bit
BFINAL and then `number_bits 2 btype`. For a stored block, `stored` says
the bits up to the next byte boundary are a pad.

No proof about `inflate` mentioned a definition of the specification.
The question was whether the contract can be stated by those
definitions, and whether it then follows from the one already proven.

## The answer

**Yes to both. It is the first statement about `inflate` that uses a
definition of the specification.**

1. **The two wordings say the same of a byte.** A byte under 256 meets
   the condition of the last spike exactly when its bits are a first
   bit, then `number_bits 2 0`, then a pad. The pad has five bits, and
   bit 0 of the byte is the first bit.
2. **The contract is restated with it.** Before, the byte's bits are
   `final :: number_bits 2 0 ++ pad`. After, the last-block flag is
   `final`, the mode is STORED, and no bits are held.
3. **It follows from the contract already proven.** VST's rule for a
   contract that asks more and promises less takes it. The function is
   not gone through again.

## What was built

| File | Contents | Result |
|---|---|---|
| `HeaderLink.v` | The two wordings joined, by a check of all 256 bytes | Four facts proven, on no axioms |
| `StoredBlock.v` | The contract in the specification's words, and its derivation | Proven, in about 20 seconds |
| `AxiomAudit.v` | What the six results rest on | The derivation and the contract on the six allowed axioms, the other four on none |

The contract derived from is `inflate_stored_any_spec` of
`spikes/headerbits`. `Deflate.v` is the specification's. Nothing is
copied, and no definition of the specification is changed.

## The two wordings

**In `spikes/headerbits`:** `stored_header b`, which is
`Z.land (Z.shiftr b 1) 3 = 0`, and the flag is `Z.land b 1`.

**In the specification's words:**
`bits_of_byte b = final :: number_bits 2 0 ++ pad`, and the flag is
`final`.

Three facts join them, for a byte under 256.

- **`header_in_words`.** From the specification's words: the byte is a
  `stored_header`, `Z.land b 1` is 1 if `final` and 0 if not, and the
  pad has five bits.
- **`header_has_words`.** And back: a `stored_header` has such a
  `final` and such a pad. So nothing is lost by the restating.
- **`first_block_stored`.** The rules of `blocks` speak of the bits of
  a whole stream. If the bits of a stream of bytes begin
  `final :: number_bits 2 0`, then the bits of its first byte do.

**How they are proven.** The specification makes bits with
`Nat.testbit` on a natural number, and the last spike's condition is
made with `Z.land` and `Z.shiftr`. No general bridge between them is
built. One check is run on each of the 256 bytes, and the facts are
read off it.

## The derivation

VST's rule asks for three things.

- **The contract already proven.** It is taken as it is.
- **That it gives the new one.** VST's tactic for that leaves two
  things to show. The byte must be a `stored_header`, which
  `header_in_words` gives. And what the old contract says afterwards
  must give what the new one says, which is the same fact about the
  flag, once for `final` true and once for false.
- **That no parameter or temporary of the function is named twice.**
  That is decided by computing.

**Five wrong versions fail.** They were tried by hand and are not kept.

- A contract that says nothing of the byte's bits: the derivation is
  left to show that the byte is a `stored_header`, with nothing to show
  it from.
- A contract whose byte has the bits of a block of type 1: the joining
  fact does not apply.
- A contract whose flag is the other way round: the derivation cannot
  be finished.
- A contract that leaves the mode at TYPE: the same.
- A check that says the pad has four bits: it fails on the bytes.

## Limits

- **It joins two statements about one byte, not two programs.** It does
  not say that `inflate` decodes what the specification says a stream
  stands for. No rule of `blocks` or `stored` is used in a proof: only
  `bits_of_byte` and `number_bits`, and the shape in which those rules
  begin a block.
- **Still one byte.** Nothing is said of the lengths of a stored block,
  its data, or any other type of block.
- **The check of all 256 bytes does not grow.** It serves for facts
  about one byte. A fact about a number of 16 or 32 bits will need a
  bridge between the specification's bits and the machine's.
- **The state of `inflate` is not yet related to a place in the
  stream.** The contract says what the fields hold. It does not say
  which bits of the stream have been used and which are held.
- **The restated contract is ours, and no one has read it.**
- **The proof under it rests on two transformations of which nothing
  is proven:** the removal of jumps and the split of the structure
  copies.
- **Nothing is said of termination.**
- **One target and one configuration.**
- **Few wrong versions were tried:** five.

## What was said beforehand

- **That the fact would go through by checking all 256 bytes.** So.
- **That the derivation was where it was most likely to stop.** Not
  so. VST's rule and its tactic took it at the first full trial.
- **That it would add under a minute to the full check.** So: its files
  take 24 seconds.

## What it means

- **A contract proven in the proof's own words can be restated
  afterwards.** The long proof need not be run again, nor written with
  the specification in mind.
- **The specification's definitions can be used from a VST contract as
  they are.** Nothing in them had to change.
- **What is still missing is a relation between the state and the
  stream.** With it a contract could say that the bits used so far are
  the beginning of a block, by the rules of `blocks`.
- **No decision is made here.**

## Files

| File | Contents |
|---|---|
| `HeaderLink.v` | The check of every byte, `header_in_words`, `header_has_words`, `first_block_stored` |
| `StoredBlock.v` | The contract, `stored_block_sub`, and `body_inflate_stored_block` |
| `AxiomAudit.v` | Prints what the results rest on |
| `Makefile` | Builds `spikes/headerbits`, then these files, and checks the axioms |

## Building

`make check` at the top of the repository first, for the specification
and the patched zlib tree. Then, in the toolchain container:

```bash
tools/in-container.sh make -C spikes/speclink
```

It builds `spikes/headerbits` first, and what that depends on, and takes
about twelve minutes. `make full` builds each spike once: there this one
takes under half a minute.
