# Review list: the contracts of the spikes

Written 2026-12-23, for a reviewer who has not seen this project. That
reviewer may be a person or an AI model. Everything needed to do the
review is in this file or in a file it names.

The owner of the project collects what the review finds, with the
owner's own findings.

## What you are asked to do

**Read sixty-three contracts and say, for each, whether it says what was
meant.** Forty-six need checking. The others are copies of those or say
nothing, and are listed so that you can see none was left out.

- **You are not asked to check any proof.** A proof checker has done
  that.
- **You are asked to check what a proof checker cannot:** that each
  contract, read as a statement about a C function, is the statement
  its author meant to make, and for four of them that it is true at
  all.
- **Change no file.** Write a report, in the form given below.

## The project, in a few lines

- **It is a formal verification of zlib 1.4,** the compression
  library. The source is in `upstream/zlib`, at commit `99623ef70973`.
  The one patch the project applies touches `adler32.c` only, so
  `inflate.c`, `inffast.c`, `inftrees.c` and `zutil.c` are as upstream.
- **The tools** are Rocq 9.2.0, CompCert 3.18 and VST 2.17, for x86-64
  Linux. Pointers and `unsigned long` are 64 bits. `unsigned` and
  `int` are 32.
- **A contract** is a statement in VST's separation logic of what a C
  function needs before a call and gives after it. Rocq checks a proof
  that the function's code meets the contract.
- **`spikes/`** holds exploratory work, one directory for each
  experiment, each with a README that says what was tried and what its
  limits are. All the contracts below are there.
- **The files ending in `_clight.v`** are made by a tool from the C.
  Do not review them.

## Why a review is needed

**A proof checker confirms that a function meets its contract. It
cannot confirm that the contract says what was meant.** Three ways a
checked proof can still mislead:

1. **The precondition cannot be met.** A contract that asks the
   impossible is proven of any function, and says nothing.
2. **The contract says less than its description claims.** It covers
   one path, or leaves a value open, and the comment above it or the
   README speaks as if it said more.
3. **A number or a name means something else than was thought.** A
   mode, a return code, a field.

**Four contracts are assumed and not proven.** They are for functions
whose code is outside the program. For those nothing is checked at
all: if one is false of the real function, every result built on it is
about a function that does not exist. They come first in the list.

## How a contract is written

```
Definition NAME_spec : ident * funspec :=
 DECLARE _function
  WITH a : type, b : type
  PRE [ C types of the parameters ]
    PROP (facts) PARAMS (arguments) GLOBALS (gv) SEP (memory)
  POST [ C type of the answer ]
    EX x : type,
    PROP (facts) RETURN (answer) SEP (memory).
```

| Written | Means |
|---|---|
| `WITH a, b` | For every choice of `a` and `b`. They are the same in `PRE` and `POST` |
| `PROP (...)` | Facts about numbers and lists. In `PRE` the caller must show them. In `POST` the caller gets them |
| `PARAMS (...)` | The arguments, in order |
| `GLOBALS (gv)` | `gv _x` is where the program's global `x` is |
| `SEP (a; b; c)` | The memory the caller hands over, or gets back, in pieces that do not overlap. **Memory that is not listed is memory the function does not touch** |
| `field_at sh t [StructField _f] v p` | Field `f` of the structure of type `t` at `p` holds `v`, owned with share `sh` |
| `field_at_ ...` | The field is there and may hold anything, or nothing yet |
| `data_at sh t v p`, `data_at_ sh t p` | The same for a whole value, such as an array |
| `memory_block sh n p` | `n` bytes at `p`, contents not said |
| `sh`, `readable_share sh`, `writable_share sh` | How much of the memory the caller owns: enough to read, or to write |
| `Ews` | The share VST gives memory that is not on the stack |
| `Vint (Int.repr z)` | The integer `z` as 32 bits. **`Int.repr` wraps:** `z` is taken modulo 2^32 |
| `Vlong (Int64.repr z)` | The same for 64 bits, modulo 2^64 |
| `Vundef` | A value that is not defined, as memory never written |
| `nullval` | The null pointer |
| `offset_val n p` | The pointer `p + n`, in bytes |
| `func_ptr' spec p` | `p` is a function that meets `spec` |
| `cstring sh s p` | The C string `s` at `p`, with a 0 after it |
| `EX x` | There is some `x`. In `POST` the caller does not get to choose it |
| `!! P && Q` | The fact `P`, and the memory `Q` |
| `emp`, `TT`, `FF` | No memory; any memory at all; nothing can satisfy this |
| `main_pre prog tt gv` | The memory a whole program starts with |

Types: `tint`, `tuint`, `tulong`, `tuchar`, `tushort`, `tschar`,
`tvoid` are C's. `tptr t` is a pointer to `t`. `tarray t n` is an array
of `n`. `tstream` is `z_stream` and `tstate` is `struct inflate_state`:
`spikes/inflatestep/Contracts.v`, lines 25 and 26.

**Things that are easy to miss.**

- **A variable of `WITH` that has no bound in `PROP` is any integer,**
  negative and huge ones too. Ask what the contract says for those.
- **`PROP (False)` in a precondition** makes a contract that can never
  be used. Some are meant so, and are marked below.
- **`SEP (TT)` in a postcondition** says nothing of memory.
- **A contract for one path** fixes the path by the values in its
  precondition: the mode, the flush value, the bytes of the input.
  Ask whether the values fixed are the ones the description names.

## zlib's numbers

The contracts write zlib's constants as numbers. Check each use
against this table, and the table against `upstream/zlib/inflate.h`
and `upstream/zlib/zlib.h`.

| Modes, `inflate.h` | |
|---|---|
| `HEAD` 16180 | `TYPE` 16191 |
| `TYPEDO` 16192 | `STORED` 16193 |
| `COPY_` 16194 | `COPY` 16195 |
| `CHECK` 16206 | `LENGTH` 16207 |
| `DONE` 16208 | `BAD` 16209 |
| `MEM` 16210 | `SYNC` 16211, the last |

| Answers, `zlib.h` | | Flush values | |
|---|---|---|---|
| `Z_OK` | 0 | `Z_NO_FLUSH` | 0 |
| `Z_STREAM_END` | 1 | `Z_FINISH` | 4 |
| `Z_DATA_ERROR` | -3 | `Z_BLOCK` | 5 |
| `Z_MEM_ERROR` | -4 | `Z_TREES` | 6 |
| `Z_BUF_ERROR` | -5 | | |

**Read the whole of a function before judging a contract for it.** One
example: `inflate` turns the mode `TYPE` into `TYPEDO` on entry, at
`inflate.c` line 507, before its `switch`. A reader who starts at
`case TYPE:` on line 717 would think several contracts below wrong.

## Where the C is

| Function | Where |
|---|---|
| `inflateStateCheck` | `upstream/zlib/inflate.c`, line 88 |
| `inflateResetKeep`, `inflateReset`, `inflateReset2` | The same file, lines 100, 125, 144 |
| `inflateInit2_` | Line 181 |
| `inflate` | Line 482. The stored-block cases are lines 717 to 790. The code that runs on leaving is at `inf_leave`, line 1140 |
| `inflateEnd` | Line 1164 |
| `syncsearch` | Line 1254 |
| `inflate_fast` | `upstream/zlib/inffast.c`, line 50 |
| `inflate_table` | `upstream/zlib/inftrees.c`, line 46 |
| `zcalloc`, `zcfree` | `upstream/zlib/zutil.c`, lines 303 and 309. Earlier definitions in that file are for other systems |
| `zmemcpy`, `zmemzero` | `upstream/zlib/zutil.h`, lines 216 and 218: they are `memcpy` and `memset` |

**The proofs are about `inflate` after two mechanical changes:** its
forward jumps removed, and its structure copies written field by
field. The contracts name that form, `f_inflate_split`. Two theorems
of the project say the changes keep the function's behaviour. Compare
each contract with the C as zlib has it.

## Definitions the contracts stand on

A contract is only as clear as the definitions it uses. Read these
too, and report on them as on a contract.

| Name | Where | What it should be |
|---|---|---|
| `any_alloc`, `any_free` | `spikes/inflatestep/Contracts.v`, lines 31 and 35 | A function of the type of `zalloc` or `zfree`, of which nothing is said. Its precondition is `False`, so it cannot be called through this |
| `stored_header b` | `spikes/headerbits/Bits.v`, line 89 | The byte `b` says a stored block: bits 1 and 2 are 0 |
| `lens l0 l1 n0 n1` | `spikes/lengths/LengthBytes.v`, line 19 | The four length bytes of a stored block |
| `block`, `lens_of`, `block_bytes`, `stream_of`, `data_of`, `vals`, `block_ok`, `stored_blocks` | `spikes/storedblocks/Blocks.v`, lines 25 to 57 | A stream of stored blocks and its data. Compare with RFC 1951 section 3.2.4, in `references/` |
| `state_fields`, `state_gaps`, `state_padding`, `state_rest`, `codes_of`, `made_fields`, `state_made` | `spikes/initclient/InitContracts.v`, lines 40 to 127 | The 37 fields of the state and its three gaps; and the state as `inflateInit2_` leaves it |
| `zlib_version` | The same file, line 467 | The bytes of the string "1.4" |
| `deflate`, `deflate_as`, `reading`, `bits_of_byte`, `bits_of_bytes`, `number_bits` | `spec/format/Deflate.v` | The project's specification of Deflate. It has its own review guide, `docs/reviews/deflate-specification-guide.md`, and is not part of this review. Take it as given |
| `zlib_deflate` | `spec/format/DeflateZlib.v`, line 76 | The same, under zlib's reading of the format |
| `sync_have`, `sync_read`, `bytes_of`, `syncsearch_cost` | `spikes/onescript/SyncModel.v`, lines 31 and 32; `spikes/onescript/SyncSpec.v`, lines 30 and 34 | What `syncsearch` computes, as a function on lists |
| `ticks gv t` | `proofs/lib/TickLogic.v`, line 20 | A counter of steps that the program holds, with `t` left |
| `tcode`, `bad_entry` | `spikes/structcopies/TableZero.v`, lines 23 and 27 | zlib's `code` structure, and the entry that makes decoding report an error |

## What to check, for every contract

Answer each for each contract. Where an answer is "yes, and nothing to
report", say so in one line.

1. **Can the precondition be met?** Name one call that meets it. If
   you cannot, say why.
2. **Is every number what it should be?** Modes, answers, flush
   values, sizes, offsets.
3. **Does it match the C?** Follow the function from entry to return
   for the values the precondition fixes. Does the function return
   what `RETURN` says, and leave each listed field as `POST` says?
4. **What does it say for edge values?** Zero lengths, the largest
   values the bounds allow, variables with no bound.
5. **Does the comment above it, and the README of its spike, say the
   same as the formal text?** Quote both where they differ.
6. **What does it leave unsaid that a reader would expect?** For
   example a field the function writes that the caller would care
   about, or bytes of the output past those written.
7. **Does it ask more than the function needs?** Say so only where
   the comment does not already say it.

For the four assumed contracts add:

8. **Is it true of the real function, for every call it allows?**
   Compare with the C standard for `memcpy` and `memset`, and with
   `zutil.c` and the C standard's `malloc` and `free` for the other
   two. A call the contract allows and the standard forbids is a
   finding. So is a promise the real function does not keep.

## How to report

**One entry for each contract, in the order of this list,** so that it
can be seen that none was skipped. Use this form.

```
[A1] memcpy_spec
Verdict: no issue | issues: N
Checked: (one line: what you compared it with)

Issue A1-1
Kind: FALSE | EMPTY | WEAKER | NUMBER | COMMENT | UNSAID | UNCLEAR
Where: file and line of the contract, and of the C or the text
What: (two or three sentences)
Evidence: (the lines quoted)
Sure: high | medium | low
```

| Kind | Meaning |
|---|---|
| `FALSE` | An assumed contract promises something the real function does not do, or allows a call it does not allow |
| `EMPTY` | The precondition cannot be met, or the postcondition says nothing |
| `WEAKER` | It says less than its comment or README claims |
| `NUMBER` | A constant, size or offset is not what it should be |
| `COMMENT` | The text and the formal statement disagree, and the formal one looks right |
| `UNSAID` | Something a reader would expect is left out, and no text says so |
| `UNCLEAR` | You could not tell what was meant |

**If anything you find looks like a fault in zlib itself,** such as a
read or write out of bounds, a crash or a loop that does not end: do
not put it in any file, issue or public place. Tell the owner only,
and say that it is of this kind. That is a rule of the project.

**Say what you did not check.** A contract you could not follow is
reported as that, not passed over.

## The list

Each entry: where the contract is, what it is about, whether it is
assumed or proven and where, what it is meant to say, and points to
look at. The points are questions, not findings.

### A. Assumed. Nothing checks these

**A1. `memcpy_spec`.** `spikes/storedcopy/Memcpy.v`, line 24 (13 lines).
- **About:** C's `memcpy`. zlib calls it as `zmemcpy` when it copies a
  stored block: `inflate.c`, the case `COPY`.
- **Assumed.** Every contract for `inflate` that copies data is proven
  against it.
- **Meant to say:** `n` bytes that can be read at `q`, and `n` that can
  be written at `p`. Afterwards the bytes at `p` are those at `q`, the
  bytes at `q` are as they were, and the answer is `p`.
- **Look at:**
  - Does the precondition keep the two ranges from overlapping? No
    fact says so. The project's record says it follows from the
    shares: a readable and a writable share cannot hold the same byte.
    Is that right?
  - `n` may be 0, with pointers that own nothing. C asks for valid
    pointers even then.
  - `contents : list int`. Does `data_at` at type `tarray tuchar n`
    force the list to have length `n` and each value to fit a byte?
  - The comment says it asks more than `memcpy` needs: the length fits
    in 32 bits, and the source bytes are defined. Is that all?

**A2. `memset_spec`.** `spikes/initclient/InitContracts.v`, line 134 (11 lines).
- **About:** C's `memset`. zlib calls it as `zmemzero` once on the
  path proven, in `inflateInit2_`, `inflate.c` line 208, on the whole
  state.
- **Assumed.**
- **Meant to say:** `n` bytes that can be written at `p`. Afterwards
  each holds the byte `c`, and the answer is `p`.
- **Look at:**
  - `c` is from 0 to 255 and `n` fits in 32 bits. The comment says
    that is more than `memset` needs.
  - `n` may be 0 with a pointer that owns nothing.
  - The second parameter is `tint` and the third `tulong`. Compare
    with the C declaration.

**A3. `zcalloc_spec`.** `spikes/initclient/InitContracts.v`, line 159 (15 lines).
- **About:** zlib's own function for getting memory, `zutil.c` line
  303. On this target it calls `malloc(items * size)`.
- **Assumed.**
- **Meant to say:** it answers null, or a block of `items * size`
  bytes that can be written and is aligned for any type, with a
  `token`. The contents of the block are not said.
- **`token p n`** is a parameter of the whole file: it stands for "`p`
  is a block of `n` bytes that `zcalloc` gave and that has not been
  given back". Nothing is said of what it is. The statement at the end
  holds for any choice of it.
- **Look at:**
  - The product is computed by the C in 32 bits. The contract asks
    that `items * size` fit in 32 bits. Is that enough to keep the two
    the same?
  - `malloc_compatible (items * size) p`: is that what `malloc`
    promises of alignment on this target?
  - `items * size` may be 0. What does the contract promise then, and
    what does `malloc(0)` do?
  - `opaque` is not used. The C does not use it either.

**A4. `zcfree_spec`.** `spikes/initclient/InitContracts.v`, line 176 (11 lines).
- **About:** zlib's own function for giving memory back, `zutil.c`
  line 309. It calls `free(ptr)`.
- **Assumed.**
- **Meant to say:** it takes a block with its token. Both are gone
  afterwards.
- **Look at:**
  - `n` has no bound and `p` is not said to be non-null. Does holding
    `token p n` and `memory_block Ews n p` make up for that?
  - Nothing is returned, and nothing is left. Is anything lost that a
    caller would need?

### B. The client's path. Proven, and what the project's statement about executions rests on

The client is `spikes/initclient/client.c`: it calls `inflateInit2`
for a raw stream, gives `inflate` one stored block of two bytes with
`Z_FINISH`, and calls `inflateEnd`. Read it first. It is 32 lines.

**B1. `state_made`,** a definition, not a contract.
`spikes/initclient/InitContracts.v`, lines 102 to 127.
- **Meant to say:** the state as `inflateInit2_` leaves it for a raw
  stream: 23 fields with the values the C assigns, one field named
  with no value, and every other field and gap holding anything.
- **Look at:** compare each line with one assignment in
  `inflateInit2_`, `inflateReset2`, `inflateReset` or
  `inflateResetKeep`. Is a field given a value that the C does not
  assign on this path? Is one the C assigns missing, and does that
  matter to `inflate`?

**B2. `inflateInit2__spec`.** `spikes/initclient/InitContracts.v`, line 469 (44 lines).
- **Proven:** `spikes/initclient/InitMake.v`, line 30.
- **Meant to say:** called with a window size of `-w`, `w` from 8 to
  15, a version string that starts with "1", and the size of a
  stream, on a stream whose two memory functions are null. It answers
  `Z_OK` and leaves a state as `state_made` says, with its token; or
  `Z_MEM_ERROR` and no state. Either way the stream's memory functions
  are now zlib's own, and its message and `opaque` are null.
- **Look at:**
  - `PARAMS` gives `- w` and `sizeof tstream`. Compare with the tests
    at the head of the C function.
  - The caller hands over the string literal "1.4" of the program,
    `gv ___stringlit_1`, as well as the version string it passes. Is
    that literal the one the C reads, `ZLIB_VERSION[0]`?
  - The record says this contract asks less than `zlib.h` does:
    `zlib.h` says `next_in`, `avail_in` and `opaque` must be set
    before the call. Is it true that the code reads none of the three
    on this path?
  - In the case `Z_MEM_ERROR`, are the fields said to be changed the
    ones the C has changed by then?
  - `next_in` is in the contract only so that the stream pointer may
    be compared with null. The comment says so.

**B3. `inflate_raw_stored_spec`.** `spikes/initclient/InitContracts.v`, line 571 (63 lines).
- **Proven:** `spikes/initclient/HJoin.v`, line 33.
- **This is the contract the project carries to a statement about
  executions.** Read it most closely of the proven ones.
- **Meant to say:** the input is the whole of a stream of one or more
  stored blocks, the last one flagged as last. There is room for all
  the data. The mode is `HEAD` or `TYPE`, no bits are held, there is
  no window, the stream is raw, and `flush` is `Z_FINISH`. `inflate`
  reads the whole stream, writes the data of all the blocks, sets the
  mode to `DONE`, and answers `Z_STREAM_END`.
- **Look at:**
  - `stored_blocks`, `stream_of` and `data_of`: is a list that
    satisfies them a stream of stored blocks as RFC 1951 has it? Is
    any stream of stored blocks left out? The definition leaves out a
    block with no data. Does the comment say so?
  - `avail_in` is exactly the length of the stream. Nothing is said of
    a call with bytes after the stream.
  - `tin`, `tout` and `total` have no bounds. The sums in the
    postcondition wrap. Is that what the C does?
  - The output past the data is `Zrepeat Vundef (m - nout)`. Is that a
    promise that those bytes are not written, or a loss of what was
    there? The precondition says nothing of their contents.
  - `data_type` becomes 64. Compare with the line after `inf_leave`
    that sets it.
  - Fields of the state that the function reads on this path and the
    contract does not list would have made the proof fail. Fields it
    lists and should not: are there any?
  - The mode may be `HEAD`. For a raw stream, does the C go from
    `HEAD` to `TYPEDO` without reading input?

**B4. `inflateEnd_spec`.** `spikes/initclient/InitContracts.v`, line 522 (29 lines).
- **Proven:** `spikes/initclient/EndProof.v`, line 23.
- **Meant to say:** the stream is in order, its function to free
  memory is zlib's own, the caller holds the whole state and its
  token, and the state has no window. The function gives the state
  back, sets the stream's pointer to it to null, and answers `Z_OK`.
- **Look at:**
  - The whole state is asked for: three named fields and
    `state_rest` for the others. Together are they all 7176 bytes?
  - `zfree` must be `gv _zcfree`. `zalloc` may be any function. Why
    the difference, and is it sound?
  - A state with a window is outside the contract.

**B5. `main_spec`, of the client.** `spikes/initclient/InitClient.v`, line 44 (7 lines).
- **Proven:** `spikes/initclient/MainProof.v`, line 28.
- **Meant to say:** the program returns 1, which is `Z_STREAM_END`, or
  -4, which is `Z_MEM_ERROR`. Nothing is said of what is left in
  memory.
- **Look at:** `SEP (TT)`. The contract does not say that the two
  bytes were written. The README says so as a limit. Is anything else
  claimed of `main` in the README that the contract does not carry?

### C. Steps inside init. Proven

Each is used by the proof of `inflateInit2_`. Each is a list of fields
set, one line for one assignment in the C. All four are for a raw
stream and one path. Proven in `spikes/initclient/InitResets.v`, lines
32, 71, 88 and 102.

**C1. `inflateStateCheck_shares_spec`.** `spikes/initclient/InitContracts.v`, line 195 (24 lines).
- **Meant to say:** on a stream that is in order the function answers
  0 and changes nothing. The stream and the state may be owned with
  two different shares.
- **Look at:** the five tests of the C against the six fields named.
  The answer 1 is outside the contract.

**C2. `inflateResetKeep_spec`.** `spikes/initclient/InitContracts.v`, line 226 (60 lines).
- **Meant to say:** for a raw stream it sets four fields of the stream
  and fourteen of the state, and answers `Z_OK`.
- **Look at:** each `post` line against lines 100 to 123 of the C. The
  C sets `strm->adler` only if `state->wrap` is not 0: is `wrap` fixed
  at 0 in the precondition? `codes_of state` is the address of the
  field `codes`: is that what the C assigns to `lencode`, `distcode`
  and `next`?

**C3. `inflateReset_spec`.** `spikes/initclient/InitContracts.v`, line 293 (72 lines).
- **Meant to say:** for a state that asks for a raw stream and whose
  window size is the one it asks for: it sets `wrap` to 0, sets
  `wsize`, `whave` and `wnext` to 0, and does what `inflateResetKeep`
  does.
- **Look at:** lines 125 to 142 of the C. The C gives a window back
  where `wbits` differs from `reqbits`: does the precondition make
  them equal? `w` is a variable of `WITH`: where is it used?

**C4. `inflateReset2_spec`.** `spikes/initclient/InitContracts.v`, line 372 (75 lines).
- **Meant to say:** called with `-w`, `w` from 8 to 15, on a state
  with no window: it sets `reqwrap` and `wrap` to 0, `reqbits` and
  `wbits` to `w`, and does what `inflateReset` does.
- **Look at:** lines 144 to 179 of the C: its handling of a negative
  `windowBits`, and its test on the range. The C gives back a window
  whose size changes: is the window known to be null in the
  precondition?

### D. The older contracts for `inflate` on stored blocks. Proven

Written between 2026-12-15 and 2026-12-19, each reaching further than
the one before. All ask for one share over the stream and the state,
and the mode `TYPE`. D9 is proven to follow from B3:
`spikes/initclient/OldContract.v`, `old_from_new`. For each, the
points of B3 that apply are to be asked again.

**D1. `inflateStateCheck_spec`.** `spikes/inflatestep/Contracts.v`, line 44 (24 lines).
Proven in the same file, line 200. As C1, with one share.

**D2. `inflate_done_spec`.** `spikes/inflatestep/Contracts.v`, line 73 (57 lines).
Proven: `spikes/inflatestep/EndState.v`, line 21.
- **Meant to say:** called when the mode is `DONE` and there is no
  window, `inflate` answers `Z_STREAM_END`, sets `data_type` to the
  bits held plus 64 if the last block has been seen, and changes
  nothing else.
- **Look at:** `flush`, `hold`, `last` and `wrap` have no bounds. With
  `flush` any value, is the answer always 1? The C changes the answer
  to `Z_BUF_ERROR` in one case at the end of the function: can that
  case arise here?

**D3. `inflate_last_spec`.** `spikes/inflatestep/Contracts.v`, line 135 (59 lines).
Proven: `spikes/inflatestep/LastBlock.v`, line 27.
- **Meant to say:** on a raw stream whose last block has been read,
  mode `TYPE` and the last-block flag set, `inflate` drops the bits
  beyond a whole byte, sets the mode to `DONE`, and answers
  `Z_STREAM_END`.
- **Look at:** the arithmetic on `hold` and `bits` against the C's
  `BYTEBITS()`. Where does the contract say the stream is raw?

**D4. `inflate_no_input_spec`.** `spikes/needbits/NoInput.v`, line 26 (54 lines).
Proven in the same file, line 82.
- **Meant to say:** mode `TYPE`, fewer than three bits held, no input:
  the mode becomes `TYPEDO`, `data_type` the bits held, and the answer
  is `Z_BUF_ERROR`.
- **Look at:** `flush` has no bound. See the note above on line 507 of
  `inflate.c`. `hold` has no bound.

**D5. `inflate_stored_spec`.** `spikes/needbits/StoredHeader.v`, line 37 (56 lines).
Proven in the same file, line 95.
- **Meant to say:** one byte of input, the byte 0, which is the header
  of a stored block that is not the last. `inflate` reads it, sets the
  mode to `STORED`, and answers `Z_OK`.
- **Look at:** the header byte's value is fixed in `SEP`, not in
  `PROP`: the first byte of the input array is `Vint (Int.repr 0)`. `flush` is not `Z_FINISH`: why does that matter to
  the answer?

**D6. `inflate_stored_any_spec`.** `spikes/headerbits/StoredHeaders.v`, line 35 (57 lines).
Proven in the same file, line 94.
- **Meant to say:** as D5, for any of the 64 bytes that say a stored
  block, last or not.
- **Look at:** `stored_header b`; `Z.land b 1` for the last-block
  flag; `64 * Z.land b 1` in `data_type`.

**D7. `inflate_lengths_spec`.** `spikes/lengths/StoredLengths.v`, line 43 (64 lines).
Proven in the same file, line 110.
- **Meant to say:** five bytes of input: a stored-block header and
  four length bytes that agree. `inflate` reads them, stores the
  length, sets the mode to `COPY`, and answers `Z_OK`.
- **Look at:** the test `l0 + 256 * l1 + (n0 + 256 * n1) = 65535`
  against the C's test of the length and its complement. The length
  is not 0. `flush` is neither 4 nor 6.

**D8. `inflate_stored_copy_spec`.** `spikes/storedcopy/StoredCopy.v`, line 52 (68 lines).
Proven twice: `spikes/storedcopy/StoredCopy.v`, line 122, and
`spikes/loopinvariant/ByInvariant.v`, line 101.
- **Meant to say:** the input is one whole stored block, flagged as
  last, of `n` bytes of data, `n` not 0, with `Z_FINISH`. `inflate`
  copies the data to the output and answers `Z_STREAM_END`.
- **Look at:** as B3. The data is `data : list Z` with only its length
  fixed: are its values said to be bytes anywhere?

**D9. `inflate_stored_blocks_spec`.** `spikes/storedblocks/StoredBlocks.v`, line 58 (61 lines).
Proven three times: `spikes/storedblocks/StoredBlocks.v`, line 182,
and `spikes/pieces/JoinInside.v` and `JoinBlocks.v`.
- **Meant to say:** as B3, with one share and the mode `TYPE` only.
- **Look at:** as B3. It is the contract of the project's first
  client, `spikes/inflateclient`.

### E. The error path. Proven

**E1. `inflate_bad_lengths_spec`.** `spikes/badlengths/WrongLengths.v`, line 68 (70 lines).
Proven in the same file, line 140.
- **Meant to say:** a stored-block header and four length bytes that
  do not agree, with any bytes after them. `inflate` reads the five
  bytes, sets the mode to `BAD` and the message to zlib's text, and
  answers `Z_DATA_ERROR`.
- **Look at:** `gv ___stringlit_13`: is that the literal "invalid
  stored block lengths"? The contract does not say what the literal
  holds. `hold` and `bits` are left at 32 bits held: compare with the
  C, which does not clear them on this path. `data_type` is
  `32 + 64 * Z.land b 1`.

**E2. `inflate_wrong_lengths_spec`.** `spikes/pieces/WrongSpec.v`, line 20 (65 lines).
Proven: `spikes/pieces/JoinWrong.v`, line 15.
- **Meant to say:** as E1, with `flush` fixed at `Z_FINISH` and the
  stream raw. The comment says it is less general than E1.
- **Look at:** is it in every way a case of E1?

### F. In the specification's words. Proven from D and E

Each is proven to follow from a contract above, by a lemma in the same
file whose name ends in `_sub`. The new part is in `PROP`: it speaks of
the project's specification of Deflate, `spec/format/Deflate.v`. Take
that specification as given.

**F1. `inflate_stored_block_spec`.** `spikes/speclink/StoredBlock.v`, line 30 (58 lines).
From D6.
- **Meant to say:** as D6, where the header byte is one whose bits,
  as the specification reads them, are a last-block flag and the two
  bits of a stored block.
- **Look at:** `bits_of_byte b = final :: number_bits 2 0 ++ pad`. Is
  that the same set of bytes as `stored_header b`? The comment says it
  joins two statements about one byte and no more.

**F2. `inflate_stored_stream_spec`.** `spikes/specstream/WholeStream.v`, line 35 (63 lines).
From D8.
- **Meant to say:** for bytes that the specification says are a
  Deflate stream standing for `data`, and that begin with a last
  stored block, `inflate` writes `data`.
- **Look at:** `data <> []`. Does `deflate_as r stream data` with the
  first three bits fixed force the stream to be exactly one stored
  block, with nothing after it? If the specification allowed bytes
  after, the contract would promise more than D8 gives, and the proof
  would have failed, so ask what in the specification rules them out.

**F3. `inflate_blocks_stream_spec`.** `spikes/specblocks/WholeBlocks.v`, line 44 (63 lines).
From D9.
- **Meant to say:** for a stream of stored blocks that the
  specification says stands for `data`, under either reading,
  `inflate` writes `data`.
- **Look at:** the stream is still given as a list of blocks, `bs`.
  The comment says the specification has no word for that. `data` and
  `data_of bs`: what makes them equal?

**F4. `inflate_refuses_spec`.** `spikes/badlengths/Refused.v`, line 34 (74 lines).
From E1.
- **Meant to say:** for bytes whose lengths do not agree, `inflate`
  answers `Z_DATA_ERROR`, and the specification says the bytes are no
  stream under any reading.
- **Look at:** the new fact is in the postcondition's `PROP`, and does
  not depend on the call. Is it a fact about the function or about the
  specification only? The comment says the contract does not say that
  `inflate` rejects everything the specification does.

### G. Other functions of zlib, and the first client. Proven

**G1. `inflate_fast_link_spec`.** `spikes/backwardjumps/FastLink.v`, line 50 (57 lines).
Proven in the same file, line 355, for `inflate_fast` with its
backward jumps written as loops.
- **Meant to say:** one narrow path through `inflate_fast`: the first
  byte of input is 1 and the second 0, and the length table has three
  entries. The function reads one byte and leaves, with the mode
  `TYPE` and 6 bits held.
- **Look at:** the README of `spikes/backwardjumps` for what the path
  is. This contract was written to try a method, not to say what the
  function does. Does its comment claim more than that?

**G2. `inflate_table_zero_spec`.** `spikes/structcopies/TableZero.v`, line 32 (21 lines).
Proven in the same file, line 95.
- **Meant to say:** called with code lengths that are all zero,
  `inflate_table` writes two entries that make decoding report an
  error, moves the table pointer past them, sets the root bits to 1,
  and answers 0.
- **Look at:** the lengths are said to be zero in `SEP`, by
  `zeros n`. `n` may be 0. `offset_val 8 tab`: two entries of four
  bytes. `type` has no bound: does the C do the same for each of its
  three kinds of table?

**G3. `syncsearch_spec`.** `spikes/onescript/SyncSpec.v`, line 36 (14 lines).
**G4. `syncsearch_ticked_spec`.** `spikes/onescript/SyncSpec.v`, line 51 (20 lines).
Proven: `spikes/onescript/script_syncsearch.v`.
- **Meant to say:** `syncsearch` reads a buffer, updates a count of
  how much of the pattern 0, 0, 255, 255 it has seen, and answers how
  many bytes it read. G4 adds that it takes at most `len + 2` steps.
- **Look at:** `sync_have` and `sync_read` against the C's loop. In G4
  the number of steps used is left open by `EX used`, bounded above.

**G5. `main_spec`, of the first client.** `spikes/inflateclient/Client.v`, line 51 (6 lines).
Proven: `spikes/inflateclient/ClientMain.v`, line 18.
- **Meant to say:** the program returns 1. Nothing is said of memory.
- **Look at:** `spikes/inflateclient/client.c`. This client does not
  call `inflateInit2`: it fills in the state by hand.

### H. Small programs of the project's own. Proven

Each tests one step of the method on a program of a few lines. None is
about zlib. The C is beside the contract. Check each against its C
file and the README of its spike.

| | Contract | Where | C | Meant to say |
|---|---|---|---|---|
| H1 | `never_spec` | `spikes/outsidecall/Contracts.v`, line 44 (7 lines) | `outside.c` | Can never be used: `PROP (False)`. Meant so |
| H2 | `refused_spec` | `spikes/outsidecall/Contracts.v`, line 52 (7 lines) | `outside.c` | Can never be used. Meant so |
| H3 | `main_spec` | `spikes/outsidecall/Contracts.v`, line 60 (6 lines) | `outside.c` | Returns 0 |
| H4 | `main_spec` | `spikes/outsidealloc/Contracts.v`, line 76 (7 lines) | `alloc.c` | Returns 0 or 1 |
| H5 | `report_spec` | `spikes/outsidereport/Contracts.v`, line 36 (11 lines) | `report.c` | An outside function that is handed sixteen zero bytes and gives them back. **Assumed.** It is where the program's output is said: `reported`, line 34 |
| H6 | `main_spec` | `spikes/outsidereport/Contracts.v`, line 79 (7 lines) | `report.c` | Returns 0 or 1 |
| H7 | `count_down_spec` | `spikes/jumpsproven/Join.v`, line 111 (12 lines) | `jump.c` | Answers `stop_at n0 stop` and stores the rest |
| H8 | `meet_spec` | `spikes/jumpsproven/Join.v`, line 124 (11 lines) | `jump.c` | Answers `stop_at n0 stop` |
| H9 | `main_spec` | `spikes/jumpsproven/Join.v`, line 136 (6 lines) | `jump.c` | Returns 0 |
| H10 | `pass_spec` | `spikes/copiesproven/Join.v`, line 123 (13 lines) | `copy.c` | Copies one table entry and answers its value |
| H11 | `main_spec` | `spikes/copiesproven/Join.v`, line 137 (6 lines) | `copy.c` | Returns 0 |
| H12 | `count_down_spec` | `spikes/transfer/verif_toy_nogoto.v`, line 18 (12 lines) | `toy.c` | As H7 |
| H13 | `count_down_ticked_spec` | `spikes/transfer/verif_toy_ticked.v`, line 22 (15 lines) | `toy.c` | As H7, in at most `count_down_cost n0` steps |
| H14 | `twice_spec` | `spikes/termination/Twice.v`, line 73 (14 lines) | None of its own: see the README of the spike | A function that calls `adler32_z` twice and refills the step counter between. Answers a number below 2^32 and leaves the buffer as it was |

### I. Nothing to check, listed so that none is missed

**The same text as a contract above.** Compared by a script. Confirm
by eye for one of them.

| Contract | Where | Same as |
|---|---|---|
| `memcpy_spec` | `spikes/outsidecall/Contracts.v`, line 29 (13 lines) | A1 |
| `memset_spec`, `zcalloc_spec`, `zcfree_spec` | `spikes/outsidealloc/Contracts.v`, line 33 (11 lines); `spikes/outsidealloc/Contracts.v`, line 48 (15 lines); `spikes/outsidealloc/Contracts.v`, line 64 (11 lines) | A2, A3, A4 |
| `memset_spec`, `zcalloc_spec`, `zcfree_spec` | `spikes/outsidereport/Contracts.v`, line 20 (11 lines); `spikes/outsidereport/Contracts.v`, line 51 (15 lines); `spikes/outsidereport/Contracts.v`, line 67 (11 lines) | A2, A3, A4 |
| `memcpy_funspec`, `memset_funspec` | `spikes/outsidebytes/MemcpyModel.v`, line 38; `spikes/outsidebytes/MemsetModel.v`, line 40 | A1, A2, without the name of the function |
| `sized_zcalloc_funspec`, `sized_zcfree_funspec` | `spikes/outsidebytes/SizedModel.v`, lines 83 and 98 | A3, A4, with `sized_token` in the place of `token` |
| `syncsearch_generated` | `spikes/onescript/SyncCheck.v`, line 22 | Made by a tactic from G3. Proven to follow from G4 and G4 from it, in the same file |

**Contracts that say nothing.** Each is there so that a tool has a
contract to start from, or so that a function can be named and never
called.

| Contract | Where |
|---|---|
| `inflate_spec` | `spikes/forwardjumps/Start.v`, line 16 (7 lines) |
| `inflate_spec`, `inflateBack_spec` | `spikes/structcopies/SplitStart.v`, line 27 (7 lines); `spikes/structcopies/SplitStart.v`, line 54 (11 lines) |
| `no_alloc_spec`, `no_free_spec` | `spikes/inflateclient/Client.v`, lines 46 and 48. They are `any_alloc` and `any_free` |

For these, check only that they do say nothing: a precondition of
`False`, or no memory and no promise.

### J. Beside the contracts: what is assumed in bytes

These are not contracts of VST. They were added on the night of
2026-12-22 to 23 and stand where A1 to A4 stood: the four contracts
are proven from them, so of each pair only the one in bytes is
assumed. They are written in CompCert's model of memory. **Review them
as assumed contracts, by question 8.**

| | Name | Where | Meant to say |
|---|---|---|---|
| J1 | `model_memcpy` | `spikes/outsidebytes/MemcpyModel.v`, line 24 | A call with two pointers and a length, whose ranges do not overlap, loads `n` bytes at the second and stores them at the first, and answers the first |
| J2 | `model_memset` | `spikes/outsidebytes/MemsetModel.v`, line 19 | A call with a pointer, a byte and a length stores the byte `n` times and answers the pointer |
| J3 | `sized_zcalloc` | `spikes/outsidebytes/SizedModel.v`, line 114 | It answers null and changes nothing; or it makes a new block that reaches from 8 bytes before the pointer it answers, and writes the size there |
| J4 | `sized_zcfree` | The same file, line 124 | It reads the size 8 bytes before the pointer and frees the block |
| J5 | `does_as`, `behaves_as` | `spikes/outsidebytes/CanHold.v`, line 34; `spikes/outsidebytes/ClientBytes.v`, line 27 | How "the real function does what the model does" is said: wherever the model has a result the function has one, and every result of the function is one of the model's |
| J6 | `client_never_goes_wrong_from_bytes` | `spikes/outsidebytes/ClientReach.v`, line 226 | The statement about executions: under seven hypotheses, the client as compiled never goes wrong |

- **Look at, for J1 to J4:** is each true of the real function on
  x86-64 Linux, wherever the model has a result? J3 and J4 are the
  shape of CompCert's own `malloc` and `free`. A real allocator keeps
  its size elsewhere: does anything in the statement depend on where?
- **Look at, for J5:** the model for `zcalloc` has two results, null
  or a block. Does `does_as` let the real function choose?
- **Look at, for J6:** read the seven hypotheses. The README of
  `spikes/outsidebytes` says what each is and what is not shown of it.

## What the project already knows

Do not report these as new. Do say if you think one is worse than the
record makes it.

- **A1 and A2 allow a length of 0 with pointers that own nothing.** C
  does not.
- **A1 and A2 ask more than the functions need:** lengths that fit in
  32 bits, defined source bytes, a byte from 0 to 255.
- **A3 asks that the product fit in 32 bits.**
- **B2 asks less than `zlib.h` does.**
- **B5 and the other contracts for `main` say nothing of memory.**
- **Every contract for `inflate` is for one path:** a raw stream, no
  window, stored blocks only. No compressed block is decoded anywhere.
- **None of these contracts has been read by anyone but its author,**
  but for A1 to A4 and B2 to B5, which the owner read on 2026-12-22.
  The files say "no one has read it" of the others, and that is so.

## Counts, to check that the list is whole

| | |
|---|---|
| To check: A, B without B1, C, D, E, F, G, H | 4 + 4 + 4 + 9 + 2 + 4 + 5 + 14 = 46 |
| The same text as one of those, or made from one | 12 |
| Say nothing | 5 |
| Contracts in `spikes/`, in all | 63 |
| `any_alloc` and `any_free`, in the table of definitions | 2 |
| Beside them: B1, and J1 to J6 | 7 |

A contract is counted wherever a file of `spikes/` defines a value of
VST's type `funspec`, with or without the function's name beside it.
There are 65 such definitions. Files ending in `_clight.v` are not
searched. The files `made_*.v` of `spikes/onescript`, which a script
writes, define none: they name contracts of `proofs/adler32`, which
are not part of this review.
