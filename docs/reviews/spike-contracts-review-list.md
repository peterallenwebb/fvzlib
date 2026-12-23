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

**Five contracts are assumed and not proven:** A1 to A4, and H5 of a
small program. They are for functions outside the program. For those
nothing is checked: if one is false of the real function, every result
built on it is about a function that does not exist. A1 to A4 come first.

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
| `SEP (a; b; c)` | The memory the caller hands over, or gets back, in pieces that can be held together: a piece that can be written shares its bytes with no other. **Memory that is not listed is memory the function does not touch** |
| `field_at sh t [StructField _f] v p` | Field `f` of the structure of type `t` at `p` holds `v`, owned with share `sh` |
| `field_at_ ...` | The field is there and may hold anything, or nothing yet |
| `data_at sh t v p`, `data_at_ sh t p` | The same for a whole value, such as an array |
| `memory_block sh n p` | `n` bytes at `p`, contents not said |
| `sh`, `readable_share sh`, `writable_share sh` | How much of the memory the caller owns: enough to read, or to write |
| `Ews` | The share VST gives memory that is not on the stack |
| `Vint (Int.repr z)` | The integer `z` as 32 bits. **`Int.repr` wraps:** `z` is taken modulo 2^32 |
| `Vlong (Int64.repr z)` | The same for 64 bits, modulo 2^64 |
| `Vundef` | A value that is not defined. In a contract: nothing is said of the value, not that the memory was never written |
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
| `ticks gv t` | `proofs/lib/TickLogic.v`, line 20 | A counter that the program with ticks added keeps, with `t` left. A tick is not a step of Clight |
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
the one before. All ask for one share over the stream and the state.
D1 takes any mode, D2 `DONE`, the others `TYPE`. D9 follows from B3:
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
  many bytes it read. G4 adds that it spends at most `len + 2` ticks.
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
| H13 | `count_down_ticked_spec` | `spikes/transfer/verif_toy_ticked.v`, line 22 (15 lines) | `toy.c` | As H7, spending at most `count_down_cost n0` ticks |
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
| J6 | `client_never_goes_wrong_from_bytes` | `spikes/outsidebytes/ClientReach.v`, line 226 | The statement about executions: under seven hypotheses, the client's Clight program, as clightgen gives it, has no behaviour that goes wrong. Nothing of machine code, of ending, of the answer or of the output |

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
- **Every contract for `inflate` is for one path:** no window in use,
  and no compressed block decoded. Some take any `wrap`: see the review.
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

## Review findings · 2026-12-23

I reviewed `bfd176e44b7c` against zlib 1.4 at `99623ef70973` on
x86-64 Linux. The most important qualification concerns the allocator.
A caller needs a token that identifies a live allocation. The abstract
token alone supplies no such fact (A3–A4), and the byte theorem assumes
a particular allocator representation (J3–J4). The client’s safety
result remains conditional.

For the stored-block client, I found no mismatch in the successful
path’s return code, output prefix, counts or final mode. The main gaps
for callers are the values lost on allocation failure (B2), the
distinction between integers and bytes (B3), and several promises of
unchanged buffers that the contracts do not express (D–G).

### Scope and checks

- I counted 65 `funspec` definitions, including the two callback
  helpers. The entries below cover all 63 listed contracts, B1 and
  J1–J6. I numbered I in table order. “No issue” means no additional
  finding beyond the recorded limits and any explicit cross-reference.
  Repeated findings are detailed once.
- I read the C paths, contracts, supporting definitions and spike
  descriptions. I used the pinned Rocq environment to inspect VST and
  CompCert definitions and to look up the two literal initializers in
  the existing compiled globals. I did not review generated
  `_clight.v` files, audit proof scripts, rebuild proofs, re-review
  the format specification or verify a linked binary.
- I ran a temporary GCC harness in the offline toolchain against the
  patched tree. The four relevant zlib C files matched upstream. The
  harness checked layout, all modes in the state check, raw window
  widths 8–15, forced allocation failure, six flush values, all 64
  stored headers, all 65,535 positive lengths at the COPY boundary,
  one- and 65,535-byte copies, two blocks with wrapping totals, the
  fast link, zero tables and sync search. The assertions passed.
  These examples test the reading of the contracts. They do not
  establish the universal assumptions.
- The mode table agrees with `inflate.h:20–53`, and the return and
  flush values agree with `zlib.h:172–189`. Unqualified zlib C paths are
  relative to `upstream/zlib`, and spike paths may omit `spikes/`. I used the [WG14 C11 draft N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
  for the C clauses cited below and `references/rfc1951.txt:576–588`
  for stored blocks.

For A3–A4 and J3–J4, `FALSE` concerns a literal claim about the C
functions over the entire proposed domain. The counterexamples do
not contradict the conditional Rocq results or indicate a zlib fault.

**Examples used below.** Unless overridden, use distinct live buffers,
a stream and state pointing to one another, usable shares, non-null
callbacks of the right types, zero totals, `TYPE`, and zero `last`,
`wrap`, `hold`, `bits` and `wsize`. Use one byte of output when none
is produced, `Z_NO_FLUSH` unless specified, and no extra input.
`Hi` means the client’s seven bytes `01 02 00 fd ff 48 69` in hex
with room for the two output bytes. `Bad` means `01 02 00 fe ff 09`.
For a program entry, use its own `main_pre` on the initial globals.
These partial-correctness contracts constrain calls that return.

**How to read the memory claims.** In VST 2.17, `field_at_` uses
`default_val` and `data_at_` is its whole-object form. For a readable
scalar, the `Vundef` alternative in `mapsto` admits an existential
value. Returning unspecified storage loses the caller’s knowledge of
its previous contents. Even equality of final values would leave
intermediate accesses open.

### A. Outside functions

The known zero-length exception applies to A1, A2, J1 and J2. The
answer to question 8 over the full domain is **no** for each. A
`Vptr` with no live object can pass an empty range check. This is
different from accepting CompCert’s null value, which fails the pointer
shape test. C §7.24.1 ¶2 still requires valid arguments. Both client
calls use positive lengths. The entries below count only new findings.

**[A1] `memcpy_spec`**\
Verdict: no issue\
Checked: Copy two bytes from `Hi + 5` into separate storage. C §7.24.2.1 and
`inflate.c:775–785` agree on source, destination and return. A writable share
contains `Rsh` and a readable one intersects it, so they cannot join on a common
byte. `data_at` fixes the length and each `int` to a byte
(`outsidebytes/BytesData.v:150–158`).

**[A2] `memset_spec`**\
Verdict: no issue\
Checked: Set 7,176 bytes to zero at init. `zutil.h:218`, `inflate.c:208` and C
§7.24.6.1 agree on `void *`, `int`, 64-bit `size_t`, the returned pointer and the
repeated byte, including 255 up to `UINT_MAX` bytes.

**[A3] `zcalloc_spec`**\
Verdict: issues: 2\
Checked: `zcalloc(NULL,1,7176)` fits. In `zutil.c:303–307` both unsigned factors and
their product fit through `UINT_MAX`. Zero permits null or a freeable pointer with
zero accessible payload bytes (C §7.22.3).

**Issue A3-1**\
Kind: COMMENT\
Where: `spikes/initclient/InitContracts.v:156–173`,
`spikes/initclient/README.md:322–324`, C §7.22.3 ¶1.\
What: “Any type” overstates the guarantee. The pinned `malloc_compatible` requires
an offset divisible by eight and room without pointer wrap, which suffices for this
state. C covers fundamental alignment, and
[GNU libc documents 16-byte alignment on 64-bit systems](https://sourceware.org/glibc/manual/latest/html_node/Aligned-Memory-Blocks.html).\
Evidence: “aligned for any type” versus `malloc_compatible (items * size) p` with
`natural_alignment = 8`.\
Sure: high

**Issue A3-2**\
Kind: FALSE\
Where: `spikes/initclient/InitContracts.v:150–154,168–173`,
`spikes/initclient/InitClient.v:67–76`, `zutil.c:305`.\
What: The contract holds of a real allocator only with a suitable token
interpretation. For example, choosing a token that is always `FF` rules out every
successful allocation. The execution theorem puts the obligation to meet the
contracts under the token quantifier, so this example does not refute it.\
Evidence: “for any choice of it” and
`token p (items * size) * memory_block Ews (items * size) p` versus
`@outside_functions_meet (Espec token) split_prog ->`.\
Sure: high

**[A4] `zcfree_spec`**\
Verdict: issues: 1\
Checked: Free the live 7,176-byte result with its matching token. `zutil.c:309–312`
ignores `opaque`, returns void and consumes the block. `memory_block` requires a
`Vptr`, excluding `free(NULL)` as documented.

**Issue A4-1**\
Kind: FALSE\
Where: `spikes/initclient/InitContracts.v:175–186`,
`spikes/initclient/README.md:326–331`, `spikes/outsidealloc/Model.v:42–45`,
`zutil.c:309–312`, C §7.22.3.3 ¶2.\
What: With `token := fun _ _ => emp`, a byte held at `Ews` at an interior address
and `n = 1` suffice, although C forbids giving that address to `free`. Even the
earlier `model_token` just supplies the remaining share of a range, which can be a
subrange, and `Z.to_nat n` gives zero bytes for nonpositive `n`. Require a token
tied to the live allocation base and full size, with the representation assumption
in J3–J4 made explicit.\
Evidence: “So a block cannot be given back twice, nor a pointer that `zcalloc` did
not give” versus `SEP (token p n; memory_block Ews n p)` and
`memory_block (Share.comp Ews) n p`.\
Sure: high

### B. Client with initialization

Here `InitContracts.v`, `InitClient.v` and the README are in
`spikes/initclient`.

**[B1] `state_made`**\
Verdict: no issue\
Checked: Successful `inflateInit2(&s,-15)`. The 37 fields match `inflate.h`, with
gaps `[36,40)`, `[84,88)` and `[7172,7176)`. `codes_of` is at 1,384. All 23 values
match `inflate.c:105–120,137–141,176–178,210–214`. `length` and the other 13 fields
retain storage only, as documented.

**[B2] `inflateInit2__spec`**\
Verdict: issues: 2\
Checked: `(&s,-8,"1x",112)` with null callbacks and readable `___stringlit_1`
(`49,46,52,0`, or “1.4” and NUL) passes `inflate.c:186–214`. The full `cstring`s
exceed the first-byte reads. Both paths install the defaults and clear `msg` and
`opaque`. Only success supplies B1 and its token.

**Issue B2-1**\
Kind: WEAKER\
Where: `InitContracts.v:457–463,484–489,509–512`, README line 396,
`inflate.c:205–211`.\
What: On allocation failure the C leaves `state`, `total_in`, `total_out` and
`data_type` alone. The contract accepts and returns these fields with unspecified
values, so a caller cannot recover a known old state pointer. Thread the old values
through `WITH` or narrow the description.\
Evidence: “the other fields of the stream are as they were” versus
`field_at_ shs tstream [StructField _state] strm` and the three adjacent `field_at_`
assertions.\
Sure: high

**Issue B2-2**\
Kind: COMMENT\
Where: `InitContracts.v:484,499`, README lines 399–402, `inflate.c:195–206`,
`zutil.h:252–253`.\
What: The path never reads the incoming `opaque`, but it does read the null value it
just stored. The precondition needs writable storage for `opaque` and `next_in` with
no initialization requirement. `avail_in` is absent.\
Evidence: “the code reads none of them” versus `strm->opaque = (voidpf)0` followed
by `(*((strm)->zalloc))((strm)->opaque, (items), (size))`.\
Sure: high

**[B3] `inflate_raw_stored_spec`**\
Verdict: issues: 2\
Checked: `Hi` from `HEAD` or `TYPE`, flush 4. `inflate.c:507–517,717–790,1081–1161`
takes both to `TYPEDO` without consuming a byte, then uses 7, produces 2, clears
`length/hold/bits`, sets `DONE`, `last=1`, `data_type=64` and returns 1. All listed
fields serve the path.

**Issue B3-1**\
Kind: UNSAID\
Where: `spikes/storedblocks/Blocks.v:25–55`, `InitContracts.v:578–607,631–633`,
`spikes/specblocks/BlocksStream.v:153–155`, `spec/format/Bytes.v:14–17`.\
What: `stored_blocks [(1,[4294967368])]` holds although the payload integer is
outside the byte range. Its representation is 72, so the input assertion can hold
and the output correctly contains 72. Add `all_bytes (data_of bs)` if the integer
lists must be RFC bytes, and make the same distinction in D8, D9 and the suffix in
F4.\
Evidence: `block_ok` tests `0 < Zlength (snd blk) <= 65535` and `vals` applies
`map Int.repr`. The bridge explicitly asks for
`stored_blocks bs -> all_bytes (stream_of bs) ->`.\
Sure: high

**Issue B3-2**\
Kind: COMMENT\
Where: `InitContracts.v:566–570,581–584,601,632–633`, README lines 426–432,
`inflate.c:130–140,1142–1144`, `spikes/storedblocks/Blocks.v:41–55`.\
What: Every block must contain 1–65,535 bytes, the entire input must fit `avail_in`
exactly and the available output must fit `unsigned`. Also, `wsize = 0` permits an
allocated but inactive window after reset. Reserve “no allocated window” for B4,
which checks the pointer.\
Evidence: “any number of stored blocks” and “no window” versus `stored_blocks bs`,
`nin <= Int.max_unsigned` and `[StructField _wsize] (Vint (Int.repr 0))`. The README
acknowledges the empty-block exclusion later.\
Sure: high

**B3 boundary checks.** `lens_of` emits the low byte first and
complements both bytes, including `ff ff 00 00` for 65,535. Only the
final block has bit 0 set. All five padding bits are free. No trailing
input is covered. The three totals wrap modulo 2^64 as unsigned long
does. With capacity `m > nout`, `Zrepeat Vundef (m - nout)` returns
the suffix storage without preserving old bytes. This also applies to
D8, D9, F2 and F3. The C skips the window update on this finish path.

**[B4] `inflateEnd_spec`**\
Verdict: no issue\
Checked: End the successful client at `DONE`. The three named fields, the 34 others
and the gaps cover 7,176 bytes. `inflate.c:1164–1173` tests `zalloc` but invokes
only the fixed `zcfree`, once, for a null window. `state` becomes null and the
return is 0, subject to A4.

**[B5] `main_spec`**\
Verdict: issues: 1\
Checked: Run `client.c:12–32` on its initial globals with `Hi`. The two actual
outcomes are 1 and −4. The known `TT` limitation applies.

**Issue B5-1**\
Kind: WEAKER\
Where: `InitClient.v:39–50`, README lines 448–452, `client.c:22–31`.\
What: The result disjunction cannot tell a caller why −4 was returned. A program
that always returns −4 would meet this return clause, even when allocation succeeds.
Attribute the correlation with failure to the C control flow or record an allocation
outcome.\
Evidence: “or -4 when no memory could be had” versus `PROP (r = 1 \/ r = -4)`.\
Sure: high

### C. Initialization steps

**[C1] `inflateStateCheck_shares_spec`**\
Verdict: no issue\
Checked: Use B1 with a stack stream and an allocated state. `inflate.c:88–98` checks
nulls, callbacks, the backlink and the inclusive `HEAD`–`SYNC` range. `next_in`
supports the address check as described for D1. The return is 0 with both shares
restored.

**[C2] `inflateResetKeep_spec`**\
Verdict: issues: 1\
Checked: Call on a raw `DONE` state. `inflate.c:100–123` sets all four stream and
fourteen state fields as listed. `wrap=0` skips `adler`. All three table pointers
use `codes_of state`.

**Issue C2-1**\
Kind: COMMENT\
Where: `spikes/initclient/InitContracts.v:222–225,231,242,270`,
`inflate.c:94–95,103,110`.\
What: The incoming mode is read before it is overwritten with `HEAD`. It has to be
initialized to an in-range mode even though the other reset targets may be
unspecified.\
Evidence: “The fields it sets may hold anything before, or nothing” versus
`16180 <= mode <= 16211` and `[StructField _mode] (Vint (Int.repr mode))`.\
Sure: high

**[C3] `inflateReset_spec`**\
Verdict: no issue\
Checked: `reqwrap=0`, `wbits=reqbits=15`. Both fields use `Int.repr w`, so even an
unbounded `w` gives equality. `inflate.c:125–142` skips the free, resets
`wrap/wsize/whave/wnext` and runs C2. A retained window is possible.

**[C4] `inflateReset2_spec`**\
Verdict: no issue\
Checked: `HEAD`, null window, `-15` or `-8`. At `inflate.c:144–179` negation is safe
and the size test passes. The null check skips the old width, both wraps become
zero, both widths become `w`, then C3 applies.

### D. Earlier inflate contracts

The window qualification in B3 applies throughout D2–F4. For D2–D7,
E1–E2, F1 and F4, all output counts and pointers agree with the C.
There is a separate question about the buffer contents.

**[D1] `inflateStateCheck_spec`**\
Verdict: no issue\
Checked: Use the first client’s local stream and state with one share and mode
`TYPE`. Same six fields and result as C1, including the address witness at offset
zero. The callback types match `zlib.h` and `any_alloc` and `any_free` each
deliberately require `False`.

**[D2] `inflate_done_spec`**\
Verdict: issues: 1\
Checked: `DONE`, one byte each way, `last=-1`, `bits=63`, flush 4 gives 127 and
returns 1. At `inflate.c:1120–1122,1140–1161`, only `Z_OK` can turn into −5. `last`
is tested after 32-bit conversion, `hold` is preserved modulo 2^64, and `wrap`
cannot trigger a checksum with zero output.

**Issue D2-1**\
Kind: WEAKER\
Where: `spikes/inflatestep/Contracts.v:69–82,103–104,128–129`, its README lines
54–62,110–115, `inflate.c:502–511,1120–1122`.\
What: The contract requires positive counts and whole buffers although these paths
consume and produce no bytes, excluding ordinary exhausted input in D2 and D3. Even
changing the first output byte from `0xa5` to zero would satisfy the postcondition.
Carry the values across the call or leave the unused storage with the caller.\
Evidence: “Everything else is as it was” versus `0 < n <= Int.max_unsigned`,
`0 < m <= Int.max_unsigned` and `data_at_ sho (tarray tuchar m) outp` on both sides.\
Sure: high

**[D3] `inflate_last_spec`**\
Verdict: issues: 1\
Checked: One byte each way, `wrap=0`, `last=1`, `bits=11`, `hold=2047`, flush 5.
Entry skips `TYPE`, then `BYTEBITS` drops 3 and leaves 8 bits and 255. `CHECK` falls
through to `DONE`, type 72, return 1. The shift is 0–7 for all admitted counts.

**Issue D3-1**\
Kind: WEAKER\
Where: `spikes/inflatestep/Contracts.v:141–145,160–166,187–193`, its README lines
110–115, `inflate.c:394–398,507,720–724`.\
What: The D2 buffer restriction and loss of contents apply here too. The flag
condition correctly excludes any `last` that represents zero, even a nonzero
multiple of 2^32.\
Evidence: “No byte of input is read and none of output is written” versus
`data_at_ shi (tarray tuchar n) inp` and `data_at_ sho (tarray tuchar m) outp`.\
Sure: high

**[D4] `inflate_no_input_spec`**\
Verdict: issues: 1\
Checked: `avail_in=0`, one real backing byte, `bits=2`, flush 6.
`inflate.c:366–379,507,726,1156–1160` leaves `hold` intact, mode `TYPEDO`, type 2,
return −5 for any flush. Null input with no bytes is allowed by C but outside the
documented pointer choice.

**Issue D4-1**\
Kind: WEAKER\
Where: `spikes/needbits/NoInput.v:6–10,24–33,54–55,78–79`, its README lines 59–65,
`inflate.c:502–504,726`.\
What: The D2 loss applies even though no byte is available. A positive writable
output array is also required although a valid non-null output pointer with zero
available space would take the same path.\
Evidence: “Nothing else is changed” versus `0 < m <= Int.max_unsigned` and
`data_at_ sho (tarray tuchar m) outp`.\
Sure: high

**[D5] `inflate_stored_spec`**\
Verdict: issues: 1\
Checked: One byte `00`, flush 0. `inflate.c:726–758,1156–1160` consumes it, clears
the accumulator, leaves `STORED`, type 0, return 0. Flush 4 would make this −5.

**Issue D5-1**\
Kind: WEAKER\
Where: `spikes/needbits/StoredHeader.v:44–49,67–68,91–92`, its README line 120,
`inflate.c:756–758`.\
What: The output pointer and count are preserved. The same extra writable storage
and loss of values as D4 remain even for an otherwise complete one-byte input.\
Evidence: “nothing is written to the output” versus
`data_at_ sho (tarray tuchar m) outp` in both assertions.\
Sure: high

**[D6] `inflate_stored_any_spec`**\
Verdict: issues: 1\
Checked: One byte `f9`, flush 6. `stored_header` tests bits 1–2 only, giving 64
possibilities. At `inflate.c:727–758` the five padding bits disappear, `last=1`,
type 64, `STORED`, return 0. Flush 6 cannot stop at `COPY_` yet.

**Issue D6-1**\
Kind: WEAKER\
Where: `spikes/headerbits/StoredHeaders.v:42–45,66–67,90–91`, its README line 102,
`inflate.c:756–758`.\
What: Changing the allowed header set leaves the D5 output gap intact. The contract
still demands a positive writable array without relating its contents across the
call.\
Evidence: “Still nothing is written to the output” versus
`data_at_ sho (tarray tuchar m) outp`.\
Sure: high

**[D7] `inflate_lengths_spec`**\
Verdict: issues: 1\
Checked: `01 ff ff 00 00`, flush 0. Bounded halves sum to 65,535 exactly when
complementary. `inflate.c:759–779` stores 65,535 and stops in `COPY`, return 0. Zero
would continue, flush 6 would stop at `COPY_`, and 4 would return −5.

**Issue D7-1**\
Kind: WEAKER\
Where: `spikes/lengths/StoredLengths.v:14–16,50–55,79,106`, its README lines 69–76,
`inflate.c:774–780`.\
What: No input remains for the copy, so the C does not write the output. As in D5
the postcondition preserves only the storage and the precondition excludes zero
available output.\
Evidence: “Nothing is written to the output” versus
`data_at_ sho (tarray tuchar m) outp`.\
Sure: high

**[D8] `inflate_stored_copy_spec`**\
Verdict: no issue\
Checked: `Hi`, `n=m=2`, flush 4. `inflate.c:756–790,1081–1161` copies 2, counts 7/2
and returns 1 as in B3. `n` ranges from 1 to 65,535. Only the represented payload
values have to fit bytes (`StoredCopy.v:63,86–90,118–119`, B3-1). The README
explicitly leaves the suffix open.

**[D9] `inflate_stored_blocks_spec`**\
Verdict: issues: 1\
Checked: Two blocks `(0,[72]), (1,[105])`, `nin=12`, `m=2`, flush 4. Same fields and
results as B3 with one share and `TYPE` only, including the representation caveat
B3-1. The README excludes empty blocks and disclaims the suffix.

**Issue D9-1**\
Kind: NUMBER\
Where: `spikes/storedblocks/StoredBlocks.v:18–20,40–45,58`, its README lines
130–136, `inflate.c:717–726,756–790,1081–1122`.\
What: Starting in `TYPE`, the outer switch runs `3k + 2` times for `k` qualifying
blocks because the transition from a nonfinal block reads the next header in the
same iteration. Two blocks visit
`TYPEDO, STORED, COPY, TYPE, STORED, COPY, TYPE, CHECK` (eight iterations). The
contract claims no cost bound.\
Evidence: “four for each block, and one more” versus “the header of the next block
is read in the same time round” and the README transition “From 3 to 1”.\
Sure: high

### E. Bad stored lengths

**[E1] `inflate_bad_lengths_spec`**\
Verdict: issues: 1\
Checked: `Bad`, flush 4 or 6. `inflate.c:757–763,1123–1125,1140–1161` exits before
clearing `hold=0xfffe0002`. Five consumed, one left, 32 bits, type 96, `BAD`, −3.
Literal 13 is “invalid stored block lengths” with NUL. The post gives its address
only.

**Issue E1-1**\
Kind: WEAKER\
Where: `spikes/badlengths/WrongLengths.v:14–24,75–81,105–107,135–137`, its README
lines 75–84, `inflate.c:757–763`.\
What: The unchanged suffix and advanced pointer establish consumption but cannot
rule out a read of a defined sixth byte. The writable output is required even here
and its contents may change under the postcondition. Keep access claims separate
from the final counts.\
Evidence: “What is after them is not read” and “Nothing is written to the output”
versus `:: rest) inp` and `data_at_ sho (tarray tuchar m) outp`.\
Sure: high

**[E2] `inflate_wrong_lengths_spec`**\
Verdict: issues: 1\
Checked: `Bad`, `nin=6`, raw, flush 4. With `rest` mapped through `vals`, `nin-5` is
E1’s remainder. The return, message, held word and type match E1. No output is
counted.

**Issue E2-1**\
Kind: UNSAID\
Where: `spikes/pieces/WrongSpec.v:9–11,23,53–56,80–83`, its README lines 166–179,
`spikes/badlengths/WrongLengths.v:71,105–107`, `inflate.c:759–764`.\
What: There are two further restrictions. E2 requires represented integer suffix
bytes where E1 can take `Vundef`, and takes an unspecified `length` field which the
error path never reaches. E1 can be used with that field kept separately, preserving
an old known length which E2 forgets.\
Evidence: “here they are [Z_FINISH] and 0” versus `rest : list Z` and
`field_at_ shs tstate [StructField _length] state` in E2, with `rest : list val` and
no such field in E1.\
Sure: high

### F. Statements using the format specification

**[F1] `inflate_stored_block_spec`**\
Verdict: no issue\
Checked: D6 with `b=249`, `final=true`, five set padding bits. `Deflate.v:40–51`
puts the low bit first. With the byte bound, the two zero type bits select exactly
D6’s 64 headers. Only one byte is covered, with D6’s output limitation.

**[F2] `inflate_stored_stream_spec`**\
Verdict: no issue\
Checked: `Hi` as one final stored block under any reading.
`Deflate.v:291–300,442–480` forces the remainder length to be divisible by eight and
below eight, hence zero. Five pad bits and 1–65,535 data bytes follow from
alignment, the length rule and `data <> []`. D8 applies.

**[F3] `inflate_blocks_stream_spec`**\
Verdict: no issue\
Checked: D9’s two blocks under either reading. `deflate_as` supplies `all_bytes`, so
`spikes/specblocks/BlocksStream.v:153–155` and uniqueness for the selected reading
give `data = data_of bs`. The explicit `bs` restricts the block kinds.
`DeflateZlib.v:68–77` selects the zlib reading.

**[F4] `inflate_refuses_spec`**\
Verdict: no issue\
Checked: `Bad` with a one-byte suffix. `spikes/badlengths/Refused.v:41–49,72–79`
pairs E1’s −3 with an independent fact about `deflate_as`. The mismatch alone rules
out every reading. A suffix outside byte range (B3-1) can also make `all_bytes`
false, but cannot repair the prefix. The E1 buffer limitation remains.

### G. Other zlib functions and the first client

**[G1] `inflate_fast_link_spec`**\
Verdict: issues: 2\
Checked: Use `LEN`, `n=6`, `m=start=258`, `db=1`, input `01 00 00 00 00 00`, zero
history and entries `(0,0,0), (1,1,2), (96,1,0)`. `inffast.c:100–112,274–304` loads
two bytes, uses two bits, gives one byte back and leaves six zero bits, `TYPE` and 5
available.

**Issue G1-1**\
Kind: UNSAID\
Where: `spikes/backwardjumps/FastLink.v:52–69,82–83`, `inffast.c:23–29,78–83`, C
§6.5.6 ¶8.\
What: The specification omits the `LEN` and `start` entry assumptions and the output
buffer prefix. Even `start=259`, `m=258` and `out` at the beginning of a standalone
output array satisfy it, although forming `beg` one byte before that array is
outside ISO C pointer arithmetic. The real caller tracks the original buffer
(`inflate.c:510,924–927`), and taking `start=m` would suffice for this experiment.\
Evidence: `PARAMS (strm; Vint (Int.repr start))` and
`[StructField _mode] (Vint (Int.repr mode))` versus `state->mode == LEN`,
`start >= strm->avail_out` and `beg = out - (start - strm->avail_out)`.\
Sure: high

**Issue G1-2**\
Kind: WEAKER\
Where: `spikes/backwardjumps/FastLink.v:7–11,82,87–90,105`, its README lines
138–144, `inffast.c:101–105,290–303`.\
What: One byte is consumed but two are read. The output pointer and count are
unchanged. The contract loses the previous output contents just as D2 does.\
Evidence: “reads one byte” versus “The read of two bytes” and “The output and
everything else are as they were” versus `data_at_ sho (tarray tuchar m) outp`.\
Sure: high

**[G2] `inflate_table_zero_spec`**\
Verdict: no issue\
Checked: `CODES`, `n=0` with a real lens address, two entries, root `UINT_MAX`, null
work. `inftrees.c:115–134` ignores `type` and `work`, even when the zero count wraps
at 65,536. `inftrees.h:23–36` confirms two `(64,1,0)` markers, eight bytes, root 1
and return 0. Later error reporting is outside the contract.

**[G3] `syncsearch_spec`**\
Verdict: issues: 1\
Checked: `got=0`, bytes `00 00 00 ff ff 01` leave 4 and return 5.
`SyncModel.v:15–32` and `inflate.c:1254–1272` agree on zero fallback, mismatch and
early stop. A zero length or any `got >= 4` through `UINT_MAX` preserves the count
and returns 0.

**Issue G3-1**\
Kind: COMMENT\
Where: `spikes/onescript/SyncSpec.v:40–44,56–63`, its README lines 240–243,
`inflate.c:1261`.\
What: For `bs=[]`, the array requires a pointer-shaped value, but no readable byte
at that address. In particular a one-past pointer is covered. The README should
distinguish it from null, which is excluded. This applies to G4 too.\
Evidence: “asks for a real buffer, even of length zero” versus
`data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) buf` and the empty-array
case in `spikes/outsidebytes/BytesData.v:86–88`.\
Sure: high

**[G4] `syncsearch_ticked_spec`**\
Verdict: issues: 1\
Checked: G3 with `t=8` allows seven ticks for five reads. The maximum required
budget is `UINT_MAX+2`, within 64 bits. `EX used` is only an upper bound on the
counter decrease, including early exit. See G3-1.

**Issue G4-1**\
Kind: COMMENT\
Where: This list lines 180,630–634,662, `spikes/onescript/SyncSpec.v:32–34,58–70`,
its README lines 158–162,244–247, `proofs/lib/TickLogic.v:18–21`.\
What: The contract bounds the difference between two values of the instrumented
counter on return. One tick pays for entry and one for each loop test, including the
final test. Neither this nor H13 establishes a bound of that many Clight steps or
instructions, or termination.\
Evidence: “at most `len + 2` steps” versus “at most the length plus 2 ticks” and
`0 <= used <= syncsearch_cost (Zlength bs)`.\
Sure: high

**[G5] `main_spec`**\
Verdict: no issue\
Checked: `spikes/inflateclient/client.c:20–46` builds `Hi` and D9’s `TYPE` state by
hand. The callbacks are present and unused. Returning 1 agrees with
`Client.v:51–56`, with no final memory claim.

### H. Small programs

**[H1] `never_spec`**\
Verdict: no issue\
Checked: No witness by design. `outsidecall/Contracts.v:44–50` requires `False`. The
`never(int)` declaration matches and H3 skips the branch.

**[H2] `refused_spec`**\
Verdict: no issue\
Checked: No witness by design. `outsidecall/Contracts.v:52–58` requires `False` for
the two `pair *` arguments. The actual copy and return 0 need no usable contract
here.

**[H3] `main_spec`**\
Verdict: no issue\
Checked: `outsidecall/outside.c` copies `[1,2,3,4]` under A1. `dst[2]=3` excludes
both calls and gives 0.

**[H4] `main_spec`**\
Verdict: no issue\
Checked: `outsidealloc/alloc.c:29–38` requests 16 bytes. Null yields 1, otherwise
byte 3 after `memset` yields 0 and the block is given back. As in B5, only set
membership is specified.

**[H5] `report_spec`**\
Verdict: no issue\
Checked: `outsidereport/report.c:34–36` supplies 16 zero bytes with a readable
share. `Contracts.v:34–46` returns them unchanged. An external no-op meets this
assumed contract. There is no body to check. Event emission needs `Seen.v:59–63`
separately.

**[H6] `main_spec`**\
Verdict: no issue\
Checked: `outsidereport/report.c:28–38` is H4 with H5 before the read. Zero or one
is correct. The return clause alone requires no report event.

**[H7] `count_down_spec`**\
Verdict: no issue\
Checked: `jumpsproven/jump.c:14–26` with `(10,4,&steps)` returns 4 and stores 6.
Zero, an immediate hit, and a stop above `n0` all match `stop_at`. At most
`UINT_MAX` decrements fit the output.

**[H8] `meet_spec`**\
Verdict: no issue\
Checked: `jumpsproven/jump.c:32–40` with `(3,7)` returns 0. Same range and endpoint
cases as H7, with no memory needed.

**[H9] `main_spec`**\
Verdict: no issue\
Checked: `jumpsproven/jump.c:42–51` exercises hit and miss for each function,
discards the results and returns 0.

**[H10] `pass_spec`**\
Verdict: issues: 1\
Checked: `copiesproven/copy.c:13–21` copies `(1,2,3)` through both temporaries,
returns 3 and preserves the source. The upper bounds 255, 255 and 65,535 match the
field widths.

**Issue H10-1**\
Kind: UNSAID\
Where: `spikes/copiesproven/Join.v:123–135`, `spikes/copiesproven/copy.c:13–20`.\
What: The share requirements exclude `pass(&a,&a)` for an initialized writable
entry. That is a valid C call since the source is read into a local before the
destination is assigned. Document the separate-object restriction if reusing this
contract.\
Evidence: `readable_share shs; writable_share shd` with
`SEP (data_at shs tcode (entry o b v) src; data_at_ shd tcode dst)` versus
`here = *src` then `*dst = last`.\
Sure: high

**[H11] `main_spec`**\
Verdict: no issue\
Checked: `copiesproven/copy.c:23–32` uses two distinct locals for H10, ignores its
return and answers 0.

**[H12] `count_down_spec`**\
Verdict: no issue\
Checked: `transfer/toy.c:12–24`, `(3,7,&steps)` returns 0 and stores 3. The bounds,
stop condition and store agree with H7, including `n0=stop=0`.

**[H13] `count_down_ticked_spec`**\
Verdict: no issue\
Checked: Same call with a separate 64-bit counter initially 5.
`transfer/verif_toy_ticked.v:16–36` allows 0–5 ticks used and returns the balance.
Even `UINT_MAX+2` fits. See G4-1 on the word “steps”.

**[H14] `twice_spec`**\
Verdict: issues: 1\
Checked: For `[0]` and an owned counter of any initial value,
`termination/Twice.v:38–86` sets 19 twice and passes the first checksum into the
second call. The post promises only a result below 2^32, the original bytes and
counter storage. No final tick count or checksum equality is specified.

**Issue H14-1**\
Kind: UNSAID\
Where: `spikes/termination/Twice.v:71–86`, its README lines 46,60–64,
`proofs/adler32/CostContract.v:42–47,60–77`.\
What: The README notes the nonempty requirement but omits the strict upper limit.
The budget expression itself fits even for the largest unsigned 64-bit length, since
the two quotients plus 19 sum to less than 2^64. Explain this extra proof
restriction or include it in the stated scope.\
Evidence: “A non-null, non-empty buffer” versus
`0 < Zlength bs; Zlength bs < 2 ^ 60`.\
Sure: high

### I. Copies, generated contract and placeholders

I compared I1 by eye and compared the eleven copied bodies by script,
normalizing whitespace, the declaration wrappers and the stated token
substitution. Verdicts here concern the correspondence. The referenced
entries supply the examples and qualifications.

**[I1] `memcpy_spec`**\
Verdict: no issue\
Checked: `outsidecall/Contracts.v:29` matches A1.

**[I2] `memset_spec`**\
Verdict: no issue\
Checked: `outsidealloc/Contracts.v:33` matches A2.

**[I3] `zcalloc_spec`**\
Verdict: no issue\
Checked: `outsidealloc/Contracts.v:48` matches A3.

**[I4] `zcfree_spec`**\
Verdict: no issue\
Checked: `outsidealloc/Contracts.v:64` matches A4.

**[I5] `memset_spec`**\
Verdict: no issue\
Checked: `outsidereport/Contracts.v:20` matches A2.

**[I6] `zcalloc_spec`**\
Verdict: no issue\
Checked: `outsidereport/Contracts.v:51` matches A3.

**[I7] `zcfree_spec`**\
Verdict: no issue\
Checked: `outsidereport/Contracts.v:67` matches A4.

**[I8] `memcpy_funspec`**\
Verdict: no issue\
Checked: `outsidebytes/MemcpyModel.v:38` matches A1 without `DECLARE`.

**[I9] `memset_funspec`**\
Verdict: no issue\
Checked: `outsidebytes/MemsetModel.v:40` matches A2 without `DECLARE`.

**[I10] `sized_zcalloc_funspec`**\
Verdict: no issue\
Checked: `outsidebytes/SizedModel.v:83` matches A3 with `sized_token` (J3).

**[I11] `sized_zcfree_funspec`**\
Verdict: no issue\
Checked: `outsidebytes/SizedModel.v:98` matches A4 with `sized_token` (J4).

**[I12] `syncsearch_generated`**\
Verdict: no issue\
Checked: `onescript/SyncCheck.v:22–32,39–50` applies `with_ticks` to G3 at the
length cost. The two `funspec_sub` statements run in opposite directions as
advertised for G4.

**[I13] `inflate_spec`**\
Verdict: no issue\
Checked: `forwardjumps/Start.v:16–22` can take null and 0, uses empty `SEP` and
permits any integer return. Start trial only.

**[I14] `inflate_spec`**\
Verdict: no issue\
Checked: `structcopies/SplitStart.v:27–33` has the same empty resources and
arbitrary integer result as I13 for the split function.

**[I15] `inflateBack_spec`**\
Verdict: no issue\
Checked: `structcopies/SplitStart.v:54–64` can take five null arguments with empty
`SEP`. Only the integer result shape is given. No body claim.

**[I16] `no_alloc_spec`**\
Verdict: no issue\
Checked: `inflateclient/Client.v:46–47` names `any_alloc`
(`inflatestep/Contracts.v:31–34`). `False` prevents any call.

**[I17] `no_free_spec`**\
Verdict: no issue\
Checked: `inflateclient/Client.v:48–49` names `any_free`
(`inflatestep/Contracts.v:35–38`). `False` prevents any call.

### J. Assumptions about bytes and executions

Files here are in `spikes/outsidebytes` unless qualified. The
allocation issues distinguish CompCert's abstract operations from
claims about the actual C allocator.

**[J1] `model_memcpy`**\
Verdict: issues: 1\
Checked: With two live disjoint ranges of length 2, `MemcpyModel.v:24–32` matches C
§7.24.2.1. The same-block inequalities allow adjacency and exclude any positive
overlap. `Mem.loadbytes` and `Mem.storebytes` copy memory values, including
unspecified ones, with 64-bit `n`. The known empty-range exception remains.

**Issue J1-1**\
Kind: COMMENT\
Where: `MemcpyModel.v:8–9,24–32`, README lines 144–147,502–509, C §7.24.1 ¶2.\
What: The self-copy statement needs a positive-length qualifier. For a valid pointer
`p` and zero length the offsets can be equal, no bytes overlap, and the model
returns `p`. This case is distinct from an invalid pointer with zero length.\
Evidence: “Of a copy onto itself it says nothing” versus
`Ptrofs.unsigned oq + Int64.unsigned n <= Ptrofs.unsigned op`, true at equal offsets
and zero length.\
Sure: high

**[J2] `model_memset`**\
Verdict: no issue\
Checked: On a live two-byte destination with `c=-1`, `MemsetModel.v:19–25` repeats
255 twice and returns the destination. `Byte.repr (Int.unsigned c)` matches C
§7.24.6.1 for every `int`, including negatives. This model uses the full 64-bit
length. See the known empty-range exception under A.

**[J3] `sized_zcalloc`**\
Verdict: issues: 2\
Checked: For `(NULL,1,7176)`, `SizedModel.v:114–122` permits unchanged abstract
memory and null, or a fresh block `[-8,7176)` with a size word and the pointer at
offset zero. A zero product still reserves the header on success. An overflowing
32-bit product has no model result.

**Issue J3-1**\
Kind: FALSE\
Where: `SizedModel.v:69–79,114–122`, `ClientReach.v:230–234`, README lines
138,498–501, `zutil.c:303–307`.\
What: The README acknowledges different layouts but understates their consequence
for J6, which requires an exact abstract memory transition including the size word.
[GNU libc rounds chunk sizes and includes flags](https://github.com/bminor/glibc/blob/master/malloc/malloc.c),
and a failed allocation
[can set `errno`](https://sourceware.org/glibc/manual/latest/html_node/Portable-Allocation.html).
Applying J6 to libc needs an account of how the logical header is represented and
which allocator state is hidden.\
Evidence: “What the theorem needs of `zcalloc` and `zcfree` is their contracts”
versus `behaves_as zcalloc_ef sized_zcalloc`, `Mem.store Mint64 m1 b (-8)` and
`m' = m`. Compare `request2size` and `SIZE_BITS` in glibc.\
Sure: high

**Issue J3-2**\
Kind: COMMENT\
Where: `SizedModel.v:114–122`, `CanHold.v:53–59,99–105`, README lines 158–162.\
What: `malloc_is` describes only the successful branch. The example semantics always
allocates, while the model also admits null. It supplies no witness that failure
occurs.\
Evidence: “the model is those two relations of CompCert’s” versus `v = nullval` in
`sized_zcalloc` and only `v = Vptr b Ptrofs.zero` in `malloc_is`.\
Sure: high

**[J4] `sized_zcfree`**\
Verdict: issues: 1\
Checked: In a J3 success memory, pass `(NULL,Vptr b 0)`. `SizedModel.v:124–127`
reads the 64-bit size at −8 and frees exactly the header and payload, including a
header-only allocation. The unconstrained `v` is immaterial to a void call. Null is
outside the model.

**Issue J4-1**\
Kind: FALSE\
Where: `SizedModel.v:124–127`, `CanHold.v:34–39,79–83`, `zutil.c:309–312`, C
§7.22.3.3 ¶2.\
What: A CompCert block `[-8,16)` with 8 stored at −8 meets the model and frees only
`[-8,8)`, leaving `[8,16)` live. `Mem.free` checks range permissions without
requiring allocation history or exact extent, whereas C `free` requires a live
allocation base and deallocates the whole allocation. J5 quantifies over such
memories even when the client never constructs them.\
Evidence: `Mem.load Mint64 m b (-8) = Some (Vlong sz)` and
`Mem.free m b (-8) (Int64.unsigned sz) = Some m'` versus `free(ptr)`.\
Sure: high

**[J5] `does_as, behaves_as`**\
Verdict: no issue\
Checked: For a J3 request, a relation choosing only success satisfies the choice
rule, as does one choosing only null. `CanHold.v:34–39` and `ClientBytes.v:27–29`
require existence and inclusion of all actual value/memory results on the model
domain. They impose no trace equality, reverse inclusion or off-domain requirement.

**[J6] `client_never_goes_wrong_from_bytes`**\
Verdict: issues: 2\
Checked: `ClientReach.v:226–234` has seven premises for the B5 program. J1–J4
provide four through J5. The other three are explained below. No joint witness for
all seven was established in this review.

**Issue J6-1**\
Kind: COMMENT\
Where: This list line 707, `ClientReach.v:226–234`, `proofs/lib/Executions.v:18–19`,
README lines 114–130,538–540.\
What: The conclusion excludes wrong behaviors of the original client’s Clight
program under `semantics2`. “As compiled” could be read as a claim about generated
machine code. The conclusion says nothing about linking, termination, a particular
return, the two output bytes or cleanup.\
Evidence: “the client as compiled never goes wrong” versus
`never_goes_wrong client_clight.prog` and
`program_behaves (Clight.semantics2 p) beh -> not_wrong beh`.\
Sure: high

**Issue J6-2**\
Kind: COMMENT\
Where: `DeclaredSound.v:294–299`, `ReachSound.v:231–235`,
`CanHold.v:590–592,697–705`, README lines 326–337,515–535.\
What: One result means at most one value/final-memory pair if a call has any result.
It does not require existence or uniqueness of traces. The README also overstates
the joint witness before qualifying it later, since `a_semantics_exists` does not
supply VST’s memory-event condition or prove the cases of builtins defined by
CompCert.\
Evidence: “meets every hypothesis about them at once” and “every call has one
result” versus `(v1, m1) = (v2, m2)` after two call premises, and the same
paragraph’s “a relation with no result”.\
Sure: high

**The other three premises.** For each of the 36 declared builtin
names, over **all signatures**, `builtins_one_result` asks for the
uniqueness above and `builtins_within_reach` asks that a call preserve
the upper offset bound of `proofs/lib/Reach.v:37–38`. Neither names
the four client externals. The remaining premise,
`more_permission_same_call` (`proofs/lib/Soundness.v:58–64`), also
reaches those four through builtin names. It requires a corresponding
call with more permission, the same trace and return, related final
memories and the same list of VST memory events. The README correctly
identifies the unproved choice of those lists.

### Other findings encountered during the review

**Issue K-1**\
Kind: COMMENT\
Where: This list lines 80–91, `spikes/initclient/README.md:283–291,403–407`,
`spikes/initclient/InitContracts.v:479–481`.\
What: Separation requires compatible resources, so two readable shares can cover the
same bytes, as happens when both version pointers identify the same literal. A1
needs the additional writable-share condition. Also distinguish an unspecified
`Vundef` in a VST assertion from evidence that memory was never written.\
Evidence: “in pieces that do not overlap” versus “they are one string, and the
caller owns enough of it to hand it over twice”.\
Sure: high

**Issue K-2**\
Kind: COMMENT\
Where: This list lines 56–59,460–461,642–654,730–731,
`spikes/inflatestep/Contracts.v:49,95–97`, `spikes/badlengths/WrongLengths.v:97–99`,
`spikes/outsidereport/Contracts.v:8–13`.\
What: The four assumptions are the ones for the init client, while H5 adds a
distinct assumed contract for a toy program. D1 accepts all modes in range, D2
requires `DONE`, and D2, D4–D7, E1, F1 and F4 allow arbitrary represented `wrap`
values. Several paths finish or stop before examining any block type.\
Evidence: “Four contracts are assumed” versus H5 “Assumed”, and “and the mode
`TYPE`” versus `16180 <= mode <= 16211` and `Int.repr 16208`.\
Sure: high

**Issue K-3**\
Kind: UNSAID\
Where: `spikes/initclient/client.c:1–5,15–26`, `zlib.h:861–866`,
`spikes/initclient/README.md:399–402`.\
What: The known difference between B2 and the public API also affects the example
itself. It leaves `next_in` and `avail_in` uninitialized until after the call.
Initialize the stream with `{0}` or set those two fields before init if the example
is meant for users to copy.\
Evidence: “as a user of zlib writes it” and `z_stream strm;` followed by
`ret = inflateInit2(&strm, -15);` before `strm.next_in = in;`, while the header
requires these fields to “be initialized before by the caller”.\
Sure: high

**Issue K-4**\
Kind: COMMENT\
Where: `spikes/transfer/README.md:23–30`, `spikes/transfer/verif_toy_nogoto.v:1–5`,
`spikes/transfer/toy.c:12–23`.\
What: The restriction applies to a proof that would have to handle a reachable jump
under its precondition. For example, requiring `n=0` skips the loop and jump
altogether. A false precondition also remains available, as H2 illustrates.\
Evidence: “A function with a reachable goto has no VST contract at all” versus the
local statement that a triple for `goto` “has a precondition that entails
falsehood”.\
Sure: high

**Issue K-5**\
Kind: COMMENT\
Where: `spikes/structcopies/SplitStart.v:3–5,11–20,35–47`.\
What: The two function trials are aborted as described. The file does prove the
separate computed acceptance example.\
Evidence: “No goal in this file is proven” versus `Example split_accepted` ending in
`Proof. vm_compute. reflexivity. Qed.`\
Sure: high

**Issue K-6**\
Kind: COMMENT\
Where: `proofs/lib/TickLogic.v:18–21`,
`spikes/outsidebytes/SizedModel.v:78–79,129–132`.\
What: The tick resource uses a writable external share. VST distinguishes that share
from the full share, so “whole” can mislead a reader about whether another share can
exist.\
Evidence: “owned whole” versus `data_at Ews tulong` and the separate
`Share.comp Ews` used to recover `Tsh` in the allocator model.\
Sure: high

## What was done with the findings · 2026-12-23

Written by the list's author, the same day, after the owner asked that
the findings be worked through.

- **All thirty-six issues hold.** Each was checked against the files
  it names, as far as the correction rests on them. None was found
  wrong. What the review says of glibc, of the C standard's clauses
  and of its own test harness was not checked.
- **None is a fault in zlib,** as the review says itself.
- **Where a text said more than a contract or the C, the text was
  corrected.** That is comments in `.v` files, READMEs of the spikes,
  and this list above the findings.
- **No contract, model, hypothesis, statement or proof was changed.**
  Whether one should be is the owner's: see the end.
- **The findings' line numbers are those of `bfd176e`.** The `.v`
  files and this list above the findings have the same lines as then.
  The READMEs have grown.
- **The findings are as the owner added them,** in commit `dea7b51`.

| Issue | Kind | What was done |
|---|---|---|
| A3-1 | COMMENT | The comment and the README say "aligned to 8 bytes" |
| A3-2 | FALSE | The comment and the README say that the token is any predicate, and that the contracts are true of the C only for a fit one. The contract is as it was: owner, 1 |
| A4-1 | FALSE | The README no longer says that a pointer `zcalloc` did not give cannot be given back. It says what an empty token would allow. The contract is as it was: owner, 1 |
| B2-1 | WEAKER | The comment and the README say that with -4 the contract forgets `state`, the two counts and `data_type`. The contract is as it was: owner, 2 |
| B2-2 | COMMENT | The README says that `opaque` is set to null and then read, and what is asked of `next_in` and `avail_in` |
| B3-1 | UNSAID | The README says that the data are integers, used modulo 2^32. `stored_blocks` is as it was: owner, 3 |
| B3-2 | COMMENT | The comment and the README say: one block or more, none empty, the whole input and no more, a window of size 0 |
| B5-1 | WEAKER | The README says that the contract does not say which answer when. The contract is as it was: owner, 4 |
| C2-1 | COMMENT | The comment says that the mode is read first and is in range |
| D2-1 to D7-1 | WEAKER | A limit is added to the README of each of the four spikes, and the two comments that said it of the contract are corrected. The six contracts are as they were: owner, 5 |
| D9-1 | NUMBER | The comment says three rounds for each block and two more. Counted again from the C and from the invariant's places: the review is right |
| E1-1 | WEAKER | A limit is added to the README, and "is not read" is now "is as it was". Owner, 5 |
| E2-1 | UNSAID | The README of `spikes/pieces` names the two further differences |
| G1-1 | UNSAID | A limit is added to the README: the contract takes any mode and any `start`, and what the C does then. The contract is as it was: owner, 6 |
| G1-2 | WEAKER | The comment says one byte used. The README's limit says two are read, and that the output is not kept. Owner, 5 |
| G3-1 | COMMENT | The README says: a pointer that is not null, which need not point at a byte |
| G4-1 | COMMENT | This list says ticks in three places, and that a tick is not a step. The README says what the bound is of |
| H10-1 | UNSAID | A limit is added to the README |
| H14-1 | UNSAID | The README names the bound of 2^60 |
| J1-1 | COMMENT | The comment and the README say: a copy of a byte or more |
| J3-1 | FALSE | The README says that the statement asks for exactly CompCert's model, size word and all, and that no account is given of a real allocator. The model is as it was: owner, 1 |
| J3-2 | COMMENT | The README says that the model lets `zcalloc` fail, CompCert's `malloc` never does, and a failing call is not witnessed |
| J4-1 | FALSE | A limit is added to the README. CompCert's own `free` is as the model is: read in its `Events.v`. The model is as it was: owner, 1 |
| J6-1 | COMMENT | This list says what the statement is of, and what it is not of |
| J6-2 | COMMENT | The README says "at most one result", and that the one choice does not meet VST's own hypothesis |
| K-1 | COMMENT | This list and the README of `spikes/initclient` say how pieces of `SEP` can be held together, and this list what `Vundef` means in a contract |
| K-2 | COMMENT | This list says five assumed contracts, which modes D1 and D2 take, and that some contracts take any `wrap` |
| K-3 | UNSAID | The README says the client is not one to copy. `client.c` is as it was: owner, 7 |
| K-4 | COMMENT | The README and the comment say: no contract under which the goto is reached |
| K-5 | COMMENT | The comment says that the example is proven |
| K-6 | COMMENT | Nothing. The comment is in `proofs/lib`, which the claim stands on: owner, 8 |

**The review's first point stands, and is the weightiest.** What the
client's statements say of `zcalloc` and `zcfree` is conditional twice.
With contracts, on a token of which nothing says that it stands for a
live block. With bytes, on an allocator that is CompCert's model
exactly. Neither is shown of a real allocator, and the texts no longer
read as if one were.

**For the owner to decide.** None of these is begun in the tree. Five
were tried outside it, in `build/scratch/q33`, which is not kept in the
repository: 2, 3, 5, 6 and 7. Each trial was compiled against the spikes as
the full check of the corrections left them. What a trial shows is that
the change can be made and what it takes, and no more: nothing of it is
in the record, and no one has read the contracts it wrote.

1. **The allocator.** Whether the token should be tied to a live block
   from its start, and how the statement from bytes is to be described,
   now that it is said to ask for CompCert's `malloc` and `free`
   exactly. A3-2, A4-1, J3-1, J4-1.
2. **Whether the contract of `inflateInit2_` should keep four fields
   when it answers -4.** It means four more variables and the proofs
   of `inflateInit2_` and of `main` again. B2-1.
   - **Tried: it can.** With the four fields named before the call and
     given back the same after -4, the spike's proof of `inflateInit2_`
     goes through with three lines more, in about a minute. The
     contract as it is follows from the new one, by VST's
     `funspec_sub`. A version that says `state` is null after -4 fails.
3. **Whether `stored_blocks` should ask for bytes.** Many proofs take
   it apart. B3-1.
   - **Tried another way: the contract asks it, and `stored_blocks` is
     left alone.** The contract on the client's path with one more
     thing asked, that each number of the data is from 0 to 255,
     follows from the contract as it is, and no proof is done again.
     The client's one block meets it. The review's block, with
     4294967368 for a byte, is in order by `stored_blocks` and does not
     meet it.
4. **Whether `main` should say more than "1 or -4".** A VST contract
   has no way to say that memory could be had. B5-1.
5. **Whether the older contracts should keep what the buffers hold.**
   Eight contracts in six spikes, each to be proven again. All are
   older than B3, which is the one on the client's path. D2-1 to D7-1,
   E1-1, G1-2.
   - **Tried: all eight can.** Each was given one more variable for
     what the output holds, and two of them one for the input as well.
     For six the spike's proof goes through word for word. For two,
     `inflate_lengths_spec` and `inflate_bad_lengths_spec`, it takes
     one line more: they have twenty-two variables already, the most
     VST's notation takes, so two of them were made one pair. Each
     contract as it is follows from the new one. A version of
     `inflate_stored_spec` that says the first byte of the output is 0
     afterwards fails.
6. **Whether the contract of `inflate_fast` should ask what the C asks
   at its entry.** G1-1.
   - **Tried in part: two of the things the C asks.** The contract
     with the mode asked to be `LEN`, which is 16200, and `start` asked
     to be the room in the output, follows from the contract as it is,
     and no proof is done again. That the output has bytes before it,
     which a larger `start` needs, was not tried.
7. **Whether the client should set `next_in` and `avail_in` before
   init,** as `zlib.h` asks. It changes the program that is proven.
   K-3.
   - **Tried: it can.** In a copy of `spikes/initclient` the two
     assignments were moved above the call, and the file clightgen
     makes was made again. Three lines of the proof of `main` change.
     The seven files that rest on the client compile, the statement
     about executions among them, and no contract changes.
8. **Whether the comment in `proofs/lib/TickLogic.v` should say
   "writable" for "whole".** K-6.
