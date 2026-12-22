# The rest of zlib, given to the verifier

Run on 2026-12-21 on the project's first target, x86-64 Linux, in the
toolchain container, with Rocq 9.2.0, CompCert 3.18 and VST 2.17. It is
run by `make full`, in about a minute.

This is question 2 of
[Milestone 3](../../docs/design/milestone-3.md). It was given two days
and took part of one.

**Corrected the same day.** As first written, and pushed, this said
that four things would stop a proof at a step, and that a union read by
a member other than the one written was one of them. The owner asked
for the count of such reads. Following that up showed that it is not
one: see [The unions of the compressor](#the-unions-of-the-compressor).

## The question

Proofs exist for one source file of zlib, `adler32.c`. The question was
what the other fourteen hold that the verifier refuses: for every
function, as the default build compiles it, whether the verifier
starts on it, and if not, why.

A survey of 2026-12-15, in
[spikes/forwardjumps](../../spikes/forwardjumps/README.md), ran one
check of the verifier on every function. It found three functions with
a statement that copies a structure, and one that takes a variable
number of arguments. It said of itself that it counted what one check
refuses, and that a function the check accepts may still hold something
the verifier cannot prove.

## The answer

**Nothing new is refused at the start. Three things would stop a proof
at a step, and the start does not see them. A fourth looked as if it
would, and does not.**

1. **Every function translates, and 151 of 155 start.** Each was given
   a contract that says nothing, and VST's `start_function` was run on
   it. Four are refused, for the two reasons already known.

   | Refused | File | Reason |
   |---|---|---|
   | `inflate` | `inflate.c` | A statement that copies a structure: 7 |
   | `inflateBack` | `infback.c` | The same: 7 |
   | `inflate_table` | `inftrees.c` | The same: 4 |
   | `gzprintf` | `gzwrite.c` | It takes a variable number of arguments |

2. **The file layer starts.** All 49 functions of the four files that
   read and write files start, but for `gzprintf`.
3. **A pointer made into a number and masked has no value in the
   semantics the verifier proves against.** `crc32_z` does this once,
   at `crc32.c` line 647, to find where a word begins. It is reached
   when the input has 47 bytes or more. No proof can pass it.
4. **VST refuses to read bytes as a word, and to read the first byte of
   a number.** `crc32_z` does both, after the line above.
5. **Two pointers have an order, and a difference, only inside one
   object.** Pointers are compared for order in 11 places of 7
   functions, and subtracted in 20 places of 13. Where both point into
   one object a proof can pass. In `inflateCopy`, after a fixed block,
   they do not, as [the record of 2026-12-20](../../docs/history/milestone-3.md)
   has it.
6. **A union read by a member other than the one written does not stop
   a proof,** for zlib's unions. VST gives such a read no value as the
   step stands. But both of zlib's unions have two members of one
   type, and for those a rule is proven here: the value written by one
   member is the same memory as the value written by the other. With
   the rule, a function that writes one member and reads the other is
   proven.

**Points 3 and 4 are not in the code that decodes a zlib stream,**
which is where the work is. They are in the CRC-32 that the gzip
wrapper uses. **Point 5 is.** `inflate_fast` compares pointers in 4
places and subtracts them in 5, each time, as the source reads, inside
one buffer. A proof has to show that at each. `inflateCopy` is a
function of the API that `inflate` does not call.

## How it was looked for

Four ways. What each can and cannot show is under
[Limits](#limits).

**VST's start, on every function.** `tools/check_survey.py` writes a
contract for each function from its types: any arguments, no memory,
any result. It runs `start_function` and takes what VST says where it
refuses. A reason has to be one the tool has a name for, and a count
has to bear it out.

**Counts, in every function.** `Counts.v` counts in the Clight of each
function what a proof has to deal with. The counts are computed by
Rocq. They say where to look, and no more.

| Count | What | In all | Functions | Where |
|---|---|---|---|---|
| `jumps` | A `goto` | 60 | 3 | `inflate` 37, `inflateBack` 21, `inflate_fast` 2 |
| `copies` | A statement that copies a structure | 18 | 3 | As in the table above |
| `union_members` | A member of a union read or written: 81 reads and 33 writes | 114 | 17 | `trees.c` 92, `deflate.c` 22 |
| `pointers_ordered` | Two pointers compared by `<`, `>`, `<=` or `>=` | 11 | 7 | `inflate_fast` 4, `inflateCopy` 2, and one each in `longest_match`, `deflate_rle`, `gzungetc`, `gz_comp`, `gz_vacate` |
| `pointers_subtracted` | One pointer subtracted from another | 20 | 13 | `inflate_fast` 5, `inflateCopy` 3, `gz_comp` 2, and one each in ten more |
| `casts_to_wider` | A pointer to numbers made into a pointer to wider numbers | 1 | 1 | `crc32_z` |
| `casts_to_narrower` | The same, to narrower numbers | 3 | 2 | `crc32_z` 2, `uncompress2_z` 1 |
| `pointers_to_numbers` | A pointer made into a number | 1 | 1 | `crc32_z` |
| `pointer_calls` | A call through a pointer to a function | 53 | 14 | `deflate.c` 21, `infback.c` 21, `inflate.c` 11 |
| `addressed_locals` | Local variables whose address is taken | 24 | 17 | |

The fourteen files have 11126 statements and 309 loops, as clightgen
gives them.

**What CompCert's semantics gives, proven.** `Semantics.v` has six
facts about CompCert's semantics of C on this target. A proof by VST is
a proof against that semantics. Where it gives an operation no value,
no proof passes a run that reaches the operation.

| Fact | What has no value | Where zlib does it |
|---|---|---|
| `pointer_masked_has_no_value` | A pointer, made into a number, and 7 | `crc32_z`, `crc32.c` line 647 |
| `pointers_apart_have_no_order` | `<`, `>`, `<=`, `>=` of two pointers into different blocks of memory | `inflateCopy`, `inflate.c` line 1383, after a fixed block |
| `pointers_apart_have_no_difference` | The difference of two such pointers | No place in zlib is known |
| `null_minus_null_has_no_value` | The null pointer minus the null pointer | `compress2_z`, `compress.c` line 63, with no destination and no room |
| `unset_plus_zero_has_no_value` | A value never set, plus 0 | `gzseek`, `gzlib.c` line 431, on a file not yet read |

The sixth fact says that a pointer made into a number is still the
pointer, which is why the mask has no value.

**The smallest example of each, given to VST.** `probe.c` has seven
small functions, and `Probe.v` tries VST on each. It compiles only if
VST does what is said here.

| Probe | What VST does |
|---|---|
| A union read by the member written | The contract is proven |
| A union read by the other member, of the same type, as the step stands | The read is given no value. VST asks for a proof that no value is a number, and there is none |
| The same, with the value first written the other way by a rule | The contract is proven |
| The same in a table of pairs of unions, which is the shape of the compressor's trees | The contract is proven |
| Eight bytes read as a word | The step is refused: the memory is held as bytes |
| The first byte of a number | The step is refused: the memory is held as a number |
| A pointer made into a number and masked | VST asks for a proof that the pointer is null |
| Two pointers compared for order | VST asks for a proof that they point into one block of memory |

## The unions of the compressor

**Looked into on the owner's word,** after the answer above was first
reported with unions among the things that stop a proof.

**zlib has two unions.** Both are in an entry of a tree of the
compressor, `ct_data` of `deflate.h`. One holds a count or a code,
`freq` or `code`. The other holds a parent or a length, `dad` or `len`.
All four members are numbers of 16 bits.

**The count.** Of the 114 places that use a member, 81 read it and 33
write it. None takes the address of one.

| Member | Reads | Writes |
|---|---|---|
| `freq` | 37 | 25 |
| `code` | 20 | 1 |
| `dad` | 1 | 2 |
| `len` | 23 | 5 |

The table has the reads and the writes of each member for each of the
17 functions.

**What VST does at the step.** It writes the value of a union with the
member it was stored by. A read of the other member is given no value.
VST prints, at such a read: "you are storing to one field of a union,
then loading from another. This is not always illegal."

**The rule.** For a union whose two members have one type, the value
written by the first member and the value written by the second
describe the same memory. Rocq sees that by computing.

- `by_either_member` of `Probe.v` is the rule for one union, and its
  proof is one word.
- `tree_by_either_member` of `Unions.v` is the rule for zlib's own
  type: two trees whose entries hold the same numbers, by whichever
  members, are the same memory.
- With the rule, the probe that writes `freq` and reads `code` is
  proven, alone and in a table of pairs of unions.

**Which reads can be of the other member.** This is from reading
`trees.c`, once, and is not proven.

- **17 of the 81 reads can be, and all are reads of the fixed tables.**
  `static_ltree` and `static_dtree` are given their values in `trees.h`
  by an initialiser, which names the first member of each union,
  `freq` and `dad`. They are read as `code` and `len`.

  | Function | Reads | When |
  |---|---|---|
  | `compress_block` | 12 | When it is given the fixed tables, at `trees.c` line 1060 |
  | `_tr_align` | 3 | Always: line 890 |
  | `gen_bitlen` | 1 of its 7 | Where the tree has a fixed table beside it: line 575 |
  | `build_tree` | 1 of its 4 | The same, for a tree of fewer than two codes: line 659 |

- **The other 64 read a tree that is built as the compressor runs,**
  by the member last written, if three things hold that a proof would
  have to show. Counts are set to zero before a block is counted. A
  parent's length is written before its children's are read. And a
  symbol that is sent was counted, so that its code was written.

**What this does not show.**

- **No function of the compressor is proven.** The rule is proven and
  used on a probe. It is not used on zlib's code.
- **The rule is for members of one type.** Both of zlib's unions are
  so. A union of a number and a pointer would need more.
- **The 17 and the three things are from one reading.**

## What is called from outside zlib

19 functions, in 122 calls.

| Kind | Functions | Calls |
|---|---|---|
| The operating system | `open`, `close`, `read`, `write`, `lseek64`, `fcntl` | 13, all in the file layer |
| Memory | `malloc`, `calloc`, `free` | 35, in the file layer and `zutil.c` |
| Bytes and strings | `memcpy`, `memset`, `memmove`, `memchr`, `strlen` | 52 |
| Errors | `__errno_location`, `strerror` | 17, in the file layer |
| Formatting | `snprintf`, `vsnprintf`, `__builtin_va_start` | 5, in the file layer |

- **Each needs a contract that is assumed.** The project has one so
  far, for `memcpy`, in a spike.
- **Three take a variable number of arguments:** `open`, `fcntl` and
  `snprintf`. VST says it has limited support for calling such a
  function. No call was tried.
- **The 53 calls through a pointer** are, by the functions they are
  in, to the caller's two allocation functions, and in `inflateBack` to
  the caller's functions for input and output. They were not looked at
  one by one.

## What no count finds

**Memory that is read before it is written.** It is not a shape of the
code. The table quotes two lines of `deflate.c`, and the tool checks
that the source still says them.

- Line 1470, in `longest_match`: "Therefore uninitialized memory will
  be accessed".
- Line 341, in `fill_window`: bytes past the data are set to zero "in
  order to avoid memory check reports".

Whether the second covers every read of the first is for a proof of
the compressor to show. Reading a value never set gives no value in the
semantics, as `unset_plus_zero_has_no_value` shows of one use.

**A pointer that is never set.** `gzseek` was found by reading, not by
this tool.

**Which pointers point into one object, and which member of a union
was written.** Both are known only at a step of a proof.

## What it means

- **For the proofs of `inflate`, little changes.** The files of
  inflate hold the jumps, the structure copies and the calls through a
  pointer that were known. They also compare and subtract pointers, in
  `inflate_fast`, `inflate_table`, `inflateCodesUsed` and
  `inflateCopy`, and only those of `inflateCopy` are known to leave one
  object. They hold no union, and no pointer made into a number or
  into a pointer to numbers of another size.
- **`crc32_z` cannot be proven as the default build compiles it,** for
  inputs of 47 bytes or more. The choices are a build that does not
  read words, which zlib has and which is not the default; a change to
  the source; or leaving the function out with that reason. That is for
  the owner, when the gzip wrapper is taken up. Nothing in the zlib
  path calls it.
- **The compressor's unions are not an obstacle.** The rule for them
  is proven. A proof uses it where a fixed table is read, or writes
  the fixed tables by their second members from the start.
- **`inflateCopy` cannot be proven as written** for a state that has
  decoded a fixed block.
- **The file layer starts, and rests on the operating system.** Its
  proofs need assumed contracts for six calls of the system and for the
  error number, and termination of its write needs one for `write`.
- **`gzprintf` is refused, and `gzvprintf` starts.** The work of the
  first is done by the second.
- **No decision is made here.**

## Limits

- **VST's start is the start.** That 151 functions start shows that
  nothing stops a proof from beginning. It does not show that any can
  be carried through.
- **Only what `Counts.v` counts is counted.** A construct no one
  thought of is not found. The counts were written by one author and
  no one has read them.
- **A count is of shapes.** It does not say whether two pointers
  compared point into one object, or whether a union is read by the
  member that was written. For the unions that was then read from the
  source, as above.
- **A probe is one small function.** That VST refuses a step, or asks
  for something that cannot be proven, does not show that no proof
  exists by another way. For the reads of bytes as a word, CompCert's
  semantics may well give a value, and a rule that VST does not have
  as it is could then prove it. That was not looked into.
- **The facts are about CompCert's semantics, not about C.** In ISO C
  the comparison in `inflateCopy`, null minus null, and the use of a
  value never set are undefined too. The mask of a pointer made into a
  number is defined by the implementation, and works on the target.
- **What a probe says VST refuses may have a way round.** The union
  was first recorded as stopping a proof, on a probe, and a rule one
  word long turned out to pass it. The reads of bytes as a word and of
  the first byte of a number are recorded on probes of the same kind,
  and no way round was looked for.
- **The 47 bytes are read from the source,** at `crc32.c` line 639, and
  not proven.
- **One target and one configuration:** x86-64 Linux and the flags of
  `proofs/zlib.mk`. Code the preprocessor leaves out is not seen. That
  those flags are what the default build compiles with is checked for
  `adler32.c` only.
- **Nothing is proven about any function of zlib here.** The facts are
  about CompCert, and the one contract proven is a probe's.
- **Termination is not looked at.**

## What was said beforehand

- **That most functions start, and that the refusals are of the kinds
  already known.** So: 151 of 155, and the two kinds.
- **That one or two kinds not yet seen would turn up, most likely in
  the file layer.** Not so at the start, where there is none. Half so
  at a step: three kinds, and none of them in the file layer.
- **That translating the file layer would be hard.** Not so, and it
  was known: the survey of 2026-12-15 had translated all fifteen
  files. The record was not read before this was said.
- **That giving every function a contract by a tool would be hard.**
  Not so. It worked at the second trial.
- **That the start refuses only what stops a proof from beginning, so
  that two of the five observations of 2026-12-20 would not be found
  by it.** So. That is why the counts, the facts and the probes were
  added.

Of the unions, said when the answer was first reported:

- **That a union read by another member would stop a proof, and that
  the compressor's trees may do it.** Not so. The trees do it, in 17
  places, and it does not stop a proof.
- **That a rule for it was looked for in VST's library by name and not
  found.** So, and it was the wrong place to stop: the rule is one
  word to prove, and VST's own message at such a read says that it is
  not always illegal.

## Files

| File | Contents |
|---|---|
| `table.toml` | The table: a row for each of the 155 functions, the 19 functions called from outside, the eight things the probes show, and two lines of the source |
| `Counts.v` | What is counted in a function, and `survey`, which gives its row |
| `Semantics.v` | Six facts about CompCert's semantics |
| `probe.c`, `Probe.v` | Seven small functions, and VST tried on each |
| `Unions.v` | The rule for zlib's own unions: `tree_by_either_member` |
| `AxiomAudit.v` | Prints what 15 of the results rest on |
| `../../tools/check_survey.py` | Finds everything afresh and holds the table to it |

## Building

`make check` at the top of the repository first, for the patched zlib
tree. Then, in the toolchain container:

```bash
tools/in-container.sh make survey
```

It works in `build/survey` and takes about a minute. It fails if
the table leaves a function out, or says of one what is not found.
`tools/check_survey.py --write` writes the table from what is found.
