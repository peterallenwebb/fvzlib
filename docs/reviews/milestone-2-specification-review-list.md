# A list for a second reading of the specification of Milestone 2

Written 2026-12-25 by the assistant, for a reader with no knowledge of
this project, such as another AI model. The owner's review of the
specification of Milestone 2 comes next, and the owner has
[an account of it in plain words](milestone-2-specification-account.md).
That account was written by the author of the specification. This list
asks for a reading that does not lean on the author.

**The reading has been made,** on 2026-12-25, in two passes:
[the first review](deflate-specification-review.md) and
[the follow-up](milestone-2-specification-review-findings.md). What was
done with them is in
[milestone-2-specification-review-response.md](milestone-2-specification-review-response.md).
This list is kept as the reviewer had it. The review found two things
unclear in it:

- It names the reading notes among what is not to be read before task
  1 is finished, and the guide brings them in at the end of its own
  first pass. The order meant is: the sources against the Rocq first,
  then the notes and the guide's questions, then the account.
- It says to change no file, and the guide asks for a report in a
  named file. A new file with the report is what was wanted.

## What the project is, in four sentences

It verifies zlib's C against a specification written in Rocq. The
specification of Milestone 2 says which bytes are a Deflate stream and
which are a zlib stream, what `uncompress` may give back, and where
zlib 1.4 reads Deflate otherwise than the RFC. A proof checker confirms
that theorems follow from these definitions. It cannot confirm that
the definitions say what the RFCs, the manual and zlib's code say, and
that is what a reader is asked to judge.

## Two tasks, in this order

### 1. Read the specification against its sources

Follow [the guide of 2026-12-06](deflate-specification-guide.md). It
was written for a reader, and it says what to read, in what order, and
what not to read. In short:

- **Read each source first,** and write down what you would define.
- **Then read the Rocq file,** and note every difference.
- **Only then** read the reading notes and the guide's own questions.

| File | Lines | Source |
|---|---|---|
| `spec/format/Deflate.v` | 485 | RFC 1951, section 3: `references/rfc1951.txt` |
| `spec/format/ZlibStream.v` | 189 | RFC 1950, section 2: `references/rfc1950.txt` |
| `spec/api/Uncompress.v` | 152 | The manual: `upstream/zlib/zlib.h`, and `upstream/zlib/uncompr.c` |
| `spec/format/DeflateZlib.v` | 77 | zlib's code: `upstream/zlib/inflate.c` and `inftrees.c` |

**Do not read these before you have finished task 1:** the account in
plain words, the reading notes
(`docs/design/deflate-reading-notes.md`), the last section of the
guide, the record of earlier readings by models
(`deflate-specification-model-reading.md`), the history, and any proof.
Each would tell you what the author thinks, and the reading is worth
most where it does not know that.

### 2. Check the account in plain words against the Rocq text

Then read
[milestone-2-specification-account.md](milestone-2-specification-account.md)
beside the four files. The owner may take that account as their
reading of the specification. Report each place where it

- says something of a definition that the definition does not say;
- leaves out a condition that changes which bytes are a stream, or
  what a call may give back;
- says a thing was checked that you cannot confirm. The account says
  it compared the two tables and the order of the code-length code
  with the RFC by a script, and read six places of zlib's source and
  `uncompr.c`. Check those again yourself;
- ranks a risk too low, or leaves one out of
  "Where to look hardest".

## What would be most worth finding

- **A fifth place where zlib 1.4 and the RFC's reading differ.** The
  specification says there are four.
- **A stream the RFC allows and `deflate` refuses, or one it refuses
  and `deflate` takes,** in a place the reading notes do not name.
- **A promise of the manual that `uncompress_spec` does not make,** or
  one it makes that the manual does not, or that `uncompr.c` does not
  keep.
- **A call of `uncompress` for which `uncompr.c` gives a result the
  specification forbids.** Small rooms and sources cut short are the
  places to try.

Anything you can run helps. The guide's section "Try it" shows how to
ask the decoder a question, and any zlib you have can be asked the
same.

## How to report

As the guide says: where, what the source says, what the text says,
why it matters, and a kind. The kinds are wrong, weak, strong, silent
choice, and unclear. For task 2 add the kind **account**, for a place
where the account and the Rocq differ.

Say also what you compared and found right, in a line each. Do not
change any file. If this list or the guide is itself wrong or
misleading, that is a finding.
