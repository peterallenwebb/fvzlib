#!/usr/bin/env python3
"""Differential test: the decoders of the zlib stream against zlib.

This is the part of `make differential` that is about the zlib stream of
RFC 1950.  tools/check_differential.py builds zlib three ways and then
calls check() here, after the part that is about Deflate.

The fixed set of inputs is

  * every pair of header bytes, 65,536 of them, each with the same six
    bytes after it: a Deflate stream that stands for no data, and the
    checksum of no data;
  * the cases of tests/differential/zlib_cases.txt, written by hand;
  * streams that zlib makes, from the data of each vector of
    spec/format/DeflateVectors.v at each level from 0 to 9 with each of
    its five strategies, by compress2() for the default strategy and by
    deflate() for the others.  Many of them are the same bytes, and each
    different stream is in the set once: whole, and with three bytes
    after it.  A stream at one of the levels LEVELS with the default
    strategy is also cut short.  One of at most EVERY_BEGINNING bytes is
    cut at every byte, a longer one at each of its first three bytes, at
    every STEP bytes, and at each of its last eight;
  * CHANGED of those streams with small changes made to them by
    tools/nearly_valid.py, as tools/deflate_differential.py has them for
    Deflate.  Each expects what zlib answers: settle() below;
  * each case of tests/differential/deflate_cases.txt with the header
    120, 156 before it, and, if it is decoded, the checksum of the data
    after the bytes that are used;
  * those streams of tools/deflate_built.py that ask for it, with the
    header before and the checksum after.  One of them stands for more
    data than zlib's window holds.

Every input but the pairs of header bytes is given to

  * zlib's inflate() after inflateInit(), in each of the three builds:
    everything in one call; one byte of input and one byte of room for
    output at a time; and with the input and the room cut into pieces, in
    the ways that tools/deflate_differential.py draws at random for each
    input and in the ways a built stream names for itself;
  * zlib's uncompress2() and uncompress(), in each of the three builds;
  * the decoder of the RFCs' reading, `decode_zlib` of
    spec/format/ZlibDecode.v;
  * the decoder of zlib's reading, `decode_zlib_1_4` of
    spec/format/ZlibDecodeFacts.v.

Each of those two is run twice: as the OCaml program that Rocq extracts
from it, and by Rocq itself.  A pair of header bytes is given to all of
those but inflate() in pieces of other sizes than one byte.

What must hold, or the test fails:

  * the three builds of zlib print the same, and the build with the
    checkers reports nothing;
  * inflate() answers the same whether it is given everything at once, a
    byte at a time, or cut into pieces in any of those ways;
  * uncompress2() returns Z_OK, with the same data from the same number
    of bytes, exactly when inflate() decodes, and Z_DATA_ERROR otherwise.
    uncompress() returns the same, given room for exactly the data;
  * for every pair of header bytes, zlib and both decoders answer the
    same of three: decoded, invalid, or a dictionary is needed;
  * zlib and the decoder of the RFCs' reading answer what each case
    expects.  A case written by hand says what, and it is expected
    exactly.  A stream made by zlib is decoded to its data, with the
    bytes after it left alone, and every cut of it is answered
    incomplete.  A case of Deflate with the header before it is answered
    as that case expects of Deflate, known differences included;
  * the decoder of zlib's reading agrees with zlib on every input: on
    whether it is decoded, to what data and from how many bytes, and on
    whether a dictionary is needed, with what identifier.  Here no case
    is an exception.  Where zlib does not decode, the two must also agree
    on invalid or incomplete.  A case of Deflate may say that our
    decoders answer incomplete where zlib answers invalid, and then that
    is required.  A case that expects no stream, or names a difference,
    leaves it open.

How the two decoders are checked is as in tools/deflate_differential.py.
The extracted program prints what each answers, and this script requires
of those answers what is said above.  Then Rocq's kernel checks, by
running the Rocq decoders, that each answers exactly what the program
printed, and that each answers as zlib does for every header.

Then uncompress2() and uncompress() are called again, with a given amount
of room, and what they give back is compared with the specification of
spec/api/Uncompress.v.  The sources are the inputs above, without the
header pairs and without the beginnings of streams of more than
EVERY_BEGINNING bytes.  For a source that inflate() decodes to n bytes
the rooms are 0, 1, n/2, n-1, n, n+1 and BIG_ROOM.  For any other they
are 0, 1, 5 and BIG_ROOM.  What must hold, or the test fails:

  * the three builds print the same, and the build with the checkers
    reports nothing.  The destination is a block of memory of exactly the
    room, so the address checker sees a write past its end;
  * uncompress() returns what uncompress2() does, and leaves the same in
    *destLen and in every byte of the destination;
  * zlib never returns Z_MEM_ERROR, which the specification allows for
    any call;
  * every call meets the specification.  Rocq's kernel checks that, by
    running `check_against` of spec/api/UncompressFacts.v on what zlib
    gave back.  `uncompress2_check_iff` there proves that the function
    computes whether the relation holds.

What this does not test: inflateInit2() with a window smaller than 32K
or with a window of 0, where zlib treats the header otherwise; a preset
dictionary beyond the answer that one is needed; uncompress() with
arguments the specification leaves to Layer 3, such as a null pointer.
"""
import dataclasses
import os
import pathlib
import re
import sys
import time

import coverage_differential
import deflate_built
import deflate_differential as deflate
import nearly_valid
from deflate_differential import Failed, run

ROOT = pathlib.Path(__file__).resolve().parent.parent
TESTS = ROOT / "tests" / "differential"
CASES = TESTS / "zlib_cases.txt"
HARNESS = "zlib_cases"
CLASSES = ("decoded", "invalid", "incomplete", "dictionary")
WHO = ("model", "zlib")
HEADER = bytes([120, 156])          # before each case of Deflate
AFTER_HEADER = bytes([3, 0, 0, 0, 0, 1])    # after each pair of bytes
IDENTIFIER = 0x03000000             # the first four of them, as DICTID
LEVELS = (0, 1, 5, 6, 9)            # FLEVEL is 0, 0, 1, 2, 3
STRATEGIES = ("", "filtered", "huffman", "rle", "fixed")    # zlib's 0 to 4
CHANGED = 150       # streams with small changes made to them
EVERY_BEGINNING = 64
STEP = 128
AFTER = bytes([1, 2, 3])
GROUP = 100         # cases in one Rocq definition
BIG_ROOM = 1 << 16  # more than any data of the set
Z_OK = 0
Z_DATA_ERROR = -3
Z_MEM_ERROR = -4
Z_BUF_ERROR = -5
HEADER_MESSAGES = ("incorrect header check", "unknown compression method",
                   "invalid window size")
WRAPPER_MESSAGES = HEADER_MESSAGES + ("incorrect data check",)


@dataclasses.dataclass
class Case:
    name: str
    source: str             # hand, wrapped, stream, after, beginning,
                            # built
    input: bytes = b""
    kind: str = ""          # decoded, invalid, incomplete, dictionary,
                            # no-stream, difference
    data: bytes = b""       # for decoded and difference
    used: int = None        # for decoded, if not all of the input
    message: str = None     # for invalid
    id: int = None          # for dictionary
    difference: str = None  # for difference
    model: str = None       # for invalid: "incomplete" if that is what
                            # our decoders answer
    cuts: tuple = ()        # ways of cutting it that it names for itself
    made: str = ""          # for changed: the stream and the changes


@dataclasses.dataclass(frozen=True)
class Answer:
    kind: str
    used: int = None
    data: bytes = None
    why: str = None
    id: int = None

    def __str__(self):
        if self.kind == "decoded":
            return (f"decoded, {len(self.data)} bytes of data from "
                    f"{self.used} of input")
        if self.kind == "invalid":
            return f"invalid ({self.why})"
        if self.kind == "dictionary":
            return f"dictionary {self.id}"
        if self.kind == "returns":
            return f"returns {self.why}"
        return self.kind


def adler32(data):
    """The Adler-32 of RFC 1950.  Used only to make inputs: zlib and the
    decoders each check what it makes."""
    s1, s2 = 1, 0
    for byte in data:
        s1 = (s1 + byte) % 65521
        s2 = (s2 + s1) % 65521
    return s2 * 65536 + s1


def check_bytes(data):
    return adler32(data).to_bytes(4, "big")


# ---- the cases written by hand --------------------------------------------

def bytes_of(words, where):
    out = bytearray()
    for word in words:
        m = re.fullmatch(r"(\d+)(?:(\.\.|x)(\d+))?", word)
        if not m:
            raise Failed(f"{where}: cannot read {word}")
        first, how = int(m.group(1)), m.group(2)
        second = int(m.group(3)) if how else None
        if first > 255 or (how == ".." and not first <= second <= 255):
            raise Failed(f"{where}: {word} is not bytes")
        if how == "..":
            out += bytes(range(first, second + 1))
        else:
            out += bytes([first]) * (second if how else 1)
    return bytes(out)


def expectation(case, words, where):
    if case.kind:
        raise Failed(f"{where}: a second `expect`")
    if not words:
        raise Failed(f"{where}: `expect` what?")
    case.kind, rest = words[0], words[1:]
    if case.kind == "decoded" and not rest:
        pass
    elif (case.kind == "decoded" and len(rest) == 2 and rest[0] == "used"
          and rest[1].isdigit()):
        case.used = int(rest[1])
    elif case.kind == "invalid" and rest:
        case.message = " ".join(rest)
    elif case.kind == "incomplete" and not rest:
        pass
    elif case.kind == "dictionary" and len(rest) == 1 and rest[0].isdigit():
        case.id = int(rest[0])
    else:
        raise Failed(f"{where}: cannot read `expect {' '.join(words)}`")


def read_cases(text):
    """The cases of zlib_cases.txt."""
    cases, case = [], None

    def finish():
        if case is None:
            return
        if not case.kind:
            raise Failed(f"case {case.name}: needs an `expect`")
        if case.data and case.kind != "decoded":
            raise Failed(f"case {case.name}: data, and it is not decoded")
        cases.append(case)

    for number, line in enumerate(text.splitlines(), 1):
        where = f"{CASES.name}:{number}"
        words = line.split("#")[0].split()
        if not words:
            continue
        if not line[0].isspace():
            finish()
            case = None
            if (words[0] != "case" or len(words) != 2
                    or not re.fullmatch(r"\w+", words[1])):
                raise Failed(f"{where}: cannot read this line")
            case = Case(words[1], "hand")
        elif case is None:
            raise Failed(f"{where}: not in a case")
        elif words[0] == "expect":
            expectation(case, words[1:], where)
        elif words[0] == "bytes":
            case.input += bytes_of(words[1:], where)
        elif words[0] == "adler":
            case.input += check_bytes(bytes_of(words[1:], where))
        elif words[0] == "data":
            case.data += bytes_of(words[1:], where)
        else:
            raise Failed(f"{where}: cannot read this line")
    finish()
    return cases


# ---- the cases of Deflate, with a header ----------------------------------

def wrapped():
    """Each case of deflate_cases.txt as a zlib stream, and the known
    differences of that file."""
    differences, cases = deflate.read_cases(deflate.CASES.read_text())
    out = []
    for d in cases:
        case = Case(f"deflate_{d.name}", "wrapped", kind=d.kind)
        if d.kind == "decoded":
            count = deflate.used(d)
            case.input = (HEADER + d.input[:count] + check_bytes(d.data)
                          + d.input[count:])
            case.data, case.used = d.data, 2 + count + 4
        elif d.kind == "difference":
            case.difference = d.difference
            case.input = HEADER + d.input
            if d.data is not None:      # one of them decodes
                case.input += check_bytes(d.data)
                case.data = d.data
        else:
            case.input = HEADER + d.input
            case.message = d.message
            case.model = d.model
        out.append(case)
    return differences, out


def from_built():
    """The streams of deflate_built.py that ask for it, as zlib streams.
    The first piece of input a stream names is longer by the header."""
    cases = []
    for b in deflate_built.built():
        if b.wrap:
            cuts = tuple(([ins[0] + len(HEADER)] + list(ins[1:]), rooms)
                         for ins, rooms in b.cuts)
            cases.append(Case(b.name, "built",
                              HEADER + b.input + check_bytes(b.data),
                              "decoded", data=b.data, cuts=cuts))
    return cases


# ---- the streams zlib makes -----------------------------------------------

def requests():
    """(name, number, data) for each stream to ask zlib for: the data of
    each vector of DeflateVectors.v, once, at each level from 0 to 9 with
    each of zlib's five strategies.  The number is the level, and ten
    times the strategy more, as tests/differential/zlib_cases.c reads it.
    The levels of LEVELS with the default strategy come first.  They are
    the ones the set had before the others, and their names are as they
    were."""
    data_of = {}
    for name, data, _ in deflate.vectors():
        if data not in data_of.values():
            data_of[name] = data
    asked = [(f"{name}_level_{level}", level, data)
             for name, data in data_of.items() for level in LEVELS]
    for strategy, word in enumerate(STRATEGIES):
        for name, data in data_of.items():
            for level in range(10):
                if strategy or level not in LEVELS:
                    asked.append((f"{name}_level_{level}"
                                  + (f"_{word}" if word else ""),
                                  level + 10 * strategy, data))
    return asked


def cuts(length):
    if length <= EVERY_BEGINNING:
        return range(1, length)
    return sorted(set(range(1, 4)) | set(range(STEP, length, STEP))
                  | set(range(length - 8, length)))


def from_streams(made):
    """The cases from the streams zlib made: (name, data, stream)."""
    cases = []
    for name, data, stream in different(made):
        cases.append(Case(f"zlib_{name}", "stream", stream, "decoded",
                          data=data))
        cases.append(Case(f"zlib_{name}_and_3_more", "after", stream + AFTER,
                          "decoded", data=data, used=len(stream)))
        if not re.search(rf"_level_[{''.join(map(str, LEVELS))}]$", name):
            # A stream at one of the other levels, or with a strategy.
            # Its beginnings are left out: they would double the time
            # the test takes, and the beginnings of the streams at the
            # levels of LEVELS are already there.
            continue
        for count in cuts(len(stream)):
            cases.append(Case(f"zlib_{name}_first_{count}", "beginning",
                              stream[:count], "incomplete"))
    return cases


def different(made):
    """The streams zlib made, without those that have the bytes of an
    earlier one.  Many levels and strategies give the same stream for
    short data."""
    seen, kept = set(), []
    for name, data, stream in made:
        if stream not in seen:
            seen.add(stream)
            kept.append((name, data, stream))
    return kept


def from_changed(made):
    """The streams zlib made, with small changes: input that is nearly
    valid.  tools/nearly_valid.py makes the changes, the same ones every
    time.  What such a case expects is what zlib answers, and settle()
    says how."""
    seeds = [(f"zlib_{name}", stream) for name, _, stream in different(made)]
    return [Case(f"changed_{n}", "changed", data, "found", made=how)
            for n, (how, data) in enumerate(
                nearly_valid.fixed("zlib stream", CHANGED, seeds))]


def settle(case, zlib):
    """A changed stream expects what zlib answers for it.  If zlib decodes
    it, or asks for a dictionary, it becomes a case that expects exactly
    that of our decoders.  If zlib does neither, it becomes a case that
    expects no stream: our decoders may not decode it, and which of
    invalid and incomplete each answers is left open."""
    if case.kind != "found":
        return
    if zlib.kind == "decoded":
        case.kind, case.data, case.used = "decoded", zlib.data, zlib.used
    elif zlib.kind == "dictionary":
        case.kind, case.id = "dictionary", zlib.id
    elif zlib.kind in ("invalid", "incomplete"):
        case.kind = "no-stream"
    else:
        raise Failed(f"case {case.name}: zlib answers {zlib}")


def made_of(asked, rows):
    """(name, data, stream) for each stream asked for, from the rows that
    the harness printed."""
    made = []
    for (name, level, data), row in zip(asked, rows):
        if len(row) != 2:
            raise Failed(f"{name}: {HARNESS} did not print a stream")
        made.append((name, data, bytes.fromhex(row[1])))
    return made


def fixed_set(made):
    """The differences and the cases, given the streams that compress2
    made."""
    differences, from_deflate = wrapped()
    cases = (read_cases(CASES.read_text()) + from_streams(made)
             + from_deflate + from_built() + from_changed(made))
    names = [c.name for c in cases]
    if len(set(names)) != len(names):
        raise Failed("two cases of the zlib stream have the same name")
    return differences, cases


# ---- what a case requires -------------------------------------------------

def allowed(case, differences):
    """For zlib and for the decoder of the RFCs' reading, the answers the
    case allows."""
    if case.kind in ("decoded", "incomplete", "dictionary"):
        return {who: {case.kind} for who in WHO}
    if case.kind == "no-stream":
        return {who: {"invalid", "incomplete"} for who in WHO}
    if case.kind == "invalid":
        return {"model": {case.model or "invalid"}, "zlib": {"invalid"}}
    return {who: {differences[case.difference][who]} for who in WHO}


def used(case):
    return len(case.input) if case.used is None else case.used


def judge(case, answer, may):
    """Fail unless zlib's answer is one the case allows."""
    if answer.kind not in may:
        raise Failed(f"case {case.name}: zlib answers {answer}, and the "
                     f"case expects {' or '.join(sorted(may))}")
    if answer.kind == "decoded" and (answer.data != case.data
                                     or answer.used != used(case)):
        raise Failed(f"case {case.name}: zlib answers {answer}, and the "
                     f"case expects {len(case.data)} bytes of data from "
                     f"{used(case)} of input"
                     + ("" if answer.data == case.data
                        else ", or the data differs"))
    if answer.kind == "dictionary" and answer.id != case.id:
        raise Failed(f"case {case.name}: zlib asks for the dictionary "
                     f"{answer.id}, and the case expects {case.id}")
    if case.kind == "invalid" and answer.why != case.message:
        raise Failed(f"case {case.name}: zlib's message is "
                     f"\"{answer.why}\", and the case expects "
                     f"\"{case.message}\"")


def judge_self_test(cases, zlib, may):
    """The comparison of zlib's answer with a case can fail: other data,
    another count of bytes used, another answer, another message, another
    identifier."""
    def caught(at, answer):
        try:
            judge(cases[at], answer, may[at]["zlib"])
        except Failed:
            return True
        return False

    decoded = next(i for i, c in enumerate(cases)
                   if c.kind == "decoded" and c.data)
    invalid = next(i for i, c in enumerate(cases) if c.kind == "invalid")
    asks = next(i for i, c in enumerate(cases) if c.kind == "dictionary")
    good = zlib[decoded]
    trials = [
        (decoded, dataclasses.replace(
            good, data=good.data[:-1] + bytes([good.data[-1] ^ 1]))),
        (decoded, dataclasses.replace(good, data=good.data[:-1])),
        (decoded, dataclasses.replace(good, used=good.used + 1)),
        (decoded, Answer("incomplete")),
        (decoded, Answer("invalid", why="incorrect data check")),
        (decoded, Answer("dictionary", id=1)),
        (invalid, dataclasses.replace(zlib[invalid], why="another message")),
        (invalid, Answer("incomplete")),
        (invalid, Answer("decoded", used=0, data=b"")),
        (asks, Answer("dictionary", id=zlib[asks].id + 1)),
        (asks, Answer("invalid", why="incorrect header check")),
    ]
    for at, answer in trials:
        if caught(at, zlib[at]) or not caught(at, answer):
            raise Failed(f"self-test: for case {cases[at].name}, the "
                         f"answer {answer} in place of zlib's was not "
                         f"caught")
    return len(trials)


def judge_model(case, answer, may):
    """Fail unless the answer of the extracted decoder of the RFCs'
    reading is one the case allows."""
    if answer.kind not in may:
        raise Failed(f"case {case.name}: the model answers {answer}, and "
                     f"the case expects {' or '.join(sorted(may))}")
    if answer.kind == "decoded" and (answer.data != case.data
                                     or answer.used != used(case)):
        raise Failed(f"case {case.name}: the model answers {answer}, and "
                     f"the case expects {len(case.data)} bytes of data "
                     f"from {used(case)} of input"
                     + ("" if answer.data == case.data
                        else ", or the data differs"))
    if answer.kind == "dictionary" and answer.id != case.id:
        raise Failed(f"case {case.name}: the model asks for the "
                     f"dictionary {answer.id}, and the case expects "
                     f"{case.id}")


def agree(case, answer, zlib):
    """Fail unless the extracted decoder of zlib's reading and zlib
    agree: on whether the input is decoded, to what data and from how many
    bytes, on whether a dictionary is needed and which, and on invalid or
    incomplete.  There are two exceptions.  A case of Deflate may say that
    our decoders answer incomplete where zlib answers invalid, and then
    that is required.  And a case that expects no stream, or names a
    difference, leaves open which of the two it is."""
    want = case.model if case.kind == "invalid" and case.model else zlib.kind
    same = answer.kind == want
    if answer.kind == "decoded":
        same = same and (answer.data, answer.used) == (zlib.data, zlib.used)
    elif answer.kind == "dictionary":
        same = same and answer.id == zlib.id
    elif case.kind in ("no-stream", "difference"):
        same = zlib.kind in ("invalid", "incomplete")
    if not same:
        raise Failed(f"case {case.name}: zlib answers {zlib}, and the "
                     f"decoder of zlib's reading answers {answer}")


def tie_self_test(cases, model, of_zlib, zlib, may):
    """The comparisons of the extracted decoders' answers can fail."""
    def caught(check, *arguments):
        try:
            check(*arguments)
        except Failed:
            return True
        return False

    decoded = next(i for i, c in enumerate(cases)
                   if c.kind == "decoded" and c.data)
    stops = next(i for i, c in enumerate(cases) if c.kind == "incomplete")
    asks = next(i for i, c in enumerate(cases) if c.kind == "dictionary")
    bad = next(i for i, c in enumerate(cases)
               if c.kind == "invalid" and c.source == "wrapped"
               and not c.model)
    late = next(i for i, c in enumerate(cases) if c.model)
    good, other = model[decoded], dataclasses.replace
    make = type(good)
    trials = [
        (judge_model, decoded, other(good, data=good.data[:-1])),
        (judge_model, decoded, other(good, used=good.used + 1)),
        (judge_model, decoded, make("incomplete")),
        (judge_model, stops, make("invalid")),
        (judge_model, stops, good),
        (judge_model, asks, other(model[asks], id=model[asks].id + 1)),
        (judge_model, asks, make("invalid")),
        (agree, decoded, other(of_zlib[decoded], data=good.data[:-1])),
        (agree, decoded, other(of_zlib[decoded], used=good.used + 1)),
        (agree, decoded, make("invalid")),
        (agree, stops, make("invalid")),
        (agree, stops, good),
        (agree, asks, other(of_zlib[asks], id=of_zlib[asks].id + 1)),
        (agree, late, good),
        (agree, late, make("dictionary", id=1)),
        (agree, late, make("invalid")),
        (judge_model, late, make("invalid")),
        (agree, bad, make("incomplete")),
        (judge_model, bad, make("incomplete")),
    ]
    against = lambda check, i: (may[i]["model"] if check is judge_model
                                else zlib[i])
    for check, i, answer in trials:
        if not caught(check, cases[i], answer, against(check, i)):
            raise Failed(f"self-test: for case {cases[i].name}, the answer "
                         f"{answer} of an extracted decoder was not caught")
    for i in (decoded, stops, asks, bad, late):
        if (caught(judge_model, cases[i], model[i], may[i]["model"])
                or caught(agree, cases[i], of_zlib[i], zlib[i])):
            raise Failed("self-test: a right answer was caught")
    return len(trials)


# ---- zlib -----------------------------------------------------------------

def build(where, name, cflags):
    env = dict(os.environ)
    flags = (cflags or "-O2").split()
    built = run(["cc", *flags, "-Wall", "-Wextra", "-I", ".",
                 str(TESTS / f"{HARNESS}.c"), "libz.a", "-o", HARNESS],
                where, env)
    if built.returncode != 0 or built.stderr:
        raise Failed(f"{name}: compiling {HARNESS}.c failed\n"
                     f"{built.stderr[-4000:]}")


def ask(where, name, lines, *arguments):
    """Give the harness in `where` the lines, and return what it
    printed."""
    env = dict(os.environ)
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=0"
    env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
    out = run([f"./{HARNESS}", *arguments], where, env, lines)
    if out.returncode != 0 or out.stderr:
        raise Failed(f"{name}: {HARNESS} exited with status "
                     f"{out.returncode}\n{out.stderr[-4000:]}")
    return out.stdout


def ask_all(work, variants, lines, what, *arguments):
    """Ask each build, require the same of each, and return the rows."""
    coverage_differential.record(work, HARNESS, list(arguments), lines)
    outputs = {}
    for name, _, _ in variants:
        outputs[name] = ask(work / name, name, lines, *arguments)
        (work / f"zlib-{what}-{name}.txt").write_text(outputs[name])
    first = variants[0][0]
    for name in outputs:
        if outputs[name] != outputs[first]:
            raise Failed(f"the {name} build and the {first} build answer "
                         f"differently; compare build/differential/"
                         f"zlib-{what}-{name}.txt and zlib-{what}-"
                         f"{first}.txt")
    rows = [line.split() for line in outputs[first].splitlines()]
    names = [line.split()[0] for line in lines.splitlines()]
    if [r[0] for r in rows] != names:
        raise Failed(f"{HARNESS} did not print one line for each input")
    return rows


def answer_of(word, where):
    parts = word.split(":")
    if parts[0] == "decoded" and len(parts) == 3:
        return Answer("decoded", used=int(parts[1]),
                      data=b"" if parts[2] == "-" else bytes.fromhex(parts[2]))
    if parts[0] == "invalid" and len(parts) == 2:
        return Answer("invalid", why=parts[1].replace("_", " "))
    if parts[0] == "dictionary" and len(parts) == 2:
        return Answer("dictionary", id=int(parts[1]))
    if parts[0] == "returns" and len(parts) == 2:
        return Answer("returns", why=parts[1])
    if word in ("incomplete", "huge"):
        return Answer(word)
    raise Failed(f"{where}: cannot read the answer {word[:60]}")


def one_answer(row):
    """zlib's answer for a row of the harness, after requiring that its
    three answers are one."""
    name = row[0]
    if len(row) != 4:
        raise Failed(f"{name}: {HARNESS} did not print three answers")
    whole, pieces, by_uncompress = (answer_of(w, name) for w in row[1:])
    if whole != pieces:
        raise Failed(f"case {name}: inflate answers {whole} given "
                     f"everything at once, and {pieces} given a byte at a "
                     f"time")
    expected = (whole if whole.kind == "decoded"
                else Answer("returns", why=str(Z_DATA_ERROR)))
    if by_uncompress != expected:
        raise Failed(f"case {name}: inflate answers {whole}, and "
                     f"uncompress {by_uncompress}")
    if whole.kind not in CLASSES:
        raise Failed(f"case {name}: zlib answers {whole}")
    return whole


def one_answer_self_test():
    """The comparison of the three answers of the harness can fail."""
    good = ["x", "decoded:9:61", "decoded:9:61", "decoded:9:61"]
    bad = ["x", "incomplete", "incomplete", f"returns:{Z_DATA_ERROR}"]
    trials = [
        [good[0], good[1], "decoded:8:61", good[3]],
        [good[0], good[1], good[2], "decoded:9:62"],
        [good[0], good[1], good[2], f"returns:{Z_DATA_ERROR}"],
        [bad[0], bad[1], "invalid:incorrect_data_check", bad[3]],
        [bad[0], bad[1], bad[2], "returns:-5"],
        [bad[0], bad[1], bad[2], "decoded:0:-"],
        ["x", "huge", "huge", f"returns:{Z_DATA_ERROR}"],
    ]
    one_answer(good)
    one_answer(bad)
    for row in trials:
        try:
            one_answer(row)
        except Failed:
            continue
        raise Failed(f"self-test: the answers {' '.join(row[1:])} were "
                     f"taken for one")
    return len(trials)


def extracted_digit(answer):
    """The digit of ZlibHarness.v for an extracted decoder's answer to a
    pair of header bytes."""
    if (answer.kind, answer.used, answer.data) == ("decoded", 8, b""):
        return "0"
    if answer.kind == "invalid":
        return "1"
    if (answer.kind, answer.id) == ("dictionary", IDENTIFIER):
        return "3"
    return "4"


def header_digit(name, answer):
    """The digit of ZlibHarness.v for zlib's answer to a pair of header
    bytes."""
    if answer == Answer("decoded", used=8, data=b""):
        return "0"
    if answer.kind == "invalid" and answer.why in HEADER_MESSAGES:
        return "1"
    if answer == Answer("dictionary", id=IDENTIFIER):
        return "3"
    raise Failed(f"{name}: zlib answers {answer}, which is none of the "
                 f"three answers there are for a header")


# ---- the model ------------------------------------------------------------

PREAMBLE = """(* Generated by tools/zlib_differential.py.  Do not edit. *)
From Stdlib Require Import ZArith List PrimString.
From fvzlib.format Require Import ZlibDecode ZlibDecodeFacts.
From fvzlib.tests.differential Require Import ZlibHarness.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
"""


def case_list(terms, zlib_terms, table=None):
    """The two lists of ZlibHarness.v, and the table if one is given."""
    out = [PREAMBLE]
    for name, items in (("cases", terms), ("zlib_cases", zlib_terms)):
        groups = [items[i:i + GROUP] for i in range(0, len(items), GROUP)]
        for n, group in enumerate(groups):
            out.append(f"Definition {name}_{n} : list case := [\n  "
                       + ";\n  ".join(group) + "\n].\n")
        out.append(f"Definition {name} : list case :=\n  "
                   + " ++ ".join([f"{name}_{n}" for n in range(len(groups))]
                                 + ["[]"]) + ".\n")
    if table is not None:
        out.append(f'Definition table : string :=\n  "{table}".\n')
    return "\n".join(out)


AGREE = """
Example count : Z.of_nat (List.length cases) = {count}.
Proof. vm_compute. reflexivity. Qed.

(* The decoders are run on every case when the kernel checks these at
   Qed. *)
Example all_agree : failures cases = [].
Proof. vm_cast_no_check (eq_refl (@nil Z)). Qed.

Example zlib_reading_agrees :
  failures_with decode_zlib_1_4 zlib_cases = [].
Proof. vm_cast_no_check (eq_refl (@nil Z)). Qed.
"""

HEADERS_AGREE = """
Example headers_agree : header_failures decode_zlib table = [].
Proof. vm_cast_no_check (eq_refl (@nil Z)). Qed.
"""

ZLIB_HEADERS_AGREE = """
Example zlib_reading_headers_agree :
  header_failures decode_zlib_1_4 table = [].
Proof. vm_cast_no_check (eq_refl (@nil Z)). Qed.
"""

PRINT = """
Set Printing Depth 10000000.
Set Printing Width 100.
"""


def model(rocq, flags, terms, zlib_terms, table):
    """Have the kernel run both decoders on every case and on every
    header, and check that each answers exactly what its term says and
    what the table has.  Returned: the cases that fail for each decoder,
    and the pairs of header bytes that do."""
    def compile_file(name):
        return run(["rocq", "compile", *flags, f"{name}.v"], rocq)

    (rocq / "ZlibCases.v").write_text(case_list(terms, zlib_terms, table))
    result = compile_file("ZlibCases")
    if result.returncode != 0:
        raise Failed("the cases of the zlib stream do not compile\n"
                     + result.stderr[-4000:])
    require = ("From fvzlib.tests.differential Require Import "
               "ZlibCases.\n")
    (rocq / "ZlibAgree.v").write_text(
        PREAMBLE + require + AGREE.format(count=len(terms))
        + HEADERS_AGREE + ZLIB_HEADERS_AGREE)
    if compile_file("ZlibAgree").returncode != 0:
        (rocq / "ZlibFailures.v").write_text(
            PREAMBLE + require + PRINT
            + "Eval vm_compute in failures cases.\n"
            + "Eval vm_compute in failures_with decode_zlib_1_4 "
              "zlib_cases.\n"
            + "Eval vm_compute in header_failures decode_zlib table.\n"
            + "Eval vm_compute in header_failures decode_zlib_1_4 table.\n")
        found = deflate.numbers(compile_file("ZlibFailures"),
                                "finding the cases that fail", 4)
        if not any(found):
            raise Failed("the kernel refuses the cases of the zlib "
                         "stream, and no case is found to fail")
        return found
    return [[], [], [], []]


def self_test(rocq, flags, cases, terms):
    """The kernel's check can fail: for one case of each kind of
    requirement, a requirement the decoder does not meet is caught."""
    def compiles(name, term):
        (rocq / f"{name}.v").write_text(
            case_list([term], []) + AGREE.format(count=1))
        return run(["rocq", "compile", *flags, f"{name}.v"],
                   rocq).returncode == 0

    wrong = {"Stops": "Rejects", "Rejects": "Stops"}
    tried = []
    for form in ("Decodes", "Asks", "Stops", "Rejects"):
        at = next((i for i, t in enumerate(terms)
                   if t.split(", ", 1)[1].startswith(form)), None)
        if at is None:
            raise Failed(f"self-test: no case requires {form}")
        source, requirement = terms[at][1:-1].split(", ", 1)
        if form in ("Decodes", "Asks"):
            altered = re.sub(r"\d+$", lambda m: str(int(m.group()) + 1),
                             requirement)
        else:
            altered = wrong[form]
        if not compiles("ZlibOne", f"({source}, {requirement})"):
            raise Failed(f"self-test: case {cases[at].name} alone does "
                         f"not compile")
        if compiles("ZlibAltered", f"({source}, {altered})"):
            raise Failed(f"self-test: case {cases[at].name} with the "
                         f"requirement changed from {form} was not caught")
        tried.append(form)
    return tried


def zlib_self_test(rocq, flags, cases, terms, zlib_terms):
    """The check of zlib's reading can fail: an answer other than zlib's
    is caught, for an input zlib decodes and for one it does not."""
    def compiles(name, zlib_term):
        (rocq / f"{name}.v").write_text(
            case_list([terms[0]], [zlib_term]) + AGREE.format(count=1))
        return run(["rocq", "compile", *flags, f"{name}.v"],
                   rocq).returncode == 0

    for decoded in (True, False):
        at = next(i for i, t in enumerate(zlib_terms)
                  if t.split(", ", 1)[1].startswith("Decodes") == decoded)
        source, answer = zlib_terms[at][1:-1].split(", ", 1)
        other = "Fails" if decoded else 'Decodes "" 0'
        if not compiles("ZlibOne", f"({source}, {answer})"):
            raise Failed(f"self-test: zlib's answer for {cases[at].name} "
                         f"alone does not compile")
        if compiles("ZlibAltered", f"({source}, {other})"):
            raise Failed(f"self-test: for {cases[at].name}, an answer "
                         f"other than zlib's was not caught")


def header_self_test(rocq, flags, table):
    """The check of the headers can fail: for one pair of each answer, a
    table with another answer there is caught, by each decoder."""
    def compiles(name, changed, statement):
        (rocq / f"{name}.v").write_text(
            case_list([], [], changed) + statement)
        return run(["rocq", "compile", *flags, f"{name}.v"],
                   rocq).returncode == 0

    other = {"0": "1", "1": "0", "3": "0"}
    tried = 0
    for statement in (HEADERS_AGREE, ZLIB_HEADERS_AGREE):
        if not compiles("ZlibOne", table, statement):
            raise Failed("self-test: the table of headers alone does not "
                         "compile")
        for digit in other:
            at = table.index(digit)
            changed = table[:at] + other[digit] + table[at + 1:]
            if compiles("ZlibAltered", changed, statement):
                raise Failed(f"self-test: another answer for the header "
                             f"{at // 256}, {at % 256} was not caught")
            tried += 1
    return tried


# ---- uncompress with a given room -----------------------------------------

CALLS_PREAMBLE = """(* Generated by tools/zlib_differential.py.  Do not edit. *)
From Stdlib Require Import ZArith List PrimString.
From fvzlib.tests.differential Require Import UncompressHarness.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
"""

ALL_MEET = """
Example count : calls_count calls = {count}.
Proof. vm_compute. reflexivity. Qed.

(* The check is run on every call when the kernel checks this at Qed. *)
Example all_meet : failures calls = [].
Proof. vm_cast_no_check (eq_refl (@nil Z)). Qed.
"""


@dataclasses.dataclass(frozen=True)
class Call:
    room: int
    result: int
    dest_len: int
    source_len: int
    shown: bytes        # of the destination: see zlib_cases.c

    def term(self):
        result = f"({self.result})" if self.result < 0 else str(self.result)
        return (f'({self.room}, {result}, "{self.shown.hex()}", '
                f"{self.dest_len}, {self.source_len})")


def rooms_for(answer):
    if answer.kind == "decoded":
        n = len(answer.data)
        if n + 1 >= BIG_ROOM:
            raise Failed("BIG_ROOM is not more than the data of the set")
        return sorted({0, 1, n // 2, max(n - 1, 0), n, n + 1, BIG_ROOM})
    return [0, 1, 5, BIG_ROOM]


def calls_file(sources):
    """The list of UncompressHarness.v: (source, calls) for each source."""
    out = [CALLS_PREAMBLE]
    items = [f'("{source.hex()}",\n   ['
             + ";\n    ".join(call.term() for call in calls) + "])"
             for source, calls in sources]
    groups = [items[i:i + GROUP] for i in range(0, len(items), GROUP)]
    for n, group in enumerate(groups):
        out.append(f"Definition calls_{n} : list calls_on := [\n  "
                   + ";\n  ".join(group) + "\n].\n")
    out.append("Definition calls : list calls_on :=\n  "
               + " ++ ".join([f"calls_{n}" for n in range(len(groups))]
                             + ["[]"]) + ".\n")
    return "\n".join(out)


def calls_self_test(rocq, flags, sources, zlib_of):
    """The check of the calls can fail: something else than zlib gave
    back is caught, in each thing the specification speaks of."""
    def compiles(name, source, call):
        (rocq / f"{name}.v").write_text(
            calls_file([(source, [call])]) + ALL_MEET.format(count=1))
        return run(["rocq", "compile", *flags, f"{name}.v"],
                   rocq).returncode == 0

    def find(wanted):
        for source, calls in sources:
            for call in calls:
                if wanted(zlib_of[source], call):
                    return source, call
        raise Failed("self-test: the calls have none of some kind")

    fits = find(lambda a, c: c.result == Z_OK and c.dest_len > 0)
    short = find(lambda a, c: (a.kind == "decoded" and c.room > 0
                               and c.result == Z_BUF_ERROR))
    bad = find(lambda a, c: a.kind != "decoded")
    flip = lambda data: data[:-1] + bytes([data[-1] ^ 1])
    replace = dataclasses.replace
    trials = [
        (fits, replace(fits[1], shown=flip(fits[1].shown))),
        (fits, replace(fits[1], dest_len=fits[1].dest_len - 1)),
        (fits, replace(fits[1], source_len=fits[1].source_len + 1)),
        (fits, replace(fits[1], result=Z_BUF_ERROR)),
        (fits, replace(fits[1], result=Z_DATA_ERROR)),
        (short, replace(short[1], shown=flip(short[1].shown))),
        (short, replace(short[1], result=Z_OK)),
        (short, replace(short[1], result=Z_DATA_ERROR)),
        (bad, replace(bad[1], result=Z_OK)),
        (bad, replace(bad[1], result=1)),
    ]
    for (source, call), altered in trials:
        if not compiles("UncompressOne", source, call):
            raise Failed("self-test: a call of zlib alone does not compile")
        if compiles("UncompressAltered", source, altered):
            raise Failed(f"self-test: {altered.term()[:80]} in place of "
                         f"what zlib gave back was not caught")
    return len(trials)


def with_room(work, variants, rocq, flags, cases, zlib, lengths, report):
    """Call uncompress2 and uncompress on the cases with several amounts
    of room, and have the kernel check each call against the
    specification.  `lengths` is the length of each stream zlib made."""
    began = time.time()
    chosen = [(case, answer) for case, answer in zip(cases, zlib)
              if case.source != "beginning"
              or lengths[case.name.rsplit("_first_", 1)[0]]
              <= EVERY_BEGINNING]
    asked, zlib_of = [], {}
    for case, answer in chosen:
        if zlib_of.setdefault(case.input, answer) != answer:
            raise Failed(f"case {case.name}: another case has the same "
                         f"bytes and another answer")
        for room in rooms_for(answer):
            asked.append((case, room))
    rows = ask_all(work, variants,
                   "".join(f"{case.name}@{room} {room} "
                           f"{case.input.hex() or '-'}\n"
                           for case, room in asked), "rooms", "room")
    by_source = {}
    for (case, room), row in zip(asked, rows):
        if len(row) != 5:
            raise Failed(f"{row[0]}: {HARNESS} did not print a call")
        call = Call(room, int(row[1]), int(row[2]), int(row[3]),
                    b"" if row[4] == "-" else bytes.fromhex(row[4]))
        if call.result == Z_MEM_ERROR:
            raise Failed(f"{row[0]}: zlib returned Z_MEM_ERROR.  The "
                         f"specification allows that for any call, so "
                         f"this run shows nothing")
        if call.result not in (Z_OK, Z_DATA_ERROR, Z_BUF_ERROR):
            raise Failed(f"{row[0]}: zlib returned {call.result}")
        calls = by_source.setdefault(case.input, [])
        if call not in calls:
            calls.append(call)
    sources = list(by_source.items())
    count = sum(len(calls) for _, calls in sources)

    # ---- the specification ----
    (rocq / "UncompressHarness.v").write_text(
        (TESTS / "UncompressHarness.v").read_text())
    built = run(["rocq", "compile", *flags, "UncompressHarness.v"], rocq)
    if built.returncode != 0:
        raise Failed("compiling UncompressHarness.v failed\n"
                     + built.stderr[-4000:])
    started = time.time()
    (rocq / "UncompressCalls.v").write_text(calls_file(sources))
    result = run(["rocq", "compile", *flags, "UncompressCalls.v"], rocq)
    if result.returncode != 0:
        raise Failed("the calls of uncompress do not compile\n"
                     + result.stderr[-4000:])
    require = ("From fvzlib.tests.differential Require Import "
               "UncompressCalls.\n")
    (rocq / "UncompressMeet.v").write_text(
        CALLS_PREAMBLE + require + ALL_MEET.format(count=count))
    if run(["rocq", "compile", *flags, "UncompressMeet.v"],
           rocq).returncode != 0:
        (rocq / "UncompressFailures.v").write_text(
            CALLS_PREAMBLE + require + PRINT
            + "Eval vm_compute in failures calls.\n")
        failing, = deflate.numbers(
            run(["rocq", "compile", *flags, "UncompressFailures.v"], rocq),
            "finding the calls that fail", 1)
        if not failing:
            raise Failed("the kernel refuses the calls of uncompress, and "
                         "no call is found to fail")
        names = {}
        for case, _ in chosen:
            names.setdefault(case.input, case.name)
        raise Failed("what uncompress gave back does not meet the "
                     "specification, for some room, on: "
                     + ", ".join(names[sources[i][0]] for i in failing[:40]))
    seconds = round(time.time() - started)

    # ---- the report ----
    kinds = {"fits": 0, "short": 0, "bad_data": 0, "bad_buf": 0}
    full = big_buf = 0
    for source, calls in sources:
        answer = zlib_of[source]
        for call in calls:
            if call.result == Z_BUF_ERROR:
                full += call.dest_len == call.room
            if answer.kind == "decoded":
                kinds["fits" if call.result == Z_OK else "short"] += 1
            elif call.result == Z_DATA_ERROR:
                kinds["bad_data"] += 1
            else:
                kinds["bad_buf"] += 1
                big_buf += call.room == BIG_ROOM
    buf = kinds["short"] + kinds["bad_buf"]
    report.append(
        f"uncompress with a given room: {count} calls of uncompress2 and "
        f"of uncompress, on {len(sources)} sources")
    report.append(
        "  zlib: the three builds give back the same, the checked build "
        "reports nothing, uncompress gives back what uncompress2 does, "
        "and Z_MEM_ERROR is never returned")
    report.append(
        f"  specification: Rocq's kernel checked that every call meets "
        f"uncompress2_spec ({seconds} seconds)")
    report.append(
        f"  a source that begins with a stream: {kinds['fits']} calls "
        f"with room return Z_OK, and {kinds['short']} without return "
        f"Z_BUF_ERROR")
    report.append(
        f"  a source that begins with no stream: {kinds['bad_data']} "
        f"calls return Z_DATA_ERROR and {kinds['bad_buf']} return "
        f"Z_BUF_ERROR")
    report.append(
        f"  seen, and not required: *destLen is the room on return in "
        f"{full} of the {buf} calls that return Z_BUF_ERROR, and "
        f"{big_buf} of the calls with room for {BIG_ROOM} bytes return "
        f"Z_BUF_ERROR")
    report.append(
        f"  self-test: something other than what zlib gave back is "
        f"caught, in {calls_self_test(rocq, flags, sources, zlib_of)} ways")
    report.append(f"  time: {round(time.time() - began)} seconds")


# ---- the check ------------------------------------------------------------

def check(work, variants, rocq, flags, report, decoders):
    """Run the fixed set.  `work` has a built copy of zlib for each of
    `variants`, `rocq` is a directory to compile generated files in, and
    `decoders` is the extracted program, of tools/extracted.py."""
    began = time.time()
    for name, _, cflags in variants:
        build(work / name, name, cflags)

    # ---- the streams zlib makes ----
    asked = requests()
    rows = ask_all(work, variants,
                   "".join(f"{name} {level} {data.hex() or '-'}\n"
                           for name, level, data in asked),
                   "streams", "make")
    made = made_of(asked, rows)

    # ---- the fixed set ----
    differences, cases = fixed_set(made)

    # ---- zlib on the cases ----
    rows = ask_all(work, variants,
                   "".join(f"{c.name} {c.input.hex() or '-'}\n"
                           for c in cases), "cases")
    pieces_lines, pieces_asked = deflate.cut_lines(cases)
    cut_rows = ask_all(work, variants, pieces_lines, "cut", "cut")
    whole_of = {row[0]: one_answer(row) for row in rows}
    for row, (case, ins, rooms) in zip(cut_rows, pieces_asked):
        if len(row) != 2:
            raise Failed(f"{row[0]}: {HARNESS} did not print one answer")
        deflate.same_cut(case, whole_of[case.name],
                         answer_of(row[1], row[0]), ins, rooms)
    extracted = decoders.ask("zlib", [(c.name, c.input) for c in cases])
    took = decoders.took
    zlib, terms, zlib_terms, may = [], [], [], []
    model_answers, of_zlib = [], []
    for case, row, (by_model, by_zlib_reading) in zip(cases, rows, extracted):
        answer = one_answer(row)
        settle(case, answer)
        allow = allowed(case, differences)
        judge(case, answer, allow["zlib"])
        judge_model(case, by_model, allow["model"])
        agree(case, by_zlib_reading, answer)
        zlib.append(answer)
        may.append(allow)
        model_answers.append(by_model)
        of_zlib.append(by_zlib_reading)
        terms.append(f'("{case.input.hex()}", {by_model.term()})')
        zlib_terms.append(
            f'("{case.input.hex()}", {by_zlib_reading.term()})')

    # ---- zlib on every header ----
    pairs = [(cmf, flg) for cmf in range(256) for flg in range(256)]
    rows = ask_all(work, variants,
                   "".join(f"header_{cmf:02x}{flg:02x} "
                           f"{(bytes([cmf, flg]) + AFTER_HEADER).hex()}\n"
                           for cmf, flg in pairs), "headers")
    header_answers = [one_answer(row) for row in rows]
    table = "".join(header_digit(row[0], answer)
                    for row, answer in zip(rows, header_answers))
    extracted = decoders.ask(
        "zlib", [(f"header_{cmf:02x}{flg:02x}",
                  bytes([cmf, flg]) + AFTER_HEADER) for cmf, flg in pairs])
    headers_took = decoders.took
    for row, digit, both in zip(rows, table, extracted):
        for who, answer in zip(("the RFCs'", "zlib's"), both):
            if extracted_digit(answer) != digit:
                raise Failed(f"{row[0]}: zlib and the extracted decoder of "
                             f"{who} reading answer differently: the "
                             f"decoder answers {answer}")

    # ---- the model ----
    (rocq / "ZlibHarness.v").write_text(
        (TESTS / "ZlibHarness.v").read_text())
    built = run(["rocq", "compile", *flags, "ZlibHarness.v"], rocq)
    if built.returncode != 0:
        raise Failed("compiling ZlibHarness.v failed\n"
                     + built.stderr[-4000:])
    started = time.time()
    (failing, zlib_failing, headers_failing,
     zlib_headers_failing) = model(rocq, flags, terms, zlib_terms, table)
    answers = [a.kind for a in model_answers]
    (work / "zlib.txt").write_text("".join(
        f"{c.name}  model: {a}  zlib: {z}\n"
        for c, a, z in zip(cases, answers, zlib)))
    if failing:
        raise Failed("the decoder of the RFCs' reading, as Rocq runs it, "
                     "does not answer these cases of the zlib stream as "
                     "the program extracted from it does: "
                     + ", ".join(cases[i].name for i in failing))
    if zlib_failing:
        raise Failed("the decoder of zlib's reading, as Rocq runs it, does "
                     "not answer these cases of the zlib stream as the "
                     "program extracted from it does: "
                     + ", ".join(cases[i].name for i in zlib_failing))
    for who, pairs_failing in (("the RFCs'", headers_failing),
                               ("zlib's", zlib_headers_failing)):
        if pairs_failing:
            raise Failed(f"zlib and the decoder of {who} reading answer "
                         f"differently for these pairs of header bytes: "
                         + ", ".join(f"{p // 256} {p % 256}"
                                     for p in pairs_failing[:40]))
    seconds = round(time.time() - started)

    # ---- the report ----
    sources = {}
    for case in cases:
        sources[case.source] = sources.get(case.source, 0) + 1
    report.append(
        f"zlib stream cases: {len(cases)} inputs, "
        f"{sum(len(c.input) for c in cases)} bytes: {sources['hand']} made "
        f"by hand, {sources['stream']} streams made by zlib, the same "
        f"{sources['after']} with {len(AFTER)} bytes after, "
        f"{sources['beginning']} beginnings of them, "
        f"{sources['wrapped']} cases of Deflate with a header, "
        f"{sources['built']} built by a program, and "
        f"{sources['changed']} of the streams with small changes")
    report.append(
        f"  streams: zlib made {len(made)}, from "
        f"{len(made) // (10 * len(STRATEGIES))} sequences of data at each "
        f"level from 0 to 9 with each of its {len(STRATEGIES)} strategies, "
        f"by compress2 for the default strategy and by deflate for the "
        f"others, the same in each of the three builds, and uncompress "
        f"gave the data back; {sources['stream']} of them are different "
        f"streams, and those are in the set")
    (work / "zlib-changed.txt").write_text("".join(
        f"{c.name}  {c.made}  {c.input.hex() or '-'}\n" for c in cases
        if c.source == "changed"))
    of_changed = [z.kind for c, z in zip(cases, zlib)
                  if c.source == "changed"]
    report.append(
        f"  changed streams: one to three changes to a stream zlib made, "
        f"as for Deflate; zlib decodes {of_changed.count('decoded')} and "
        f"asks for a dictionary for {of_changed.count('dictionary')}, and "
        f"our decoders must answer the same; zlib answers invalid for "
        f"{of_changed.count('invalid')} and incomplete for "
        f"{of_changed.count('incomplete')}, and ours may not decode "
        f"those; how each was made is in "
        f"build/differential/zlib-changed.txt")
    report.append(
        f"  zlib: the three builds answer the same, the checked build "
        f"reports nothing, and inflate answers the same given everything "
        f"at once, a byte at a time, and with the input and the room for "
        f"output cut into pieces in {len(pieces_asked)} ways: "
        f"{deflate.CUTS} drawn at random for each input, and "
        f"{sum(len(c.cuts) for c in cases)} that the built streams name")
    report.append(
        "  uncompress: uncompress2 returns Z_OK with the same data from "
        "the same number of bytes where inflate decodes, and Z_DATA_ERROR "
        "where it does not, and uncompress returns the same, given room "
        "for exactly the data")
    report.append(
        f"  extracted: the two decoders as an OCaml program answer as each "
        f"case expects, the one of zlib's reading as zlib does, and both "
        f"as zlib does for every header ({took}; the headers, "
        f"{headers_took})")
    report.append(
        f"  model: Rocq's kernel ran both decoders on all {len(cases)} and "
        f"on every header, and checked that each answers exactly as the "
        f"program extracted from it, and as zlib for every header "
        f"({seconds} seconds)")
    report.append(
        f"  zlib's reading: the decoder of it and zlib agree on all "
        f"{len(cases)}, on what is decoded, to what data and from how many "
        f"bytes, and on what dictionary is needed, with no exception")
    count = {k: sum(a == k for a in answers) for k in CLASSES}
    report.append(
        f"  model and zlib answer as each case expects: {count['decoded']} "
        f"decoded by the model, {count['invalid']} invalid, "
        f"{count['incomplete']} incomplete, {count['dictionary']} that "
        f"need a dictionary")

    by_digit = {d: table.count(d) for d in "013"}
    by_message = {m: sum(a.why == m for a in header_answers)
                  for m in HEADER_MESSAGES}
    report.append(
        f"  headers: zlib and both decoders answer the same for all "
        f"{len(table)} pairs of bytes: {by_digit['0']} are a header and "
        f"the stream is decoded, {by_digit['3']} are a header that names a "
        f"dictionary, and {by_digit['1']} are invalid")
    report.append("    zlib's messages for those: "
                  + "; ".join(f"{m}, {by_message[m]}"
                              for m in HEADER_MESSAGES))

    used_differences = {}
    for case in cases:
        if case.difference:
            used_differences.setdefault(case.difference, []).append(case.name)
    for key in differences:
        if key not in used_differences:
            raise Failed(f"difference {key} has no case of the zlib stream")
        says = ", ".join(f"{who} {differences[key][who]}" for who in WHO)
        report.append(f"  known difference {key} ({says}): "
                      + ", ".join(used_differences[key]))

    soft = [(c.name, a, z.kind) for c, a, z in zip(cases, answers, zlib)
            if "decoded" not in (a, z.kind) and a != z.kind]
    changed = {c.name for c in cases if c.source == "changed"}
    report.append(f"  invalid for one and incomplete for the other, which "
                  f"is reported and not a failure: {len(soft)} cases, of "
                  f"which {sum(name in changed for name, _, _ in soft)} are "
                  f"changed streams and are not named here")
    for name, a, z in soft:
        if name not in changed:
            report.append(f"    {name}: model {a}, zlib {z}")

    seen = ({z.why for z in zlib if z.kind == "invalid"}
            | {a.why for a in header_answers if a.kind == "invalid"})
    can = deflate.zlib_messages(work / variants[0][0])
    if not seen <= can:
        raise Failed(f"zlib gave a message that its source does not have: "
                     f"{sorted(seen - can)}")
    missing = [m for m in WRAPPER_MESSAGES if m not in seen]
    if missing:
        raise Failed(f"no case draws zlib's message \"{missing[0]}\"")
    report.append(f"  zlib's inflate has {len(can)} messages for bad data, "
                  f"and these inputs draw {len(seen)} of them, with all "
                  f"{len(WRAPPER_MESSAGES)} that are about the header and "
                  f"the checksum of a zlib stream")
    report.append("    not drawn: " + "; ".join(sorted(can - seen)))

    tried = self_test(rocq, flags, cases, terms)
    report.append(f"  self-test: an answer the decoder does not give is "
                  f"caught by the kernel, for each of {', '.join(tried)}")
    report.append(
        f"  self-test: an answer of an extracted decoder that a case or "
        f"zlib does not allow is caught, in "
        f"{tie_self_test(cases, model_answers, of_zlib, zlib, may)} ways")
    report.append(f"  self-test: an answer from zlib that a case does not "
                  f"expect is caught, in {judge_self_test(cases, zlib, may)} "
                  f"ways")
    report.append(f"  self-test: answers of inflate and uncompress that "
                  f"are not one are caught, in {one_answer_self_test()} "
                  f"ways")
    decoded = next(i for i, c in enumerate(cases)
                   if c.kind == "decoded" and c.data)
    report.append(
        f"  self-test: another answer from inflate given pieces is caught, "
        f"in {deflate.cut_self_test(cases[decoded], zlib[decoded])} ways")
    zlib_self_test(rocq, flags, cases, terms, zlib_terms)
    report.append("  self-test: an answer other than zlib's is caught by "
                  "the check of zlib's reading, for an input zlib decodes "
                  "and for one it does not")
    report.append(f"  self-test: another answer for a header is caught, "
                  f"in {header_self_test(rocq, flags, table)} ways")
    report.append(f"  time: {round(time.time() - began)} seconds")

    # ---- uncompress with a given room ----
    lengths = {f"zlib_{name}": len(stream) for name, _, stream in made}
    with_room(work, variants, rocq, flags, cases, zlib, lengths, report)


if __name__ == "__main__":
    # List the cases written by hand with their bytes, for a reader who
    # wants to see what the notation comes to.
    try:
        for c in read_cases(CASES.read_text()):
            print(f"{c.name}: {' '.join(str(b) for b in c.input)}")
    except Failed as e:
        print(f"zlib_differential: ERROR {e}")
        sys.exit(1)
