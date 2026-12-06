#!/usr/bin/env python3
"""Differential test: the Deflate reference decoder against zlib and puff.

This is the part of `make differential` that is about Deflate.
tools/check_differential.py builds zlib three ways and then calls check()
here.

The fixed set of inputs is

  * the cases of tests/differential/deflate_cases.txt, written by hand;
  * each stream of spec/format/DeflateVectors.v, which zlib's compressor
    made: whole, with three bytes after it, and cut short.  A stream of at
    most EVERY_BEGINNING bytes is cut at every byte, a longer one at every
    STEP bytes and at each of its last eight;
  * the streams of tools/deflate_built.py, built by a program for parts
    of zlib's inflate code, and of our decoders, that the others do not
    reach;
  * the streams of tools/deflate_generated.py, which makes them by
    following the rules of the relation with random choices: streams,
    streams cut short, streams that break one rule, and streams that
    show one of the known differences.  They are the same in every
    build;
  * CHANGED of the streams of DeflateVectors.v with small changes made
    to them by tools/nearly_valid.py: bits flipped, bytes set, dropped
    and put in, the end cut off, the end of another stream joined on.
    They are drawn once and are the same in every build.  Nobody says
    beforehand what such an input is.  It expects what zlib answers:
    settle() below.

Every input is given to

  * zlib's inflate(), in each of the three builds: everything in one call;
    one byte of input and one byte of room for output at a time; and with
    the input and the room cut into pieces, in CUTS ways drawn at random
    for each input and in the ways a built stream names for itself;
  * puff, from contrib/puff of the same tree;
  * the reference decoder, `inflate` of spec/format/DeflateDecode.v;
  * the decoder under zlib's reading, `zlib_inflate` of
    spec/format/DeflateZlibFacts.v.

Each of those two is run twice: as the OCaml program that Rocq extracts
from it, and by Rocq itself.

What must hold, or the test fails:

  * the three builds of zlib print the same, and the build with the
    checkers reports nothing;
  * zlib answers the same whether it is given everything at once, a byte
    at a time, or cut into pieces in any of those ways;
  * each of the three decoders answers what the case expects.  A stream
    made by zlib is decoded to its data, with the bytes after it left
    alone, and every cut of it is answered incomplete.  For a case written
    by hand the file says what is expected;
  * so no two of them decode an input to different data, or use a
    different number of bytes, and none decodes what another does not,
    except where the case names a known difference, and then they differ
    exactly as that difference says;
  * the decoder under zlib's reading agrees with zlib on every input: on
    whether it is decoded, to what data, and from how many bytes.  Here
    no case is an exception;
  * where an input is not decoded, both of our decoders answer invalid
    or incomplete as the case says.  A case that expects invalid has
    them answer invalid, unless it says `model incomplete`.  Only a case
    that expects no stream leaves it open.

What is reported and is not a failure: an input that puff answers
incomplete where zlib answers invalid, or the other way, and a case that
expects no stream.  The specification of Milestone 2 says why: for bytes
that begin no stream and end early, the documents do not fix which it is.
What our decoders answer is fixed all the same, case by case, so that a
change to it is noticed.  tools/check_model_mutants.py showed that it was
not: until 2026-12-06 a case that expected invalid let them answer
either.

How the two decoders are checked.  The extracted program prints what each
answers for every input.  This script requires of those answers what is
said above.  Then a generated file states, for each input and each
decoder, the exact answer the program printed, and Rocq's kernel checks
it by running the Rocq decoder.  So the failure conditions rest on the
kernel: an answer of the program that the Rocq decoder does not give
fails the test.  tools/extracted.py says more.
"""
import dataclasses
import os
import pathlib
import random
import re
import subprocess
import sys
import time

import coverage_differential
import deflate_built
import deflate_generated
import nearly_valid

ROOT = pathlib.Path(__file__).resolve().parent.parent
TESTS = ROOT / "tests" / "differential"
CASES = TESTS / "deflate_cases.txt"
VECTORS = ROOT / "spec" / "format" / "DeflateVectors.v"
HARNESS = "deflate_cases"
CLASSES = ("decoded", "invalid", "incomplete")
WHO = ("model", "zlib", "puff")
EVERY_BEGINNING = 300
STEP = 16
AFTER = bytes([1, 2, 3])
GROUP = 100         # cases in one Rocq definition
PUFF_ERRORS = range(-11, 0)
CUTS = 2            # ways of cutting each input that are drawn at random
CHANGED = 300       # streams with small changes made to them
# A piece is drawn from one of three ranges of sizes.  zlib's inflate()
# decodes in inflate_fast() only when it has at least 6 bytes of input and
# room for at least 258 of output, so the first range of each is too
# little for that.
IN_SIZES = ((1, 5), (6, 64), (65, 4096))
ROOM_SIZES = ((1, 257), (258, 1024), (1025, 70000))


class Failed(Exception):
    pass


@dataclasses.dataclass
class Case:
    name: str
    source: str             # hand, stream, after, beginning, built,
                            # generated, changed
    input: bytes = b""
    kind: str = ""          # decoded, invalid, incomplete, no-stream,
                            # difference; found, until settle() has
                            # made it one of the others
    data: bytes = None      # for decoded and difference
    used: int = None        # for decoded, if not all of the input
    message: str = None     # for invalid
    model: str = None       # for invalid: "incomplete" if that is what the
                            # reference decoders answer
    difference: str = None  # for difference
    cuts: tuple = ()        # ways of cutting it that it names for itself
    made: str = ""          # for changed: the stream and the changes;
                            # for generated: what it is, and its blocks


@dataclasses.dataclass(frozen=True)
class Answer:
    kind: str
    used: int = None
    data: bytes = None
    why: str = None

    def __str__(self):
        if self.kind == "decoded":
            return (f"decoded, {len(self.data)} bytes of data from "
                    f"{self.used} of input")
        if self.kind == "invalid":
            return f"invalid ({self.why})"
        return self.kind


# ---- the cases written by hand --------------------------------------------

def data_of(word, where):
    if word == "-":
        return b""
    m = re.fullmatch(r"((?:[0-9a-f]{2})+)(?:\*(\d+))?", word)
    if not m:
        raise Failed(f"{where}: bad data {word[:40]}")
    return bytes.fromhex(m.group(1)) * int(m.group(2) or 1)


def bits_of(word, where):
    if re.fullmatch(r"[01]+", word):
        return [int(b) for b in word]
    m = re.fullmatch(r"(\d+)/(\d+)(?:x(\d+))?", word)
    if not m:
        raise Failed(f"{where}: cannot read {word}")
    number, width, times = int(m.group(1)), int(m.group(2)), m.group(3)
    if number >= 2 ** width:
        raise Failed(f"{where}: {number} does not fit in {width} bits")
    return [number >> i & 1 for i in range(width)] * int(times or 1)


def bytes_of_bits(bits):
    bits = bits + [0] * (-len(bits) % 8)
    return bytes(sum(bit << i for i, bit in enumerate(bits[at:at + 8]))
                 for at in range(0, len(bits), 8))


def expectation(case, words, differences, where):
    if case.kind:
        raise Failed(f"{where}: a second `expect`")
    if not words:
        raise Failed(f"{where}: `expect` what?")
    case.kind = words[0]
    rest = words[1:]
    if case.kind == "decoded" and len(rest) in (1, 3):
        case.data = data_of(rest[0], where)
        if len(rest) == 3:
            if rest[1] != "used" or not rest[2].isdigit():
                raise Failed(f"{where}: expected `used N`")
            case.used = int(rest[2])
    elif case.kind == "invalid" and rest:
        case.message = " ".join(rest)
    elif case.kind in ("incomplete", "no-stream") and not rest:
        pass
    elif case.kind == "difference" and len(rest) in (1, 2):
        case.difference = rest[0]
        if case.difference not in differences:
            raise Failed(f"{where}: no difference {case.difference}")
        decodes = "decoded" in differences[case.difference].values()
        if decodes != (len(rest) == 2):
            raise Failed(f"{where}: data is given exactly when one of the "
                         f"three decodes")
        if decodes:
            case.data = data_of(rest[1], where)
    else:
        raise Failed(f"{where}: cannot read `expect {' '.join(words)}`")


def read_cases(text):
    """The differences and the cases of deflate_cases.txt."""
    differences, cases = {}, []
    case, bits, how = None, [], None

    def finish():
        if case is None:
            return
        if how is None or not case.kind:
            raise Failed(f"case {case.name}: needs bytes and an `expect`")
        if how == "bits":
            case.input = bytes_of_bits(bits)
        cases.append(case)

    for number, line in enumerate(text.splitlines(), 1):
        where = f"{CASES.name}:{number}"
        words = line.split("#")[0].split()
        if not words:
            continue
        if not line[0].isspace():
            finish()
            case, bits, how = None, [], None
            if words[0] == "difference" and len(words) == 5:
                answers = dict(w.split("=", 1) for w in words[2:]
                               if "=" in w)
                if (set(answers) != set(WHO) or words[1] in differences
                        or not set(answers.values()) <= set(CLASSES)):
                    raise Failed(f"{where}: bad difference")
                differences[words[1]] = answers
            elif words[0] == "case" and len(words) == 2:
                if not re.fullmatch(r"\w+", words[1]):
                    raise Failed(f"{where}: bad name")
                case = Case(words[1], "hand")
            else:
                raise Failed(f"{where}: cannot read this line")
        elif case is None:
            raise Failed(f"{where}: not in a case")
        elif words[0] == "expect":
            expectation(case, words[1:], differences, where)
        elif words[0] == "model":
            if (case.kind != "invalid" or case.model
                    or words[1:] != ["incomplete"]):
                raise Failed(f"{where}: `model incomplete` comes once, "
                             f"after `expect invalid`")
            case.model = "incomplete"
        elif words[0] == "bytes":
            if how is not None:
                raise Failed(f"{where}: the bytes are given twice")
            how = "bytes"
            if not all(w.isdigit() and int(w) < 256 for w in words[1:]):
                raise Failed(f"{where}: not bytes")
            case.input = bytes(int(w) for w in words[1:])
        else:
            if how == "bytes":
                raise Failed(f"{where}: the bytes are given twice")
            how = "bits"
            for word in words:
                bits.extend(bits_of(word, where))
    finish()
    return differences, cases


# ---- the streams zlib made ------------------------------------------------

def vectors():
    """(name, data, stream) for each vector of DeflateVectors.v."""
    found, order = {}, []
    for m in re.finditer(r"Definition (\w+)_(data|stream) : list Z :=\s*"
                         r"\[([^\]]*)\]\.", VECTORS.read_text()):
        name, part, body = m.groups()
        if name not in found:
            found[name] = {}
            order.append(name)
        found[name][part] = bytes(int(x) for x in body.split(";")
                                  if x.strip())
    for name in order:
        if set(found[name]) != {"data", "stream"}:
            raise Failed(f"{VECTORS.name}: {name} is not data and a stream")
    if not order:
        raise Failed(f"{VECTORS.name}: no vectors found")
    return [(name, found[name]["data"], found[name]["stream"])
            for name in order]


def cuts(length):
    if length <= EVERY_BEGINNING:
        return range(1, length)
    return sorted(set(range(STEP, length, STEP))
                  | set(range(length - 8, length)))


def from_vectors():
    cases = []
    for name, data, stream in vectors():
        cases.append(Case(f"zlib_{name}", "stream", stream, "decoded",
                          data=data))
        cases.append(Case(f"zlib_{name}_and_3_more", "after", stream + AFTER,
                          "decoded", data=data, used=len(stream)))
        for count in cuts(len(stream)):
            cases.append(Case(f"zlib_{name}_first_{count}", "beginning",
                              stream[:count], "incomplete"))
    return cases


def from_built():
    return [Case(b.name, "built", b.input, "decoded", data=b.data,
                 cuts=b.cuts) for b in deflate_built.built()]


def from_generated():
    """The streams of tools/deflate_generated.py, which makes them by
    following the rules of the relation: streams, streams cut short,
    streams that break one rule, and streams that show one of the known
    differences.  Each says what it expects."""
    return [Case(m.name, "generated", m.input, m.kind, data=m.data,
                 used=m.used, message=m.message, difference=m.difference,
                 made=f"{m.what}: {m.shape}")
            for m in deflate_generated.generated()]


def from_changed():
    """The streams zlib made, with small changes: input that is nearly
    valid.  tools/nearly_valid.py makes the changes, the same ones every
    time.  What such a case expects is what zlib answers, and settle()
    says how."""
    seeds = [(f"zlib_{name}", stream) for name, _, stream in vectors()]
    return [Case(f"changed_{n}", "changed", data, "found", made=made)
            for n, (made, data) in enumerate(
                nearly_valid.fixed("Deflate", CHANGED, seeds))]


def settle(case, zlib):
    """A changed stream expects what zlib answers for it.  If zlib decodes
    it, it becomes a case that expects that data, from that many bytes,
    of all three decoders.  If zlib does not, it becomes a case that
    expects no stream: none of the three may decode it, and which of
    invalid and incomplete each answers is left open."""
    if case.kind != "found":
        return
    if zlib.kind == "decoded":
        case.kind, case.data, case.used = "decoded", zlib.data, zlib.used
    elif zlib.kind in ("invalid", "incomplete"):
        case.kind = "no-stream"
    else:
        raise Failed(f"case {case.name}: zlib answers {zlib}")


def fixed_set():
    differences, cases = read_cases(CASES.read_text())
    cases += from_vectors()
    cases += from_built()
    cases += from_generated()
    cases += from_changed()
    names = [c.name for c in cases]
    if len(set(names)) != len(names):
        raise Failed("two cases have the same name")
    return differences, cases


# ---- what a case requires -------------------------------------------------

def allowed(case, differences):
    """For each of the three, the answers the case allows."""
    if case.kind == "decoded":
        return {who: {"decoded"} for who in WHO}
    if case.kind == "incomplete":
        return {who: {"incomplete"} for who in WHO}
    if case.kind == "no-stream":
        return {who: {"invalid", "incomplete"} for who in WHO}
    if case.kind == "invalid":
        return {"model": {case.model or "invalid"}, "zlib": {"invalid"},
                "puff": {"invalid", "incomplete"}}
    return {who: {differences[case.difference][who]} for who in WHO}


def used(case):
    return len(case.input) if case.used is None else case.used


def judge(case, who, answer, may):
    """Fail unless a C decoder's answer is one the case allows."""
    if answer.kind not in may:
        raise Failed(f"case {case.name}: {who} answers {answer}, and the "
                     f"case expects {' or '.join(sorted(may))}")
    if answer.kind == "decoded" and (answer.data != case.data
                                     or answer.used != used(case)):
        raise Failed(f"case {case.name}: {who} answers {answer}, and the "
                     f"case expects {len(case.data)} bytes of data from "
                     f"{used(case)} of input"
                     + ("" if answer.data == case.data
                        else ", or the data differs"))
    if (who == "zlib" and case.kind == "invalid"
            and answer.why != case.message):
        raise Failed(f"case {case.name}: zlib's message is "
                     f"\"{answer.why}\", and the case expects "
                     f"\"{case.message}\"")


def judge_self_test(cases, zlib, may):
    """The comparison of a C decoder's answer with a case can fail: other
    data, another count of bytes used, another answer, another message."""
    def caught(at, answer):
        try:
            judge(cases[at], "zlib", answer, may[at]["zlib"])
        except Failed:
            return True
        return False

    decoded = next(i for i, c in enumerate(cases)
                   if c.kind == "decoded" and c.data)
    invalid = next(i for i, c in enumerate(cases) if c.kind == "invalid")
    good = zlib[decoded]
    trials = [
        (decoded, dataclasses.replace(
            good, data=good.data[:-1] + bytes([good.data[-1] ^ 1]))),
        (decoded, dataclasses.replace(good, data=good.data[:-1])),
        (decoded, dataclasses.replace(good, used=good.used + 1)),
        (decoded, Answer("incomplete")),
        (decoded, Answer("invalid", why="invalid block type")),
        (invalid, dataclasses.replace(zlib[invalid], why="another message")),
        (invalid, Answer("incomplete")),
        (invalid, Answer("decoded", used=0, data=b"")),
    ]
    for at, answer in trials:
        if caught(at, zlib[at]) or not caught(at, answer):
            raise Failed(f"self-test: for case {cases[at].name}, the "
                         f"answer {answer} in place of zlib's was not "
                         f"caught")
    return len(trials)


def judge_model(case, answer, may):
    """Fail unless the answer of the extracted reference decoder is one
    the case allows."""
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


def agree(case, answer, zlib):
    """Fail unless the extracted decoder under zlib's reading and zlib
    agree: both decode, to the same data from the same number of bytes,
    or neither does.  Where neither does, the decoder has to answer
    incomplete as zlib does, and invalid as zlib does, unless the case
    says that our decoders answer incomplete there.  Only a case that
    expects no stream leaves it open."""
    if (answer.kind == "decoded") != (zlib.kind == "decoded"):
        raise Failed(f"case {case.name}: zlib answers {zlib}, and the "
                     f"decoder under zlib's reading answers {answer}")
    want = case.model if case.kind == "invalid" and case.model else zlib.kind
    if (answer.kind != "decoded" and case.kind != "no-stream"
            and answer.kind != want):
        raise Failed(f"case {case.name}: zlib answers {zlib}, the decoder "
                     f"under zlib's reading answers {answer}, and the case "
                     f"expects it to answer {want}")
    if answer.kind == "decoded" and (answer.data != zlib.data
                                     or answer.used != zlib.used):
        raise Failed(f"case {case.name}: zlib answers {zlib}, and the "
                     f"decoder under zlib's reading answers {answer}"
                     + ("" if answer.data == zlib.data
                        else ", and the data differs"))


def tie_self_test(cases, model, under_zlib, zlib, may):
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
    bad = next(i for i, c in enumerate(cases)
               if c.kind == "invalid" and not c.model)
    late = next(i for i, c in enumerate(cases) if c.model)
    good, other = model[decoded], dataclasses.replace
    trials = [
        (judge_model, cases[bad], type(good)("incomplete"),
         may[bad]["model"]),
        (judge_model, cases[late], type(good)("invalid"),
         may[late]["model"]),
        (agree, cases[bad], type(good)("incomplete"), zlib[bad]),
        (agree, cases[late], type(good)("invalid"), zlib[late]),
        (agree, cases[stops], type(good)("invalid"), zlib[stops]),
        (judge_model, cases[decoded],
         other(good, data=good.data[:-1]), may[decoded]["model"]),
        (judge_model, cases[decoded],
         other(good, used=good.used + 1), may[decoded]["model"]),
        (judge_model, cases[decoded],
         type(good)("incomplete"), may[decoded]["model"]),
        (judge_model, cases[stops],
         type(good)("invalid"), may[stops]["model"]),
        (judge_model, cases[stops], good, may[stops]["model"]),
        (agree, cases[decoded],
         other(under_zlib[decoded], data=good.data[:-1]), zlib[decoded]),
        (agree, cases[decoded],
         other(under_zlib[decoded], used=good.used + 1), zlib[decoded]),
        (agree, cases[decoded], type(good)("invalid"), zlib[decoded]),
        (agree, cases[stops], good, zlib[stops]),
    ]
    for check, case, answer, against in trials:
        if not caught(check, case, answer, against):
            raise Failed(f"self-test: for case {case.name}, the answer "
                         f"{answer} of an extracted decoder was not caught")
    for i in (decoded, stops, bad, late):
        if (caught(judge_model, cases[i], model[i], may[i]["model"])
                or caught(agree, cases[i], under_zlib[i], zlib[i])):
            raise Failed("self-test: a right answer was caught")
    return len(trials)


# ---- the input and the room in pieces --------------------------------------

def drawn_cuts(name):
    """CUTS ways of cutting the input of the case `name`: for each, the
    sizes of the pieces of input and the sizes of the pieces of room.
    They are drawn at random, and are the same on every run."""
    ways = []
    for n in range(CUTS):
        rng = random.Random(f"fvzlib cut {name} {n}")

        def sizes(ranges):
            return [rng.randint(*rng.choice(ranges))
                    for _ in range(rng.randint(1, 6))]
        ways.append((sizes(IN_SIZES), sizes(ROOM_SIZES)))
    return ways


def cuts_of(case):
    return [(list(i), list(o)) for i, o in case.cuts] + drawn_cuts(case.name)


def cut_lines(cases):
    """The lines for the harness with the argument `cut`, and for each
    line its case and its way of cutting."""
    lines, asked = [], []
    for case in cases:
        for n, (ins, rooms) in enumerate(cuts_of(case)):
            lines.append(f"{case.name}@{n} {','.join(map(str, ins))} "
                         f"{','.join(map(str, rooms))} "
                         f"{case.input.hex() or '-'}\n")
            asked.append((case, ins, rooms))
    return "".join(lines), asked


def same_cut(case, whole, answer, ins, rooms):
    """Fail unless zlib, given the input and the room in pieces, answers
    as it does given everything at once."""
    if answer != whole:
        raise Failed(f"case {case.name}: zlib answers {whole} given "
                     f"everything at once, and {answer} given the input in "
                     f"pieces of {ins} bytes and room in pieces of {rooms}")


def cut_self_test(case, whole):
    """The comparison of an answer in pieces can fail."""
    trials = [dataclasses.replace(whole, used=whole.used + 1),
              dataclasses.replace(whole, data=whole.data[:-1]),
              type(whole)("incomplete"),
              type(whole)("invalid", why="invalid block type")]
    same_cut(case, whole, whole, [1], [1])
    for answer in trials:
        try:
            same_cut(case, whole, answer, [1], [1])
        except Failed:
            continue
        raise Failed(f"self-test: for case {case.name}, the answer "
                     f"{answer} in pieces was not caught")
    return len(trials)


# ---- zlib and puff --------------------------------------------------------

def run(cmd, cwd, env=None, text=None, timeout=1800):
    return subprocess.run(cmd, cwd=cwd, env=env, input=text, text=True,
                          timeout=timeout, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


def build(where, name, cflags):
    """Build the harness against the library in `where`."""
    flags = (cflags or "-O2").split()
    built = run(["cc", *flags, "-Wall", "-Wextra", "-I", ".",
                 "-I", "contrib/puff", str(TESTS / f"{HARNESS}.c"),
                 "contrib/puff/puff.c", "libz.a", "-o", HARNESS], where,
                dict(os.environ))
    if built.returncode != 0:
        raise Failed(f"{name}: compiling {HARNESS}.c failed\n"
                     f"{built.stderr[-4000:]}")


def harness(where, name, lines, *arguments):
    """Give the harness in `where` the inputs, and return what it
    printed."""
    env = dict(os.environ)
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=0"
    env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
    out = run([f"./{HARNESS}", *arguments], where, env, lines)
    if out.returncode != 0 or out.stderr:
        raise Failed(f"{name}: {HARNESS} exited with status "
                     f"{out.returncode}\n{out.stderr[-4000:]}")
    return out.stdout


def same_in_each(outputs, variants, what):
    """Fail unless each build printed the same.  Returns what."""
    first = variants[0][0]
    for name in outputs:
        if outputs[name] != outputs[first]:
            raise Failed(f"the {name} build and the {first} build answer "
                         f"differently; compare build/differential/"
                         f"{what}-{name}.txt and {what}-{first}.txt")
    return outputs[first]


def answer_of(word, where):
    parts = word.split(":")
    if parts[0] == "decoded" and len(parts) == 3:
        return Answer("decoded", used=int(parts[1]),
                      data=b"" if parts[2] == "-" else bytes.fromhex(parts[2]))
    if parts[0] == "invalid" and len(parts) == 2:
        return Answer("invalid", why=parts[1].replace("_", " "))
    if word in ("incomplete", "huge"):
        return Answer(word)
    raise Failed(f"{where}: cannot read the answer {word[:60]}")


def zlib_messages(tree):
    """Every message zlib's inflate can set for bad data."""
    found = set()
    for source in ("inflate.c", "inffast.c"):
        found |= set(re.findall(r'msg\s*=\s*\(z_const char \*\)\s*"([^"]*)"',
                                (tree / source).read_text()))
    return found


# ---- the model ------------------------------------------------------------

HEADER = """(* Generated by tools/deflate_differential.py.  Do not edit. *)
From Stdlib Require Import ZArith List PrimString.
From fvzlib.format Require Import DeflateDecode DeflateZlibFacts.
From fvzlib.tests.differential Require Import DeflateHarness.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
"""


def case_list(terms, zlib_terms):
    """The two lists of DeflateHarness.v: what is required of the
    reference decoder, and what zlib answered."""
    out = [HEADER]
    for name, items in (("cases", terms), ("zlib_cases", zlib_terms)):
        groups = [items[i:i + GROUP] for i in range(0, len(items), GROUP)]
        for n, group in enumerate(groups):
            out.append(f"Definition {name}_{n} : list case := [\n  "
                       + ";\n  ".join(group) + "\n].\n")
        out.append(f"Definition {name} : list case :=\n  "
                   + " ++ ".join([f"{name}_{n}" for n in range(len(groups))]
                                 + ["[]"]) + ".\n")
    return "\n".join(out)


AGREE = """
Example count : Z.of_nat (List.length cases) = {count}.
Proof. vm_compute. reflexivity. Qed.

(* The decoders are run on every case when the kernel checks these at
   Qed. *)
Example all_agree : failures cases = [].
Proof. vm_cast_no_check (eq_refl (@nil Z)). Qed.

Example zlib_reading_agrees : failures_with zlib_inflate zlib_cases = [].
Proof. vm_cast_no_check (eq_refl (@nil Z)). Qed.
"""

PRINT = """
Set Printing Depth 10000000.
Set Printing Width 100.
"""


def numbers(result, what, lists):
    """The lists of numbers that `Eval`s of a `list Z` printed."""
    if result.returncode != 0:
        raise Failed(f"{what} failed\n{result.stderr[-4000:]}")
    found = re.findall(r"=\s*\[([^\]]*)\]\s*:\s*list Z", result.stdout)
    if len(found) != lists:
        raise Failed(f"{what}: cannot read what Rocq printed\n"
                     f"{result.stdout[-2000:]}")
    return [[int(x) for x in body.split(";") if x.strip()] for body in found]


def model(rocq, flags, terms, zlib_terms):
    """Have the kernel run both decoders on every case, and check that
    each answers exactly what its term says.  Returned: the cases that
    fail for the reference decoder, and for the decoder under zlib's
    reading."""
    def compile_file(name):
        return run(["rocq", "compile", *flags, f"{name}.v"], rocq)

    (rocq / "DeflateCases.v").write_text(case_list(terms, zlib_terms))
    result = compile_file("DeflateCases")
    if result.returncode != 0:
        raise Failed("the Deflate cases do not compile\n"
                     + result.stderr[-4000:])
    require = ("From fvzlib.tests.differential Require Import "
               "DeflateCases.\n")
    (rocq / "DeflateAgree.v").write_text(
        HEADER + require + AGREE.format(count=len(terms)))
    if compile_file("DeflateAgree").returncode != 0:
        (rocq / "DeflateFailures.v").write_text(
            HEADER + require + PRINT
            + "Eval vm_compute in failures cases.\n"
            + "Eval vm_compute in failures_with zlib_inflate zlib_cases.\n")
        failing, zlib_failing = numbers(compile_file("DeflateFailures"),
                                        "finding the cases that fail", 2)
        if not failing and not zlib_failing:
            raise Failed("the kernel refuses the cases, and no case is "
                         "found to fail")
        return failing, zlib_failing
    return [], []


def self_test(rocq, flags, cases, terms):
    """The kernel's check can fail: for one case of each kind of
    requirement, a requirement the decoder does not meet is caught."""
    def compiles(name, term, zlib_term=None):
        (rocq / f"{name}.v").write_text(
            case_list([term], [zlib_term] if zlib_term else [])
            + AGREE.format(count=1))
        return run(["rocq", "compile", *flags, f"{name}.v"],
                   rocq).returncode == 0

    wrong = {"Stops": "Rejects", "Rejects": "Stops"}
    tried = []
    for form in ("Decodes", "Stops", "Rejects"):
        at = next((i for i, t in enumerate(terms)
                   if t.split(", ", 1)[1].startswith(form)), None)
        if at is None:
            raise Failed(f"self-test: no case requires {form}")
        source, requirement = terms[at][1:-1].split(", ", 1)
        if form == "Decodes":
            altered = re.sub(r"\d+$", lambda m: str(int(m.group()) + 1),
                             requirement)
        else:
            altered = wrong[form]
        if not compiles("DeflateOne", f"({source}, {requirement})"):
            raise Failed(f"self-test: case {cases[at].name} alone does "
                         f"not compile")
        if compiles("DeflateAltered", f"({source}, {altered})"):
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
        if not compiles("DeflateOne", f"({source}, {answer})"):
            raise Failed(f"self-test: zlib's answer for {cases[at].name} "
                         f"alone does not compile")
        if compiles("DeflateAltered", f"({source}, {other})"):
            raise Failed(f"self-test: for {cases[at].name}, an answer "
                         f"other than zlib's was not caught")


# ---- the check ------------------------------------------------------------

def check(work, variants, rocq, flags, report, decoders):
    """Run the fixed set.  `work` has a built copy of zlib for each of
    `variants`, `rocq` is a directory to compile generated files in, and
    `decoders` is the extracted program, of tools/extracted.py."""
    began = time.time()
    differences, cases = fixed_set()
    lines = "".join(f"{c.name} {c.input.hex() or '-'}\n" for c in cases)

    # ---- zlib and puff ----
    outputs, in_pieces = {}, {}
    pieces_lines, pieces_asked = cut_lines(cases)
    coverage_differential.record(work, HARNESS, [], lines)
    coverage_differential.record(work, HARNESS, ["cut"], pieces_lines)
    for name, _, cflags in variants:
        build(work / name, name, cflags)
        outputs[name] = harness(work / name, name, lines)
        (work / f"deflate-{name}.txt").write_text(outputs[name])
        in_pieces[name] = harness(work / name, name, pieces_lines, "cut")
        (work / f"deflate-cut-{name}.txt").write_text(in_pieces[name])
    first = same_in_each(outputs, variants, "deflate")
    rows = [line.split() for line in first.splitlines()]
    if [r[0] for r in rows] != [c.name for c in cases]:
        raise Failed(f"{HARNESS} did not print one line for each case")
    cut_rows = [line.split() for line in
                same_in_each(in_pieces, variants, "deflate-cut").splitlines()]
    if (len(cut_rows) != len(pieces_asked)
            or any(len(row) != 2 for row in cut_rows)):
        raise Failed(f"{HARNESS} did not print one answer for each way of "
                     f"cutting")
    whole_of = {row[0]: answer_of(row[1], row[0]) for row in rows}
    for row, (case, ins, rooms) in zip(cut_rows, pieces_asked):
        same_cut(case, whole_of[case.name], answer_of(row[1], row[0]),
                 ins, rooms)
    extracted = decoders.ask("deflate", [(c.name, c.input) for c in cases])
    took = decoders.took
    zlib, puff, terms, zlib_terms, may = [], [], [], [], []
    model_answers, under_zlib = [], []
    for case, row, (by_model, by_zlib_reading) in zip(cases, rows, extracted):
        whole, pieces, by_puff = (answer_of(w, case.name) for w in row[1:])
        if whole != pieces:
            raise Failed(f"case {case.name}: zlib answers {whole} given "
                         f"everything at once, and {pieces} given a byte "
                         f"at a time")
        settle(case, whole)
        allow = allowed(case, differences)
        judge(case, "zlib", whole, allow["zlib"])
        judge(case, "puff", by_puff, allow["puff"])
        judge_model(case, by_model, allow["model"])
        agree(case, by_zlib_reading, whole)
        zlib.append(whole)
        puff.append(by_puff)
        may.append(allow)
        model_answers.append(by_model)
        under_zlib.append(by_zlib_reading)
        terms.append(f'("{case.input.hex()}", {by_model.term()})')
        zlib_terms.append(
            f'("{case.input.hex()}", {by_zlib_reading.term()})')

    # ---- the model ----
    (rocq / "DeflateHarness.v").write_text(
        (TESTS / "DeflateHarness.v").read_text())
    built = run(["rocq", "compile", *flags, "DeflateHarness.v"], rocq)
    if built.returncode != 0:
        raise Failed("compiling DeflateHarness.v failed\n"
                     + built.stderr[-4000:])
    started = time.time()
    failing, zlib_failing = model(rocq, flags, terms, zlib_terms)
    answers = [a.kind for a in model_answers]
    table = "".join(
        f"{c.name}  model: {a}  zlib: {z}  puff: {p}\n"
        for c, a, z, p in zip(cases, answers, zlib, puff))
    (work / "deflate.txt").write_text(table)
    if failing:
        raise Failed("the reference decoder, as Rocq runs it, does not "
                     "answer these cases as the program extracted from it "
                     "does: " + ", ".join(cases[i].name for i in failing))
    if zlib_failing:
        raise Failed("the decoder under zlib's reading, as Rocq runs it, "
                     "does not answer these cases as the program extracted "
                     "from it does: "
                     + ", ".join(cases[i].name for i in zlib_failing))
    seconds = round(time.time() - started)

    # ---- the report ----
    sources = {}
    for case in cases:
        sources[case.source] = sources.get(case.source, 0) + 1
    report.append(
        f"Deflate cases: {len(cases)} inputs, {sum(len(c.input) for c in cases)}"
        f" bytes: {sources['hand']} made by hand, {sources['stream']} "
        f"streams made by zlib, the same {sources['after']} with "
        f"{len(AFTER)} bytes after, {sources['beginning']} beginnings "
        f"of them, {sources['built']} built by a program, "
        f"{sources['generated']} made by following the rules of the "
        f"relation, and {sources['changed']} of the streams with small "
        f"changes")
    made = deflate_generated.generated()
    whats = [m.what for m in made]
    (work / "deflate-generated.txt").write_text("".join(
        f"{c.name}  {c.made}  zlib: {z}  {c.input.hex() or '-'}\n"
        for c, z in zip(cases, zlib) if c.source == "generated"))
    report.append(
        f"  generated streams: {whats.count('valid')} that are streams "
        f"under both readings, and every decoder decodes each to the data "
        f"the generator worked out; {whats.count('cut')} of those cut "
        f"short, which every decoder answers incomplete; "
        f"{sum(w in deflate_generated.RULES for w in whats)} that break "
        f"one rule, {len(deflate_generated.RULES)} rules in all, which no "
        f"decoder decodes, and for "
        f"{len(deflate_generated.MESSAGES)} of the rules zlib gives the "
        f"message that names the rule and our decoders answer invalid; "
        f"{sum(w in deflate_generated.DIFFERENCES for w in whats)} that "
        f"show one of the {len(deflate_generated.DIFFERENCES)} known "
        f"differences, and the decoders differ as it says")
    report.append("    the valid ones come to these corners: " + "; ".join(
        f"{note}, {count}" for note, count
        in deflate_generated.corners(made).items()))
    (work / "deflate-changed.txt").write_text("".join(
        f"{c.name}  {c.made}  {c.input.hex() or '-'}\n" for c in cases
        if c.source == "changed"))
    of_changed = [z.kind for c, z in zip(cases, zlib)
                  if c.source == "changed"]
    report.append(
        f"  changed streams: one to three changes to a stream zlib made, "
        f"each a bit or two flipped, a byte set, dropped or put in, the "
        f"end cut off, or the end of another stream joined on; zlib "
        f"decodes {of_changed.count('decoded')}, and the model and puff "
        f"must decode them to the same; zlib answers invalid for "
        f"{of_changed.count('invalid')} and incomplete for "
        f"{of_changed.count('incomplete')}, and neither of the others may "
        f"decode those; how each was made is in "
        f"build/differential/deflate-changed.txt")
    named = sum(len(c.cuts) for c in cases)
    report.append(
        f"  zlib: the three builds answer the same, the checked build "
        f"reports nothing, and inflate answers the same given everything "
        f"at once, a byte at a time, and with the input and the room for "
        f"output cut into pieces in {len(pieces_asked)} ways: {CUTS} drawn "
        f"at random for each input, and {named} that the built streams "
        f"name")
    report.append(
        f"  extracted: the two decoders as an OCaml program answer as "
        f"each case expects, and the one under zlib's reading as zlib "
        f"does ({took})")
    report.append(
        f"  model: Rocq's kernel ran both decoders on all {len(cases)} and "
        f"checked that each answers exactly as the program extracted from "
        f"it ({seconds} seconds)")
    report.append(
        f"  zlib's reading: the decoder under it and zlib agree on all "
        f"{len(cases)}, on what is decoded, to what data and from how many "
        f"bytes, with no exception")
    count = {k: sum(a == k for a in answers) for k in CLASSES}
    report.append(
        f"  model, zlib and puff answer as each case expects: "
        f"{count['decoded']} decoded by the model, {count['invalid']} "
        f"invalid, {count['incomplete']} incomplete")

    used_differences = {}
    for case in cases:
        if case.difference:
            used_differences.setdefault(case.difference, []).append(case.name)
    for key in differences:
        if key not in used_differences:
            raise Failed(f"difference {key} has no case")
        says = ", ".join(f"{who} {differences[key][who]}" for who in WHO)
        report.append(f"  known difference {key} ({says}): "
                      + ", ".join(used_differences[key]))

    soft = [(c.name, a, z.kind, p.kind)
            for c, a, z, p in zip(cases, answers, zlib, puff)
            if "decoded" not in (a, z.kind, p.kind)
            and len({a, z.kind, p.kind}) > 1]
    changed = {c.name for c in cases if c.source == "changed"}
    report.append(f"  invalid for one and incomplete for another, which is "
                  f"reported and not a failure: {len(soft)} cases, of which "
                  f"{sum(name in changed for name, _, _, _ in soft)} are "
                  f"changed streams and are not named here")
    for name, a, z, p in soft:
        if name not in changed:
            report.append(f"    {name}: model {a}, zlib {z}, puff {p}")

    can = zlib_messages(work / variants[0][0])
    seen = {z.why for z in zlib if z.kind == "invalid"}
    if not seen <= can:
        raise Failed(f"zlib gave a message that its source does not have: "
                     f"{sorted(seen - can)}")
    report.append(f"  zlib's inflate has {len(can)} messages for bad data, "
                  f"and the cases draw {len(seen)} of them")
    report.append("    not drawn: " + "; ".join(sorted(can - seen)))
    codes = {int(p.why) for p in puff if p.kind == "invalid"}
    missing = [str(c) for c in reversed(PUFF_ERRORS) if c not in codes]
    report.append(f"  puff has {len(PUFF_ERRORS)} error returns, and the "
                  f"cases draw {len(codes)} of them"
                  + (f"; not drawn: {', '.join(missing)}" if missing else ""))

    tried = self_test(rocq, flags, cases, terms)
    report.append(f"  self-test: an answer the decoder does not give is "
                  f"caught by the kernel, for each of {', '.join(tried)}")
    report.append(
        f"  self-test: an answer of an extracted decoder that a case or "
        f"zlib does not allow is caught, in "
        f"{tie_self_test(cases, model_answers, under_zlib, zlib, may)} ways")
    report.append(f"  self-test: an answer from zlib that a case does not "
                  f"expect is caught, in {judge_self_test(cases, zlib, may)} "
                  f"ways")
    decoded = next(i for i, c in enumerate(cases)
                   if c.kind == "decoded" and c.data)
    report.append(f"  self-test: another answer from zlib given pieces is "
                  f"caught, in {cut_self_test(cases[decoded], zlib[decoded])} "
                  f"ways")
    zlib_self_test(rocq, flags, cases, terms, zlib_terms)
    report.append("  self-test: an answer other than zlib's is caught by "
                  "the check of zlib's reading, for an input zlib decodes "
                  "and for one it does not")
    report.append(f"  time: {round(time.time() - began)} seconds")


if __name__ == "__main__":
    # List the cases written by hand with their bytes, for a reader who
    # wants to see what the bit-by-bit notation comes to.
    try:
        for c in read_cases(CASES.read_text())[1]:
            print(f"{c.name}: {' '.join(str(b) for b in c.input)}")
    except Failed as e:
        print(f"deflate_differential: ERROR {e}")
        sys.exit(1)
