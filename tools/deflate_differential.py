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
    STEP bytes and at each of its last eight.

Every input is given to

  * zlib's inflate(), in each of the three builds, twice: everything in one
    call, and one byte of input and one byte of room for output at a time;
  * puff, from contrib/puff of the same tree;
  * the reference decoder, `inflate` of spec/format/DeflateDecode.v, which
    Rocq evaluates;
  * the decoder under zlib's reading, `zlib_inflate` of
    spec/format/DeflateZlibFacts.v, which Rocq evaluates too.

What must hold, or the test fails:

  * the three builds of zlib print the same, and the build with the
    checkers reports nothing;
  * zlib answers the same whether it is given everything at once or a byte
    at a time;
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
    no case is an exception.

What is reported and is not a failure: an input that one decoder answers
invalid and another incomplete, where the case allows either.  The
specification of Milestone 2 says why: for bytes that begin no stream and
end early, the documents do not fix which it is.

The reference decoder's answers are checked twice.  Rocq prints them, and
this script reads them for the report and for the comparison of invalid
with incomplete.  Then a generated file states what each case requires of
each decoder, and Rocq's kernel checks it by running the decoders again.
Only the second is relied on for the failure conditions above.
"""
import dataclasses
import os
import pathlib
import re
import subprocess
import sys
import time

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


class Failed(Exception):
    pass


@dataclasses.dataclass
class Case:
    name: str
    source: str             # hand, stream, after, beginning
    input: bytes = b""
    kind: str = ""          # decoded, invalid, incomplete, no-stream,
                            # difference
    data: bytes = None      # for decoded and difference
    used: int = None        # for decoded, if not all of the input
    message: str = None     # for invalid
    difference: str = None  # for difference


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


def fixed_set():
    differences, cases = read_cases(CASES.read_text())
    cases += from_vectors()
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
        return {"model": {"invalid", "incomplete"}, "zlib": {"invalid"},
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


def wanted(case, may):
    """The Rocq term for what the case requires of the model."""
    if may == {"decoded"}:
        return f'Decodes "{case.data.hex()}" {used(case)}'
    if may == {"incomplete"}:
        return "Stops"
    if may == {"invalid"}:
        return "Rejects"
    return "Fails"


# ---- zlib and puff --------------------------------------------------------

def run(cmd, cwd, env=None, text=None, timeout=1800):
    return subprocess.run(cmd, cwd=cwd, env=env, input=text, text=True,
                          timeout=timeout, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


def harness(where, name, cflags, lines):
    """Build the harness against the library in `where`, give it the
    inputs, and return what it printed."""
    env = dict(os.environ)
    flags = (cflags or "-O2").split()
    built = run(["cc", *flags, "-Wall", "-Wextra", "-I", ".",
                 "-I", "contrib/puff", str(TESTS / f"{HARNESS}.c"),
                 "contrib/puff/puff.c", "libz.a", "-o", HARNESS], where, env)
    if built.returncode != 0:
        raise Failed(f"{name}: compiling {HARNESS}.c failed\n"
                     f"{built.stderr[-4000:]}")
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=0"
    env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
    out = run([f"./{HARNESS}"], where, env, lines)
    if out.returncode != 0 or out.stderr:
        raise Failed(f"{name}: {HARNESS} exited with status "
                     f"{out.returncode}\n{out.stderr[-4000:]}")
    return out.stdout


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
    """Run the decoders on every case.  The reference decoder is run once
    for its answers, which are returned.  Then both are run for the kernel
    to check what is required.  Also returned: the cases that fail for the
    reference decoder, and for the decoder under zlib's reading."""
    def compile_file(name):
        return run(["rocq", "compile", *flags, f"{name}.v"], rocq)

    (rocq / "DeflateCases.v").write_text(case_list(terms, zlib_terms))
    result = compile_file("DeflateCases")
    if result.returncode != 0:
        raise Failed("the Deflate cases do not compile\n"
                     + result.stderr[-4000:])
    require = ("From fvzlib.tests.differential Require Import "
               "DeflateCases.\n")
    (rocq / "DeflateAnswers.v").write_text(
        HEADER + require + PRINT + "Eval vm_compute in answers cases.\n")
    answers, = numbers(compile_file("DeflateAnswers"),
                       "evaluating the decoder", 1)
    if len(answers) != len(terms) or not set(answers) <= {0, 1, 2}:
        raise Failed("Rocq printed something other than one answer for "
                     "each case")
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
        return [CLASSES[a] for a in answers], failing, zlib_failing
    return [CLASSES[a] for a in answers], [], []


def self_test(rocq, flags, cases, terms):
    """The kernel's check can fail: for one case of each kind of
    requirement, a requirement the decoder does not meet is caught."""
    def compiles(name, term, zlib_term=None):
        (rocq / f"{name}.v").write_text(
            case_list([term], [zlib_term] if zlib_term else [])
            + AGREE.format(count=1))
        return run(["rocq", "compile", *flags, f"{name}.v"],
                   rocq).returncode == 0

    wrong = {"Stops": "Rejects", "Rejects": "Stops",
             "Fails": 'Decodes "" 0'}
    tried = []
    for form in ("Decodes", "Stops", "Rejects", "Fails"):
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
                  if t.endswith(", Fails)") != decoded)
        source, answer = zlib_terms[at][1:-1].split(", ", 1)
        other = "Fails" if decoded else 'Decodes "" 0'
        if not compiles("DeflateOne", f"({source}, {answer})"):
            raise Failed(f"self-test: zlib's answer for {cases[at].name} "
                         f"alone does not compile")
        if compiles("DeflateAltered", f"({source}, {other})"):
            raise Failed(f"self-test: for {cases[at].name}, an answer "
                         f"other than zlib's was not caught")


# ---- the check ------------------------------------------------------------

def check(work, variants, rocq, flags, report):
    """Run the fixed set.  `work` has a built copy of zlib for each of
    `variants`, and `rocq` is a directory to compile generated files in."""
    began = time.time()
    differences, cases = fixed_set()
    lines = "".join(f"{c.name} {c.input.hex() or '-'}\n" for c in cases)

    # ---- zlib and puff ----
    outputs = {}
    for name, _, cflags in variants:
        outputs[name] = harness(work / name, name, cflags, lines)
        (work / f"deflate-{name}.txt").write_text(outputs[name])
    first = outputs[variants[0][0]]
    for name in outputs:
        if outputs[name] != first:
            raise Failed(f"the {name} build and the {variants[0][0]} build "
                         f"answer differently; compare build/differential/"
                         f"deflate-{name}.txt and deflate-"
                         f"{variants[0][0]}.txt")
    rows = [line.split() for line in first.splitlines()]
    if [r[0] for r in rows] != [c.name for c in cases]:
        raise Failed(f"{HARNESS} did not print one line for each case")
    zlib, puff, terms, zlib_terms, may = [], [], [], [], []
    for case, row in zip(cases, rows):
        whole, pieces, by_puff = (answer_of(w, case.name) for w in row[1:])
        if whole != pieces:
            raise Failed(f"case {case.name}: zlib answers {whole} given "
                         f"everything at once, and {pieces} given a byte "
                         f"at a time")
        allow = allowed(case, differences)
        judge(case, "zlib", whole, allow["zlib"])
        judge(case, "puff", by_puff, allow["puff"])
        zlib.append(whole)
        puff.append(by_puff)
        may.append(allow)
        terms.append(f'("{case.input.hex()}", '
                     f'{wanted(case, allow["model"])})')
        zlib_terms.append(
            f'("{case.input.hex()}", '
            + (f'Decodes "{whole.data.hex()}" {whole.used}'
               if whole.kind == "decoded" else "Fails") + ")")

    # ---- the model ----
    (rocq / "DeflateHarness.v").write_text(
        (TESTS / "DeflateHarness.v").read_text())
    built = run(["rocq", "compile", *flags, "DeflateHarness.v"], rocq)
    if built.returncode != 0:
        raise Failed("compiling DeflateHarness.v failed\n"
                     + built.stderr[-4000:])
    started = time.time()
    answers, failing, zlib_failing = model(rocq, flags, terms, zlib_terms)
    table = "".join(
        f"{c.name}  model: {a}  zlib: {z}  puff: {p}\n"
        for c, a, z, p in zip(cases, answers, zlib, puff))
    (work / "deflate.txt").write_text(table)
    for case, answer, allow in zip(cases, answers, may):
        if answer not in allow["model"]:
            raise Failed(f"case {case.name}: the model answers {answer}, "
                         f"and the case expects "
                         f"{' or '.join(sorted(allow['model']))}")
    if failing:
        raise Failed("the model decodes these cases, but not to the data "
                     "or the number of bytes used that the case expects: "
                     + ", ".join(cases[i].name for i in failing))
    if zlib_failing:
        raise Failed("zlib and the decoder under zlib's reading do not "
                     "both decode these cases, or decode them differently: "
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
        f"{len(AFTER)} bytes after, and {sources['beginning']} beginnings "
        f"of them")
    report.append(
        "  zlib: the three builds answer the same, the checked build "
        "reports nothing, and inflate answers the same given everything "
        "at once or a byte at a time")
    report.append(
        f"  model: Rocq ran both decoders on all {len(cases)} and its "
        f"kernel checked what each case requires ({seconds} seconds)")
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
    report.append(f"  invalid for one and incomplete for another, which is "
                  f"reported and not a failure: {len(soft)} cases")
    for name, a, z, p in soft:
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
    report.append(f"  self-test: a requirement the decoder does not meet "
                  f"is caught, for each of {', '.join(tried)}")
    report.append(f"  self-test: an answer from zlib that a case does not "
                  f"expect is caught, in {judge_self_test(cases, zlib, may)} "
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
