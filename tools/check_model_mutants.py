#!/usr/bin/env python3
"""Mutants of the model: change the reference decoders a little and see
that the differential test notices.

A test that never fails proves little.  The differential test compares the
reference decoders with zlib on a fixed set of inputs.  This script asks
how much of the decoders that set pins down.  It makes many small changes
to the Rocq definitions the decoders are made of, one at a time.  Each
changed set of definitions is called a mutant.  For each mutant the script
extracts the decoders to OCaml, as tools/extracted.py does for the real
ones, runs them on the fixed set, and judges their answers as the
differential test judges those of the real decoders.

A mutant is "killed" when the test would fail.  A mutant "survives" when
the test would pass.  A survivor is either the same function as the
original, written another way, or a hole in the test: a wrong decoder that
the fixed set does not tell from the right one.  Each survivor must be
listed in audit/mutants-model.toml, with which of the two it is and why.
The script fails if a survivor is not listed, or if a listed mutant no
longer survives.

What is changed.  The four decoders that are extracted, and every
definition they are computed with: the tables and the codes of Deflate.v,
the decoder of DeflateDecode.v, the checks of zlib's reading, the header
and the checksum of the zlib stream.  Some of those are trusted reading,
which the relation uses too.  Only what follows the `:=` of a `Definition`
or a `Fixpoint` is changed, and only in the files that
tests/extracted/Extract.v needs.

The changes made:

  constant    one number raised or lowered by one
  comparison  <?  by  <=?  and back;  =?  by  <=?  and by  <?
  operator    &&  by  ||  and back;  +  by  -  and back;  *  by  +;
              /  by  *;  mod  by  /
  condition   the condition of one `if` negated
  answer      Bad  by  Short  and back, Invalid by Incomplete and back,
              Zlib_invalid by Zlib_incomplete and back, true by false and
              back

A mutant is dropped, and is not counted as killed or as surviving, if

  * Rocq does not accept it, or
  * Rocq writes the same OCaml for it as for the original.  Then the
    change is not in the decoders: it is in a definition that only the
    relation uses, or it is one Rocq sees through.

What "the test would fail" means.  The script runs no zlib.  It reads the
cases and zlib's answers that `make differential` left in
build/differential, and makes the comparisons that
tools/deflate_differential.py and tools/zlib_differential.py make there
on the answers of the extracted program:

  * the decoder of the RFCs' reading answers as each case expects;
  * the decoder of zlib's reading agrees with zlib;
  * for the zlib stream, both answer as zlib for all 65536 pairs of header
    bytes.

A mutant whose program stops with an error or runs out of time or memory
on the fixed set is killed too, and is counted apart.

What is not done.  The test also has Rocq's kernel run the Rocq decoders
on the fixed set, to tie the extracted program to them.  For a mutant
that is left out: only the extracted program is run.  So a kill here
trusts extraction, as the campaign does.

How a mutant is built.  The specification files are compiled with
`rocq compile -vos`, which skips the proofs.  A mutant does not have to
keep the proofs, only to be accepted as definitions, and the statements
of the lemmas still have to make sense.  Rocq will not extract from files
compiled so, and the script gives them the names of fully compiled files
to make it.  That is a trick, and it is checked on every run: for the
unchanged files it must give exactly the OCaml that the fully compiled
ones give.

A run can be made in parts, for machines with few processors.  With
--part K/N only the mutants of part K of N are tried: those whose place
in the whole list, counted from 0, leaves K-1 when divided by N.  The N
parts together try every mutant once.  A part requires of the list of
survivors what a whole run requires, for the mutants it tries, and each
part fails if a listed name is no mutant at all.  A part writes its
report to build/mutants/model-part-K-of-N.txt.

Run inside the toolchain container, after `make` and `make differential`:

    tools/in-container.sh make model-mutants

Usage: tools/check_model_mutants.py [--jobs N] [--only REGEX] [--part K/N]
                                    [--list] [--keep]
"""
import argparse
import concurrent.futures
import multiprocessing
import os
import pathlib
import re
import resource
import shutil
import subprocess
import sys
import time
import tomllib

import check_differential
import deflate_differential as dd
import extracted
import zlib_differential as zd

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD = ROOT / "build"
SPEC = ROOT / "spec" / "format"
LIBRARY = "fvzlib.format"
SAVED = BUILD / "differential"
WORK = BUILD / "mutants" / "model"
REPORT = BUILD / "mutants" / "model.txt"
ALLOW = ROOT / "audit" / "mutants-model.toml"
KINDS = ("same", "hole")

SHORT = 1024            # inputs up to this many bytes are given first
MEMORY = 4 << 30        # the most a mutant's program may use, in bytes
PATIENCE = 20           # times as long as the unchanged program may take

COMPARISONS = {"<?": ["<=?"], "<=?": ["<?"], "=?": ["<=?", "<?"]}
OPERATORS = {"&&": ["||"], "||": ["&&"], "+": ["-"], "-": ["+"], "*": ["+"],
             "/": ["*"], "mod": ["/"]}
ANSWERS = {"Bad": "Short", "Short": "Bad", "Invalid": "Incomplete",
           "Incomplete": "Invalid", "Zlib_invalid": "Zlib_incomplete",
           "Zlib_incomplete": "Zlib_invalid", "true": "false",
           "false": "true"}
SITE = re.compile(r"""
    (?P<number>(?<![\w.'])\d+(?![\w.']))
  | (?<=\s)(?P<operator><=\?|<\?|=\?|&&|\|\||\+|-|\*|/|mod)(?=\s)
  | (?P<answer>\b(?:Bad|Short|Invalid|Incomplete|Zlib_invalid
                    |Zlib_incomplete|true|false)\b)
  | (?P<word>\b(?:if|then)\b)
""", re.VERBOSE)


class Failed(Exception):
    pass


# ---- reading Rocq ---------------------------------------------------------

def without_comments(text):
    """The text with every comment turned to spaces, so that places in it
    are places in the file."""
    out, depth, at = [], 0, 0
    while at < len(text):
        two = text[at:at + 2]
        if two == "(*":
            depth += 1
            out.append("  ")
            at += 2
        elif two == "*)" and depth:
            depth -= 1
            out.append("  ")
            at += 2
        else:
            c = text[at]
            out.append(c if not depth or c == "\n" else " ")
            at += 1
    if depth:
        raise Failed("a comment does not end")
    return "".join(out)


def sentences(clean):
    """(start, end) of each sentence: it ends at a full stop that white
    space or the end of the file follows."""
    start = 0
    for m in re.finditer(r"\.(?=\s|$)", clean):
        yield start, m.end()
        start = m.end()


def needs(text):
    """The files of the library that a file asks for."""
    found = []
    for m in re.finditer(r"From\s+" + re.escape(LIBRARY)
                         + r"\s+Require\s+Import\s+([\w\s]+?)\.(?=\s)",
                         without_comments(text)):
        found += m.group(1).split()
    return found


def order_of(roots):
    """The files that the roots need, each after those it needs, and for
    each the files it needs, directly or not."""
    order, all_needs = [], {}

    def visit(name):
        if name in all_needs:
            return
        direct = needs((SPEC / f"{name}.v").read_text())
        all_needs[name] = set()
        for other in direct:
            visit(other)
            all_needs[name] |= {other} | all_needs[other]
        order.append(name)

    for root in roots:
        visit(root)
    return order, all_needs


def position(text, offset):
    line = text.count("\n", 0, offset) + 1
    return line, offset - (text.rfind("\n", 0, offset) + 1) + 1


def mutants_of(name, text):
    """The mutants of one file: (definition, line, column, change, start,
    end, new text)."""
    clean = without_comments(text)
    found = []
    for start, end in sentences(clean):
        head = re.match(r"\s*(?:Definition|Fixpoint)\s+(\w+)",
                        clean[start:end])
        body = clean.find(":=", start, end)
        if not head or body < 0:
            continue
        sites, opened = [], []
        for m in SITE.finditer(clean, body + 2, end):
            word = m.group()
            if m.lastgroup == "number":
                value = int(word)
                changes = [str(value + 1)] + ([str(value - 1)] if value else [])
                sites.append([(m.start(), m.end(), word, new, new)
                              for new in changes])
            elif m.lastgroup == "operator":
                sites.append([(m.start(), m.end(), word, new, new)
                              for new in COMPARISONS.get(word, [])
                              + OPERATORS.get(word, [])])
            elif m.lastgroup == "answer":
                sites.append([(m.start(), m.end(), word, ANSWERS[word],
                               ANSWERS[word])])
            elif word == "if":
                opened.append((len(sites), m.end()))
                sites.append(None)
            elif opened:
                at, begins = opened.pop()
                condition = text[begins:m.start()]
                sites[at] = [(begins, m.start(), "if",
                              f" negb ({condition.strip()}) ", "if not")]
        for n, site in enumerate(s for s in sites if s):
            for begins, ends, old, new, shown in site:
                line, column = position(text, begins)
                found.append({
                    "name": f"{name}.{head.group(1)} {n + 1}: {old} to {shown}",
                    "file": name, "line": line, "column": column,
                    "text": text[:begins] + new + text[ends:]})
    return found


# ---- what the test requires -----------------------------------------------

def rows_of(name):
    path = SAVED / name
    if not path.exists():
        raise Failed(f"no build/differential/{name}; run `make "
                     f"differential` first")
    return [line.split() for line in path.read_text().splitlines()]


def named(rows, names, what):
    if [row[0] for row in rows] != names:
        raise Failed(f"what `make differential` left for {what} is not for "
                     f"the cases there are now; run `make differential` "
                     f"again")
    return rows


def requirements():
    """The stages of the test.  A stage is (kind of decoders, inputs, a
    function that fails unless the two answers for an input are what the
    test requires).  The short inputs come first, so that most mutants
    are killed early."""
    first = check_differential.VARIANTS[0][0]

    differences, cases = dd.fixed_set()
    rows = named(rows_of(f"deflate-{first}.txt"), [c.name for c in cases],
                 "Deflate")
    deflate = {}
    for case, row in zip(cases, rows):
        zlib = dd.answer_of(row[1], case.name)
        dd.settle(case, zlib)
        deflate[case.name] = (case, dd.allowed(case, differences)["model"],
                              zlib)

    def judge_deflate(name, by_model, by_zlib_reading):
        case, may, zlib = deflate[name]
        dd.judge_model(case, by_model, may)
        dd.agree(case, by_zlib_reading, zlib)

    asked = zd.requests()
    made = zd.made_of(asked, named(rows_of(f"zlib-streams-{first}.txt"),
                                   [name for name, _, _ in asked],
                                   "the streams"))
    differences, zcases = zd.fixed_set(made)
    rows = named(rows_of(f"zlib-cases-{first}.txt"),
                 [c.name for c in zcases], "the zlib stream")
    stream = {}
    for case, row in zip(zcases, rows):
        zlib = zd.one_answer(row)
        zd.settle(case, zlib)
        stream[case.name] = (case, zd.allowed(case, differences)["model"],
                             zlib)

    def judge_stream(name, by_model, by_zlib_reading):
        case, may, zlib = stream[name]
        zd.judge_model(case, by_model, may)
        zd.agree(case, by_zlib_reading, zlib)

    pairs = [(cmf, flg) for cmf in range(256) for flg in range(256)]
    headers = [(f"header_{cmf:02x}{flg:02x}",
                bytes([cmf, flg]) + zd.AFTER_HEADER) for cmf, flg in pairs]
    rows = named(rows_of(f"zlib-headers-{first}.txt"),
                 [name for name, _ in headers], "the headers")
    digit = {row[0]: zd.header_digit(row[0], zd.one_answer(row))
             for row in rows}

    def judge_header(name, by_model, by_zlib_reading):
        for who, answer in (("the RFCs'", by_model),
                            ("zlib's", by_zlib_reading)):
            if zd.extracted_digit(answer) != digit[name]:
                raise zd.Failed(f"{name}: zlib and the decoder of {who} "
                                f"reading answer differently: the decoder "
                                f"answers {answer}")

    def inputs(some, short):
        return sorted(((c.name, c.input) for c in some
                       if (len(c.input) <= SHORT) == short),
                      key=lambda pair: len(pair[1]))

    return [("deflate", inputs(cases, True), judge_deflate),
            ("zlib", inputs(zcases, True), judge_stream),
            ("zlib", headers, judge_header),
            ("deflate", inputs(cases, False), judge_deflate),
            ("zlib", inputs(zcases, False), judge_stream)]


def limit_memory():
    resource.setrlimit(resource.RLIMIT_DATA, (MEMORY, MEMORY))


def verdict(decoders, stages, allowed_seconds):
    """What the test makes of a program: None if it passes, or else
    (how it fails, on what)."""
    for (kind, inputs, judge), seconds in zip(stages, allowed_seconds):
        try:
            answers = decoders.ask(kind, inputs, timeout=seconds,
                                   before=limit_memory)
        except subprocess.TimeoutExpired:
            return ("time", f"more than {round(seconds)} seconds on "
                            f"{len(inputs)} inputs of {kind}")
        except extracted.Failed as e:
            return ("error", " ".join(str(e).split())[:200])
        for (name, _), (by_model, by_zlib_reading) in zip(inputs, answers):
            try:
                judge(name, by_model, by_zlib_reading)
            except (dd.Failed, zd.Failed) as e:
                return ("answer", " ".join(str(e).split())[:300])
    return None


# ---- building -------------------------------------------------------------

def run(cmd, cwd, timeout=600):
    return subprocess.run(cmd, cwd=cwd, text=True, timeout=timeout,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def compile_without_proofs(where, name):
    """Compile one file of the library, skipping proofs, and give the
    result the name of a fully compiled file too."""
    done = run(["rocq", "compile", "-vos", "-Q", ".", LIBRARY, f"{name}.v"],
               where)
    if done.returncode == 0:
        shutil.copy(where / f"{name}.vos", where / f"{name}.vo")
    return done


def flags(where):
    return ["-Q", str(where), LIBRARY]


def baseline(order):
    """Build the unchanged decoders the way mutants are built, and
    require the OCaml to be what the fully compiled files give."""
    if WORK.exists():
        shutil.rmtree(WORK)
    library = WORK / "base" / "format"
    library.mkdir(parents=True)
    for name in order:
        shutil.copy(SPEC / f"{name}.v", library)
        done = compile_without_proofs(library, name)
        if done.returncode != 0:
            raise Failed(f"{name}.v does not compile without its proofs\n"
                         f"{done.stderr[-2000:]}")
    extracted.extract(WORK / "base" / "program", flags(library))
    extracted.extract(WORK / "real", flags(SPEC))
    for part in ("decoders.ml", "decoders.mli"):
        if ((WORK / "base" / "program" / part).read_bytes()
                != (WORK / "real" / part).read_bytes()):
            raise Failed(f"for the unchanged files, Rocq writes another "
                         f"{part} from the files compiled without proofs "
                         f"than from those fully compiled")
    return extracted.Decoders(WORK / "base" / "program", None, extracted=True)


# What every mutant needs, set once before the processes that try them are
# started, which then have it too: the order of the files and what each
# needs, the stages of the test, and how long each may take.
SHARED = {}


def try_one(index, mutant, keep):
    """Build one mutant and judge it.  Returns (outcome, detail)."""
    order, all_needs = SHARED["order"], SHARED["needs"]
    stages, allowed_seconds = SHARED["stages"], SHARED["seconds"]
    where = WORK / f"m{index:05d}"
    try:
        shutil.copytree(WORK / "base" / "format", where / "format")
        library = where / "format"
        (library / f"{mutant['file']}.v").write_text(mutant["text"])
        for name in order[order.index(mutant["file"]):]:
            if name != mutant["file"] and mutant["file"] not in all_needs[name]:
                continue
            done = compile_without_proofs(library, name)
            if done.returncode != 0:
                error = " ".join(done.stderr.split())
                return ("rejected", f"{name}.v: {error[-200:]}")
        try:
            extracted.extract(where / "program", flags(library))
        except extracted.Failed as e:
            return ("rejected", f"Extract.v: {' '.join(str(e).split())[-200:]}")
        if all((where / "program" / part).read_bytes()
               == (WORK / "base" / "program" / part).read_bytes()
               for part in ("decoders.ml", "decoders.mli")):
            return ("unchanged", "")
        decoders = extracted.Decoders(where / "program", None, extracted=True)
        found = verdict(decoders, stages, allowed_seconds)
        if found is None:
            return ("survives", "")
        return (f"killed-{found[0]}", found[1])
    finally:
        if not keep:
            shutil.rmtree(where, ignore_errors=True)


# ---- the list of survivors ------------------------------------------------

def read_list():
    """name -> (same or hole, reason) for each listed survivor."""
    if not ALLOW.exists():
        return {}
    listed = {}
    for entry in tomllib.loads(ALLOW.read_text()).get("survivors", []):
        kind, reason = entry.get("kind"), entry.get("reason", "").strip()
        if kind not in KINDS or not reason or not entry.get("names"):
            raise Failed(f"{ALLOW.name}: an entry needs a kind, which is "
                         f"one of {' and '.join(KINDS)}, a reason, and "
                         f"names")
        for name in entry["names"]:
            if name in listed:
                raise Failed(f"{ALLOW.name}: {name} is listed twice")
            listed[name] = (kind, reason)
    return listed


# ---- the run --------------------------------------------------------------

def part_of(text):
    """(K, N) of --part K/N."""
    m = re.fullmatch(r"(\d+)/(\d+)", text)
    if not m or not 1 <= int(m.group(1)) <= int(m.group(2)):
        raise argparse.ArgumentTypeError("K/N, with K from 1 to N")
    return int(m.group(1)), int(m.group(2))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--jobs", type=int,
                        default=max(1, (os.cpu_count() or 2) // 2))
    parser.add_argument("--only", help="mutants whose name matches")
    parser.add_argument("--part", type=part_of,
                        help="K/N: only part K of N of the mutants")
    parser.add_argument("--list", action="store_true",
                        help="list the mutants and stop")
    parser.add_argument("--keep", action="store_true",
                        help="keep each mutant's directory")
    args = parser.parse_args()

    roots = needs((extracted.SOURCES / "Extract.v").read_text())
    order, all_needs = order_of(roots)
    mutants = []
    for name in order:
        mutants += mutants_of(name, (SPEC / f"{name}.v").read_text())
    names = [m["name"] for m in mutants]
    if len(set(names)) != len(names):
        raise Failed("two mutants have the same name")
    whole = len(mutants)
    report = REPORT
    if args.part:
        k, n = args.part
        mutants = [m for i, m in enumerate(mutants) if i % n == k - 1]
        report = REPORT.with_name(f"model-part-{k}-of-{n}.txt")
    if args.only:
        mutants = [m for m in mutants if re.search(args.only, m["name"])]
    if args.list:
        for m in mutants:
            print(f"{m['file']}.v:{m['line']}:{m['column']}  {m['name']}")
        print(f"model-mutants: {len(mutants)} mutants in "
              f"{len({m['file'] for m in mutants})} files")
        return 0
    listed = read_list()

    began = time.time()
    stages = requirements()
    decoders = baseline(order)
    allowed_seconds = []
    for kind, inputs, judge in stages:
        started = time.time()
        found = verdict(decoders, [(kind, inputs, judge)], [1800])
        if found is not None:
            raise Failed(f"the unchanged decoders do not pass: {found[1]}")
        allowed_seconds.append(max(30, PATIENCE * (time.time() - started)))
    print(f"model-mutants: the unchanged decoders pass, on "
          f"{sum(len(inputs) for _, inputs, _ in stages)} inputs in "
          f"{len(stages)} stages; {len(mutants)} mutants to try, "
          f"{args.jobs} at a time", flush=True)

    SHARED.update(order=order, needs=all_needs, stages=stages,
                  seconds=allowed_seconds)
    results = [None] * len(mutants)
    with concurrent.futures.ProcessPoolExecutor(
            args.jobs, multiprocessing.get_context("fork")) as pool:
        futures = {pool.submit(try_one, i, m, args.keep): i
                   for i, m in enumerate(mutants)}
        for done, future in enumerate(
                concurrent.futures.as_completed(futures), 1):
            results[futures[future]] = future.result()
            if done % 50 == 0:
                print(f"model-mutants: {done} of {len(mutants)} tried, "
                      f"{round(time.time() - began)} seconds", flush=True)

    # ---- the report ----
    count = {}
    lines = []
    for m, (outcome, detail) in zip(mutants, results):
        count[outcome] = count.get(outcome, 0) + 1
        lines.append(f"{outcome:14} {m['file']}.v:{m['line']}:{m['column']}  "
                     f"{m['name']}" + (f"\n{'':14} {detail}" if detail else ""))
    report.parent.mkdir(parents=True, exist_ok=True)
    report.write_text("\n".join(lines) + "\n")

    survivors = [m["name"] for m, (outcome, _) in zip(mutants, results)
                 if outcome == "survives"]
    tried = {m["name"] for m in mutants}
    unlisted = [name for name in survivors if name not in listed]
    stale = [name for name in listed
             if name in tried and name not in survivors]
    unknown = [name for name in listed if name not in set(names)]
    killed = sum(n for outcome, n in count.items()
                 if outcome.startswith("killed"))
    alive = killed + len(survivors)

    say = lambda text: print(f"model-mutants: {text}")
    say(f"{len(mutants)} mutants"
        + (f" of {whole}" if len(mutants) != whole else "")
        + (f", part {args.part[0]} of {args.part[1]}," if args.part else "")
        + f" in {len({m['file'] for m in mutants})} files")
    say(f"  {count.get('rejected', 0)} that Rocq does not accept, and "
        f"{count.get('unchanged', 0)} for which it writes the same OCaml: "
        f"dropped")
    say(f"  {alive} that change the decoders: {killed} killed, "
        f"{len(survivors)} survive"
        + (f" ({100 * killed / alive:.1f}% killed)" if alive else ""))
    say(f"  killed by an answer {count.get('killed-answer', 0)}, by an "
        f"error of the program {count.get('killed-error', 0)}, by running "
        f"out of time {count.get('killed-time', 0)}")
    by_kind = {kind: sum(1 for name in survivors
                         if listed.get(name, ("",))[0] == kind)
               for kind in KINDS}
    say(f"  survivors listed as the same function {by_kind['same']}, as a "
        f"hole in the test {by_kind['hole']}, not listed {len(unlisted)}")
    say(f"  every mutant is in {report.relative_to(ROOT)}")
    say(f"  time: {round(time.time() - began)} seconds")
    for name in unlisted:
        say(f"ERROR survives and is not in {ALLOW.name}: {name}")
    for name in stale:
        say(f"ERROR listed in {ALLOW.name} and does not survive: {name}")
    for name in unknown:
        say(f"ERROR listed in {ALLOW.name} and is no mutant: {name}")
    if unlisted or stale or unknown:
        return 1
    say("every survivor is listed" if len(mutants) == whole
        else "every survivor among these is listed")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (Failed, dd.Failed, zd.Failed, extracted.Failed) as e:
        print(f"model-mutants: ERROR {e}")
        sys.exit(1)
