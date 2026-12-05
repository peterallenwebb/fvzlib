#!/usr/bin/env python3
"""Coverage: the differential test runs every line of zlib's inflate code
that is not listed as unreachable.

This is the part of `make differential` that checks the test itself.
tools/check_differential.py calls check() here, after the parts that are
about Deflate and about the zlib stream.

Those two parts keep, under build/differential/given, every line they
give to the two C programs of tests/differential, with the argument the
program had.  This part

  * builds the patched zlib once more, with the compiler recording which
    lines run, and builds the two programs against it;
  * gives the programs the same lines again, in the same order;
  * asks gcov which lines of inflate.c, inffast.c and inftrees.c ran;
  * compares the lines that did not run with the list of
    tests/differential/inflate_unreached.txt, which has a reason for each.

What must hold, or the test fails:

  * every line of code that did not run is on the list, once;
  * every line on the list is a line of code that did not run, and every
    function on the list has no line that ran;
  * every place where the code sets a message for bad data either ran,
    or is on the list, or is listed as left out by the compiler and is
    indeed not a line of code as built;
  * every reason of the list is used, and nothing on the list is there
    for no line.

What this does not show.  A line counts as run if it ran once: nothing
is known of which ways through it were taken, or with what values.  The
reasons of the list are a person's reading, and nothing checks that a
listed line cannot be reached.  The build that is measured is not one of
the three that the test compares: it has no optimization, so that the
compiler's lines are the source's lines.

Writes build/differential/coverage.txt, with each line that did not run.
"""
import dataclasses
import json
import os
import pathlib
import re
import shutil
import subprocess
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
TESTS = ROOT / "tests" / "differential"
LIST = TESTS / "inflate_unreached.txt"
PATCHED = ROOT / "build" / "zlib-patched"
FILES = ("inflate.c", "inffast.c", "inftrees.c")
FLAGS = ["-O0", "-g", "--coverage"]
MESSAGE = "msg = (z_const char *)"
PROGRAMS = {"deflate_cases": ["-I", "contrib/puff", "contrib/puff/puff.c"],
            "zlib_cases": []}


class Failed(Exception):
    pass


def run(cmd, cwd, env=None, text=None, timeout=3600):
    return subprocess.run(cmd, cwd=cwd, env=env, input=text, text=True,
                          timeout=timeout, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)


def must(result, what):
    if result.returncode != 0:
        raise Failed(f"{what} failed\n{result.stdout[-2000:]}"
                     f"{result.stderr[-4000:]}")
    return result


# ---- what the test gives to zlib ------------------------------------------

def record(work, program, arguments, lines):
    """Keep lines that are given to a program of zlib's side, so that
    they can be given again to the build that records which lines run."""
    where = work / "given"
    where.mkdir(exist_ok=True)
    count = len(list(where.iterdir()))
    name = ".".join([f"{count:02}", program, *(arguments or ["plain"])])
    (where / f"{name}.txt").write_text(lines)


def forget(work):
    if (work / "given").exists():
        shutil.rmtree(work / "given")


def given(work):
    """(program, arguments, lines) for each record, in order."""
    files = sorted((work / "given").glob("*.txt"))
    if not files:
        raise Failed("nothing was kept of what the test gives to zlib; run "
                     "`make differential`")
    out = []
    for file in files:
        _, program, *arguments = file.name[:-len(".txt")].split(".")
        if program not in PROGRAMS:
            raise Failed(f"{file.name}: no program {program}")
        out.append((program, [a for a in arguments if a != "plain"],
                    file.read_text()))
    return out


# ---- the build that records which lines run -------------------------------

def build(tree):
    """zlib as patched and the two programs, in `tree`, with coverage
    recorded.  Anything there before is removed, so every count starts
    at nothing."""
    if tree.exists():
        shutil.rmtree(tree)
    tree.parent.mkdir(parents=True, exist_ok=True)
    shutil.copytree(PATCHED, tree)
    env = dict(os.environ, CFLAGS=" ".join(FLAGS))
    must(run(["./configure"], tree, env), "./configure")
    must(run(["make", "libz.a"], tree, env), "make libz.a")
    for program, more in PROGRAMS.items():
        must(run(["cc", *FLAGS, "-I", ".", *more,
                  str(TESTS / f"{program}.c"), "libz.a", "-o", program],
                 tree), f"compiling {program}.c")


def give(tree, program, arguments, lines):
    out = run([f"./{program}", *arguments], tree, text=lines)
    if out.returncode != 0 or out.stderr:
        raise Failed(f"{program} exited with status {out.returncode}\n"
                     f"{out.stderr[-4000:]}")


def lines_run(tree):
    """(file, line) -> (times run, function), for each line of code of the
    three files, as gcov has it now."""
    out = must(run(["gcov", "--json-format", "--stdout",
                    *(f.replace(".c", ".gcda") for f in FILES)], tree),
               "gcov")
    found = {}
    for document in out.stdout.splitlines():
        if not document.strip():
            continue
        for entry in json.loads(document)["files"]:
            name = pathlib.Path(entry["file"]).name
            if name not in FILES:
                continue
            for line in entry["lines"]:
                key = (name, line["line_number"])
                count, function = found.get(key, (0, None))
                found[key] = (count + line["count"],
                              line.get("function_name", function))
    if {f for f, _ in found} != set(FILES):
        raise Failed("gcov did not report on the three files")
    return found


def message_sites(tree):
    """(file, line, message) for each place that sets a message for bad
    data."""
    sites = []
    for name in FILES:
        source = (tree / name).read_text().splitlines()
        for number, text in enumerate(source, 1):
            if MESSAGE in text:
                # the message is on this line or, if it is full, the next
                said = re.search(r'"([^"]*)"', text.split(MESSAGE, 1)[1]
                                 + source[number])
                sites.append((name, number, said.group(1)))
    return sites


# ---- the list -------------------------------------------------------------

@dataclasses.dataclass
class Listed:
    whys: dict          # key -> the reason in words
    functions: list     # (file, name, key)
    ranges: list        # (file, first, last, key)
    absent: list        # (file, first, last, key)


def read_list(text):
    listed, key = Listed({}, [], [], []), None

    def span(word, where):
        m = re.fullmatch(r"(\d+)(?:-(\d+))?", word)
        if not m or int(m.group(2) or m.group(1)) < int(m.group(1)):
            raise Failed(f"{where}: {word} is not a line or lines")
        return int(m.group(1)), int(m.group(2) or m.group(1))

    for number, line in enumerate(text.splitlines(), 1):
        where = f"{LIST.name}:{number}"
        words = line.split("#")[0].split()
        if not words:
            continue
        if line[0].isspace():
            if key is None:
                raise Failed(f"{where}: words that belong to no reason")
            listed.whys[key] = (listed.whys[key] + " "
                                + " ".join(words)).strip()
            continue
        key = None
        if words[0] == "why" and len(words) == 2:
            key = words[1]
            if key in listed.whys:
                raise Failed(f"{where}: the reason {key} is given twice")
            listed.whys[key] = ""
        elif words[0] == "function" and len(words) == 4:
            listed.functions.append(tuple(words[1:]))
        elif words[0] in ("lines", "absent") and len(words) == 4:
            first, last = span(words[2], where)
            (listed.ranges if words[0] == "lines"
             else listed.absent).append((words[1], first, last, words[3]))
        else:
            raise Failed(f"{where}: cannot read this line")
    return listed


def problems(found, listed, sites):
    """What is wrong between the lines that ran and the list: nothing, if
    the test is to pass.  `found` is of lines_run()."""
    wrong = []
    for key, words in listed.whys.items():
        if not words:
            wrong.append(f"the reason {key} is not said in words")
    used = set()
    covered = {}        # (file, line) -> (the entry that lists it, key)

    def cover(place, entry, key):
        if key not in listed.whys:
            wrong.append(f"{entry}: there is no reason {key}")
        used.add(key)
        if place in covered:
            wrong.append(f"{place[0]}:{place[1]} is listed twice, by "
                         f"{covered[place][0]} and by {entry}")
        covered[place] = (entry, key)

    for file, name, key in listed.functions:
        entry = f"function {file} {name}"
        inside = [p for p, (_, function) in found.items()
                  if p[0] == file and function == name]
        if not inside:
            wrong.append(f"{entry}: no such function has lines of code")
        for place in inside:
            cover(place, entry, key)
    for file, first, last, key in listed.ranges:
        entry = f"lines {file} {first}-{last}"
        inside = [p for p in found if p[0] == file and first <= p[1] <= last]
        if not inside:
            wrong.append(f"{entry}: no line of code is there")
        for place in inside:
            cover(place, entry, key)
    for place in sorted(covered):
        if found[place][0] > 0:
            wrong.append(f"{place[0]}:{place[1]} is listed, by "
                         f"{covered[place][0]}, and it is reached: take it "
                         f"off the list")
    for place in sorted(found):
        if found[place][0] == 0 and place not in covered:
            wrong.append(f"{place[0]}:{place[1]}, in "
                         f"{found[place][1] or 'no function'}, is not "
                         f"reached and is not listed")

    left_out = {}
    for file, first, last, key in listed.absent:
        entry = f"absent {file} {first}-{last}"
        if key not in listed.whys:
            wrong.append(f"{entry}: there is no reason {key}")
        used.add(key)
        for place in found:
            if place[0] == file and first <= place[1] <= last:
                wrong.append(f"{entry}: {file}:{place[1]} is a line of "
                             f"code as built")
        inside = [(f, n) for f, n, _ in sites if f == file
                  and first <= n <= last]
        if not inside:
            wrong.append(f"{entry}: no message for bad data is set there")
        for place in inside:
            left_out[place] = key
    for file, number, message in sites:
        if (file, number) not in found and (file, number) not in left_out:
            wrong.append(f"{file}:{number}, which sets the message "
                         f"\"{message}\", is not a line of code as built "
                         f"and is not listed as absent")
    for key in listed.whys:
        if key not in used:
            wrong.append(f"the reason {key} is used for no line")
    return wrong, covered, left_out


def self_test(found, listed, sites):
    """The comparison can fail.  Each trial changes what ran or what is
    listed, and the change must be found."""
    def count(found, listed):
        return len(problems(found, listed, sites)[0])

    reached = next(p for p in sorted(found) if found[p][0] > 0)
    unreached = next(p for p in sorted(found) if found[p][0] == 0)
    site = next((f, n) for f, n, _ in sites if found.get((f, n), (0,))[0])
    change = dataclasses.replace
    with_line = lambda place, n: {**found, place: (n, found[place][1])}
    absent = listed.absent[0]
    trials = {
        "a line that is reached and now is not":
            (with_line(reached, 0), listed),
        "a place that sets a message and now is not reached":
            (with_line(site, 0), listed),
        "a listed line that now is reached":
            (with_line(unreached, 1), listed),
        "a function taken off the list":
            (found, change(listed, functions=listed.functions[1:])),
        "lines taken off the list":
            (found, change(listed, ranges=listed.ranges[1:])),
        "lines listed twice":
            (found, change(listed, ranges=listed.ranges + listed.ranges[:1])),
        "lines listed where no code is":
            (found, change(listed, ranges=listed.ranges
                           + [(FILES[0], 1, 1, listed.ranges[0][3])])),
        "a reason that is not given":
            (found, change(listed, whys={k: v for k, v in listed.whys.items()
                                         if k != listed.ranges[0][3]})),
        "an absent place taken off the list":
            (found, change(listed, absent=listed.absent[1:])),
        "an absent place that is a line of code":
            (found, change(listed, absent=listed.absent
                           + [(reached[0], reached[1], reached[1],
                               absent[3])])),
    }
    if count(found, listed) != 0:
        raise Failed("self-test: the comparison finds something wrong "
                     "before anything is changed")
    for what, (changed, other) in trials.items():
        if count(changed, other) == 0:
            raise Failed(f"self-test: {what} was not found")
    return len(trials)


# ---- the check ------------------------------------------------------------

def measure(work, tree):
    """Build, give again what the test gave, and return what ran and how
    much was given."""
    build(tree)
    count = 0
    for program, arguments, lines in given(work):
        give(tree, program, arguments, lines)
        count += len(lines.splitlines())
    return lines_run(tree), count


def table(found, covered, left_out, sites, tree):
    """The lines that did not run, for a reader."""
    source = {f: (tree / f).read_text().splitlines() for f in FILES}
    out = []
    for place in sorted(covered):
        file, number = place
        out.append(f"{file}:{number:<5} {covered[place][1]:15} "
                   f"{found[place][1] or '':22} {source[file][number - 1]}\n")
    out.append("\nwhere the code sets a message for bad data:\n")
    for file, number, message in sites:
        place = (file, number)
        how = (f"not compiled: {left_out[place]}" if place in left_out
               else "reached" if found[place][0]
               else f"not reached: {covered[place][1]}")
        out.append(f"{file}:{number:<5} \"{message}\": {how}\n")
    return "".join(out)


def check(work, report):
    began = time.time()
    tree = work / "coverage"
    found, count = measure(work, tree)
    listed = read_list(LIST.read_text())
    sites = message_sites(tree)
    wrong, covered, left_out = problems(found, listed, sites)
    if wrong:
        raise Failed(f"the lines of zlib's inflate code that the test does "
                     f"not run are not those of "
                     f"{LIST.relative_to(ROOT)}:\n  "
                     + "\n  ".join(wrong[:40])
                     + (f"\n  and {len(wrong) - 40} more"
                        if len(wrong) > 40 else ""))
    (work / "coverage.txt").write_text(
        table(found, covered, left_out, sites, tree))

    report.append(
        f"coverage: zlib as patched, built once more with "
        f"{' '.join(FLAGS)}, and given again the {count} lines that the "
        f"two parts above gave to zlib")
    for name in FILES + ("all three",):
        keys = [k for k in found if name in (k[0], "all three")]
        reached = sum(found[k][0] > 0 for k in keys)
        report.append(f"  {name:11} {len(keys):5} lines of code, {reached:5} "
                      f"reached ({100 * reached / len(keys):.1f}%)")
    by_key = {}
    for _, key in covered.values():
        by_key[key] = by_key.get(key, 0) + 1
    report.append(
        f"  every line that is not reached, {len(covered)} of them, is "
        f"listed with a reason in {LIST.relative_to(ROOT)}, and no listed "
        f"line is reached")
    report.append("  by reason: " + ", ".join(
        f"{key} {by_key[key]}" for key in listed.whys if key in by_key))
    reached = sum(found.get((f, n), (0,))[0] > 0 for f, n, _ in sites)
    unreached = [(f, n) for f, n, _ in sites
                 if (f, n) in found and found[(f, n)][0] == 0]
    report.append(
        f"  places that set a message for bad data: {len(sites)}, of "
        f"which {reached} are reached, {len(unreached)} are listed as "
        f"not reached, and {len(left_out)} are left out by the compiler")
    report.append(f"  self-test: a difference between what ran and the "
                  f"list is found, in {self_test(found, listed, sites)} ways")
    report.append(f"  time: {round(time.time() - began)} seconds")
