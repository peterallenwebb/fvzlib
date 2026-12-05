#!/usr/bin/env python3
"""Coverage: which lines of zlib's inflate code the tests reach.

This is not part of the build.  It is the first measurement of criterion
9 of docs/design/milestone-2.md: how much of inflate.c, inffast.c and
inftrees.c the differential test runs.

It builds the patched zlib once more, with the compiler recording which
lines run, and builds the two C programs of tests/differential against
it.  Then it runs, in two stages,

  * the fixed set: every input that `make differential` gives to zlib's
    inflate and uncompress, in every way it gives it.  That is the
    Deflate inputs and the zlib streams, each whole, a byte at a time and
    cut into pieces; the 65,536 header pairs; the calls of uncompress
    with a given room; and the streams compress2 makes;
  * a sample of the campaign: the inputs of the first --shards shards of
    tools/campaign.py, with the seed --seed.

After each stage it asks gcov which lines have run.  It reports, for each
of the three files, how many lines there are and how many are reached,
by the fixed set and by the two stages together.  It lists every line
that is not reached, with the function it is in, and every place where
the code sets a message for bad data, with whether it is reached.

It does not judge the lines.  Which of the unreached lines these calls
could reach and which they could not is for a person to say.

A line is "reached" if it ran at least once.  That says nothing about
which ways through the line were taken.

Run it inside the toolchain container, after `make differential`:

    tools/in-container.sh python3 -B tools/coverage_inflate.py

Writes build/coverage/report.txt and build/coverage/unreached.txt.
"""
import argparse
import collections
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time

import campaign
import deflate_differential as dd
import zlib_differential as zd

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD = ROOT / "build"
DIFFERENTIAL = BUILD / "differential"
WORK = BUILD / "coverage"
TREE = WORK / "zlib"
TESTS = ROOT / "tests" / "differential"
FILES = ("inflate.c", "inffast.c", "inftrees.c")
FLAGS = ["-O0", "-g", "--coverage"]
MESSAGE = "msg = (z_const char *)"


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


def build():
    """zlib and the two programs, with coverage recorded."""
    if WORK.exists():
        shutil.rmtree(WORK)
    WORK.mkdir(parents=True)
    shutil.copytree(BUILD / "zlib-patched", TREE)
    env = dict(os.environ, CFLAGS=" ".join(FLAGS))
    must(run(["./configure"], TREE, env), "./configure")
    must(run(["make", "libz.a"], TREE, env), "make libz.a")
    must(run(["cc", *FLAGS, "-I", ".", "-I", "contrib/puff",
              str(TESTS / f"{dd.HARNESS}.c"), "contrib/puff/puff.c",
              "libz.a", "-o", dd.HARNESS], TREE), "compiling the programs")
    must(run(["cc", *FLAGS, "-I", ".", str(TESTS / f"{zd.HARNESS}.c"),
              "libz.a", "-o", zd.HARNESS], TREE), "compiling the programs")


def give(program, lines, *arguments):
    """Run a program of zlib's side on the lines.  Returns their count."""
    out = run([f"./{program}", *arguments], TREE, text="".join(lines))
    if out.returncode != 0 or out.stderr:
        raise Failed(f"{program} exited with status {out.returncode}\n"
                     f"{out.stderr[-4000:]}")
    return len(lines)


def line_of(name, data, *between):
    return " ".join([name, *(str(b) for b in between),
                     data.hex() or "-"]) + "\n"


def fixed_set():
    """Give zlib every input of the fixed set.  Returns what was given."""
    given = collections.OrderedDict()
    _, deflate = dd.fixed_set()
    given["Deflate inputs"] = give(
        dd.HARNESS, [line_of(c.name, c.input) for c in deflate])
    given["ways of cutting the Deflate inputs"] = give(
        dd.HARNESS, dd.cut_lines(deflate)[0].splitlines(keepends=True),
        "cut")

    asked = zd.requests()
    rows = [line.split() for line in
            (DIFFERENTIAL / "zlib-streams-pristine.txt").read_text()
            .splitlines()]
    if [r[0] for r in rows] != [name for name, _, _ in asked]:
        raise Failed("run `make differential` first")
    made = [(name, data, bytes.fromhex(row[1]))
            for (name, _, data), row in zip(asked, rows)]
    cases = (zd.read_cases(zd.CASES.read_text()) + zd.from_streams(made)
             + zd.wrapped()[1] + zd.from_built())
    given["zlib streams"] = give(
        zd.HARNESS, [line_of(c.name, c.input) for c in cases])
    given["ways of cutting the zlib streams"] = give(
        zd.HARNESS, dd.cut_lines(cases)[0].splitlines(keepends=True), "cut")
    given["header pairs"] = give(
        zd.HARNESS, [line_of(f"header_{cmf:02x}{flg:02x}",
                             bytes([cmf, flg]) + zd.AFTER_HEADER)
                     for cmf in range(256) for flg in range(256)])
    by_name = {c.name: c.input for c in cases}
    calls = []
    for row in (DIFFERENTIAL / "zlib-rooms-pristine.txt").read_text() \
            .splitlines():
        name, _, room = row.split()[0].rpartition("@")
        calls.append(line_of(f"{name}@{room}", by_name[name], room))
    given["calls of uncompress with a given room"] = give(
        zd.HARNESS, calls, "room")
    given["streams made by compress2"] = give(
        zd.HARNESS, [line_of(name, data, level)
                     for name, level, data in asked], "make")
    return given


def campaign_sample(seed, shards):
    """Give zlib the inputs of the first shards of the campaign."""
    count = 0
    for kind in campaign.KINDS:
        seeds = campaign.seeds_of(kind)
        for shard in range(shards):
            inputs = campaign.inputs_of(kind, seed, shard, campaign.SHARD,
                                        seeds)
            count += give(campaign.HARNESS[kind],
                          [line_of(name, data)
                           for name, (_, data) in inputs.items()])
    return count


def lines_run():
    """(file, line) -> (times run, function), for each line of code of the
    three files, as gcov has it now."""
    out = must(run(["gcov", "--json-format", "--stdout",
                    *(f.replace(".c", ".gcda") for f in FILES)], TREE),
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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--shards", type=int, default=20)
    args = parser.parse_args()
    if not (DIFFERENTIAL / "zlib-rooms-pristine.txt").exists():
        print("coverage: ERROR run `make differential` first")
        return 1
    began = time.time()
    report = []

    def say(line):
        report.append(line)
        print(f"coverage: {line}", flush=True)

    build()
    cc = run(["cc", "--version"], ROOT).stdout.splitlines()
    say(f"zlib as patched, built with {' '.join(FLAGS)}, "
        f"{cc[0] if cc else 'an unknown compiler'}")
    given = fixed_set()
    say("the fixed set: " + ", ".join(f"{n} {what}"
                                      for what, n in given.items()))
    first = lines_run()
    sample = campaign_sample(args.seed, args.shards)
    say(f"a sample of the campaign: {sample} inputs, the first "
        f"{args.shards} shards of each kind with seed {args.seed}")
    both = lines_run()

    source = {f: (TREE / f).read_text().splitlines() for f in FILES}
    say("lines of code, lines the fixed set reaches, and lines the fixed "
        "set and the sample reach:")
    for name in FILES + ("all three",):
        keys = [k for k in first if name in (k[0], "all three")]
        a = sum(first[k][0] > 0 for k in keys)
        b = sum(both[k][0] > 0 for k in keys)
        say(f"  {name:11} {len(keys):5}  {a:5} ({100 * a / len(keys):.1f}%)"
            f"  {b:5} ({100 * b / len(keys):.1f}%)")

    # ---- by function ----
    functions = collections.OrderedDict()
    for (name, number), (count, function) in sorted(both.items()):
        entry = functions.setdefault((name, function), [0, 0, 0])
        entry[0] += 1
        entry[1] += first[(name, number)][0] > 0
        entry[2] += count > 0
    say("by function: lines, reached by the fixed set, reached by both")
    for (name, function), (lines, a, b) in functions.items():
        say(f"  {name:11} {function or '?':24} {lines:4} {a:4} {b:4}"
            + ("   never called" if b == 0 else ""))

    # ---- where a message is set ----
    say("where the code sets a message for bad data:")
    for name in FILES:
        for number, text in enumerate(source[name], 1):
            if MESSAGE not in text:
                continue
            # the message is on this line or, if the line is full, the next
            said = re.search(r'"([^"]*)"',
                             text.split(MESSAGE, 1)[1]
                             + source[name][number])
            if (name, number) not in first:
                reached = "not compiled in this configuration"
            elif first[(name, number)][0] > 0:
                reached = "reached by the fixed set"
            elif both[(name, number)][0] > 0:
                reached = "reached by the sample only"
            else:
                reached = "NOT REACHED"
            say(f"  {name}:{number} \"{said.group(1)}\": {reached}")

    # ---- what is not reached ----
    out = []
    for (name, function), (lines, a, b) in functions.items():
        if b == lines:
            continue
        out.append(f"{name}, {function}: {lines - b} of {lines} lines not "
                   f"reached" + (", never called" if b == 0 else "") + "\n")
        if b == 0:
            continue
        for (file, number), (count, where) in sorted(both.items()):
            if file == name and where == function and count == 0:
                out.append(f"  {number:5}  {source[name][number - 1]}\n")
    only_sample = [(k, both[k]) for k in sorted(both)
                   if both[k][0] > 0 and first[k][0] == 0]
    out.append(f"\nreached by the sample and not by the fixed set: "
               f"{len(only_sample)} lines\n")
    for (name, number), (_, function) in only_sample:
        out.append(f"  {name}:{number} ({function})  "
                   f"{source[name][number - 1].strip()}\n")
    (WORK / "unreached.txt").write_text("".join(out))
    say(f"lines the sample reaches and the fixed set does not: "
        f"{len(only_sample)}")
    say(f"time: {round(time.time() - began)} seconds")
    (WORK / "report.txt").write_text("\n".join(report) + "\n")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (Failed, dd.Failed, campaign.Failed) as e:
        print(f"coverage: ERROR {e}")
        sys.exit(1)
