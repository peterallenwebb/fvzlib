#!/usr/bin/env python3
"""Coverage: which lines of zlib's inflate code the tests reach, and what
a sample of the campaign adds.

This is not part of the build.  The build has its own check, in
tools/coverage_differential.py, that the fixed set runs every line of
inflate.c, inffast.c and inftrees.c that is not listed as unreachable.
This tool measures the same way and says more: what each function has,
and what inputs of the campaign reach that the fixed set does not.

It builds the patched zlib once more, with the compiler recording which
lines run, and builds the two C programs of tests/differential against
it.  Then it runs, in two stages,

  * the fixed set: every line that `make differential` gave to the two
    programs, which that test keeps under build/differential/given;
  * a sample of the campaign: the inputs of the first --shards shards of
    tools/campaign.py, with the seed --seed.

After each stage it asks gcov which lines have run.  It reports, for each
of the three files, how many lines there are and how many are reached,
by the fixed set and by the two stages together.  It lists every line
that is not reached, with the function it is in, and every place where
the code sets a message for bad data, with whether it is reached.

It does not judge the lines.  tests/differential/inflate_unreached.txt
has the reasons for those the fixed set does not reach.

A line is "reached" if it ran at least once.  That says nothing about
which ways through the line were taken.

Run it inside the toolchain container, after `make differential`:

    tools/in-container.sh python3 -B tools/coverage_inflate.py

Writes build/coverage/report.txt and build/coverage/unreached.txt.
"""
import argparse
import collections
import pathlib
import sys
import time

import campaign
import coverage_differential as cd
import deflate_differential as dd

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD = ROOT / "build"
DIFFERENTIAL = BUILD / "differential"
WORK = BUILD / "coverage"
TREE = WORK / "zlib"
FILES = cd.FILES


def campaign_sample(seed, shards):
    """Give zlib the inputs of the first shards of the campaign."""
    count = 0
    for kind in campaign.KINDS:
        seeds = campaign.seeds_of(kind)
        for shard in range(shards):
            inputs = campaign.inputs_of(kind, seed, shard, campaign.SHARD,
                                        seeds)
            cd.give(TREE, campaign.HARNESS[kind], [],
                    "".join(f"{name} {data.hex() or '-'}\n"
                            for name, (_, data) in inputs.items()))
            count += len(inputs)
    return count


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--shards", type=int, default=20)
    args = parser.parse_args()
    began = time.time()
    report = []

    def say(line):
        report.append(line)
        print(f"coverage: {line}", flush=True)

    given = cd.given(DIFFERENTIAL)
    cd.build(TREE)
    cc = cd.run(["cc", "--version"], ROOT).stdout.splitlines()
    say(f"zlib as patched, built with {' '.join(cd.FLAGS)}, "
        f"{cc[0] if cc else 'an unknown compiler'}")
    for program, arguments, lines in given:
        cd.give(TREE, program, arguments, lines)
    say("the fixed set, as `make differential` gave it: " + ", ".join(
        f"{len(lines.splitlines())} lines to "
        f"{' '.join([program, *arguments])}"
        for program, arguments, lines in given))
    first = cd.lines_run(TREE)
    sample = campaign_sample(args.seed, args.shards)
    say(f"a sample of the campaign: {sample} inputs, the first "
        f"{args.shards} shards of each kind with seed {args.seed}")
    both = cd.lines_run(TREE)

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
    for name, number, message in cd.message_sites(TREE):
        if (name, number) not in first:
            reached = "not compiled in this configuration"
        elif first[(name, number)][0] > 0:
            reached = "reached by the fixed set"
        elif both[(name, number)][0] > 0:
            reached = "reached by the sample only"
        else:
            reached = "NOT REACHED"
        say(f"  {name}:{number} \"{message}\": {reached}")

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
    except (cd.Failed, dd.Failed, campaign.Failed) as e:
        print(f"coverage: ERROR {e}")
        sys.exit(1)
