#!/usr/bin/env python3
"""What inflateEnd gives back, with a dictionary and without, tried
against pristine zlib.

For step 7 of the design of Milestone 4.  The draft DLife.v says of a
stream that may be given a dictionary what `lives` of
spikes/streamobligations says of one that is not: inflateEnd returns
Z_OK and gives back the state once, and the window once if the
allocator granted it and not otherwise.  With a dictionary the window
is asked for by inflateSetDictionary, and `lives` counts only the
windows granted to calls of inflate.  This tries the rule against zlib
before it is put to the owner.

The scripts are those of rules.py and of after.py, and streams with no
dictionary, so that inflate asks for the window.  Then each again cut
off after some of its calls, so that streams are ended wherever they
stand: at a request, with a dictionary taken and inflate not yet
called, in the data, after the end, after a refusal.  And each again
with the second request for memory refused, and one in four with the
third.  The first request is inflateInit2's, and is never refused here:
then there is no stream to end.

The program is dictcalls with `--end`: its allocator keeps the blocks it
has granted, and reports which of them inflateEnd gave back, in order,
and how many are left.

It uses the scripts' form of rules.py."""
import argparse
import collections
import concurrent.futures
import os
import random
import subprocess
import sys
import zlib

import after as A
import rules as R

WRONG_RULES = ("only-inflate-asks", "the-window-is-kept", "state-first")
WRONG = ""
count = collections.Counter()
broken = []


def law(name, holds, script, why=""):
    if holds:
        count[name] += 1
    else:
        count[name + " BROKEN"] += 1
        broken.append(f"{name}: {script.name}: {why}")


def make_scripts():
    out = []
    base = A.make_scripts()
    for s in base:
        s.expect["dict"] = s.ops[1][1]
    out += base + A.make_request_scripts(base) + A.make_raw_scripts()
    out += R.make_scripts((1, 5, 30, 300, 5000), (0, 1, 60, 3000))
    out += R.make_window_scripts(small=True)
    # streams with no dictionary, so that inflate asks for the window
    r = random.Random("life")
    for kind, bits in (("zlib", 15), ("raw", -15)):
        for n in (0, 1, 60, 3000):
            data = R.text(n, r)
            c = zlib.compressobj(9, zlib.DEFLATED, bits)
            z = c.compress(data) + c.flush()
            for way, ops in A.ways(len(z), n, r).items():
                out.append(R.Script(f"plain/{kind}/n{n}/{way}", kind, z, ops + [("i", 0, 0, "n")]))
    return out


def with_more(scripts):
    """Each script, and after it the same cut off and the same with a
    request refused.  One at a time, so that they are not all held."""
    r = random.Random("life-cuts")
    for s in scripts:
        yield s
        k = r.randrange(len(s.ops) + 1)
        if k:
            # a script of no calls cannot be written as a line: five words
            yield R.Script(s.name + f"/cut{k}", s.kind, s.stream, s.ops[:k],
                           refuse=s.refuse, bits=s.bits)
        if s.refuse == 0:
            yield R.Script(s.name + "/refuse2", s.kind, s.stream, s.ops,
                           refuse=2, bits=s.bits)
            if r.randrange(4) == 0:
                yield R.Script(s.name + "/refuse3", s.kind, s.stream, s.ops,
                               refuse=3, bits=s.bits)


BATCH = 1000


def run_batches(program, scripts):
    """Run the scripts a batch at a time, a few batches at once, and
    check each batch as it comes back: the answers hold all the data
    written, and are not kept.  Returns how many scripts and calls."""
    def one(batch):
        chunk = "".join(s.line() + "\n" for s in batch)
        done = subprocess.run([program, "--end"], input=chunk, capture_output=True, text=True)
        if done.returncode != 0:
            sys.exit(f"life: ERROR {program} stopped: " + done.stderr[-600:])
        lines = done.stdout.splitlines()
        if len(lines) != len(batch) or any(
                not o.split() or o.split()[0] != s.name for s, o in zip(batch, lines)):
            sys.exit(f"life: ERROR {program} did not give one row to each "
                     "script, in order and under its name")
        return batch, lines

    scripts_n = calls = 0
    parts = os.cpu_count() or 4
    waiting = collections.deque()

    def take():
        nonlocal scripts_n, calls
        batch, lines = waiting.popleft().result()
        scripts_n += len(batch)
        calls += sum(check(s, o) for s, o in zip(batch, lines))

    with concurrent.futures.ThreadPoolExecutor(max_workers=parts) as pool:
        batch = []
        for s in scripts:
            batch.append(s)
            if len(batch) == BATCH:
                waiting.append(pool.submit(one, batch))
                batch = []
                if len(waiting) >= parts:
                    take()
        if batch:
            waiting.append(pool.submit(one, batch))
        while waiting:
            take()
    return scripts_n, calls


def check(s, line):
    """The rules, of one script's answers.  Returns how many calls."""
    words = line.split()
    assert words[0] == s.name and words[1] == "init:0", line[:100]
    e = words[-2].split(":")
    assert e[0] == "e", line[:200]
    ret, early, freed, left, asked_end = int(e[1]), e[2], e[3], int(e[4]), int(e[5])
    # One answer of its kind for each thing the script does.  Until
    # 2026-12-28 this was not looked at, and answers with a call of
    # inflate left out passed when the windows still balanced: the
    # collaborator's review of that day showed it.
    kinds = [w.split(":")[0] for w in words[2:-2]] == [op[0] for op in s.ops]
    law("every thing done has its answer, of its kind", kinds, s, f"{len(words) - 4} answers to {len(s.ops)}")
    if not kinds:
        return 0
    # Which request each call's was, counted from 1 with inflateInit2's
    # first; the one the script names is refused, and the others granted.
    number, by_inflate, by_dictionary, refused = 1, 0, 0, 0
    for answer in words[2:-2]:
        f = answer.split(":")
        requests = int(f[4]) if f[0] == "i" else int(f[2])
        law("a call asks for memory once at most", requests <= 1, s, answer)
        for _ in range(requests):
            number += 1
            if number == s.refuse:
                refused += 1
            elif f[0] == "i":
                by_inflate += 1
            else:
                by_dictionary += 1
    windows = by_inflate + by_dictionary
    law("the window is granted once at most, from inflateInit2 to inflateEnd", windows <= 1, s, str(windows))
    law("inflateEnd returns Z_OK", ret == 0, s, str(ret))
    law("nothing is given back before inflateEnd", early == "-", s, early)
    law("inflateEnd asks for no memory", asked_end == 0, s, str(asked_end))
    want = by_inflate if WRONG == "only-inflate-asks" else 0 if WRONG == "the-window-is-kept" else windows
    got = "" if freed == "-" else freed
    law("inflateEnd gives back the state once, and the window once if it was granted and not otherwise",
        sorted(got) == sorted("s" + "w" * want), s, f"{freed}, {windows} granted")
    if windows:
        law("  of those: the window was granted to inflateSetDictionary" if by_dictionary
            else "  of those: the window was granted to inflate", True, s)
        law("the window is given back before the state",
            got == ("sw" if WRONG == "state-first" else "ws"), s, freed)
    if refused:
        law("  of those: a request for the window was refused", True, s)
    law("nothing granted is left when inflateEnd returns", left == 0, s, str(left))
    return len(words) - 4


def main():
    global WRONG
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    parser.add_argument("--wrong-rule", choices=WRONG_RULES,
                        help="check with this rule made wrong: the check has to break")
    args = parser.parse_args()
    WRONG = args.wrong_rule or ""
    scripts_n, calls = run_batches(args.zlib, with_more(make_scripts()))
    if args.wrong_rule:
        if broken:
            print(f"life: with the wrong rule {args.wrong_rule} the check breaks, "
                  f"as it should: {sum(v for k, v in count.items() if k.endswith(' BROKEN'))} times")
            return 0
        print(f"life: ERROR with the wrong rule {args.wrong_rule} every rule held")
        return 1
    print(f"life: {scripts_n} scripts, {calls} calls of zlib")
    for key in sorted(count):
        print(f"life:   {count[key]:7d}  {key}")
    for b in broken:
        print("life: ERROR broken:", b[:400])
    if broken:
        return 1
    print(f"life: passed: every rule held, in {scripts_n} scripts and {calls} calls of zlib")
    return 0


if __name__ == "__main__":
    sys.exit(main())
