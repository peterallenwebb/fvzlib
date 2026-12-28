#!/usr/bin/env python3
"""The trial of the whole call against pristine zlib.

For each input, cases of calls are made: what each call is offered, its
room and its flush value, and whether the allocator refuses the window.
The same cases are given to zlib (`calls`) and to the function written
out from Rocq (`model`), and every call's answer must be the same: the
return value, the bytes used, the bytes written, whether memory was
asked for, total_in, total_out and adler; and the data.

The inputs are the differential test's raw Deflate inputs and zlib
streams.  A first run of zlib on each input whole, with room for
everything, says how much data it gives.  The ways of calling are made
from that.

Usage: trial.py --zlib PROGRAM --model PROGRAM --out DIRECTORY
                --raw FILE --wrapped FILE [--share N] [--longest BYTES]
                [--wrong NAME=PROGRAM ...] [--wrong-cases N]
"""
import argparse
import collections
import concurrent.futures
import os
import pathlib
import random
import subprocess
import sys

FLUSHES = "nsf"
POLICIES = ("n", "s", "f", "mixed")


# Inputs that every run has, whatever share of the given inputs it takes:
# a header that names a dictionary, with bytes after it; a small zlib
# stream, and the same with a wrong check value; a raw stream whose
# data is one literal and a copy of twenty; a stored block; and two
# bytes that are no header.  And a raw stream of a stored block of abc
# and a copy from six back, further than the data: see FAR_COPY.
ALWAYS = [
    ("raw", "always_far_copy", "000300fcff616263039200"),
    ("zlib", "always_dictionary", "78bb0102030400"),
    ("zlib", "always_aa", "789c4b4c0400012500c3"),
    ("zlib", "always_aa_wrong_check", "789c4b4c0400012500c4"),
    ("raw", "always_copy", "73c40600"),
    ("zlib", "always_stored", "789c010300fcff616263024d0127"),
    ("zlib", "always_no_header", "00004b"),
]


# A copy from too far back, read by a call that is left no room, is not
# refused by that call.  The stop is seen from outside: the call
# returns Z_OK with ten bytes used and three written, and the next call
# with room returns Z_DATA_ERROR and does nothing.  The case is the
# stream whole with room for three bytes, then with room.  zlib's
# answers to it are kept here, and the trial fails if zlib gives others.
FAR_COPY = ("always_far_copy/1n0", ["0:10:3:", "-3:0:0:"])


def read(path, share, longest):
    out = []
    for line in pathlib.Path(path).read_text().splitlines()[::share]:
        words = line.split()
        if len(words) == 2 and (words[1] == "-" or len(words[1]) <= 2 * longest):
            out.append((words[0], words[1]))
    return out


def run(program, text):
    done = subprocess.run([str(pathlib.Path(program).resolve())], input=text,
                          capture_output=True,
                          text=True)
    if done.returncode != 0:
        sys.exit(f"trial: ERROR {program} stopped: {done.stderr[-400:]}")
    return done.stdout.splitlines()


def in_parts(program, lines, parts):
    size = max(1, (len(lines) + parts - 1) // parts)
    chunks = ["\n".join(lines[i:i + size]) + "\n"
              for i in range(0, len(lines), size)]
    with concurrent.futures.ThreadPoolExecutor(max_workers=parts) as pool:
        out = []
        for part in pool.map(lambda text: run(program, text), chunks):
            out += part
    return out


def ways(n, length, rng):
    """Lists of (offered, room) for an input of `n` bytes that gives
    `length` bytes of data when it is given whole."""
    big = length + 300
    out = [[(n, big)],
           [(n, length)],
           [(n, max(0, length - 1)), (n, 1)],
           [(n, 0), (n, length), (n, 0)],
           [(n, length // 2), (n, big)]]
    for k in sorted({1, 2, 3, 4, 5, rng.randint(1, 9)}):
        if k <= n:
            out.append([(n - k, big), (n, big)])
            out.append([(n - k, length), (n, 0)])
    calls = []
    for _ in range(rng.randint(2, 10)):
        offered = rng.choice([0, 1, 2, 3, rng.randint(0, n), rng.randint(0, n), n])
        room = rng.choice([0, 1, 2, rng.randint(0, length + 2),
                           rng.randint(0, length + 2), length, big])
        calls.append((offered, room))
    out.append(calls)
    out.append([(1, 1)] * min(n + length + 2, 48))
    out.append([(rng.randint(1, 4), rng.randint(0, 3))
                for _ in range(min(n + length + 2, 48))])
    return out, big


def cases_for(kind, name, digits, length, rng):
    n = 0 if digits == "-" else len(digits) // 2
    made, big = ways(n, length, rng)
    out = []
    for w, calls in enumerate(made):
        for policy in POLICIES:
            for refuse in (0, 1):
                tail = calls + [(n, big), (n, big)]
                words = []
                for offered, room in tail:
                    f = rng.choice(FLUSHES) if policy == "mixed" else policy
                    words.append(f"{offered}:{room}:{f}")
                out.append(f"{name}/{w}{policy[0]}{refuse} {kind} {digits} "
                           f"{refuse} {','.join(words)}")
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--zlib", type=pathlib.Path, required=True)
    parser.add_argument("--model", type=pathlib.Path, required=True)
    parser.add_argument("--out", type=pathlib.Path, required=True)
    parser.add_argument("--raw", type=pathlib.Path, required=True)
    parser.add_argument("--wrapped", type=pathlib.Path, required=True)
    parser.add_argument("--share", type=int, default=1)
    parser.add_argument("--longest", type=int, default=3000)
    parser.add_argument("--wrong", action="append", default=[])
    parser.add_argument("--wrong-cases", type=int, default=6000)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    parts = os.cpu_count() or 4

    inputs = [("raw", n, d) for n, d in read(args.raw, args.share, args.longest)]
    inputs += [("zlib", n, d)
               for n, d in read(args.wrapped, args.share, args.longest)]
    have = {(kind, digits) for kind, _, digits in inputs}
    inputs += [(kind, name, digits) for kind, name, digits in ALWAYS
               if (kind, digits) not in have]

    # how much data each input gives, whole: asked of zlib
    first = [f"{name} {kind} {digits} 0 "
             f"{0 if digits == '-' else len(digits) // 2}:1000000:n"
             for kind, name, digits in inputs]
    lengths = []
    for line in in_parts(args.zlib, first, parts):
        data = line.split()[-1]
        lengths.append(0 if data == "-" else len(data) // 2)

    cases = []
    for (kind, name, digits), length in zip(inputs, lengths):
        rng = random.Random(f"{kind}/{name}")
        cases += cases_for(kind, name, digits, length, rng)
    (args.out / "cases.txt").write_text("\n".join(cases) + "\n")

    theirs = in_parts(args.zlib, cases, parts)
    ours = in_parts(args.model, cases, parts)
    (args.out / "zlib.txt").write_text("\n".join(theirs) + "\n")
    (args.out / "model.txt").write_text("\n".join(ours) + "\n")
    if len(theirs) != len(cases) or len(ours) != len(cases):
        sys.exit("trial: ERROR a program did not answer every case")
    kept = False
    for case, a, b in zip(cases, theirs, ours):
        name = case.split()[0]
        if a.split()[:1] != [name] or b.split()[:1] != [name]:
            sys.exit(f"trial: ERROR an answer is not the case's: {name}")
        if name == FAR_COPY[0]:
            kept = True
            for want, got in zip(FAR_COPY[1], a.split()[1:]):
                if not got.startswith(want):
                    sys.exit(f"trial: ERROR the kept run of a far copy: zlib "
                             f"answers {got}, not {want}")
    if not kept:
        sys.exit("trial: ERROR the kept run of a far copy is not among the cases")

    different = 0
    count = collections.Counter()
    for case, a, b in zip(cases, theirs, ours):
        if a != b:
            different += 1
            if different <= 5:
                print(f"trial: DIFFERENT {case[:200]}\n  zlib:  {a[:300]}\n"
                      f"  model: {b[:300]}")
        words = case.split()
        flushes = [c.split(":")[2] for c in words[4].split(",")]
        answers = a.split()[1:-1]
        seen = set()
        for f, answer in zip(flushes, answers):
            ret, used, wrote, asked, _, _, _ = answer.split(":")
            count["calls"] += 1
            count[f"ret {ret}"] += 1
            count[f"flush {f}"] += 1
            if asked != "0":
                count["asked"] += 1
                count[f"asked, flush {f}"] += 1
                if asked != "1":
                    count["asked more than once"] += 1
            if ret == "-4" and asked == "1":
                count["refused the window"] += 1
                if wrote != "0":
                    seen.add("mem-wrote")
            if ret == "-4" and asked == "0":
                count["after a refusal"] += 1
            if ret == "1" and asked == "1":
                count["asked by the call that ended the stream"] += 1
            if ret == "-5" and (used != "0" or wrote != "0"):
                count["Z_BUF_ERROR with something done"] += 1
        count[f"cases {words[1]}"] += 1
        count[f"cases, window {'refused' if words[3] == '1' else 'granted'}"] += 1

    print(f"trial: {len(inputs)} inputs: "
          f"{sum(1 for i in inputs if i[0] == 'raw')} raw, "
          f"{sum(1 for i in inputs if i[0] == 'zlib')} zlib streams; "
          f"none longer than {args.longest} bytes; one in {args.share}")
    print(f"trial: {len(cases)} cases, {count['calls']} calls of zlib, "
          f"{different} cases different")
    for key in sorted(count):
        if key != "calls":
            print(f"trial:   {key}: {count[key]}")
    need = ["ret 0", "ret 1", "ret 2", "ret -3", "ret -4", "ret -5",
            "asked, flush n", "asked, flush s", "asked, flush f",
            "refused the window", "after a refusal",
            "asked by the call that ended the stream",
            "Z_BUF_ERROR with something done"]
    missing = [k for k in need if count[k] == 0]
    if missing:
        sys.exit(f"trial: ERROR the cases never show: {', '.join(missing)}")
    if count["asked more than once"]:
        sys.exit("trial: ERROR a call asked for memory more than once")
    if different:
        sys.exit(f"trial: ERROR the function and zlib differ in {different} cases")

    # The cases the wrong versions are run on: a sample by a fixed seed,
    # so that it is not in step with the order the cases are made in.
    # Every k-th case was taken before.  On every input that was every
    # 72nd case, and most inputs have 144 cases: the same two of each,
    # neither with Z_FINISH at the check value, so one wrong version
    # went untold.
    pick = sorted(random.Random(0).sample(
        range(len(cases)), min(len(cases), args.wrong_cases)))
    few = [cases[i] for i in pick]
    few_zlib = [theirs[i] for i in pick]
    for spec in args.wrong:
        name, program = spec.split("=", 1)
        got = in_parts(program, few, parts)
        if len(got) != len(few):
            sys.exit(f"trial: ERROR the wrong version {name} did not answer "
                     "every case")
        differ = sum(1 for a, b in zip(few_zlib, got) if a != b)
        print(f"trial: wrong version {name}: differs from zlib in {differ} "
              f"of {len(few)} cases")
        if differ == 0:
            sys.exit(f"trial: ERROR the wrong version {name} is not told from zlib")
    print("trial: passed")


if __name__ == "__main__":
    main()
