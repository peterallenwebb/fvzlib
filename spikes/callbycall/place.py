#!/usr/bin/env python3
"""The stronger hypothesis of the design's first trial, tried directly
against pristine zlib: two runs of inflate brought to the same place by
different calls, then given the same calls, answer the same.

"The same place" is the design's, in step 5: the same kind of stream,
the same window asked for, the same dictionary or none, and the same
bytes used and the same bytes written since inflateInit2.  Here the
window is 32K, no dictionary is set, and every request for memory is
granted.

For each input and each of about eight cuts of it, twelve ways of
calling bring zlib to the cut: whole; a part at a time; no room first;
room a byte at a time; Z_FINISH; Z_SYNC_FLUSH; three at random.  The
first calls are cut so that the bytes used and written in all do not
pass the cut.  Each is followed by the same later calls, four lists of
them.  Runs that reached the same bytes used and written are compared
in what the later calls return, use and write, the counters and adler,
and the data.  What was asked of the allocator is not compared, as the
design says, nor is data_type.

Two readings are counted from the same runs:
  as worded   a place is the bytes used and the bytes written
  apart       and whether a call has refused the stream: a run in which
              a call returned Z_DATA_ERROR is at a place of its own

What was found on 2026-12-27, and what this check holds to: as worded,
the hypothesis fails of zlib, at places where one run was refused and
another read the same bytes with no room; with a refused run apart, no
place differs.  The check fails if a place differs with a refused run
apart, or if none differs as worded.

The inputs are the differential test's raw Deflate inputs and zlib
streams of at most 3,000 bytes, one in `--share`, and some written by
hand.  The cuts and the calls are drawn by a fixed seed.

Usage: place.py --zlib PROGRAM --raw FILE --wrapped FILE [--share N]
"""
import argparse
import collections
import concurrent.futures
import hashlib
import itertools
import os
import pathlib
import random
import subprocess
import sys

HAND = [("raw", "far_copy", "000300fcff616263039200"),
        ("zlib", "dictionary", "78bb0102030400"),
        ("zlib", "aa", "789c4b4c0400012500c3"),
        ("zlib", "aa_wrong_check", "789c4b4c0400012500c4"),
        ("raw", "copy", "73c40600"),
        ("zlib", "stored", "789c010300fcff616263024d0127"),
        ("zlib", "no_header", "00004b"),
        ("raw", "empty_table", "05000000"),
        ("zlib", "stored_no_data", "789c010400fbff")]
BIG = 1 << 20
FLUSHES = "nsf"
SEED = 11
LONGEST = 3000


def run(program, text):
    done = subprocess.run([program], input=text, capture_output=True,
                          text=True)
    if done.returncode != 0:
        sys.exit(f"place: ERROR the program stopped: {done.stderr[-600:]}")
    return done.stdout.splitlines()


def in_batches(program, lines, parts, size=2000):
    """The rows of the cases, each read.  The cases are run a few
    thousand at a time, `parts` batches at once, so that neither all
    the cases nor all the rows are held as text: each case holds its
    input, and each row its data."""
    lines = iter(lines)
    out = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=parts) as pool:
        while True:
            group = [list(itertools.islice(lines, size)) for _ in range(parts)]
            group = [g for g in group if g]
            if not group:
                break
            texts = ["\n".join(g) + "\n" for g in group]
            for g, rows in zip(group,
                               pool.map(lambda t: run(program, t), texts)):
                if len(rows) != len(g):
                    sys.exit(f"place: ERROR {len(rows)} rows for "
                             f"{len(g)} cases")
                out += [parse(row) for row in rows]
    return out


def parse(line):
    """What is kept of a row: of the calls that led to the place, only
    whether one refused; of the data, a SHA-256, which is compared."""
    words = line.split(" ")
    at = words.index("@")
    bar = words.index("|")
    used, wrote, last, dtype = (int(x) for x in words[at + 1:bar])
    refused = any(int(x.split(":")[0]) not in (0, 1, 2, -5)
                  for x in words[1:at])
    return dict(name=words[0], refused=refused, used=used, wrote=wrote,
                last=last, dtype=dtype, after=tuple(words[bar + 1:-1]),
                data=hashlib.sha256(words[-1].encode()).hexdigest())


def strip(answer, keep_type):
    """An answer without what was asked of the allocator, and without
    data_type unless it is kept."""
    f = answer.split(":")
    return ":".join(f[:3] + f[4:7] + (f[7:] if keep_type else []))


def calls(lst):
    return ",".join(f"{o}:{r}:{f}" for o, r, f in lst) if lst else "-"


def reading(inputs, meta, out, apart, show):
    """Count the places, and those where the later calls differ."""
    groups = collections.defaultdict(list)
    for m, o in zip(meta, out):
        refused = apart and o["refused"]
        groups[(m[0], m[1], m[2], o["used"], o["wrote"], refused)].append(
            (m[3], o))
    count = collections.Counter()
    kinds = collections.Counter()
    for key, members in sorted(groups.items()):
        if len(members) < 2:
            continue
        count["places"] += 1
        count["runs"] += len(members)
        if len({o["dtype"] for _, o in members}) > 1:
            count["data_type"] += 1
        answers = {(tuple(strip(x, False) for x in o["after"]), o["data"])
                   for _, o in members}
        if len(answers) == 1:
            typed = {tuple(strip(x, True) for x in o["after"])
                     for _, o in members}
            if len(typed) > 1:
                count["data_type later"] += 1
            continue
        count["differ"] += 1
        i = key[0]
        lasts = tuple(sorted({o["last"] for _, o in members}))
        kinds[(inputs[i][0], lasts)] += 1
        if count["differ"] <= show:
            print(f"place:   {inputs[i][1]} ({inputs[i][0]}, "
                  f"{len(inputs[i][2]) // 2} bytes), {key[3]} used, "
                  f"{key[4]} written:")
            seen = set()
            for way, o in members:
                k = (tuple(strip(x, False) for x in o["after"]), o["data"][:40])
                if k not in seen:
                    seen.add(k)
                    print(f"place:     {way}: the last call returned "
                          f"{o['last']}; then "
                          f"{' '.join(strip(x, False) for x in o['after'])}")
    return count, kinds


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--zlib", required=True, type=pathlib.Path)
    parser.add_argument("--raw", required=True, type=pathlib.Path)
    parser.add_argument("--wrapped", required=True, type=pathlib.Path)
    parser.add_argument("--share", type=int, default=1)
    args = parser.parse_args()
    rng = random.Random(SEED)
    parts = os.cpu_count() or 4
    program = str(args.zlib.resolve())
    inputs = list(HAND)
    for kind, path in (("raw", args.raw), ("zlib", args.wrapped)):
        for line in path.read_text().splitlines()[::args.share]:
            w = line.split()
            if len(w) == 2 and w[1] != "-" and len(w[1]) <= 2 * LONGEST:
                inputs.append((kind, w[0], w[1]))

    # first, where one call with all the room gets, for each cut
    one = []
    for i, (kind, name, digits) in enumerate(inputs):
        n = len(digits) // 2
        cuts = sorted({n, max(0, n - 1), max(0, n - 4), min(n, 2), min(n, 3)}
                      | {rng.randint(0, n) for _ in range(4)})
        one += [(i, u) for u in cuts]
    lines = [f"{i}.{u} {inputs[i][0]} {inputs[i][2]} {u} {BIG} {u}:{BIG}:n -"
             for i, u in one]
    got = in_batches(program, lines, parts)

    # then other ways to the same cut, each followed by the same calls
    meta = []

    def cases():
        for (i, u), g in zip(one, got):
            kind, name, digits = inputs[i]
            n = len(digits) // 2
            W = g["wrote"]
            later = [[(n, BIG, "n"), (n, BIG, "n")],
                     [(n, 0, "n"), (0, BIG, "n"), (n, BIG, "n")],
                     [(rng.choice([0, 1, 2, n]), rng.choice([0, 1, 2, BIG]),
                       rng.choice(FLUSHES)) for _ in range(rng.randint(1, 5))]
                     + [(n, BIG, "n"), (n, BIG, "n")],
                     [(n, BIG, "f"), (n, BIG, "f")]]
            step = max(1, (u + 47) // 48)
            ways = [("whole", BIG, [(u, BIG, "n")]),
                    ("whole-capped", W, [(u, W, "n")] * 2),
                    ("bytes", W, [(step, W, "n")] * 50),
                    ("bytes-big", BIG, [(step, BIG, "n")] * 50),
                    ("no-room-first", W, [(u, 0, "n")] * 2 + [(u, W, "n")] * 2),
                    ("room-by-one", W,
                     [(u, 1, "n")] * min(W + 2, 48) + [(u, W, "n")] * 2),
                    ("finish", W, [(u, W, "f")] * 2),
                    ("finish-big", BIG, [(u, BIG, "f")]),
                    ("sync", W, [(u, W, "s")] * 2)]
            for k in range(3):
                ways.append((f"random{k}", W,
                             [(rng.choice([0, 1, 2, 3, rng.randint(0, u), u]),
                               rng.choice([0, 1, 2, rng.randint(0, W + 2), W]),
                               rng.choice(FLUSHES))
                              for _ in range(rng.randint(2, 10))]
                             + [(u, W, "n")] * 2))
            for c, after in enumerate(later):
                for way, cap, first in ways:
                    meta.append((i, u, c, way))
                    yield (f"{i}.{u}.{c}.{way} {kind} {digits} {u} {cap} "
                           f"{calls(first)} {calls(after)}")

    out = in_batches(program, cases(), parts)
    for m, o in zip(meta, out):
        if o["name"] != ".".join(str(x) for x in m):
            sys.exit("place: ERROR a row is not its case's")

    print(f"place: {len(inputs)} inputs, one in {args.share} and "
          f"{len(HAND)} by hand; {len(one)} cuts; {len(meta)} runs of zlib")
    failed = False
    print("place: as worded, a place is the bytes used and the bytes "
          "written.  The first places where the later calls differ:")
    worded, kinds = reading(inputs, meta, out, False, 2)
    print(f"place: as worded: {worded['places']} places with two runs or "
          f"more, {worded['runs']} runs; the later calls differ at "
          f"{worded['differ']}")
    for (kind, lasts), v in sorted(kinds.items()):
        print(f"place:   of them, {kind} streams where the last calls "
              f"returned {' and '.join(map(str, lasts))}: {v}")
    if any(lasts != (-5, -3) and lasts != (-3, 0) and lasts != (-5, -3, 0)
           for _, lasts in kinds):
        print("place: ERROR a place differs as worded where no run was "
              "refused")
        failed = True
    if worded["differ"] == 0:
        print("place: ERROR no place differs as worded: what the README "
              "says was found is not found")
        failed = True
    apart, _ = reading(inputs, meta, out, True, 6)
    print(f"place: with a refused run apart: {apart['places']} places with "
          f"two runs or more, {apart['runs']} runs; the later calls differ "
          f"at {apart['differ']}")
    print(f"place: seen, and not compared: data_type differs between runs "
          f"at {apart['data_type']} of those places, and in a later call at "
          f"{apart['data_type later']} where all else agrees")
    if apart["differ"]:
        print("place: ERROR with a refused run apart, later calls differ")
        failed = True
    print("place: FAILED" if failed else "place: passed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
