#!/usr/bin/env python3
"""Try the function with a window against pristine zlib, call by call.

For raw Deflate and for zlib streams, and for each window asked for, the
same calls are made of zlib (`pieces`) and of the function written out
from Rocq (`model`).  What each call ends with is compared: the answer,
the bytes used, the data so far, and at the end the data.

The inputs:
  crafted   streams made by hand by craft.py, one copy each, whose
            distance is a byte under a window's size, the size, and a
            byte over, with the data before it of several lengths
  made      streams made by pristine zlib's own deflate by `made`, with
            copies from about a chosen distance back; as zlib streams
            their headers name windows from 512 bytes to 32K
  given     some of the differential test's inputs, if they are given

The ways of calling: the input whole or in pieces, and room for
everything, for a window's worth, for random amounts, and for the
crafted streams room that ends just before the copy, just after its
first byte, and a window's worth before it.

Wrong versions of the function are run on the smaller inputs too, to
see that the trial tells: see driver.ml.  The trial fails if the
function differs from zlib anywhere, or if a wrong version that should
differ does not.

Usage: trial.py --zlib PIECES --model MODEL --out DIR --crafted FILE
                --made-raw FILE --made-zlib FILE [--given-raw FILE]
                [--given-zlib FILE] [--share N] [--given-share N]
                [--jobs N]
"""
import argparse
import concurrent.futures
import pathlib
import random
import re
import subprocess
import sys
import zlib as pyzlib

BIG = 1 << 21          # more than any data here; `pieces` has 1 << 22
VARIANT_MOST = 4200    # wrong versions run on inputs of at most this
CRAFTED = re.compile(r"^w(\d+)-d(\d+)-b(\d+)-l(\d+)-n(\d+)$")
MADE = re.compile(r"^(raw|zlib)-L(\d+)-v(\d+)-b(\d+)$")
# The wrong versions, and whether each has to differ from zlib somewhere.
VARIANTS = {"planted": True, "waiting-off": True, "both-off": True,
            "larger": True, "next-off": False}


def header_window(digits):
    """The bits of the window that a zlib stream's header names; 15 if
    the header is not one zlib takes."""
    if len(digits) >= 4:
        cmf, flg = int(digits[0:2], 16), int(digits[2:4], 16)
        if cmf & 15 == 8 and cmf >> 4 <= 7 and (cmf * 256 + flg) % 31 == 0:
            return 8 + (cmf >> 4)
    return 15


def rows_wrong(lines, rows, who):
    """None if the program gave one row to each case, in the cases'
    order and with their names; or what is wrong."""
    if len(rows) != len(lines):
        return f"{who} gave {len(rows)} rows for {len(lines)} cases"
    for line, row in zip(lines, rows):
        name = line.split()[0]
        if not row.split() or row.split()[0] != name:
            return f"{who} gave the row {row[:60]!r} for the case {name}"
    return None


def cuts(n, rng, k):
    if n < 2:
        return [n]
    at = sorted(rng.sample(range(1, n), min(k, n - 1)))
    return [b - a for a, b in zip([0] + at, at + [n])]


def ways(name, n, W, rng):
    """(sizes of the pieces, rooms) for one input at one window."""
    small = max(1, n // 40)
    out = [([n], [BIG]),
           ([n], [W]),
           ([n], [rng.randint(1, max(2, 4 * W)), BIG]),
           ([n], [rng.randint(small, small + 2 * W),
                  rng.randint(small, small + 2 * W)]),
           (cuts(n, rng, 3), [BIG]),
           (cuts(n, rng, 4), [rng.randint(small, small + W),
                              rng.randint(small, small + W),
                              rng.randint(small, small + W)]),
           ([n], [small + 1])]
    m = CRAFTED.match(name.split("@")[0])
    if m:
        p = int(m.group(3)) + int(m.group(4))      # data before the copy
        for rooms in ([p, BIG], [p + 1, BIG], [p, 0, BIG], [p + 1, 0, 7, BIG],
                      [max(1, p - 1), 1, BIG], [max(1, p - W), W, BIG],
                      [max(1, p - W + 1), W, BIG]):
            out.append(([n], rooms))
    return out


def windows_for(name):
    """The windows asked for, for an input: 8 to 15."""
    m = CRAFTED.match(name.split("@")[0])
    if m:
        w = int(m.group(1))
        return sorted({w, min(w + 1, 15), max(w - 1, 8)})
    m = MADE.match(name)
    if m:
        length = int(m.group(2))
        w = 8
        while w < 15 and (1 << w) < length:
            w += 1
        return sorted({8, max(w - 1, 8), w, min(w + 1, 15), 15})
    return [8, 12, 15]


def read(path, share=1):
    lines = pathlib.Path(path).read_text().splitlines()[::share]
    return [tuple(line.split()) for line in lines if line.strip()]


def as_zlib(raw, named):
    """A zlib stream around raw Deflate, whose header names 2^named."""
    cmf = ((named - 8) << 4) | 8
    flg = (31 - (cmf * 256) % 31) % 31
    try:
        check = pyzlib.adler32(pyzlib.decompressobj(-15).decompress(raw))
    except pyzlib.error:
        check = 1
    return bytes([cmf, flg]) + raw + check.to_bytes(4, "big")


def run(program, kind, bits, text, extra=()):
    done = subprocess.run([str(program.resolve()), kind, str(bits), *extra],
                          input=text, capture_output=True, text=True)
    return done.returncode, done.stdout.splitlines(), done.stderr


def one(args, kind, bits, lines):
    text = "\n".join(lines) + "\n"
    zc, zout, zerr = run(args.zlib, kind, bits, text)
    mc, mout, merr = run(args.model, kind, bits, text)
    small = [i for i, line in enumerate(lines)
             if len(line.split()[1]) <= 2 * VARIANT_MOST]
    wrong = {}
    # each program has to answer every case it was given, by name: rows
    # are not paired off until that is seen
    problems = [w for w in (rows_wrong(lines, zout, "zlib"),
                            rows_wrong(lines, mout, "the function")) if w]
    if small and not problems:
        few = [lines[i] for i in small]
        text = "\n".join(few) + "\n"
        for v in VARIANTS:
            if v == "larger" and (kind != "raw" or bits == 15):
                continue
            _, vout, _ = run(args.model, kind, bits, text, (v,))
            w = rows_wrong(few, vout, f"the wrong version {v}")
            if w:
                problems.append(w)
                continue
            wrong[v] = sum(1 for i, got in zip(small, vout) if got != zout[i])
    return (kind, bits, zc, zout, zerr, mc, mout, merr, len(small), wrong,
            problems)


def main():
    parser = argparse.ArgumentParser()
    for name in ("zlib", "model", "out", "crafted", "made_raw", "made_zlib"):
        parser.add_argument("--" + name.replace("_", "-"), required=True,
                            type=pathlib.Path)
    parser.add_argument("--given-raw", type=pathlib.Path)
    parser.add_argument("--given-zlib", type=pathlib.Path)
    parser.add_argument("--share", type=int, default=1)
    parser.add_argument("--given-share", type=int, default=20)
    parser.add_argument("--jobs", type=int, default=12)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)

    raw, wrapped = [], []
    crafted = read(args.crafted, args.share)
    raw += crafted
    for name, digits in crafted:
        m = CRAFTED.match(name)
        named = int(m.group(1)) if m else 15
        wrapped.append((f"{name}@h{named}",
                        as_zlib(bytes.fromhex(digits), named).hex()))
    raw += read(args.made_raw, args.share)
    wrapped += read(args.made_zlib, args.share)
    if args.given_raw:
        raw += [(n, d) for n, d in read(args.given_raw, args.given_share)
                if d != "-" and len(d) < 4000]
    if args.given_zlib:
        wrapped += [(n, d) for n, d in read(args.given_zlib, args.given_share)
                    if d != "-" and len(d) < 4000]

    jobs = {}
    for kind, inputs in (("raw", raw), ("zlib", wrapped)):
        for name, digits in inputs:
            n = len(digits) // 2
            asked = windows_for(name)
            if kind == "zlib":
                asked = sorted(set(asked) | {0})
            for bits in asked:
                # nought asked for is the window the header names
                W = 1 << (bits if bits else header_window(digits))
                rng = random.Random(f"{name}/{kind}/{bits}")
                for i, (sizes, rooms) in enumerate(ways(name, n, W, rng)):
                    jobs.setdefault((kind, bits), []).append(
                        f"{name}#{i} {digits} " + ",".join(map(str, sizes))
                        + " " + ",".join(map(str, rooms)))

    results = {}
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        futures = []
        for (kind, bits), lines in sorted(jobs.items()):
            # in shares, so that the long ones run side by side
            step = max(1, -(-len(lines) // 8))
            for at in range(0, len(lines), step):
                futures.append(pool.submit(one, args, kind, bits,
                                           lines[at:at + step]))
        for f in futures:
            (kind, bits, zc, zout, zerr, mc, mout, merr, small, wrong,
             problems) = f.result()
            r = results.setdefault((kind, bits),
                                   dict(z=[], m=[], bad=[], small=0, wrong={}))
            if zc != 0 or mc != 0:
                r["bad"].append(f"zlib exit {zc}, model exit {mc}: "
                                + (zerr + merr).strip()[-300:])
            r["bad"] += problems
            r["z"] += zout
            r["m"] += mout
            r["small"] += small
            for v, count in wrong.items():
                r["wrong"][v] = r["wrong"].get(v, 0) + count

    failed = False
    total = dict(cases=0, calls=0, refused=0, differ=0, small=0)
    wrong_total = {v: 0 for v in VARIANTS}
    endings = {}
    for (kind, bits), r in sorted(results.items()):
        z, m = r["z"], r["m"]
        (args.out / f"zlib-{kind}-{bits}.txt").write_text("\n".join(z) + "\n")
        (args.out / f"model-{kind}-{bits}.txt").write_text("\n".join(m) + "\n")
        differ = [(a, b) for a, b in zip(z, m) if a != b]
        calls = sum(len(line.split()) - 2 for line in z)
        refused = sum(1 for line in z if " bad:" in line)
        for line in z:
            parts = line.split()
            how = "refused" if " bad:" in line else \
                  "ended" if " end:" in line else "other"
            endings.setdefault((kind, bits, parts[0].split("#")[0]),
                               set()).add(how)
        told = ", ".join(f"{v} {r['wrong'].get(v, 0)}" for v in VARIANTS
                         if v in r["wrong"])
        print(f"trial: {kind} {bits:2}: {len(z)} cases, {calls} calls, "
              f"{refused} cases refused, {len(differ)} different; "
              f"wrong versions on {r['small']}: {told}")
        if r["bad"] or len(z) != len(m) or differ:
            failed = True
            for line in r["bad"][:3]:
                print("trial: ERROR", line)
            if len(z) != len(m):
                print(f"trial: ERROR {len(z)} lines of zlib, "
                      f"{len(m)} of the function")
            for a, b in differ[:4]:
                print("trial: DIFFERENT zlib    :", a[:200])
                print("trial:           function:", b[:200])
        total["cases"] += len(z)
        total["calls"] += calls
        total["refused"] += refused
        total["differ"] += len(differ)
        total["small"] += r["small"]
        for v, count in r["wrong"].items():
            wrong_total[v] += count
    both = sum(1 for hows in endings.values()
               if "ended" in hows and "refused" in hows)
    print(f"trial: {len(endings)} inputs each at a window; {both} of them "
          "zlib brings to the end in one way of calling and refuses in "
          "another")
    for v, must in VARIANTS.items():
        note = "" if must else " (none is expected: see the README)"
        print(f"trial: wrong version {v}: differs from zlib in "
              f"{wrong_total[v]} of {total['small']} cases{note}")
        if must and wrong_total[v] == 0:
            print(f"trial: ERROR the wrong version {v} was not told from zlib")
            failed = True
    print(f"trial: {total['cases']} cases, {total['calls']} calls, "
          f"{total['refused']} cases refused, {total['differ']} different")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
