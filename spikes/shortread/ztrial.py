#!/usr/bin/env python3
"""The trial of the function of ZCall.v against pristine zlib, call by
call: the zlib stream around the function in the decided shape.

The inputs are the zlib streams of the differential test, as it gave
them, and every header of two bytes, which it gives too.  Of each
stream there are six forms:

  itself;
  ~w  its last byte changed, so that the check value is wrong;
  ~c  its last one to four bytes left off, so that the check value is
      cut short;
  ~d  its header changed for one that asks for a dictionary, with four
      bytes of an identifier after it;
  ~h  the second byte of its header changed, so that the header is
      refused;
  ~x  one byte in the middle changed.

Each form is cut in pieces: whole; a byte at a time if it is short; in
two at each of the first six places and the last five, where a header,
an identifier and a check value are cut; and three ways drawn at
random.  The stream itself is cut as part one of trial.py cuts its
inputs as well.  That is part one, with room for everything.

In part two a share of those are given room call by call: a byte to a
call if the data is short, a fifth of the data, exactly the data, a
byte more, and three sizes drawn at random.

Every header of two bytes is given whole and cut in two.

It requires that zlib's program and the function print the same line
for every case: at each call how it stopped, the bytes it took and the
data so far, and at the end the data.  A refusing call and one that
asks for a dictionary are printed with the bytes they took.  It
requires too that a difference planted on purpose is caught, and that
the function over a version of Call.v whose refusing call takes too
few bytes is told from zlib.

zlib is built with the address and undefined-behaviour checkers, by the
Makefile, and its program stops on the first thing they find.
"""
import argparse
import pathlib
import random
import sys
import time

sys.dont_write_bytecode = True
from trial import (DEADLINE, EVERY, LARGEST, MOST, PLANTED, SHORT,  # noqa: E402
                   finished, started, ways)
import subprocess  # noqa: E402


def reference(program, text):
    try:
        ran = subprocess.run([str(program), "used", "zlib"], input=text,
                             text=True, capture_output=True, timeout=DEADLINE)
    except subprocess.TimeoutExpired:
        raise SystemExit("ztrial: ERROR zlib's program had not finished "
                         f"after {DEADLINE} seconds, and was stopped")
    if ran.returncode != 0:
        raise SystemExit("ztrial: ERROR zlib's program failed: "
                         + ran.stderr[-2000:])
    return ran.stdout.splitlines()


def forms(name, data, rng):
    """The six forms of a stream, as (name, bytes)."""
    n = len(data)
    yield name, data
    if n == 0:
        return
    yield name + "~w", data[:-1] + bytes([data[-1] ^ 1])
    yield name + "~c", data[:n - rng.randint(1, min(4, n))]
    if n >= 2:
        yield name + "~d", (bytes([0x78, 0xbb])
                            + bytes(rng.randrange(256) for _ in range(4))
                            + data[2:])
        yield name + "~h", data[:1] + bytes([data[1] ^ 1]) + data[2:]
    if n >= 8:
        at = rng.randrange(2, n - 4)
        yield name + "~x", (data[:at]
                            + bytes([data[at] ^ rng.randrange(1, 256)])
                            + data[at + 1:])


def cuts(n, rng, full):
    """Ways of cutting n bytes in pieces."""
    seen = set()

    def new(sizes):
        key = tuple(sizes)
        if key in seen or any(s <= 0 for s in sizes):
            return False
        seen.add(key)
        return True

    if full:
        for sizes in ways(n, rng):
            if new(sizes):
                yield sizes
    if new([n]):
        yield [n]
    if 2 <= n <= 64 and new([1] * n):
        yield [1] * n
    for k in list(range(1, 7)) + list(range(n - 5, n)):
        if 0 < k < n and new([k, n - k]):
            yield [k, n - k]
    for _ in range(3):
        if n >= 2:
            count = rng.randint(2, min(n, 8))
            at = sorted(rng.sample(range(1, n), count - 1))
            sizes = [b - a for a, b in zip([0] + at, at + [n])]
            if new(sizes):
                yield sizes


def compare(args, stem, where, text, want=None):
    """zlib and the function on these cases.  (whether they differ,
    zlib's lines, the seconds the function took)."""
    began = time.monotonic()
    got = finished(started(args.model, "zcall", text),
                   "the function of ZCall.v")
    took = time.monotonic() - began
    if want is None:
        want = reference(args.zlib, text)
    (args.out / f"{stem}-cases.txt").write_text(text)
    (args.out / f"{stem}-zlib.txt").write_text("\n".join(want) + "\n")
    (args.out / f"{stem}.txt").write_text("\n".join(got) + "\n")
    failed = len(got) != len(want)
    if failed:
        print(f"ztrial: ERROR {where}: the function printed {len(got)} "
              f"lines, and zlib {len(want)}")
    differ = [(z, t) for z, t in zip(want, got) if z != t]
    for z, t in differ[:10]:
        print("ztrial: DIFFERS\n  zlib    ", z[:300], "\n  function", t[:300])
    words = [word.split(":")[0] for a in want for word in a.split()[1:-1]]
    kinds = {k: words.count(k) for k in ("end", "bad", "dict", "buf", "ok")}
    if "other" in words:
        print(f"ztrial: ERROR {where}: zlib answered something else")
        failed = True
    print(f"ztrial: {where}: {len(want)} ways, {len(words)} calls of zlib: "
          f"{kinds['ok']} went on, {kinds['end']} ended a stream, "
          f"{kinds['bad']} refused, {kinds['dict']} asked for a dictionary, "
          f"{kinds['buf']} could do nothing; {len(differ)} ways on which "
          f"the function and zlib differ")
    return failed or bool(differ), want, took


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", type=pathlib.Path, required=True)
    parser.add_argument("--headers", type=pathlib.Path, required=True)
    parser.add_argument("--zlib", type=pathlib.Path, required=True)
    parser.add_argument("--model", type=pathlib.Path, required=True)
    parser.add_argument("--out", type=pathlib.Path, required=True)
    parser.add_argument("--share", type=int, default=1)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    failed = False
    rng = random.Random(20261228)

    # Part one: the six forms of each stream, cut in pieces.
    lines, used, left_out, by_form = [], 0, 0, {}
    for line in args.inputs.read_text().splitlines()[::args.share]:
        name, digits = line.split()
        data = b"" if digits == "-" else bytes.fromhex(digits)
        if len(data) == 0:
            continue
        if len(data) > MOST:
            left_out += 1
            continue
        used += 1
        for form, changed in forms(name, data, rng):
            n = len(changed)
            if n == 0:
                continue
            tag = form[len(name):] or "itself"
            by_form[tag] = by_form.get(tag, 0) + 1
            for i, sizes in enumerate(cuts(n, rng, form == name)):
                lines.append(f"{form}#{i} {changed.hex()} "
                             + ",".join(map(str, sizes)))
    if args.share > 1:
        print(f"ztrial: one input in {args.share}")
    print(f"ztrial: {used} zlib streams, {left_out} left out as longer than "
          f"{MOST} bytes; forms: "
          + ", ".join(f"{v} {k}" for k, v in by_form.items()))
    text = "\n".join(lines) + "\n"
    wrong, want, _ = compare(args, "zcall", "in pieces", text)
    failed |= wrong

    # Part two: a share of them with room given call by call.
    rng2 = random.Random(20261229)
    totals = {a.split()[0][:-2]: int(a.split()[-2].split(":")[2])
              for a in want if a.split()[0].endswith("#0")}
    rlines, rused, rleft = [], 0, 0
    for line in lines:
        name, digits, _ = line.split()
        if not name.endswith("#0"):
            continue
        name = name[:-2]
        n, total = len(digits) // 2, totals[name]
        if total > LARGEST:
            rleft += 1
            continue
        rused += 1
        ways2 = [[n]]
        if 2 <= n <= 32:
            ways2.append([1] * n)
        if n >= 2:
            count = rng2.randint(2, min(n, 5))
            at = sorted(rng2.sample(range(1, n), count - 1))
            ways2.append([b - a for a, b in zip([0] + at, at + [n])])
        if n >= 6:
            ways2.append([n - rng2.randint(1, 5)])
            ways2[-1].append(n - ways2[-1][0])
        rooms = [[1]] if total <= SHORT else []
        rooms += [[max(1, total // 5)], [max(1, total)], [total + 1],
                  [rng2.randint(1, max(2, total)) for _ in range(3)]]
        seen = set()
        for i, sizes in enumerate(ways2):
            for j, room in enumerate(rooms):
                key = (tuple(sizes), tuple(room))
                if key in seen:
                    continue
                seen.add(key)
                rlines.append(f"{name}#{i}.{j} {digits} "
                              + ",".join(map(str, sizes)) + " "
                              + ",".join(map(str, room)))
    rtext = "\n".join(rlines) + "\n"
    print(f"ztrial: with room: {rused} forms of streams, {rleft} left out "
          f"as more than {LARGEST} bytes of data")
    wrong, rwant, _ = compare(args, "zcall-room", "with room", rtext)
    failed |= wrong

    # Every header of two bytes, whole and cut in two.
    hlines = []
    headers = args.headers.read_text().splitlines()
    if len({line.split()[1][:4] for line in headers}) != 65536:
        raise SystemExit("ztrial: ERROR the file of headers does not have "
                         "every header of two bytes")
    for line in headers[::args.share]:
        name, digits = line.split()
        n = len(digits) // 2
        hlines.append(f"{name}#0 {digits} {n}")
        if n >= 2:
            hlines.append(f"{name}#1 {digits} 1,{n - 1}")
    htext = "\n".join(hlines) + "\n"
    wrong, hwant, _ = compare(args, "zcall-headers",
                              "every header of two bytes", htext)
    failed |= wrong

    # The checks on the trial itself.
    some = "\n".join(lines[:PLANTED]) + "\n"
    got = finished(started(args.model, "zcall-planted", some),
                   "the planted function of ZCall.v")
    caught = sum(z != t for z, t in zip(want, got))
    print(f"ztrial: the planted difference is caught on {caught} of "
          f"{len(got)} ways")
    if caught == 0:
        print("ztrial: ERROR the planted difference was not caught")
        failed = True
    told = 0
    for cases, zlibs in ((text, want), (rtext, rwant)):
        got = finished(started(args.model, "zcall-early", cases),
                       "the function of ZCall.v over the early version")
        told += sum(z != t for z, t in zip(zlibs, got))
    print(f"ztrial: over a version of Call.v whose refusing call takes too "
          f"few bytes, the function differs from zlib on {told} ways")
    if told == 0:
        print("ztrial: ERROR no input tells such a version from zlib")
        failed = True

    if failed:
        raise SystemExit("ztrial: FAILED")
    print("ztrial: passed")


if __name__ == "__main__":
    main()
