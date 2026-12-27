#!/usr/bin/env python3
"""The decoder that reads an item at a time, against pristine zlib, call
by call.

The inputs are the raw Deflate inputs of the differential test, as it
gave them: streams, and input that is no stream.

For each call the two programs print how it stopped, how many bytes of
input it used, and how much data there is so far; and at the end the
data.  The trial compares what they print.

Part one: input in pieces, and room for all the output.  Each input is
cut in these ways: all at once; a byte at a time; in two, at every place
for an input of at most EVERY bytes and at 16 places otherwise; and three
ways drawn at random, the same every time.  It requires:

- The decoder with zlib's timing, of Timing.v, prints what zlib prints,
  on every way of cutting.  So does the fast decoder, of Fast.v.
- The decoder of Items.v differs from zlib only on input that zlib
  refuses with one of the two messages named in TIMING.  Those are the
  two differences that Timing.v describes.
- With a difference planted on purpose, the comparison fails.

Part two: input in pieces, and room for the output given call by call.
The calls are those of a caller's usual loop, which pieces.c describes.
Each input whose data is at most LARGEST bytes is cut in a few ways and
given room in a few ways: a byte or two to a call if the data is short,
a fifth of the data, exactly the data, a byte more, 257 and 258 bytes,
and three sizes drawn at random.  It requires:

- The decoder with room, of Room.v, prints what zlib prints.  So does
  the fast one, of FastRoom.v.
- With a difference planted on purpose, the comparison fails.
- With any one of the three switches of Room.v turned off, the decoder
  differs from zlib.  So the trial has inputs that tell each of the
  three apart, and each is needed.

Part three: every input that is not empty, the longest among them,
each given whole.  It requires:

- The fast decoder, of Fast.v, given room for all the output, prints
  what zlib prints.
- The fast function with room, of FastRoom.v, given room for ROOM bytes
  at each call, prints what zlib prints.
- Each takes at most LIMIT seconds for all of them.  That is the limit
  the design of Milestone 4 sets for the function of step 4.

Kept cases: a few inputs written here, that the inputs of the
differential test have none like.  They are run in every trial, apart
from the three parts and counted apart, cut at every place and a byte at
a time, and with room in the ways named beside them.  It requires:

- The decoders of Timing.v and Fast.v, and with room those of Room.v
  and FastRoom.v, print what zlib prints.
- The decoder of Items.v differs from zlib on a kept case of a code for
  the code lengths with no code in it.  That is the third difference
  that Timing.v describes.
- zlib answers four of them as is written of them here.

The function in the decided shape: every case of the three parts and
every kept case is given to the function of Call.v as well.  It is the
fast function with room in the shape the owner decided for step 4: the
caller keeps the bytes a call did not take, and each call says how many
it took.  zlib's program is asked for the bytes a refusing call used,
which the comparisons above leave out.  It requires:

- The function prints what zlib prints, at every call: the refusing
  calls with the bytes they took.
- With a difference planted on purpose, the comparison fails.
- A version whose refusing call takes only the bytes before the item it
  refuses differs from zlib.  So the trial has refusals that tell it
  apart.
- On every input whole, with room for all the output and with ROOM
  bytes at each call, it takes at most LIMIT seconds.

With --share N only one input in N is used in parts one and two: the
first, and every Nth after it.  The Makefile's `trial` does that, to
keep the full check short, and its `trial-all` uses every input.  Part
three always uses every input.

Every program is given DEADLINE seconds, and those of part three five
times LIMIT.  One that has not finished by then is stopped, and the
trial fails saying how far it had got.

Usage: trial.py --inputs FILE --zlib PROGRAM --model PROGRAM --out DIR
                [--share N]
"""
import argparse
import collections
import pathlib
import random
import re
import subprocess
import sys
import time

EVERY = 40
MOST = 6000     # bytes: longer inputs are left out, and counted
PLANTED = 300   # ways of cutting given to the planted difference
LARGEST = 20000 # bytes of data: inputs with more are left out of part two
SHORT = 400     # bytes of data: up to here a call may be given a byte or two
LIMIT = 60      # seconds: the design's limit for the fixed inputs whole
ROOM = 4096     # bytes: the room at each call, in part three
DEADLINE = 3600 # seconds: a program still running then is stopped
TIMING = ("invalid bit length repeat",
          "invalid code -- missing end-of-block")
# Kept cases: a name and the bytes.  The first three are of zlib's third
# timing.  A dynamic block whose code for the code lengths has no code
# in it: zlib waits for a bit for each code length declared, 287 bits in
# the first two and 289 in the third, and then refuses.  So zlib waits
# on four bytes, refuses the second on its 36th byte and the third on
# its 37th.  The next two are of callers: the letter A, and a stored
# block of the letters AB.  The last three are of zlib's fourth timing,
# from the review of the branch at 766f394.  A last block with codes of
# its own, in which no distance has a code, and whose last bit is a
# length's: zlib waits on the twelve bytes for a bit to look for the
# distance with, and refuses on the thirteenth.  With the last bit the
# other way the block ends.
EMPTY = "kept-empty-code"
NODIST = "kept-no-distance-code"
NODIST_BLOCK = "0dc1810800000000207febaf"
KEPT = [
    (EMPTY + "-4", "05000000"),
    (EMPTY + "-36", "05" + "00" * 35),
    (EMPTY + "-37", "15" + "00" * 36),
    ("kept-letter-A", "730400"),
    ("kept-stored-AB", "010200fdff4142"),
    (NODIST + "-12", NODIST_BLOCK),
    (NODIST + "-13", NODIST_BLOCK + "00"),
    (NODIST + "-ends", NODIST_BLOCK[:-2] + "2f"),
]
# Kept cases with room: a name, the bytes, the pieces and the room.  In
# the first a call wants input and has used up its room at once: the
# caller of pieces.c calls again with nothing, and zlib answers that it
# could do nothing.  In the second zlib leaves a byte with its caller.
KEPT_ROOM = [
    ("kept-letter-A", "730400", "2,1", "1"),
    ("kept-stored-AB", "010200fdff4142", "7", "1"),
    (EMPTY + "-4", "05000000", "4", "1"),
    (EMPTY + "-36", "05" + "00" * 35, "35,1", "1"),
    (NODIST + "-13", NODIST_BLOCK + "00", "12,1", "1"),
]
# What zlib answers on those five, as the README and Schedules.v say.
KEPT_SHOWN = [
    ("kept-letter-A#r0", "ok:2:1 buf:0:1 end:1:1 41"),
    ("kept-stored-AB#r1", "ok:6:1 end:1:2 4142"),
    (EMPTY + "-4#r2", "ok:4:0 -"),
    (EMPTY + "-36#r3", "ok:35:0 bad:?:0 -"),
    (NODIST + "-13#r4", "ok:12:0 bad:?:0 -"),
]
# The decoder of Room.v with one switch off, and what it then does.
SWITCHES = {
    "room-stops": "stops as soon as its room is used up",
    "room-takes": "takes a byte of a stored block with no room",
    "room-refuses": "refuses a copy from too far back when it is read",
}


def ways(n, rng):
    yield [n]
    if n >= 2:
        yield [1] * n
        places = (range(1, n) if n <= EVERY
                  else sorted(rng.sample(range(1, n), 16)))
        for k in places:
            yield [k, n - k]
        for _ in range(3):
            count = rng.randint(2, min(n, 8))
            at = sorted(rng.sample(range(1, n), count - 1))
            yield [b - a for a, b in zip([0] + at, at + [n])]


def cases(inputs, share):
    """(lines for the programs, inputs used, inputs left out)."""
    rng = random.Random(20261226)
    lines, used, left_out = [], 0, 0
    for line in inputs.read_text().splitlines()[::share]:
        name, digits = line.split()
        n = 0 if digits == "-" else len(digits) // 2
        if n == 0:
            continue
        if n > MOST:
            left_out += 1
            continue
        used += 1
        for i, sizes in enumerate(ways(n, rng)):
            lines.append(f"{name}#{i} {digits} " + ",".join(map(str, sizes)))
    return lines, used, left_out


def room_cases(lines, totals):
    """Part two's lines for the programs, and the inputs left out.
    `totals` gives, for an input's name, the bytes of data zlib had
    written when it stopped, given the input whole."""
    rng = random.Random(20261227)
    out, left_out, used = [], 0, 0
    for line in lines:
        name, digits, _ = line.split()
        if not name.endswith("#0"):
            continue
        name = name[:-2]
        n, total = len(digits) // 2, totals[name]
        if total > LARGEST:
            left_out += 1
            continue
        used += 1
        cuts = [[n]]
        if 2 <= n <= 64:
            cuts.append([1] * n)
        for _ in range(2):
            if n >= 2:
                count = rng.randint(2, min(n, 5))
                at = sorted(rng.sample(range(1, n), count - 1))
                cuts.append([b - a for a, b in zip([0] + at, at + [n])])
        rooms = [[1], [2], [3, 1]] if total <= SHORT else []
        rooms += [[max(1, total // 5)], [max(1, total)], [total + 1],
                  [257], [258],
                  [rng.randint(1, max(2, total)) for _ in range(3)]]
        seen = set()
        for i, sizes in enumerate(cuts):
            for j, room in enumerate(rooms):
                key = (tuple(sizes), tuple(room))
                if key in seen:
                    continue
                seen.add(key)
                out.append(f"{name}#{i}.{j} {digits} "
                           + ",".join(map(str, sizes)) + " "
                           + ",".join(map(str, room)))
    return out, used, left_out


def started(program, variant, text):
    """A run of the decoder's program.  Its stack is raised: what Rocq
    writes out is not tail-recursive."""
    return subprocess.Popen(
        ["sh", "-c", f'ulimit -s unlimited 2>/dev/null; exec "$0" {variant}',
         str(program)],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE, text=True), text


def finished(run, what, deadline=DEADLINE):
    process, text = run
    try:
        out, err = process.communicate(text, timeout=deadline)
    except subprocess.TimeoutExpired:
        process.kill()
        out, err = process.communicate()
        done = out.splitlines()
        raise SystemExit(
            f"trial: ERROR {what} had not finished after {deadline} "
            f"seconds, and was stopped; it had answered {len(done)} cases"
            + (f", the last: {done[-1][:160]}" if done else ""))
    if process.returncode != 0 or err.strip():
        raise SystemExit(f"trial: ERROR {what} failed: {err[-2000:]}")
    return out.splitlines()


def reference(program, text, deadline=DEADLINE, used=False):
    """A run of zlib's program: the lines it printed, and what it wrote
    to standard error.  The checkers it is built with stop it, and so
    the trial, on the first thing they find.  With `used`, a refusing
    call is printed with the bytes it used."""
    try:
        ran = subprocess.run([str(program)] + (["used"] if used else []),
                             input=text, text=True,
                             capture_output=True, timeout=deadline)
    except subprocess.TimeoutExpired:
        raise SystemExit(
            f"trial: ERROR zlib's program had not finished after {deadline} "
            f"seconds, and was stopped")
    if ran.returncode != 0:
        raise SystemExit("trial: ERROR zlib's program failed: "
                         + ran.stderr[-2000:])
    return ran.stdout.splitlines(), ran.stderr


def shaped(args, where, stem, text, timed=False):
    """The function of Call.v against zlib on these cases, at every
    call, the refusing ones with the bytes they took.  Gives whether
    something is wrong, and zlib's lines."""
    began = time.monotonic()
    got = finished(started(args.model, "call", text),
                   "the function of Call.v", 5 * LIMIT if timed else DEADLINE)
    took = time.monotonic() - began
    want, _ = reference(args.zlib, text, used=True)
    (args.out / f"{stem}-zlib.txt").write_text("\n".join(want) + "\n")
    (args.out / f"{stem}.txt").write_text("\n".join(got) + "\n")
    failed = False
    if len(got) != len(want):
        print(f"trial: ERROR {where}: the function of Call.v printed "
              f"{len(got)} lines, and zlib {len(want)}")
        failed = True
    differ = [(z, t) for z, t in zip(want, got) if z != t]
    for z, t in differ[:10]:
        print("trial: DIFFERS\n  zlib    ", z[:300], "\n  function", t[:300])
    words = [word for a in want for word in a.split()[1:-1]]
    refusing = sum(word.startswith("bad:") for word in words)
    if any(word.startswith("bad:?") for word in words):
        print(f"trial: ERROR {where}: zlib's program did not say what a "
              f"refusing call used")
        failed = True
    print(f"trial: {where}: the function of Call.v: {len(words)} calls of "
          f"zlib, {refusing} of them refusing; {len(differ)} ways on which "
          f"it and zlib differ")
    if timed:
        print(f"trial: {where}: the function of Call.v took {took:.1f} "
              f"seconds; the limit is {LIMIT}")
        if took > LIMIT:
            print("trial: ERROR the function of Call.v is over the limit")
            failed = True
    return failed or bool(differ), want


def shaped_wrong(args, wanted):
    """The two wrong versions of the function of Call.v.  `wanted` is
    pairs of cases and zlib's lines for them.  True if either is not
    told from zlib."""
    failed = False
    text, want = wanted[0]
    some = "\n".join(text.splitlines()[:PLANTED]) + "\n"
    got = finished(started(args.model, "call-planted", some),
                   "the planted function of Call.v")
    caught = sum(z != t for z, t in zip(want, got))
    print(f"trial: the function of Call.v: the planted difference is caught "
          f"on {caught} of {len(got)} ways")
    if caught == 0:
        print("trial: ERROR the planted difference was not caught")
        failed = True
    told = 0
    for text, want in wanted:
        got = finished(started(args.model, "call-early", text),
                       "the function of Call.v that takes too little")
        told += sum(z != t for z, t in zip(want, got))
    print(f"trial: the function of Call.v: a version whose refusing call "
          f"takes only the bytes before the item it refuses differs from "
          f"zlib on {told} ways")
    if told == 0:
        print("trial: ERROR no input tells such a version from zlib")
        failed = True
    return failed


def kept(args):
    """The kept cases.  True if something is wrong."""
    rng = random.Random(20261228)
    lines = [f"{name}#{i} {digits} " + ",".join(map(str, sizes))
             for name, digits in KEPT
             for i, sizes in enumerate(ways(len(digits) // 2, rng))]
    rlines = [f"{name}#r{i} {digits} {cuts} {room}"
              for i, (name, digits, cuts, room) in enumerate(KEPT_ROOM)]
    for name, digits in KEPT:
        n = len(digits) // 2
        for j, room in enumerate(("1", "2", "3,1", "258")):
            rlines.append(f"{name}#w{j} {digits} {n} {room}")
            rlines.append(f"{name}#e{j} {digits} "
                          + ",".join(["1"] * n) + f" {room}")
    text, rtext = "\n".join(lines) + "\n", "\n".join(rlines) + "\n"
    (args.out / "kept-cases.txt").write_text(text)
    (args.out / "kept-room-cases.txt").write_text(rtext)
    want, _ = reference(args.zlib, text)
    rwant, _ = reference(args.zlib, rtext)
    (args.out / "kept-zlib.txt").write_text("\n".join(want + rwant) + "\n")
    failed = False
    calls = sum(len(a.split()) - 2 for a in want + rwant)
    print(f"trial: kept: {len(KEPT)} inputs written in the trial; "
          f"{len(lines)} ways of cutting and {len(rlines)} with room; "
          f"{calls} calls of zlib")
    for variant, what, cases, wanted in (
            ("timed", "the decoder of Timing.v", text, want),
            ("fast", "the decoder of Fast.v", text, want),
            ("room", "the decoder of Room.v", rtext, rwant),
            ("room-fast", "the function of FastRoom.v", rtext, rwant)):
        got = finished(started(args.model, variant, cases), what)
        differ = [(z, t) for z, t in zip(wanted, got) if z != t]
        for z, t in differ[:10]:
            print("trial: DIFFERS\n  zlib   ", z[:300],
                  "\n  decoder", t[:300])
        if len(got) != len(wanted):
            print(f"trial: ERROR kept: {what} printed {len(got)} lines for "
                  f"{len(wanted)} cases")
            failed = True
        print(f"trial: kept: {what}: {len(differ)} on which it and zlib "
              f"differ")
        failed |= bool(differ)
    for where, stem, cases in (("kept: in pieces", "kept-call", text),
                               ("kept: with room", "kept-call-room", rtext)):
        wrong, _ = shaped(args, where, stem, cases)
        failed |= wrong
    plain = finished(started(args.model, "plain", text),
                     "the decoder of Items.v")
    told = sum(z != p for z, p in zip(want, plain)
               if z.startswith(EMPTY))
    told4 = sum(z != p for z, p in zip(want, plain)
                if z.startswith(NODIST))
    other = [(z, p) for z, p in zip(want, plain)
             if z != p and not z.startswith((EMPTY, NODIST))]
    print(f"trial: kept: without the third timing, {told} ways of cutting "
          f"differ where the code for the code lengths has no code in it")
    print(f"trial: kept: without the fourth timing, {told4} ways of cutting "
          f"differ where no distance has a code")
    if told == 0:
        print("trial: ERROR no kept case tells the third timing apart")
        failed = True
    if told4 == 0:
        print("trial: ERROR no kept case tells the fourth timing apart")
        failed = True
    for z, p in other[:10]:
        print("trial: DIFFERS, and not in timing\n  zlib   ", z[:200],
              "\n  decoder", p[:200])
    failed |= bool(other)
    # zlib must do what is written of these four, or they no longer
    # show it.
    shown = {a.split()[0]: " ".join(a.split()[1:]) for a in rwant}
    for name, calls_wanted in KEPT_SHOWN:
        if shown.get(name) != calls_wanted:
            print(f"trial: ERROR kept: zlib answers `{shown.get(name)}` on "
                  f"{name}, and `{calls_wanted}` is written of it")
            failed = True
    return failed


def main():
    parser = argparse.ArgumentParser()
    for name in ("inputs", "zlib", "model", "out"):
        parser.add_argument("--" + name, required=True, type=pathlib.Path)
    parser.add_argument("--share", type=int, default=1)
    args = parser.parse_args()
    if args.share < 1:
        parser.error("--share is 1 or more")
    args.out.mkdir(parents=True, exist_ok=True)

    kept_failed = kept(args)
    lines, used, left_out = cases(args.inputs, args.share)
    if args.share > 1:
        print(f"trial: one input in {args.share}")
    if not lines:
        print("trial: ERROR no inputs")
        return 1
    text = "\n".join(lines) + "\n"
    (args.out / "cases.txt").write_text(text)

    plain = started(args.model, "plain", text)
    timed = started(args.model, "timed", text)
    fast = started(args.model, "fast", text)
    planted = started(args.model, "planted",
                      "\n".join(lines[:PLANTED]) + "\n")
    zlib_out, zlib_err = reference(args.zlib, text)
    answers = {"zlib": zlib_out,
               "plain": finished(plain, "the decoder of Items.v"),
               "timed": finished(timed, "the decoder of Timing.v"),
               "fast": finished(fast, "the decoder of Fast.v"),
               "planted": finished(planted, "the planted decoder")}
    for name, got in answers.items():
        (args.out / f"{name}.txt").write_text("\n".join(got) + "\n")
        want = min(PLANTED, len(lines)) if name == "planted" else len(lines)
        if len(got) != want:
            print(f"trial: ERROR {name} printed {len(got)} lines "
                  f"for {want} cases")
            return 1
    (args.out / "zlib-messages.txt").write_text(zlib_err)

    # zlib's message for each way of cutting that it refuses.
    message = {}
    for line in zlib_err.splitlines():
        m = re.fullmatch(r"(\S+) used \d+ of \d+: (.*)", line)
        if not m:
            print("trial: ERROR zlib's program wrote:", line[:200])
            return 1
        message[m.group(1)] = m.group(2)

    calls = sum(len(a.split()) - 2 for a in answers["zlib"])
    last = collections.Counter(a.split()[-2].split(":")[0]
                               for a in answers["zlib"])
    if set(last) - {"ok", "end", "bad"}:
        print("trial: ERROR zlib answered otherwise than ok, end or bad:",
              dict(last))
        return 1
    print(f"trial: {used} inputs, {left_out} left out as longer than "
          f"{MOST} bytes; {len(lines)} ways of cutting; {calls} calls of "
          f"zlib")
    print(f"trial: zlib's last call: {last['end']} at the end of a stream, "
          f"{last['ok']} wanting more, {last['bad']} refusing")

    failed = kept_failed
    differ = [(z, t) for z, t in zip(answers["zlib"], answers["timed"])
              if z != t]
    for z, t in differ[:10]:
        print("trial: DIFFERS\n  zlib   ", z[:200], "\n  decoder", t[:200])
    print(f"trial: with zlib's timing, {len(differ)} ways of cutting on "
          f"which the decoder and zlib differ")
    failed |= bool(differ)
    differ = [(z, t) for z, t in zip(answers["zlib"], answers["fast"])
              if z != t]
    for z, t in differ[:10]:
        print("trial: DIFFERS\n  zlib   ", z[:200], "\n  fast   ", t[:200])
    print(f"trial: the fast decoder: {len(differ)} ways of cutting on "
          f"which it and zlib differ")
    failed |= bool(differ)

    by_message = collections.Counter()
    for z, p in zip(answers["zlib"], answers["plain"]):
        if z != p:
            why = message.get(z.split()[0], "not refused by zlib")
            by_message[why] += 1
            if why not in TIMING:
                failed = True
                print("trial: DIFFERS, and not in timing\n  zlib   ", z[:200],
                      "\n  decoder", p[:200])
    for why, count in sorted(by_message.items()):
        print(f"trial: without it, {count} differ where zlib says: {why}")

    caught = sum(z != p for z, p in zip(answers["zlib"], answers["planted"]))
    print(f"trial: the planted difference is caught on {caught} of "
          f"{len(answers['planted'])} ways of cutting")
    if caught == 0:
        print("trial: ERROR the planted difference was not caught")
        failed = True

    # The function in the decided shape, on the same ways of cutting.
    wrong, call_want = shaped(args, "in pieces", "call", text)
    failed |= wrong

    # Part two: with room.
    totals = {a.split()[0][:-2]: int(a.split()[-2].split(":")[2])
              for a in answers["zlib"] if a.split()[0].endswith("#0")}
    rlines, rused, rleft = room_cases(lines, totals)
    rtext = "\n".join(rlines) + "\n"
    (args.out / "room-cases.txt").write_text(rtext)
    room = started(args.model, "room", rtext)
    room_fast = started(args.model, "room-fast", rtext)
    room_planted = started(args.model, "room-planted",
                           "\n".join(rlines[:PLANTED]) + "\n")
    off = {name: started(args.model, name, rtext) for name in SWITCHES}
    zlib_out, zlib_err = reference(args.zlib, rtext)
    ranswers = {"room-zlib": zlib_out,
                "room": finished(room, "the decoder of Room.v"),
                "room-fast": finished(room_fast,
                                      "the function of FastRoom.v"),
                "room-planted": finished(room_planted,
                                         "the planted decoder with room")}
    for name in SWITCHES:
        ranswers[name] = finished(off[name], f"the decoder {name}")
    for name, got in ranswers.items():
        (args.out / f"{name}.txt").write_text("\n".join(got) + "\n")
        want = (min(PLANTED, len(rlines)) if name == "room-planted"
                else len(rlines))
        if len(got) != want:
            print(f"trial: ERROR {name} printed {len(got)} lines "
                  f"for {want} cases")
            return 1
    (args.out / "room-zlib-messages.txt").write_text(zlib_err)
    kinds = collections.Counter(
        word.split(":")[0] for a in ranswers["room-zlib"]
        for word in a.split()[1:-1])
    if set(kinds) - {"ok", "end", "bad", "buf"}:
        print("trial: ERROR zlib answered otherwise than ok, end, bad or "
              "buf:", dict(kinds))
        return 1
    print(f"trial: with room: {rused} inputs, {rleft} left out as more than "
          f"{LARGEST} bytes of data; {len(rlines)} ways of cutting and of "
          f"giving room; {sum(kinds.values())} calls of zlib")
    print(f"trial: with room: zlib's calls: {kinds['ok']} went on, "
          f"{kinds['end']} ended a stream, {kinds['bad']} refused, "
          f"{kinds['buf']} could do nothing")
    differ = [(z, t) for z, t in zip(ranswers["room-zlib"], ranswers["room"])
              if z != t]
    for z, t in differ[:10]:
        print("trial: DIFFERS\n  zlib   ", z[:300], "\n  decoder", t[:300])
    print(f"trial: with room: {len(differ)} ways on which the decoder and "
          f"zlib differ")
    failed |= bool(differ)
    differ = [(z, t) for z, t in zip(ranswers["room-zlib"],
                                     ranswers["room-fast"]) if z != t]
    for z, t in differ[:10]:
        print("trial: DIFFERS\n  zlib   ", z[:300], "\n  fast   ", t[:300])
    print(f"trial: with room: the fast function: {len(differ)} ways on "
          f"which it and zlib differ")
    failed |= bool(differ)
    caught = sum(z != p for z, p in zip(ranswers["room-zlib"],
                                        ranswers["room-planted"]))
    print(f"trial: with room: the planted difference is caught on {caught} "
          f"of {len(ranswers['room-planted'])} ways")
    if caught == 0:
        print("trial: ERROR the planted difference was not caught")
        failed = True
    for name, what in SWITCHES.items():
        told = sum(z != t for z, t in zip(ranswers["room-zlib"],
                                          ranswers[name]))
        print(f"trial: with room: a decoder that {what} differs from zlib "
              f"on {told} ways")
        if told == 0:
            print(f"trial: ERROR no input tells such a decoder from zlib")
            failed = True

    # The function in the decided shape, on the same ways.
    wrong, call_rwant = shaped(args, "with room", "call-room", rtext)
    failed |= wrong
    failed |= shaped_wrong(args, [(text, call_want), (rtext, call_rwant)])

    # Part three: every input whole, the fast decoder, and its time.
    whole, longest = [], 0
    for line in args.inputs.read_text().splitlines():
        name, digits = line.split()
        if digits != "-":
            whole.append(f"{name}#0 {digits} {len(digits) // 2}")
            longest = max(longest, len(digits) // 2)
    wtext = "\n".join(whole) + "\n"
    (args.out / "whole-cases.txt").write_text(wtext)
    began = time.monotonic()
    got = finished(started(args.model, "fast", wtext), "the fast decoder",
                   5 * LIMIT)
    took = time.monotonic() - began
    want, _ = reference(args.zlib, wtext)
    (args.out / "whole-zlib.txt").write_text("\n".join(want) + "\n")
    (args.out / "whole-fast.txt").write_text("\n".join(got) + "\n")
    if len(got) != len(whole) or len(want) != len(whole):
        print(f"trial: ERROR whole: {len(got)} and {len(want)} lines for "
              f"{len(whole)} inputs")
        return 1
    differ = [(z, t) for z, t in zip(want, got) if z != t]
    for z, t in differ[:10]:
        print("trial: DIFFERS\n  zlib   ", z[:200], "\n  fast   ", t[:200])
    print(f"trial: whole: all {len(whole)} inputs that are not empty, the "
          f"longest of {longest} bytes; {len(differ)} on which the fast "
          f"decoder and zlib differ")
    failed |= bool(differ)
    print(f"trial: whole: the fast decoder took {took:.1f} seconds for all "
          f"of them; the limit is {LIMIT}")
    if took > LIMIT:
        print("trial: ERROR the fast decoder is over the limit")
        failed = True

    wrong, _ = shaped(args, "whole", "whole-call", wtext, timed=True)
    failed |= wrong

    # The same inputs whole, with room given call by call.
    wrtext = "".join(f"{line} {ROOM}\n" for line in whole)
    (args.out / "whole-room-cases.txt").write_text(wrtext)
    began = time.monotonic()
    got = finished(started(args.model, "room-fast", wrtext),
                   "the fast function with room", 5 * LIMIT)
    took = time.monotonic() - began
    want, _ = reference(args.zlib, wrtext)
    (args.out / "whole-room-zlib.txt").write_text("\n".join(want) + "\n")
    (args.out / "whole-room-fast.txt").write_text("\n".join(got) + "\n")
    if len(got) != len(whole) or len(want) != len(whole):
        print(f"trial: ERROR whole with room: {len(got)} and {len(want)} "
              f"lines for {len(whole)} inputs")
        return 1
    differ = [(z, t) for z, t in zip(want, got) if z != t]
    for z, t in differ[:10]:
        print("trial: DIFFERS\n  zlib   ", z[:200], "\n  fast   ", t[:200])
    calls = sum(len(a.split()) - 2 for a in want)
    print(f"trial: whole with room: the same inputs, {ROOM} bytes of room "
          f"at each call, {calls} calls of zlib; {len(differ)} inputs on "
          f"which the fast function with room and zlib differ")
    failed |= bool(differ)
    print(f"trial: whole with room: the fast function took {took:.1f} "
          f"seconds for all of them; the limit is {LIMIT}")
    if took > LIMIT:
        print("trial: ERROR the fast function with room is over the limit")
        failed = True

    wrong, _ = shaped(args, "whole with room", "whole-room-call", wrtext,
                      timed=True)
    failed |= wrong

    if failed:
        print("trial: ERROR see above")
        return 1
    print("trial: passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
