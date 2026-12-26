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

With --share N only one input in N is used in parts one and two: the
first, and every Nth after it.  The Makefile's `trial` does that, to
keep the full check short, and its `trial-all` uses every input.  Part
three always uses every input.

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
TIMING = ("invalid bit length repeat",
          "invalid code -- missing end-of-block")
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


def finished(run, what):
    process, text = run
    out, err = process.communicate(text)
    if process.returncode != 0 or err.strip():
        raise SystemExit(f"trial: ERROR {what} failed: {err[-2000:]}")
    return out.splitlines()


def main():
    parser = argparse.ArgumentParser()
    for name in ("inputs", "zlib", "model", "out"):
        parser.add_argument("--" + name, required=True, type=pathlib.Path)
    parser.add_argument("--share", type=int, default=1)
    args = parser.parse_args()
    if args.share < 1:
        parser.error("--share is 1 or more")
    args.out.mkdir(parents=True, exist_ok=True)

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
    zlib = subprocess.run([str(args.zlib)], input=text, text=True,
                          capture_output=True)
    if zlib.returncode != 0:
        print("trial: ERROR zlib's program failed:", zlib.stderr[-2000:])
        return 1
    answers = {"zlib": zlib.stdout.splitlines(),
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
    (args.out / "zlib-messages.txt").write_text(zlib.stderr)

    # zlib's message for each way of cutting that it refuses.
    message = {}
    for line in zlib.stderr.splitlines():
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

    failed = False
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
    zlib = subprocess.run([str(args.zlib)], input=rtext, text=True,
                          capture_output=True)
    if zlib.returncode != 0:
        print("trial: ERROR zlib's program failed:", zlib.stderr[-2000:])
        return 1
    ranswers = {"room-zlib": zlib.stdout.splitlines(),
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
    (args.out / "room-zlib-messages.txt").write_text(zlib.stderr)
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
    got = finished(started(args.model, "fast", wtext), "the fast decoder")
    took = time.monotonic() - began
    zlib = subprocess.run([str(args.zlib)], input=wtext, text=True,
                          capture_output=True)
    if zlib.returncode != 0:
        print("trial: ERROR zlib's program failed:", zlib.stderr[-2000:])
        return 1
    want = zlib.stdout.splitlines()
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

    # The same inputs whole, with room given call by call.
    wrtext = "".join(f"{line} {ROOM}\n" for line in whole)
    (args.out / "whole-room-cases.txt").write_text(wrtext)
    began = time.monotonic()
    got = finished(started(args.model, "room-fast", wrtext),
                   "the fast function with room")
    took = time.monotonic() - began
    zlib = subprocess.run([str(args.zlib)], input=wrtext, text=True,
                          capture_output=True)
    if zlib.returncode != 0:
        print("trial: ERROR zlib's program failed:", zlib.stderr[-2000:])
        return 1
    want = zlib.stdout.splitlines()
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

    if failed:
        print("trial: ERROR see above")
        return 1
    print("trial: passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
