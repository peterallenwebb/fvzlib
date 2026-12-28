#!/usr/bin/env python3
"""What the raw draft promises after a dictionary given at another time
than the start, tried against pristine zlib.

DRawObligations.v promises the data of a raw stream with one
dictionary given before the first call of inflate.  A dictionary given
at any other time leaves the stream "free": nothing more is promised
of its data.  Until 2026-12-28 nothing at all was promised then.  The
collaborator's review of that day asked that the bounds, the counters
and the memory still be promised, and that a dictionary taken after
memory was refused should not bring the stream back.  The owner
decided so.  This follows the phases of that text and checks each
rule that it gives for a free stream, and for a dictionary given
where the stream stands, wherever the rule says something.

The scripts give a raw stream dictionaries at the start, between
calls, after the end, after a block that is no block, and after memory
was refused; the allocator refuses the window's first request, or its
second, or none.

It uses the scripts' form and the program of rules.py."""
import argparse
import collections
import random
import sys
import zlib

import rules as R

WRONG_RULES = ("a-dictionary-brings-it-back", "the-dictionary-is-counted",
               "a-second-window", "free-asks-for-memory")
WRONG = ""
count = collections.Counter()
broken = []


def law(name, holds, s, why=""):
    count[name] += 1
    if not holds:
        count[name + " BROKEN"] += 1
        if len(broken) < 6:
            broken.append(f"{name}: {s.name}: {why}")


def make():
    scripts = []
    for cw in (9, 15):
        for ds in (0, 40):
            for n in (0, 1, 60, 700):
                for level in (9, 0):
                    r = random.Random(f"f/{cw}/{ds}/{n}/{level}")
                    d = R.text(ds, r) if ds else b""
                    data = R.from_dictionary(d, n, r) if ds else R.text(n, r)
                    c = zlib.compressobj(level, zlib.DEFLATED, -cw, zdict=d) if ds else \
                        zlib.compressobj(level, zlib.DEFLATED, -cw)
                    z = c.compress(data) + c.flush()
                    c = zlib.compressobj(level, zlib.DEFLATED, -cw, zdict=d) if ds else \
                        zlib.compressobj(level, zlib.DEFLATED, -cw)
                    bad = c.compress(data) + c.flush(zlib.Z_SYNC_FLUSH) + b"\x07" + bytes(9)
                    other = R.text(7, r)
                    for vname, stream in (("right", z), ("bad", bad), ("junk", z + b"\x00\x01")):
                        for k in range(10):
                            ops = []
                            if ds and r.random() < 0.6:
                                ops.append(("d", d))
                            for _ in range(r.randrange(3, 14)):
                                if r.random() < 0.3:
                                    ops.append(("d", r.choice([other, d, b"", b"x"])))
                                else:
                                    ops.append(("i", r.choice([0, 1, 2, 5, 30, len(stream)]),
                                                r.choice([0, 1, 3, 40, n + 64]), r.choice("nnsf")))
                            ops += [("i", len(stream), n + 64, "n"), ("d", other), ("i", 5, 5, "f"),
                                    ("i", 0, 3, "n")]
                            for refuse in (0, 2, 3):
                                s = R.Script(f"f/{cw}/d{ds}/n{n}/l{level}/{vname}/{k}/r{refuse}", "raw",
                                             stream, ops, refuse=refuse, bits=15)
                                scripts.append(s)
    return scripts


def check(s, line):
    words = line.split()
    law("the answers are this script's", bool(words) and words[0] == s.name, s, line[:60])
    if not words or words[0] != s.name:
        return 0
    answers, got = R.parse(line)
    kinds = [a[0] for a in answers] == [op[0] for op in s.ops]
    law("every call has its answer, of its kind", kinds, s)
    if not kinds:
        return 0
    law("what is written is what the calls say they wrote",
        len(got) == sum(a[3] for a in answers if a[0] == "i"), s)
    phase = ("start",)
    asked_so_far = 1                  # inflateInit2's request
    windows = 0
    pos = 0
    for op, a in zip(s.ops, answers):
        why = f"{phase} {op if op[0] == 'i' else ('d', len(op[1]))} {a}"
        if op[0] == "d":
            ret, req = a[1], a[2]
            law("a dictionary asks for memory once at most", req in (0, 1), s, why)
            asked = req == 1
            granted = asked_so_far + 1 != s.refuse
            asked_so_far += req
            refused = asked and not granted
            if asked and granted:
                windows += 1
            want = -4 if refused else 0
            if phase[0] == "start":
                law("at the start: the window is asked for; Z_OK, or Z_MEM_ERROR if it is refused",
                    asked and ret == want, s, why)
                phase = ("dead",) if refused else ("going", 0, 0)
            elif phase[0] in ("going", "over"):
                law("after the dictionary of the start, live or over: no memory is asked for, and Z_OK",
                    not asked and ret == 0, s, why)
                phase = ("free", phase[-2], phase[-1], False)
            elif phase[0] == "dead":
                law("after memory was refused at the start: the window is asked for again; Z_OK, or Z_MEM_ERROR if it is refused",
                    asked and ret == want, s, why)
                phase = ("free", 0, 0, WRONG != "a-dictionary-brings-it-back")
            else:
                if phase[0] == "free" and not phase[3]:
                    law("free, and not refused memory: a dictionary asks for no memory, and Z_OK",
                        not asked and ret == 0, s, why)
                law("plain or free: Z_MEM_ERROR if memory is asked for and refused, and Z_OK otherwise",
                    ret == want, s, why)
                dead = phase[3] or refused
                if WRONG == "a-dictionary-brings-it-back" and not refused:
                    dead = False
                phase = ("free", phase[1], phase[2], dead)
            continue
        _, ret, used, wrote, req, tin, tout, _ = a
        offered = min(op[1], len(s.stream) - pos)
        room = op[2]
        pos += used
        granted = asked_so_far + 1 != s.refuse
        asked_so_far += req
        if req and granted:
            windows += 1
        if phase[0] == "start":
            phase = ("plain", tin, tout, ret == -4)
        elif phase[0] == "plain":
            phase = ("plain", tin, tout, phase[3] or ret == -4)
        elif phase[0] == "going":
            phase = ("over", ret, tin, tout) if ret in (1, -3) else ("going", tin, tout)
        elif phase[0] in ("over", "dead"):
            pass
        elif phase[3]:
            law("free, memory refused before: Z_MEM_ERROR, nothing used, written or asked for, and the counters stay",
                ret == -4 and used == 0 and wrote == 0 and req == 0 and tin == phase[1] and tout == phase[2], s, why)
        else:
            n, m = phase[1], phase[2]
            law("free: no memory is asked for", req == (1 if WRONG == "free-asks-for-memory" else 0), s, why)
            law("free: the codes: Z_OK, Z_BUF_ERROR, Z_STREAM_END or Z_DATA_ERROR", ret in (0, -5, 1, -3), s, why)
            law("free: bounds: no more used than given, no more written than the room",
                used <= offered and wrote <= room, s, why)
            counted = len(s.ops[0][1]) if WRONG == "the-dictionary-is-counted" and s.ops[0][0] == "d" else 0
            law("free: total_in grows by what the call used, total_out by what it wrote",
                tin == n + used and tout == m + wrote + counted, s, why)
            phase = ("free", tin, tout, False)
    law("the window is granted once at most", windows <= (0 if WRONG == "a-second-window" else 1), s, f"{windows}")
    return len(s.ops)


def main():
    global WRONG
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    parser.add_argument("--wrong-rule", choices=WRONG_RULES,
                        help="check with this rule made wrong: the check has to break")
    args = parser.parse_args()
    WRONG = args.wrong_rule or ""
    scripts = make()
    outs = R.run_all(args.zlib, [s.line() for s in scripts])
    if len(outs) != len(scripts):
        print(f"free: ERROR {len(scripts)} scripts and {len(outs)} lines of answers")
        return 1
    calls = 0
    for s, o in zip(scripts, outs):
        calls += check(s, o)
    if args.wrong_rule:
        if broken:
            print(f"free: with the wrong rule {args.wrong_rule} the check breaks, "
                  f"as it should: {sum(v for k, v in count.items() if k.endswith(' BROKEN'))} times")
            return 0
        print(f"free: ERROR with the wrong rule {args.wrong_rule} every rule held")
        return 1
    for k in sorted(count):
        print(f"free:   {count[k]:8d}  {k}")
    for b in broken:
        print("free: ERROR broken:", b[:400])
    if broken:
        return 1
    print(f"free: passed: every rule held, in {len(scripts)} scripts and {calls} calls of zlib")
    return 0


if __name__ == "__main__":
    sys.exit(main())
