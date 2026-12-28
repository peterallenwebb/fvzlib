#!/usr/bin/env python3
"""A candidate rule, tried against pristine zlib: the data of the blocks
a call has used is written, when there is room.

No draft says it, and the obligations without a dictionary do not say
it: DKeptBack.v, DKeptBackRaw.v and KeptBackPlain.v prove that a
decoder may use all of a stream up to a sync flush, write nothing with
room for all of it, and then do nothing.  A reader that the assistant
started found that on 2026-12-28.  This tries what zlib does, so that a
rule can be put to the owner.

The streams have flushes in them, which end a block on a byte: zlib
streams and raw ones, with a dictionary and without, at three windows
and three levels of compression, one of them stored blocks, with sync
flushes and with full ones.  The calls go to each flush with room for
everything, with exactly the room for the data, in halves, a byte at a
time, with room for three bytes, and in random pieces, with the three
flush values.

Two things are checked at every call that goes on.

- The candidate: when the bytes used reach a flush, the data up to that
  flush is written, or the call filled its room.
- And more than the candidate: with room to spare, what is written is
  what one call of a decoder given the bytes used, and all the room,
  writes.  The decoder is Python's, which is zlib's C called another
  way: so this says that zlib's output does not depend on how the calls
  are cut, and not that it is right.

It uses the scripts' form and the program of rules.py."""
import argparse
import collections
import random
import sys
import zlib

import rules as R

WRONG_RULES = ("six-bytes-earlier",)
WRONG = ""
count = collections.Counter()
broken = []
def law(name, holds, s, why=""):
    count[name] += 1
    if not holds:
        count[name + " BROKEN"] += 1
        if len(broken) < 6: broken.append(f"{name}: {s.name}: {why}")

def make():
    scripts = []
    for kind in ("zlib", "raw"):
        for cw in (9, 12, 15):
            for ds in (0, 3, 300, (1 << cw) + 300):
                for level in (9, 1, 0):
                    for sizes in ((6, 1, 40), (300, 0, 5), (3000, 700, 1)):
                        for fm, fname in ((zlib.Z_SYNC_FLUSH, "sync"), (zlib.Z_FULL_FLUSH, "full")):
                            r = random.Random(f"h/{kind}/{cw}/{ds}/{level}/{sizes}/{fname}")
                            d = R.text(ds, r) if ds else b""
                            wb = cw if kind == "zlib" else -cw
                            c = zlib.compressobj(level, zlib.DEFLATED, wb, zdict=d) if ds else zlib.compressobj(level, zlib.DEFLATED, wb)
                            z = b""; data = b""; ends = []
                            for n in sizes:
                                piece = R.from_dictionary(d, n, r) if ds else R.text(n, r)
                                data += piece
                                z += c.compress(piece) + c.flush(fm)
                                ends.append((len(z), len(data)))
                            more = R.text(20, r); data += more
                            z += c.compress(more) + c.flush()
                            head = 0 if kind == "raw" else (6 if ds else 2)
                            pre = []
                            if kind == "raw":
                                if ds: pre = [("d", d)]
                            elif ds:
                                pre = [("i", len(z), 64, "n"), ("d", d)]
                            n = len(data)
                            ways = {}
                            for f in "nsf":
                                # to each flush, with room for everything; then given nothing
                                ops = []; at = head
                                for e, _ in ends:
                                    ops += [("i", e - at, n + 64, f), ("i", 0, n + 64, f)]; at = e
                                ways[f"to-flush-{f}"] = ops
                                # to each flush with exactly the room for the data so far
                                ops = []; at = head; wr = 0
                                for e, dn in ends:
                                    ops += [("i", e - at, dn - wr, f), ("i", 0, 5, f)]; at = e; wr = dn
                                ways[f"exact-{f}"] = ops
                            # to each flush in two calls
                            ops = []; at = head
                            for e, _ in ends:
                                half = (e - at) // 2
                                ops += [("i", half, n + 64, "n"), ("i", e - at - half, n + 64, "s")]; at = e
                            ways["halves"] = ops
                            if len(z) <= 600:
                                ways["bytes"] = [("i", 1, n + 64, "n")] * (len(z) + 2)
                                ways["bytes-sync"] = [("i", 1, n + 64, "s")] * (len(z) + 2)
                            # to each flush with little room, again and again
                            if n <= 400:
                                ops = []; at = head; wr = 0
                                for e, dn in ends:
                                    ops += [("i", e - at, 3, "s")] * ((dn - wr) // 3 + 2); at = e; wr = dn
                                ways["room3"] = ops
                            for k in range(3):
                                ways[f"pieces{k}"] = [("i", r.randrange(0, 80), r.randrange(0, 90), r.choice("nnsf"))
                                                      for _ in range((len(z) + n) // 30 + 12)]
                            for bits in sorted({cw, 15}):
                                for way, ops in ways.items():
                                    s = R.Script(f"h/{kind}/w{cw}/d{ds}/l{level}/{sizes[0]}/{fname}/b{bits}/{way}", kind, z,
                                                 pre + ops + [("i", len(z), n + 64, "n")], bits=bits)
                                    s.expect = dict(data=data, ends=ends, head=head, d=d, npre=len(pre))
                                    scripts.append(s)
    return scripts

def decoded(d, used):
    o = zlib.decompressobj(-15, zdict=d) if d else zlib.decompressobj(-15)
    return o.decompress(used)

def check(s, answers, got):
    e = s.expect
    law("every call has its answer", len(answers) == len(s.ops), s)
    if len(answers) != len(s.ops): return 0
    pos = written = 0; n = 0
    shift = 6 if WRONG == "six-bytes-earlier" else 0
    for i, (op, a) in enumerate(zip(s.ops, answers)):
        if op[0] == "d":
            law("the dictionary is taken", a[1] == 0, s, f"{a}"); continue
        ret, used, wrote = a[1], a[2], a[3]
        pos += used; written += wrote
        if i < e["npre"]:
            continue
        n += 1
        why = f"call {i} {op} {a}: used to {pos}, {written} written"
        room = op[2]
        law("the codes after the header: Z_OK, Z_BUF_ERROR, Z_STREAM_END", ret in (0, -5, 1), s, why)
        if ret == 1: break
        for end, dn in e["ends"]:
            if end - shift <= pos:
                law("CANDIDATE: the bytes used hold whole blocks to a flush: their data is written, or the room is filled",
                    written >= dn or wrote == room, s, why + f"; flush at {end} with {dn} of data")
                if written < dn: count["   of those, the room was filled first"] += 1
        if wrote < room and pos >= e["head"]:
            out = decoded(e["d"], s.stream[e["head"]:pos])
            law("with room to spare, what is written is what one call with all the room writes of the bytes used",
                written == len(out) and got[:written] == out, s, why + f"; one call writes {len(out)}")
    law("what is written begins the data", got == e["data"][:len(got)], s)
    return n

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
    calls = 0
    for s, o in zip(scripts, outs):
        answers, got = R.parse(o)
        calls += check(s, answers, got)
    if args.wrong_rule:
        if broken:
            print(f"held: with the wrong rule {args.wrong_rule} the check breaks, "
                  f"as it should: {sum(v for k, v in count.items() if k.endswith(' BROKEN'))} times")
            return 0
        print(f"held: ERROR with the wrong rule {args.wrong_rule} every rule held")
        return 1
    print(f"held: {len(scripts)} scripts, {calls} calls of zlib after the header and the dictionary")
    for k in sorted(count):
        print(f"held:   {count[k]:8d}  {k}")
    for b in broken:
        print("held: ERROR broken:", b[:400])
    if broken:
        return 1
    print(f"held: passed: every rule held, in {len(scripts)} scripts and {calls} calls of zlib")
    return 0


if __name__ == "__main__":
    sys.exit(main())
