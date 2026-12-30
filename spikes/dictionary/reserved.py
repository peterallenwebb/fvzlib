#!/usr/bin/env python3
"""A first block of the reserved type after a dictionary, tried against
pristine zlib.

Obligation 27 of spikes/streamobligations is of a stream with no
dictionary.  The drafts DObligations.v and DRawObligations.v say it
again after a dictionary: `drefuses` and `rrefuses`.  Of a stream that
has taken its dictionary and has used none of the Deflate data, the
call that is given the first byte of the data, where that byte begins a
block of the reserved type, returns Z_DATA_ERROR, uses that byte and no
more, writes nothing, and asks for no memory.  And nothing was written
since the dictionary.  This tries the rule against zlib.

A zlib stream: a header that names a dictionary, its identifier, then
the data; the dictionary is given at the request.  A raw stream: one
dictionary given before the first call of inflate.  Every window from 8
to 15 bits, four dictionaries from 1 byte to 40,000, six reserved bytes
each, with 0, 1 or 5 bytes after; the stream given whole, a byte at a
time, and cut in two at every place; three flush values; room 0, 1 and
64.

A wrong rule has to be broken, and so has an answer of zlib's made
wrong: `--wrong-rule` and `--wrong-answer`.

The program is dictcalls.  It uses the scripts' form of rules.py."""
import argparse
import random
import sys
import zlib

import rules as R

WRONG_RULES = ("before-the-dictionary", "one-byte-more", "asks-for-memory")
WRONG_ANSWERS = ("returns-ok", "uses-one-more", "writes-a-byte")


def header(bits):
    """The two bytes of a header that names a dictionary."""
    cmf = ((bits - 8) << 4) | 8
    flg = 0x20 | (2 << 6)
    flg += 31 - ((cmf << 8) | flg) % 31
    return bytes([cmf, flg])


def cuts(total):
    """Ways of giving the stream: whole, a byte at a time, and cut in
    two at each place."""
    out = [[total], [1] * total]
    for at in range(1, total):
        out.append([at, total - at])
    return out


def scripts():
    r = random.Random("reserved-after-a-dictionary")
    dicts = [b"a", b"hello hello", bytes(range(256)) * 3, r.randbytes(40000)]
    reserved = [b for b in range(256) if b & 6 == 6]
    out = []
    for kind in ("zlib", "raw"):
        for bits in range(8, 16):
            for d in dicts:
                for b in r.sample(reserved, 6):
                    more = r.randbytes(r.choice([0, 1, 5]))
                    if kind == "zlib":
                        stream = (header(bits) + zlib.adler32(d).to_bytes(4, "big")
                                  + bytes([b]) + more)
                        first = 6
                    else:
                        stream = bytes([b]) + more
                        first = 0
                    for cut in cuts(len(stream)):
                        for flush in "nsf":
                            for room in (0, 1, 64):
                                ops = []
                                if kind == "raw":
                                    ops.append(("d", d))
                                pos = 0
                                given = False
                                for c in cut:
                                    ops.append(("i", c, room, flush))
                                    pos += c
                                    if kind == "zlib" and not given and pos >= 6:
                                        # zlib asks at the call that uses
                                        # the sixth byte
                                        ops.append(("d", d))
                                        ops.append(("i", len(stream), room, flush))
                                        given = True
                                ops.append(("i", len(stream), room, flush))
                                s = R.Script(f"r{len(out)}", kind, stream, ops, bits=bits)
                                s.first = first
                                out.append(s)
    return out


def check(s, row, wrong_rule, wrong_answer):
    """(times the rule spoke, what broke) for one script's row."""
    answers, data = R.parse(row)
    pos = 0
    taken = final = hit = False
    said = 0
    broke = []
    wrote_all = 0
    for op, ans in zip(s.ops, answers):
        if op[0] == "d":
            taken = taken or ans[1] == 0
            continue
        _, ret, used, wrote, req, _tin, _tout, _ad = ans
        offered = min(op[1], len(s.stream) - pos)
        before = pos
        speaks = (taken and not final and not hit and before == s.first
                  and offered > 0)
        if wrong_rule == "before-the-dictionary":
            speaks = not final and not hit and before + offered > s.first
        if speaks:
            if wrong_answer == "returns-ok":
                ret = 0
            if wrong_answer == "uses-one-more":
                used += 1
            if wrong_answer == "writes-a-byte":
                wrote += 1
        pos += used
        wrote_all += wrote
        if speaks:
            hit = True
            said += 1
            want = 2 if wrong_rule == "one-byte-more" else 1
            ok = (ret == -3 and used == want and pos == s.first + want
                  and wrote_all == 0 and req == 0)
            if wrong_rule == "asks-for-memory":
                ok = ok and req == 1
            if not ok:
                broke.append(f"{s.name} {s.kind} bits {s.bits}: ret {ret}, used {used}, "
                             f"written {wrote_all}, asked {req}")
        if ret in (1, -3, -4, -2):
            final = True
    return said, broke


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    parser.add_argument("--wrong-rule", choices=WRONG_RULES,
                        help="check a rule made wrong; it has to break")
    parser.add_argument("--wrong-answer", choices=WRONG_ANSWERS,
                        help="make zlib's answer wrong; the rule has to refuse it")
    args = parser.parse_args()
    ss = scripts()
    rows = R.run_all(args.zlib, [s.line() for s in ss])
    if len(rows) != len(ss):
        print(f"reserved: ERROR {len(ss)} scripts and {len(rows)} rows")
        return 1
    said = silent = 0
    broke = []
    for s, row in zip(ss, rows):
        n, b = check(s, row, args.wrong_rule or "", args.wrong_answer or "")
        said += n
        silent += n == 0
        broke += b
    wrong = args.wrong_rule or args.wrong_answer
    if wrong:
        what = "rule" if args.wrong_rule else "answer"
        if broke:
            print(f"reserved: with the wrong {what} {wrong} the check breaks, "
                  f"in {len(broke)} of {said} calls, as it should")
            return 0
        print(f"reserved: ERROR with the wrong {what} {wrong} the rule held")
        return 1
    if silent:
        print(f"reserved: ERROR the rule did not speak in {silent} scripts")
        return 1
    for b in broke[:5]:
        print("reserved: ERROR broken:", b[:400])
    if broke:
        return 1
    print(f"reserved: passed: the rule spoke once in each of {len(ss)} scripts "
          f"and held in each")
    return 0


if __name__ == "__main__":
    sys.exit(main())
