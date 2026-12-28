"""Rules for calls of inflate after a dictionary is taken, tried against
pristine zlib.

For step 7 of the design of Milestone 4.  The draft of the obligations
for a dictionary, DObligations.v, says of a call after a dictionary what
the obligations without one say of any call: no byte past the end, the
return value by flush value, the data whatever the check, where a call
stops, a whole stream with other bytes after it, and that what is over
stays over.  This tries each against zlib before it is put to the owner.

The streams are zlib streams with a dictionary from a compressor, at
each window it makes, 512 bytes to 32K.  Each is run as it is, with
other bytes after it, with itself after it, and with a wrong check.
inflateInit2 is given the stream's window, 32K, and 0 for "take the
header's".  A window of 256 bytes is not here: the compressor makes
none.

It uses the scripts' form and the program of rules.py."""
import argparse
import collections
import random
import sys
import zlib

import rules as R

# A wrong rule to check with, to see that the checks can fail.
WRONG_RULES = ("stops-short", "the-end-takes-what-follows", "a-wrong-check-ends")
WRONG = ""

count = collections.Counter()
broken = []


def law(name, holds, script, why=""):
    count[name] += 1
    if not holds:
        count[name + " BROKEN"] += 1
        if len(broken) < 30:
            broken.append(f"{name}: {script.name}: {why}")


def ways(left, data_len, r):
    """Ways of calling inflate on the rest of a stream."""
    w = {"whole": [("i", left, data_len + 64, "n")],
         "exact": [("i", left, data_len, "n")],
         "exact-sync": [("i", left, data_len, "s")],
         "finish": [("i", left, data_len + 64, "f")],
         "finish-exact": [("i", left, data_len, "f")],
         "finish-short": [("i", left, max(0, data_len - 1), "f"), ("i", left, 5, "f")]}
    if left <= 400 and data_len <= 3000:
        w["bytes"] = [("i", 1, data_len + 64, "n")] * (left + 2)
        w["bytes-finish"] = [("i", 1, data_len + 64, "f")] * (left + 2)
    if data_len <= 300:
        w["room1"] = [("i", left, 1, "n")] * (data_len + 3)
        w["room0-then"] = [("i", left, 0, "n"), ("i", left, 0, "s"), ("i", left, data_len, "n")]
    for k in range(3):
        pieces = []
        for _ in range(4 * (left + data_len) // 40 + 12):
            pieces.append(("i", r.randrange(0, 80), r.randrange(0, 90), r.choice("nnsf")))
        pieces += [("i", left, data_len + 64, "n")]
        w[f"pieces{k}"] = pieces
    return w


def make_scripts():
    scripts = []
    for cw in range(9, 16):
        size = 1 << cw
        for ds in (3, 300, size + 300):
            for n in (0, 1, 60, 3000):
                r = random.Random(f"a{cw}/{ds}/{n}")
                d = R.text(ds, r)
                data = R.from_dictionary(d, n, r)
                c = zlib.compressobj(9, zlib.DEFLATED, cw, zdict=d)
                z = c.compress(data) + c.flush()
                assert z[1] & 0x20
                junk = bytes(r.randrange(256) for _ in range(50))
                variants = {"plain": (z, True), "junk1": (z + b"\x00", True),
                            "junk50": (z + junk, True), "again": (z + z, True),
                            "badcheck-last": (z[:-1] + bytes([z[-1] ^ 1]) + junk[:7], False),
                            "badcheck-first": (z[:-4] + bytes([z[-4] ^ 0x80]) + z[-3:], False)}
                for vname, (stream, right) in variants.items():
                    for bits in sorted({cw, 15, 0}):
                        for way, ops in ways(len(stream) - 6, n, r).items():
                            if bits != 15 and way.startswith(("bytes", "room1", "pieces1", "pieces2")):
                                continue
                            # after the stream is over: inflate, a dictionary, inflate
                            tail = [("i", 10, 10, "n"), ("d", d), ("i", 10, 10, "f"), ("i", 0, 0, "s")]
                            s = R.Script(f"a{cw}/d{ds}/n{n}/{vname}/b{bits}/{way}", "zlib", stream,
                                         [("i", len(stream), n + 64, "n"), ("d", d)] + ops + tail,
                                         bits=bits)
                            s.expect = dict(data=data, zend=len(z), right=right)
                            scripts.append(s)
    return scripts


def check(s, answers, got):
    data, zend, right = s.expect["data"], s.expect["zend"], s.expect["right"]
    law("every call has its answer", len(answers) == len(s.ops), s)
    if len(answers) != len(s.ops):
        return
    a0 = answers[0]
    law("the first call asks for the dictionary, with six bytes used",
        a0[1] == 2 and a0[2] == 6 and a0[3] == 0, s, f"{a0}")
    law("the dictionary is taken", answers[1][1] == 0, s, f"{answers[1]}")
    if a0[1] != 2 or answers[1][1] != 0:
        return
    pos, written, over = 6, 0, None
    for op, ans in zip(s.ops[2:], answers[2:]):
        if op[0] == "d":
            _, ret, req, ad = ans
            if over is not None:
                law("over: a dictionary given after the end or a refusal: Z_STREAM_ERROR, no request for memory",
                    ret == -2 and req == 0, s, f"{ans}")
            continue
        _, ret, used, wrote, req, tin, tout, ad = ans
        flush = op[3]
        offered = min(op[1], len(s.stream) - pos)
        room = op[2]
        before_pos, before_written = pos, written
        pos += used
        written += wrote
        why = f"{op} {ans} at {before_pos} of {zend}, {before_written} of {len(data)} written"
        if over is not None:
            law("over: after Z_STREAM_END or Z_DATA_ERROR every call returns the same and does nothing",
                ret == over and used == 0 and wrote == 0 and req == 0, s, why)
            continue
        law("the codes: Z_OK, Z_BUF_ERROR, Z_STREAM_END or Z_DATA_ERROR", ret in (0, -5, 1, -3), s, why)
        law("no memory is asked for", req == 0, s, why)
        law("bounds: no more used than given, no more written than the room",
            used <= offered and wrote <= room, s, why)
        law("15: what is written begins the data, whatever the check",
            got[:written] == data[:written] and written <= len(data), s, why)
        law("4: no byte is used past the end of the stream", pos <= zend, s, why)
        if pos > zend - 4:
            law("15: no byte of the check is used before all the data is written",
                written == len(data), s, why)
        if flush == "f":
            law("9: with Z_FINISH, never Z_OK", ret != 0, s, why)
        else:
            if ret == 0:
                law("9: Z_OK only with something used or written", used > 0 or wrote > 0, s, why)
            if ret == -5:
                law("9: Z_BUF_ERROR, without Z_FINISH, only with nothing used and nothing written",
                    used == 0 and wrote == 0, s, why)
        if ret in (0, -5):
            law("17: Z_OK or Z_BUF_ERROR: all that was given is used, or all the room is filled",
                used == offered or (wrote == room and WRONG != "stops-short"), s, why)
        if right and offered >= zend - before_pos and room >= len(data) - before_written:
            end = len(s.stream) if WRONG == "the-end-takes-what-follows" else zend
            law("the rest of the stream given, with room, whatever follows it: Z_STREAM_END, and none of what follows is used",
                ret == 1 and pos == end and written == len(data), s, why)
            if offered > zend - before_pos:
                count["   of those, with other bytes after the stream in what was given"] += 1
        if ret == 1:
            law("the end: all the stream used and all the data written",
                pos == zend and written == len(data) and right, s, why)
            over = 1
        if ret == -3:
            law("a refusal is of a stream whose check is wrong: all the data written first, and the four bytes of the check used",
                (not right) and written == len(data) and pos == zend, s, why)
            over = -3
    want = 1 if right or WRONG == "a-wrong-check-ends" else -3
    law("a right stream ends, and one with a wrong check is refused", over == want, s, f"{over}")


def main():
    global WRONG
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    parser.add_argument("--wrong-rule", choices=WRONG_RULES,
                        help="check with this rule made wrong: the check has to break")
    args = parser.parse_args()
    WRONG = args.wrong_rule or ""
    scripts = make_scripts()
    outs = R.run_all(args.zlib, [s.line() for s in scripts])
    assert len(outs) == len(scripts)
    calls = 0
    for s, o in zip(scripts, outs):
        assert o.split()[0] == s.name
        answers, got = R.parse(o)
        calls += len(s.ops)
        check(s, answers, got)
    if args.wrong_rule:
        if broken:
            print(f"after: with the wrong rule {args.wrong_rule} the check breaks, "
                  f"as it should: {sum(v for k, v in count.items() if k.endswith(' BROKEN'))} times")
            return 0
        print(f"after: ERROR with the wrong rule {args.wrong_rule} every rule held")
        return 1
    print(f"after: {len(scripts)} scripts, {calls} calls of zlib")
    for key in sorted(count):
        print(f"after:   {count[key]:7d}  {key}")
    for b in broken:
        print("after: ERROR broken:", b[:400])
    if broken:
        return 1
    print(f"after: passed: every rule held, in {len(scripts)} scripts and {calls} calls of zlib")
    return 0


if __name__ == "__main__":
    sys.exit(main())
