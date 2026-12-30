#!/usr/bin/env python3
"""Rules for output that is held back, tried against pristine zlib.

A decoder may use the bytes of whole blocks, write none of their data
with room for it, and stop: DKeptBack.v, DKeptBackRaw.v and
KeptBackPlain.v prove that the obligations let that by.  The
collaborator's review of 2026-12-28 proposed two rules, and the owner
took them.  InflateStream.v says them in Rocq.  This tries them on zlib.

At every call after the header and the dictionary that goes on, that
is, returns Z_OK or Z_BUF_ERROR:

- 25, whole blocks.  The data of every whole block in the Deflate
  bytes used so far is written, or the call filled its room.
- 26, a stored block so far.  When the bytes used end inside the bytes
  of a stored block, after its two lengths, the bytes of it used are
  written, or the call filled its room.
- 13 for every flush value.  When the calls before used all the
  Deflate data, and some is not written, and there is room, the call
  writes something.
- And more than those: with room to spare, what is written is what one
  call of Python's decoder writes of the bytes used.  That decoder is
  zlib's C called another way, so this is of how the calls are cut and
  not of what is right.

Where the blocks end is worked out here, by a decoder written for
this file, `blocks`.  It is checked on every stream: its data has to
be the data that was compressed.

The streams are zlib streams and raw ones, with a dictionary and
without, at three windows and three levels, one of them stored blocks,
with fixed codes and without.  A compressor's flush ends a block: sync
and full flushes on a byte, partial flushes and Z_BLOCK in the middle
of one.  Some streams end in a run, so that data can wait when all the
bytes are used.  Some have a block that is no block after whole ones.
Three are written by hand.

It uses the scripts' form and the program of rules.py."""
import argparse
import collections
import random
import sys
import zlib

import rules as R

WRONG_RULES = ("one-block-further", "stored-one-byte-more", "finish-drains-all",
               "a-byte-earlier")
WRONG = ""
count = collections.Counter()
broken = []


def law(name, holds, s, why=""):
    count[name] += 1
    if not holds:
        count[name + " BROKEN"] += 1
        if len(broken) < 6:
            broken.append(f"{name}: {s.name}: {why}")


class Short(Exception):
    pass


class Bad(Exception):
    pass


ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]
LBASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99,
         115, 131, 163, 195, 227, 258]
LEXT = [0] * 8 + [1] * 4 + [2] * 4 + [3] * 4 + [4] * 4 + [5] * 4 + [0]
DBASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025,
         1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
DEXT = [0, 0, 0, 0] + [i // 2 for i in range(2, 28)]


def table(lens):
    """Canonical codes: (length, code) to symbol."""
    out = {}
    code = 0
    for l in range(1, 16):
        for s, sl in enumerate(lens):
            if sl == l:
                out[(l, code)] = s
                code += 1
        code <<= 1
    return out


FIXED_L = table([8] * 144 + [9] * 112 + [7] * 24 + [8] * 8)
FIXED_D = table([5] * 30)


def blocks(z, hist=b""):
    """The whole blocks at the start of Deflate bytes, read after `hist`.

    Gives (whole, stored, data, state).  `whole` has, for each whole
    block, the bit after it and the length of the data up to it.
    `stored` has, for each stored block whose two lengths are whole and
    agree, the byte its bytes start at, how many there are, and the
    length of the data before it.  `state` is "end" after a last block,
    "short" where the bytes stop, "bad" where they are no block."""
    out = bytearray(hist)
    h = len(hist)
    pos = 0
    whole = []
    stored = []

    def bit():
        nonlocal pos
        if pos >= 8 * len(z):
            raise Short
        b = (z[pos >> 3] >> (pos & 7)) & 1
        pos += 1
        return b

    def num(n):
        v = 0
        for i in range(n):
            v |= bit() << i
        return v

    def sym(t):
        code = 0
        for l in range(1, 16):
            code = (code << 1) | bit()
            if (l, code) in t:
                return t[(l, code)]
        raise Bad

    state = "end"
    try:
        while True:
            final = bit()
            bt = num(2)
            if bt == 0:
                pos = (pos + 7) & ~7
                n = num(16)
                nn = num(16)
                if n ^ nn != 0xffff:
                    raise Bad
                start = pos >> 3
                stored.append((start, n, len(out) - h))
                if start + n > len(z):
                    raise Short
                out += z[start:start + n]
                pos += 8 * n
            elif bt == 3:
                raise Bad
            else:
                if bt == 1:
                    tl, td = FIXED_L, FIXED_D
                else:
                    hlit, hdist, hclen = num(5) + 257, num(5) + 1, num(4) + 4
                    cl = [0] * 19
                    for i in range(hclen):
                        cl[ORDER[i]] = num(3)
                    tc = table(cl)
                    lens = []
                    while len(lens) < hlit + hdist:
                        s = sym(tc)
                        if s < 16:
                            lens.append(s)
                        elif s == 16:
                            if not lens:
                                raise Bad
                            lens += [lens[-1]] * (3 + num(2))
                        elif s == 17:
                            lens += [0] * (3 + num(3))
                        else:
                            lens += [0] * (11 + num(7))
                    if len(lens) > hlit + hdist:
                        raise Bad
                    tl, td = table(lens[:hlit]), table(lens[hlit:])
                while True:
                    s = sym(tl)
                    if s < 256:
                        out.append(s)
                    elif s == 256:
                        break
                    else:
                        if s > 285:
                            raise Bad
                        length = LBASE[s - 257] + num(LEXT[s - 257])
                        ds = sym(td)
                        if ds > 29:
                            raise Bad
                        dist = DBASE[ds] + num(DEXT[ds])
                        if dist > len(out):
                            raise Bad
                        for _ in range(length):
                            out.append(out[-dist])
            whole.append((pos, len(out) - h))
            if final:
                break
    except Short:
        state = "short"
    except Bad:
        state = "bad"
    return whole, stored, bytes(out[h:]), state


FLUSHES = (("sync", zlib.Z_SYNC_FLUSH), ("full", zlib.Z_FULL_FLUSH),
           ("partial", zlib.Z_PARTIAL_FLUSH), ("block", zlib.Z_BLOCK))


def make():
    scripts = []

    def add(name, kind, z, d, data, ends, cw, bad=False):
        """The ways of calling for one stream."""
        head = 0 if kind == "raw" else (6 if d else 2)
        pre = []
        if kind == "raw":
            if d:
                pre = [("d", d)]
        elif d:
            pre = [("i", len(z), 64, "n"), ("d", d)]
        # where the first call after the header and the dictionary starts
        first = head if pre else 0
        r = random.Random(name)
        n = len(data)
        ways = {}
        for f in "nsf":
            # to each flush, with room for everything; then given nothing
            ops = []
            at = first
            for e, _ in ends:
                ops += [("i", e - at, n + 64, f), ("i", 0, n + 64, f)]
                at = e
            ways[f"to-flush-{f}"] = ops
            # to each flush with exactly the room for the data so far
            ops = []
            at = first
            wr = 0
            for e, dn in ends:
                ops += [("i", e - at, dn - wr, f), ("i", 0, 5, f)]
                at = e
                wr = dn
            ways[f"exact-{f}"] = ops
            # everything, with little room, again and again: data waits
            if n <= 400:
                for room in (1, 3):
                    ways[f"drain{room}-{f}"] = [("i", len(z), room, f)] * (n // room + 3)
        # to each flush in two calls
        ops = []
        at = first
        for e, _ in ends:
            half = (e - at) // 2
            ops += [("i", half, n + 64, "n"), ("i", e - at - half, n + 64, "s")]
            at = e
        ways["halves"] = ops
        if len(z) <= 600:
            for f in "nsf":
                ways[f"bytes-{f}"] = [("i", 1, n + 64, f)] * (len(z) + 2)
            # a byte, then nothing
            ways["bytes-then-nothing"] = [("i", 1, n + 64, "n"), ("i", 0, n + 64, "s")] * (len(z) + 1)
        # to each flush with little room, again and again
        if n <= 400:
            ops = []
            at = first
            wr = 0
            for e, dn in ends:
                ops += [("i", e - at, 3, "s")] * ((dn - wr) // 3 + 2)
                at = e
                wr = dn
            ways["room3"] = ops
        for k in range(3):
            ways[f"pieces{k}"] = [("i", r.randrange(0, 80), r.randrange(0, 90), r.choice("nnsf"))
                                  for _ in range((len(z) + n) // 30 + 12)]
        for bits in sorted({cw, 15}):
            for way, ops in ways.items():
                s = R.Script(f"{name}/b{bits}/{way}", kind, z,
                             pre + ops + [("i", len(z), n + 64, "n")], bits=bits)
                s.expect = dict(data=data, head=head, d=d, npre=len(pre), bad=bad)
                scripts.append(s)

    for kind in ("zlib", "raw"):
        for cw in (9, 12, 15):
            for ds in (0, 3, 300, (1 << cw) + 300):
                for level, strategy in ((9, zlib.Z_DEFAULT_STRATEGY), (1, zlib.Z_DEFAULT_STRATEGY),
                                        (0, zlib.Z_DEFAULT_STRATEGY), (9, zlib.Z_FIXED)):
                    for sizes in ((6, 1, 40), (300, 0, 5), (3000, 700, 1)):
                        for fname, fm in FLUSHES:
                            name = f"h/{kind}/w{cw}/d{ds}/l{level}s{strategy}/{sizes[0]}/{fname}"
                            r = random.Random(name)
                            d = R.text(ds, r) if ds else b""
                            wb = cw if kind == "zlib" else -cw
                            if ds:
                                c = zlib.compressobj(level, zlib.DEFLATED, wb, 8, strategy, d)
                            else:
                                c = zlib.compressobj(level, zlib.DEFLATED, wb, 8, strategy)
                            z = b""
                            data = b""
                            ends = []
                            for n in sizes:
                                piece = R.from_dictionary(d, n, r) if ds else R.text(n, r)
                                data += piece
                                z += c.compress(piece) + c.flush(fm)
                                ends.append((len(z), len(data)))
                            # the end: some text, and for some a run, so that
                            # the last copy and the end of the block share a byte
                            more = R.text(20, r)
                            if sizes[0] != 3000:
                                more += b"x" * r.randrange(1, 40)
                            data += more
                            z += c.compress(more) + c.flush()
                            add(name, kind, z, d, data, ends, cw)
                            if fname in ("sync", "block") and sizes[0] == 6 and ds in (0, 300):
                                # after the second flush, a block that is no block
                                head = 0 if kind == "raw" else (6 if ds else 2)
                                end_tail = len(z) - (0 if kind == "raw" else 4)
                                whole, _, _, _ = blocks(z[head:end_tail], d)
                                cut = [w for w in whole if w[1] >= sizes[0] + sizes[1]][0]
                                at = cut[0]
                                zb = bytearray(z[:head + (at + 2) // 8 + 1]) + b"\0\0\0\0"
                                for b in (at + 1, at + 2):
                                    zb[head + (b >> 3)] |= 1 << (b & 7)
                                add(name + "/bad", kind, bytes(zb), d, data[:cut[1]],
                                    [e for e in ends if e[0] <= head + at // 8], cw, bad=True)
    # written by hand
    tight = bytes.fromhex("9a3071d2e4295301") + bytes([3, 0])
    six = bytes([144, 145, 146, 147, 148, 149])
    s = R.Script("hand/tight", "raw", tight, [("i", 8, 5, "n"), ("i", 0, 1, "f"), ("i", 2, 3, "f")])
    s.expect = dict(data=six, head=0, d=b"", npre=0, bad=False,
                    exact=[(0, 8, 5), (-5, 0, 1), (1, 2, 0)])
    scripts.append(s)
    for f in "nsf":
        s = R.Script(f"hand/partial-stored-{f}", "zlib", bytes.fromhex("789c010400fbff7778"),
                     [("i", 9, 64, f), ("i", 0, 64, f)])
        s.expect = dict(data=b"wx", head=2, d=b"", npre=0, bad=False, open=True,
                        exact=[(-5 if f == "f" else 0, 9, 2), (-5, 0, 0)])
        scripts.append(s)
    return scripts


def decoded(d, used):
    o = zlib.decompressobj(-15, zdict=d) if d else zlib.decompressobj(-15)
    return o.decompress(used)


CACHE = {}


def check(s, line):
    """Check one script's answers.  Gives the number of calls counted."""
    e = s.expect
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
    key = (s.stream, e["d"], s.kind)
    if key not in CACHE:
        CACHE[key] = blocks(s.stream[e["head"]:], e["d"])
    whole, stored, odata, state = CACHE[key]
    if e["bad"]:
        law("the decoder of this file: the blocks before the bad one give the data", state == "bad" and
            whole and whole[-1][1] == len(e["data"]) and odata[:len(e["data"])] == e["data"], s, state)
    elif e.get("open"):
        law("the decoder of this file: the stream is cut short", state == "short", s, state)
    else:
        law("the decoder of this file gives the data that was compressed",
            state == "end" and odata == e["data"], s, state)
    # where the Deflate data ends, in bytes after the header
    data_end = (whole[-1][0] + 7) // 8 if state == "end" else None
    pos = written = 0
    n = 0
    ended = False
    for i, (op, a) in enumerate(zip(s.ops, answers)):
        if op[0] == "d":
            law("the dictionary is taken", a[1] == 0, s, f"{a}")
            continue
        ret, used, wrote = a[1], a[2], a[3]
        before_pos, before_written = pos, written
        pos += used
        written += wrote
        if i < e["npre"]:
            continue
        n += 1
        room, f = op[2], op[3]
        why = f"call {i} {op} {a}: used to {pos}, {written} written"
        if "exact" in e:
            law("by hand: the code, the bytes used and the bytes written are these",
                (ret, used, wrote) == e["exact"][i], s, why)
        if ret == 1:
            law("the end: all the stream used, and all the data written, and it is the data",
                not e["bad"] and pos == len(s.stream) and written == len(e["data"]) and got == e["data"], s, why)
            ended = True
            break
        if ret == -3:
            law("bad data is answered only where there is a block that is no block",
                e["bad"] and pos >= e["head"] + whole[-1][0] // 8, s, why)
            ended = True
            break
        law("a call that neither ends nor refuses: Z_OK or Z_BUF_ERROR", ret in (0, -5), s, why)
        if ret not in (0, -5):
            break
        u = pos - e["head"]
        # 25: whole blocks
        done = [w for w in whole if w[0] <= 8 * u]
        if WRONG == "a-byte-earlier":
            done = [w for w in whole if w[0] <= 8 * (u + 1)]
        if WRONG == "one-block-further" and len(done) < len(whole):
            done = whole[:len(done) + 1]
        if done:
            dn = done[-1][1]
            law("25: the data of the whole blocks in the bytes used is written, or the call filled its room",
                written >= dn or wrote == room, s, why + f"; a block ends at bit {done[-1][0]} with {dn} of data")
            count[f"   25: of those, with {min(len(done), 3)}{'' if len(done) < 3 else ' or more'} whole blocks"] += 1
            if done[-1][0] > 8 * (u - 1) and done[-1][0] < 8 * u:
                count["   25: of those, the last block ends inside the last byte used"] += 1
            if written < dn:
                count["   25: of those, the room was filled first"] += 1
        # 26: a stored block so far
        for start, length, before in stored:
            if start < u < start + length:
                dn = before + (u - start) + (1 if WRONG == "stored-one-byte-more" else 0)
                law("26: the bytes used of a stored block that is not whole are written, or the call filled its room",
                    written >= dn or wrote == room, s, why + f"; stored at {start}, {length} long")
                if written < dn:
                    count["   26: of those, the room was filled first"] += 1
        # 13, for every flush value
        if data_end is not None and before_pos >= e["head"] + data_end and \
                before_written < len(e["data"]) and room > 0:
            want = wrote > 0
            if WRONG == "finish-drains-all" and room > 1:
                want = wrote == len(e["data"]) - before_written
            law(f"13 with {dict(n='Z_NO_FLUSH', s='Z_SYNC_FLUSH', f='Z_FINISH')[f]}: all the Deflate data used "
                "before, some not written, and room: something is written", want, s, why)
        if wrote < room and pos >= e["head"]:
            out = decoded(e["d"], s.stream[e["head"]:pos])
            law("with room to spare, what is written is what one call with all the room writes of the bytes used",
                written == len(out) and got[:written] == out, s, why + f"; one call writes {len(out)}")
    if not e.get("open"):
        law("the last call, given everything, ends the stream or meets the bad block", ended, s)
    law("what is written begins the data, or the data and what a bad block gave",
        got == e["data"][:len(got)] or (e["bad"] and got[:len(e["data"])] == e["data"]), s)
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
    if len(outs) != len(scripts):
        print(f"held: ERROR {len(scripts)} scripts and {len(outs)} lines of answers")
        return 1
    calls = 0
    for s, o in zip(scripts, outs):
        calls += check(s, o)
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
