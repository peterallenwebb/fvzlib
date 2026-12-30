"""Rules for inflateSetDictionary, tried against pristine zlib.

For step 7 of the design of Milestone 4, which asks that each rule be
tried against zlib before it is written.  This makes scripts of calls of
inflate and inflateSetDictionary, runs them on zlib, follows each with
the rules, and checks every rule wherever it says something.  The data a
stream should give is worked out by Python's zlib, given the history the
rules say; for the streams written by hand it is written here.

The scripts of `make_scripts` are for a window of 32K.  Those of
`make_window_scripts` are for every window that inflateInit2 takes, 256
bytes to 32K, and for a window taken from the header.

`make_scripts` is also where the trial of the function, dtrial.py, gets
its scripts."""
import argparse
import collections
import concurrent.futures
import os
import random
import subprocess
import sys
import zlib

WINDOW = 32768
# A wrong rule to check with, to see that the checks can fail: one of
# these, set by --wrong-rule.
WRONG_RULES = ("adler-with-dictionary", "last-dictionary-only", "wrong-is-final",
               "header-window")
WRONG = ""
WORDS = [b"alpha", b"beta", b"gamma", b"delta", b"stream", b"window", b"inflate",
         b"dictionary", b"zlib", b"the", b"of", b"and", b"a", b"check", b"byte"]


def text(n, r):
    out = bytearray()
    while len(out) < n:
        out += r.choice(WORDS) + r.choice([b" ", b" ", b", ", b". ", b"\n"])
    return bytes(out[:n])


def from_dictionary(d, n, r):
    """Data that repeats pieces of the dictionary, with other text between."""
    out = bytearray()
    while len(out) < n:
        if d and r.random() < 0.7:
            at = r.randrange(len(d))
            out += d[at:at + r.randrange(3, 60)]
        else:
            out += text(r.randrange(1, 30), r)
    return bytes(out[:n])


def adler(b):
    return zlib.adler32(b) & 0xffffffff


def hexs(b):
    return b.hex() or "-"


def raw_decode(deflate, history, bits=15):
    """What a raw Deflate stream gives with that history and a window of
    that many bits, by Python's zlib: (data, bytes after the stream) or
    None if it is refused."""
    try:
        d = (zlib.decompressobj(-bits, zdict=history[-(1 << bits):]) if history
             else zlib.decompressobj(-bits))
        data = d.decompress(deflate)
        if not d.eof:
            return None
        return data, d.unused_data
    except zlib.error:
        return None


class Unpaired(SystemExit):
    """A program did not give one row to each script, in the scripts'
    order and under their names.  Not caught, it ends the trial as an
    error."""


# What a program's rows can be made into, to see that run_all refuses
# them: by name, a change to the rows of one part.
SPOILED = {
    "no-rows": lambda rows: [],
    "the-last-row-missing": lambda rows: rows[:-1],
    "a-row-more": lambda rows: rows + rows[-1:],
    "two-rows-in-the-other-order": lambda rows: rows[1:2] + rows[0:1] + rows[2:],
    "a-row-under-another-name": lambda rows: ["x" + rows[0]] + rows[1:],
}


def run_all(program, lines, spoil=None):
    """What the program prints for each script, in the scripts' order:
    one row for each, under the script's name.  Anything else is
    Unpaired: a comparison of rows that are not there, or of one
    script's row with another's, is no comparison.  With `spoil`, the
    rows of each part are first changed by it, to see that."""
    parts = os.cpu_count() or 4
    size = max(1, (len(lines) + parts - 1) // parts)
    chunks = [lines[i:i + size] for i in range(0, len(lines), size)]

    def one(chunk):
        done = subprocess.run([program], input="\n".join(chunk) + "\n",
                              capture_output=True, text=True)
        if done.returncode != 0:
            sys.exit(f"rules: ERROR {program} stopped: " + done.stderr[-600:])
        rows = done.stdout.splitlines()
        return spoil(rows) if spoil else rows
    out = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=parts) as pool:
        for chunk, part in zip(chunks, pool.map(one, chunks)):
            if len(part) != len(chunk):
                raise Unpaired(f"rules: ERROR {program} gave {len(part)} rows "
                               f"for {len(chunk)} scripts")
            for line, row in zip(chunk, part):
                name = line.split()[0]
                if not row.split() or row.split()[0] != name:
                    raise Unpaired(f"rules: ERROR {program} gave the row "
                                   f"{row[:60]!r} for the script {name}")
            out += part
    return out


class Script:
    def __init__(self, name, kind, stream, ops, refuse=0, expect=None, bits=15):
        self.name, self.kind, self.stream, self.ops = name, kind, stream, ops
        self.refuse, self.expect = refuse, expect or {}
        # the window's bits given to inflateInit2; 0 takes the header's
        self.bits = bits

    def line(self):
        calls = ",".join(f"d:{hexs(op[1])}" if op[0] == "d" else f"i:{op[1]}:{op[2]}:{op[3]}"
                         for op in self.ops)
        kind = self.kind + ("" if self.bits == 15 else str(self.bits))
        return f"{self.name} {kind} {hexs(self.stream)} {self.refuse} {calls}"

    def window_bits(self):
        """The bits of the window the rules give the stream."""
        if self.bits:
            return self.bits
        return (self.stream[0] >> 4) + 8


def parse(line):
    words = line.split()
    assert words[1] == "init:0", line[:80]
    answers = []
    for w in words[2:-1]:
        f = w.split(":")
        if f[0] == "d":
            # a fifth part, from dictcalls, is for dtrial.py
            answers.append(("d", int(f[1]), int(f[2]), int(f[3], 16)))
        else:
            answers.append(("i", int(f[1]), int(f[2]), int(f[3]), int(f[4]), int(f[5]), int(f[6]), int(f[7], 16)))
    data = b"" if words[-1] == "-" else bytes.fromhex(words[-1])
    return answers, data


count = collections.Counter()
broken = []


def law(name, holds, script, why=""):
    count[name] += 1
    if not holds:
        count[name + " BROKEN"] += 1
        if len(broken) < 40:
            broken.append(f"{name}: {script.name}: {why}")


def check(script, answers, data):
    """Follow the calls with the candidate rules, and check each rule
    where it says something."""
    kind = script.kind
    requests = 1                      # inflateInit2's
    window = False                    # the window is made
    phase = "start"                   # start, asked, taken, going, mem, done, bad
    ident = None
    history = b""                     # dictionaries taken, in order
    written = b""
    set_mid = False                   # raw: a dictionary set after data was written
    took = False
    pos = 0
    law("every call has its answer, of its own kind",
        len(answers) == len(script.ops) and all(o[0] == a[0] for o, a in zip(script.ops, answers)),
        script, f"{len(answers)} answers to {len(script.ops)} calls")
    if len(answers) != len(script.ops):
        return
    for op, ans in zip(script.ops, answers):
        if op[0] == "d":
            _, ret, req, ad = ans
            d = op[1]
            if kind == "zlib" and phase not in ("asked", "taken"):
                law("D1 zlib: not at a request: Z_STREAM_ERROR, no request for memory", ret == -2 and req == 0, script, f"{phase} {ans}")
                continue
            if kind == "zlib" and adler(d) != ident:
                law("D2 zlib: a dictionary with another Adler-32: Z_DATA_ERROR, no request", ret == -3 and req == 0, script, f"{ans}")
                if WRONG == "wrong-is-final":
                    phase = "bad"
                continue
            want_req = 0 if window else 1
            refused = (not window) and requests + 1 == script.refuse
            requests += want_req
            if refused:
                law("D5 memory refused while the dictionary is taken: Z_MEM_ERROR, one request", ret == -4 and req == 1, script, f"{ans}")
                phase = "mem"
                continue
            law(f"D3 {kind}: the dictionary is taken: Z_OK", ret == 0, script, f"{phase} {ans}")
            law(f"D3 {kind}: it asks for the window if it is not made, and only then", req == want_req, script, f"{ans} want {want_req}")
            if kind == "zlib":
                law("D3 zlib: adler is still the identifier after it is taken", ad == ident, script, f"{ans}")
            window = True
            took = True
            if kind == "raw" and written:
                set_mid = True
            history = history + d
            if phase in ("asked", "taken"):
                phase = "taken"
            continue
        _, ret, used, wrote, req, tin, tout, ad = ans
        offered = min(op[1], len(script.stream) - pos)
        pos += used
        new = data[len(written):len(written) + wrote]
        written += new
        if req and not (requests + 1 == script.refuse):
            window = True
        requests += req
        before = phase
        if phase == "mem":
            law("D5 after memory was refused there, every call of inflate returns Z_MEM_ERROR and does nothing",
                ret == -4 and used == 0 and wrote == 0 and req == 0, script, f"{ans}")
            continue
        if ret == -4:
            law("inflate returns Z_MEM_ERROR only at a call whose request for memory was refused",
                req == 1 and requests == script.refuse, script, f"{ans}")
            phase = "mem"
            continue
        if phase == "bad":
            law("after Z_DATA_ERROR, every call of inflate returns Z_DATA_ERROR and does nothing, a dictionary taken or not",
                ret == -3 and used == 0 and wrote == 0 and req == 0, script, f"{ans}")
            continue
        if phase == "done":
            law("after Z_STREAM_END, every call of inflate returns Z_STREAM_END and does nothing",
                ret == 1 and used == 0 and wrote == 0 and req == 0, script, f"{ans}")
            continue
        if phase == "asked":
            law("D0 zlib: without a dictionary taken, inflate asks again and does nothing",
                ret == 2 and used == 0 and wrote == 0 and ad == ident and req == 0, script, f"{ans}")
            continue
        if kind == "zlib" and took:
            law("D4 zlib: after the dictionary is taken, inflate goes on: it does not return Z_NEED_DICT",
                ret != 2, script, f"{ans}")
            if ret == 2:
                continue
        elif ret == 2:
            law("D0 zlib: a request comes with six bytes used in all, by the calls and by total_in, and adler the identifier",
                tin == 6 and pos == 6 and wrote == 0 and ad == int.from_bytes(script.stream[2:6], "big"), script, f"{ans}")
            phase, ident = "asked", ad
            continue
        if phase == "taken":
            phase = "going"
        if kind == "zlib" and took:
            law("D4 zlib: and makes no request for memory", req == 0, script, f"{ans}")
            if ret in (0, 1, -5, -3):
                law("D4 zlib: adler is the Adler-32 of the data written, the dictionary not in it",
                    ad == adler((history if WRONG == "adler-with-dictionary" else b"") + written), script, f"{ans} {adler(written):08x}")
                law("D4 zlib: total_out counts the data and not the dictionary", tout == len(written), script, f"{ans}")
                law("D4 zlib: total_in counts the stream's bytes", tin == pos, script, f"{ans} {pos}")
        if ret == 1:
            phase = "done"
        if ret == -3:
            phase = "bad"
    # the end, against Python's decoding with the history the rules give
    e = dict(script.expect)
    rets = [a[1] for a in answers if a[0] == "i"]
    if WRONG == "last-dictionary-only" and "twice-taken" in script.name:
        e["history"] = e["history"][len(e["history"]) // 2:]
    if "history" in e:
        ref = raw_decode(e["deflate"], e["history"], script.window_bits())
        if ref is None:
            law(f"D6 {kind}: with that history Python refuses the stream, and zlib returns Z_DATA_ERROR",
                -3 in rets and 1 not in rets, script, f"{rets[-3:]}")
            if -3 in rets:
                count[f"   of those, {kind}: refused"] += 1
        else:
            want, after = ref
            if kind == "raw" or (len(after) >= 4 and int.from_bytes(after[:4], "big") == adler(want)):
                law(f"D6 {kind}: the data is what the stream gives with the dictionaries taken as history, and the stream ends",
                    data == want and 1 in rets, script, f"{len(data)} of {len(want)}, {rets[-3:]}")
                if kind == "zlib":
                    law("D6 zlib: the check at the end is of the data alone", 1 in rets, script)
            else:
                law("D6 zlib: the data with that history is not what the check is of, and zlib returns Z_DATA_ERROR with it written",
                    -3 in rets and 1 not in rets and data == want, script, f"{len(data)} of {len(want)}, {rets[-3:]}")
    if (WRONG == "header-window" and "zlib-wider-init" in script.name and "data" in e):
        # the wrong rule: the window is the header's, so this copy is refused
        del e["data"]
        e["refused"] = True
    if "data" in e and script.name.startswith("w"):
        law(f"D6 {kind}: by hand, a copy from within the window's size reaches the dictionary, and the stream ends",
            data == e["data"] and 1 in rets, script, f"{data!r} for {e['data']!r}, {rets[-3:]}")
    elif "data" in e:
        law(f"D8 {kind}: a dictionary set after data was written: the data is as if the dictionary had been written and not given",
            data == e["data"], script, f"{data!r} for {e['data']!r}")
    if "refused" in e:
        law(f"D6 {kind}: by hand, a copy from further back than the window's size is refused: Z_DATA_ERROR, nothing written",
            -3 in rets and 1 not in rets and data == b"", script, f"{data!r}, {rets[-3:]}")
    if "same_as" in e:
        other_answers, other_data = e["same_as"]
        mine = [a for a in answers if a[0] == "i"]
        law(f"D7 {kind}: a call of inflateSetDictionary that is refused changes nothing: every call of inflate answers as without it",
            mine == [a for a in other_answers if a[0] == "i"] and data == other_data, script)


def loops(stream, data_len, r, start=0):
    """Ways of calling inflate until the stream is over."""
    left = len(stream) - start
    ways = {"whole": [("i", left, data_len + 64, "n"), ("i", left, 64, "n")]}
    if left <= 300 and data_len <= 3000:
        ways["bytes"] = [("i", 1, data_len + 64, "n")] * (left + 2)
    if data_len <= 300:
        ways["room1"] = [("i", left, 1, "n")] * (data_len + 3)
    pieces = []
    for _ in range(4 * (left + data_len) // 40 + 12):
        pieces.append(("i", r.randrange(0, 80), r.randrange(0, 90), r.choice("nns")))
    pieces += [("i", left, data_len + 64, "n"), ("i", left, data_len + 64, "n")]
    ways["pieces"] = pieces
    ways["finish"] = [("i", left, data_len + 64, "f"), ("i", left, 64, "f")]
    return ways


LENGTH_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51,
               59, 67, 83, 99, 115, 131, 163, 195, 227, 258]
LENGTH_EXTRA = [0] * 8 + [1] * 4 + [2] * 4 + [3] * 4 + [4] * 4 + [5] * 4 + [0]
DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385,
             513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]
DIST_EXTRA = [0, 0, 0, 0] + [b for b in range(1, 14) for _ in (0, 1)]


def bits_fixed(items, final=True):
    """A fixed-Huffman block of literals and (length, distance) pairs, as
    bytes."""
    out = []

    def put(value, n):          # least significant bit first
        for i in range(n):
            out.append((value >> i) & 1)

    def code(value, n):         # a Huffman code, most significant bit first
        for i in reversed(range(n)):
            out.append((value >> i) & 1)
    put(1 if final else 0, 1)
    put(1, 2)
    for it in items:
        if isinstance(it, int):
            if it < 144:
                code(0x30 + it, 8)
            else:
                code(0x190 + it - 144, 9)
        else:
            length, dist = it
            assert 3 <= length <= 258 and 1 <= dist <= 32768
            sym = max(i for i in range(29) if LENGTH_BASE[i] <= length)
            if sym < 23:
                code(sym + 1, 7)                     # 257 + sym, in seven bits
            else:
                code(0xc0 + sym - 23, 8)             # 280 and up, in eight
            put(length - LENGTH_BASE[sym], LENGTH_EXTRA[sym])
            sym = max(i for i in range(30) if DIST_BASE[i] <= dist)
            code(sym, 5)
            put(dist - DIST_BASE[sym], DIST_EXTRA[sym])
    code(0, 7)                                       # end of block
    while len(out) % 8:
        out.append(0)
    return bytes(sum(out[i + j] << j for j in range(8)) for i in range(0, len(out), 8))


def stored(b, final=False):
    n = len(b)
    return bytes([1 if final else 0, n & 255, n >> 8, (~n) & 255, ((~n) >> 8) & 255]) + b


def make_scripts(dict_sizes=(1, 5, 30, 300, 5000, WINDOW, 40000),
                 data_sizes=(0, 1, 60, 3000, 70000)):
    """The scripts, each with what the rules expect of it."""
    scripts = []
    number = 0
    for ds in dict_sizes:
        for n in data_sizes:
            for level in (1, 9):
                number += 1
                r = random.Random(f"{ds}/{n}/{level}")
                d = text(ds, r)
                data = from_dictionary(d, n, r)
                c = zlib.compressobj(level, zlib.DEFLATED, 15, zdict=d)
                z = c.compress(data) + c.flush()
                assert z[1] & 0x20 and int.from_bytes(z[2:6], "big") == adler(d)
                deflate = z[6:]
                ask = [("i", len(z), n + 64, "n")]
                base = f"z{number}"
                for way, ops in loops(z, n, r, 6).items():
                    # the right dictionary
                    scripts.append(Script(f"{base}/right/{way}", "zlib", z, ask + [("d", d)] + ops,
                                          expect=dict(history=d, deflate=deflate)))
                    # a wrong one first, with and without a call of inflate between
                    for wname, wrong in (("changed", d[:-1] + bytes([d[-1] ^ 1])), ("none", b""),
                                         ("longer", d + b"x"), ("shorter", d[1:])):
                        if adler(wrong) == adler(d):
                            continue
                        if way in ("whole", "pieces"):
                            scripts.append(Script(f"{base}/wrong-{wname}/{way}", "zlib", z,
                                                  ask + [("d", wrong), ("i", 40, 40, "n"), ("d", wrong), ("d", d)] + ops,
                                                  expect=dict(history=d, deflate=deflate)))
                    # twice
                    if way in ("whole", "pieces"):
                        scripts.append(Script(f"{base}/twice/{way}", "zlib", z, ask + [("d", d), ("d", d)] + ops,
                                              expect=dict(history=d + d, deflate=deflate)))
                        # a wrong one after the right one was taken, before inflate is called
                        scripts.append(Script(f"{base}/right-then-wrong/{way}", "zlib", z,
                                              ask + [("d", d), ("d", d + b"y")] + ops,
                                              expect=dict(history=d, deflate=deflate)))
                    # the header a byte at a time
                    if way == "whole":
                        scripts.append(Script(f"{base}/header-in-bytes/{way}", "zlib", z,
                                              [("i", 1, 10, "n")] * 6 + [("d", d)] + ops,
                                              expect=dict(history=d, deflate=deflate)))
                    # at the wrong times: before any call, after going on, after the end
                    if way in ("whole", "pieces"):
                        key = f"{base}/right/{way}"
                        for where, at in (("before", 0), ("after-one-call", len(ask) + 2), ("at-the-end", len(ask) + 1 + len(ops))):
                            for which, dd in (("right", d), ("other", b"q")):
                                sc = Script(f"{base}/late-{where}-{which}/{way}", "zlib", z,
                                            (ask + [("d", d)] + ops)[:at] + [("d", dd)] + (ask + [("d", d)] + ops)[at:],
                                            expect=dict(history=d, deflate=deflate, compare=key))
                                scripts.append(sc)
                    # memory refused when the dictionary is taken
                    if way in ("whole", "pieces"):
                        scripts.append(Script(f"{base}/no-memory/{way}", "zlib", z,
                                              ask + [("d", d), ("i", 40, 40, "n"), ("d", d)] + ops[:6] + [("d", d)], refuse=2))
                # the identifier of a shorter or longer dictionary than the compressor's
                if ds >= 30:
                    half = d[len(d) // 2:]
                    zz = z[:2] + adler(half).to_bytes(4, "big") + deflate
                    for way, ops in loops(zz, n, r, 6).items():
                        if way in ("whole", "pieces"):
                            scripts.append(Script(f"{base}/half-the-dictionary/{way}", "zlib", zz,
                                                  ask + [("d", half)] + ops, expect=dict(history=half, deflate=deflate)))
                    # the compressor's dictionary is the half twice: taken once, and taken twice
                    c2 = zlib.compressobj(level, zlib.DEFLATED, 15, zdict=half + half)
                    z2 = c2.compress(data) + c2.flush()
                    z2 = z2[:2] + adler(half).to_bytes(4, "big") + z2[6:]
                    for way, ops in loops(z2, n, r, 6).items():
                        if way in ("whole", "pieces"):
                            scripts.append(Script(f"{base}/twice-needed-once-taken/{way}", "zlib", z2,
                                                  ask + [("d", half)] + ops, expect=dict(history=half, deflate=z2[6:])))
                            scripts.append(Script(f"{base}/twice-needed-twice-taken/{way}", "zlib", z2,
                                                  ask + [("d", half), ("d", half)] + ops,
                                                  expect=dict(history=half + half, deflate=z2[6:])))
                # a raw stream with the dictionary set before any call
                cr = zlib.compressobj(level, zlib.DEFLATED, -15, zdict=d)
                zr = cr.compress(data) + cr.flush()
                for way, ops in loops(zr, n, r).items():
                    scripts.append(Script(f"{base}/raw-right/{way}", "raw", zr, [("d", d)] + ops,
                                          expect=dict(history=d, deflate=zr)))
                    if way in ("whole", "pieces"):
                        scripts.append(Script(f"{base}/raw-none/{way}", "raw", zr, ops, expect=dict(history=b"", deflate=zr)))
                        scripts.append(Script(f"{base}/raw-twice/{way}", "raw", zr, [("d", d), ("d", d)] + ops,
                                              expect=dict(history=d + d, deflate=zr)))
                        scripts.append(Script(f"{base}/raw-other/{way}", "raw", zr, [("d", d[1:] + b"!")] + ops,
                                              expect=dict(history=d[1:] + b"!", deflate=zr)))
                        scripts.append(Script(f"{base}/raw-no-memory/{way}", "raw", zr,
                                              [("d", d)] + ops[:4] + [("d", d)] + ops[:2], refuse=2))
                # a zlib stream with no dictionary: inflateSetDictionary at any time is refused
                cp = zlib.compressobj(level)
                zp = cp.compress(data) + cp.flush()
                for way, ops in loops(zp, n, r).items():
                    if way in ("whole", "pieces"):
                        key = f"{base}/plain/{way}"
                        scripts.append(Script(key, "zlib", zp, ops))
                        for at in sorted({0, 1, len(ops) // 2, len(ops)}):
                            scripts.append(Script(f"{base}/plain-set-at-{at}/{way}", "zlib", zp,
                                                  ops[:at] + [("d", d)] + ops[at:], expect=dict(compare=key)))
    # an identifier of 1 and a dictionary of no bytes
    for n in (0, 5, 200):
        r = random.Random(f"empty/{n}")
        data = text(n, r)
        cr = zlib.compressobj(9, zlib.DEFLATED, -15)
        deflate = cr.compress(data) + cr.flush() + adler(data).to_bytes(4, "big")
        z = bytes([0x78, 0xbb, 0, 0, 0, 1]) + deflate
        for way, ops in loops(z, n, r, 6).items():
            scripts.append(Script(f"empty{n}/{way}", "zlib", z, [("i", len(z), n + 64, "n"), ("d", b"")] + ops,
                                  expect=dict(history=b"", deflate=deflate)))
    # a raw stream by hand, with a dictionary set after data was written
    for dist, want in ((3, b"XYZ"), (6, b"abc"), (5, b"bcX"), (1, b"ZZZ")):
        z = stored(b"abc") + bits_fixed([(3, dist)])
        scripts.append(Script(f"mid/after-a-block/{dist}", "raw", z,
                              [("i", 8, 64, "n"), ("d", b"XYZ"), ("i", 64, 64, "n"), ("i", 64, 64, "n")],
                              expect=dict(data=b"abc" + want)))
    z = stored(b"abc") + bits_fixed([(6, 3)])
    scripts.append(Script("mid/in-a-copy", "raw", z,
                          [("i", 64, 5, "n"), ("d", b"XYZ"), ("i", 64, 64, "n"), ("i", 64, 64, "n")],
                          expect=dict(data=b"abcab" + b"XYZX")))
    scripts.append(Script("mid/in-a-copy-none-set", "raw", z,
                          [("i", 64, 5, "n"), ("i", 64, 64, "n"), ("i", 64, 64, "n")],
                          expect=dict(data=b"abcabcabc")))
    # after a raw stream ended, and after it was refused
    scripts.append(Script("mid/after-the-end", "raw", z, [("i", 64, 64, "n"), ("d", b"XYZ"), ("i", 64, 64, "n")],
                          expect=dict(data=b"abcabcabc")))
    bad = stored(b"abc") + bytes([7])
    scripts.append(Script("mid/after-an-error", "raw", bad, [("i", 64, 64, "n"), ("d", b"XYZ"), ("i", 64, 64, "n")],
                          expect=dict(data=b"abc")))

    # a zlib stream written by hand whose one copy reaches further back
    # than one dictionary: it decodes only if the dictionary is taken twice
    d = b"abcdef"
    for dist, want in ((9, b"def"), (12, b"abc")):
        deflate = bits_fixed([(3, dist)]) + adler(want).to_bytes(4, "big")
        z = bytes([0x78, 0xbb]) + adler(d).to_bytes(4, "big") + deflate
        go = [("i", 64, 64, "n"), ("i", 64, 64, "n")]
        scripts.append(Script(f"by-hand/twice-taken/{dist}", "zlib", z,
                              [("i", 64, 64, "n"), ("d", d), ("d", d)] + go,
                              expect=dict(history=d + d, deflate=deflate)))
        scripts.append(Script(f"by-hand/once/{dist}", "zlib", z,
                              [("i", 64, 64, "n"), ("d", d)] + go,
                              expect=dict(history=d, deflate=deflate)))
    return scripts


def header(bits, level_bits=2):
    """The two bytes of a zlib header that names a dictionary, for a
    window of that many bits."""
    cmf = ((bits - 8) << 4) | 8
    flg = (level_bits << 6) | 0x20
    flg += (31 - (cmf * 256 + flg) % 31) % 31
    return bytes([cmf, flg])


def make_window_scripts(windows=range(8, 16), small=False):
    """Scripts at each window that inflateInit2 takes, with what the
    rules expect: the history is the last bytes of the window's size."""
    scripts = []
    go = [("i", 1 << 20, 1 << 20, "n"), ("i", 64, 64, "n")]
    for w in windows:
        size = 1 << w
        # streams from a compressor.  It takes no window of 8 bits, so
        # those are made for 9: some reach further back than 256.
        for ds in (3, size - 1, size, size + 1, size + 300):
            for n in ((60, 3000) if small or w > 12 else (0, 60, 3000, size + 500)):
                r = random.Random(f"w{w}/{ds}/{n}")
                d = text(ds, r)
                data = from_dictionary(d, n, r)
                cw = max(w, 9)
                cr = zlib.compressobj(9, zlib.DEFLATED, -cw, zdict=d)
                zr = cr.compress(data) + cr.flush()
                base = f"w{w}/d{ds}/n{n}"
                scripts.append(Script(f"{base}/raw", "raw", zr, [("d", d)] + go, bits=w,
                                      expect=dict(history=d, deflate=zr)))
                scripts.append(Script(f"{base}/raw-twice", "raw", zr, [("d", d), ("d", d)] + go, bits=w,
                                      expect=dict(history=d + d, deflate=zr)))
                scripts.append(Script(f"{base}/raw-pieces", "raw", zr,
                                      [("d", d)] + loops(zr, n, r)["pieces"], bits=w,
                                      expect=dict(history=d, deflate=zr)))
                z = header(w) + adler(d).to_bytes(4, "big") + zr + adler(data).to_bytes(4, "big")
                ask = [("i", len(z), n + 64, "n")]
                for name, bits in (("zlib", w), ("zlib-header-window", 0), ("zlib-wider-init", 15)):
                    scripts.append(Script(f"{base}/{name}", "zlib", z, ask + [("d", d)] + go, bits=bits,
                                          expect=dict(history=d, deflate=zr + adler(data).to_bytes(4, "big"))))
                scripts.append(Script(f"{base}/zlib-twice", "zlib", z, ask + [("d", d), ("d", d)] + go, bits=w,
                                      expect=dict(history=d + d, deflate=zr + adler(data).to_bytes(4, "big"))))
                scripts.append(Script(f"{base}/zlib-no-memory", "zlib", z,
                                      ask + [("d", d), ("i", 40, 40, "n"), ("d", d)], bits=w, refuse=2))
        # by hand: a copy from exactly the window's size back, and from
        # one byte further.  The dictionary is longer than the window.
        r = random.Random(f"w{w}/hand")
        d = bytes(r.randrange(256) for _ in range(size + 40))
        for dist, ok in ((size, True), (size - 1, True), (size + 1, False), (size + 40, False)):
            if dist > 32768:
                continue                 # Deflate has no such distance
            want = d[len(d) - dist:len(d) - dist + 3] if ok else None
            block = bits_fixed([(3, dist)])
            scripts.append(Script(f"w{w}/by-hand/raw/{dist}", "raw", block,
                                  [("d", d), ("i", 64, 64, "n"), ("i", 64, 64, "n")], bits=w,
                                  expect=dict(data=want) if ok else dict(refused=True)))
            if ok:
                z = header(w) + adler(d).to_bytes(4, "big") + block + adler(want).to_bytes(4, "big")
            else:
                z = header(w) + adler(d).to_bytes(4, "big") + block + bytes(4)
            for name, bits in (("zlib", w), ("zlib-header-window", 0)):
                scripts.append(Script(f"w{w}/by-hand/{name}/{dist}", "zlib", z,
                                      [("i", 64, 64, "n"), ("d", d), ("i", 64, 64, "n"), ("i", 64, 64, "n")],
                                      bits=bits, expect=dict(data=want) if ok else dict(refused=True)))
        # by hand: the window is inflateInit2's and not the header's.  With
        # 15 bits asked for and a header that names this window, a copy
        # reaches the whole dictionary.
        if w < 15:
            dist = size + 40
            want = d[:3]
            z = header(w) + adler(d).to_bytes(4, "big") + bits_fixed([(3, dist)]) + adler(want).to_bytes(4, "big")
            scripts.append(Script(f"w{w}/by-hand/zlib-wider-init/{dist}", "zlib", z,
                                  [("i", 64, 64, "n"), ("d", d), ("i", 64, 64, "n"), ("i", 64, 64, "n")],
                                  bits=15, expect=dict(data=want)))
    return scripts


def changed_answers(zlib):
    """The check is tried on zlib's answers changed by hand.  It has to
    break on each, and to hold of the answers as they were.  A check
    that passed a wrong answer would say less of zlib than it seems
    to."""
    global count, broken
    kept = (count, broken)
    d = b"abcdef"
    whole = bytes([120, 187, 8, 30, 2, 86, 3, 34, 0, 2, 95, 1, 48])
    asks = Script("self/asks", "zlib", whole[:6],
                  [("i", 6, 64, "n"), ("d", d), ("i", 0, 64, "n")])
    ends = Script("self/ends", "zlib", whole,
                  [("i", 64, 64, "n"), ("d", d), ("i", 64, 64, "n"), ("i", 64, 64, "n")])
    bad = Script("self/after-an-error", "raw", stored(b"abc") + bytes([7]),
                 [("i", 64, 64, "n"), ("d", b"XYZ"), ("i", 64, 64, "n")],
                 expect=dict(data=b"abc"))
    outs = run_all(zlib, [x.line() for x in (asks, ends, bad)])
    (a, a_data), (e, e_data), (b, b_data) = (parse(o) for o in outs)
    cases = {
        "a second Z_NEED_DICT after the dictionary is taken":
            (asks, a[:2] + [("i", 2, 0, 0, 0, 6, 0, a[0][7])], a_data),
        "Z_MEM_ERROR at a call that asked for no memory":
            (asks, a[:2] + [("i", -4, 0, 0, 0, 6, 0, 1)], a_data),
        "a last answer missing":
            (asks, a[:2], a_data),
        "a request after five bytes used, with total_in six":
            (asks, [("i", 2, 5) + a[0][3:]] + a[1:], a_data),
        "Z_STREAM_END after Z_DATA_ERROR and a dictionary":
            (bad, b[:2] + [("i", 1) + b[2][2:]], b_data),
        "a byte used after Z_DATA_ERROR":
            (bad, b[:2] + [("i", -3, 1) + b[2][3:]], b_data),
        "Z_OK after Z_STREAM_END":
            (ends, e[:3] + [("i", 0) + e[3][2:]], e_data),
        "total_out one more at the end":
            (ends, e[:2] + [e[2][:6] + (e[2][6] + 1,) + e[2][7:]] + e[3:], e_data),
    }
    try:
        for script, answers, data in ((asks, a, a_data), (ends, e, e_data), (bad, b, b_data)):
            count, broken = collections.Counter(), []
            check(script, answers, data)
            if broken:
                sys.exit(f"rules: ERROR self-test: zlib's own answers break the check: {broken[0][:200]}")
        for what, (script, answers, data) in cases.items():
            count, broken = collections.Counter(), []
            check(script, answers, data)
            if not broken:
                sys.exit(f"rules: ERROR self-test: the check holds of {what}")
    finally:
        count, broken = kept
    print(f"rules: self-test: the check breaks on each of {len(cases)} changed answers")


def main():
    global WRONG
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    parser.add_argument("--wrong-rule", choices=WRONG_RULES,
                        help="check with this rule made wrong: the check has to break")
    parser.add_argument("--small", action="store_true",
                        help="leave out the data of 70,000 bytes and the dictionaries of 32,768 and 40,000")
    args = parser.parse_args()
    WRONG = args.wrong_rule or ""
    scripts = (make_scripts((1, 5, 30, 300, 5000), (0, 1, 60, 3000)) if args.small
               else make_scripts())
    scripts += make_window_scripts(small=args.small)
    outs = run_all(args.zlib, [s.line() for s in scripts])
    assert len(outs) == len(scripts)
    parsed = {}
    for s, o in zip(scripts, outs):
        assert o.split()[0] == s.name
        parsed[s.name] = parse(o)
    for s in scripts:
        if "compare" in s.expect:
            s.expect["same_as"] = parsed[s.expect["compare"]]
        answers, data = parsed[s.name]
        check(s, answers, data)
    calls = sum(len(s.ops) for s in scripts)
    if not args.wrong_rule:
        changed_answers(args.zlib)
    if args.wrong_rule:
        if broken:
            print(f"rules: with the wrong rule {args.wrong_rule} the check breaks, "
                  f"as it should: {sum(v for k, v in count.items() if k.endswith(' BROKEN'))} times")
            return 0
        print(f"rules: ERROR with the wrong rule {args.wrong_rule} every rule held")
        return 1
    print(f"rules: {len(scripts)} scripts, {calls} calls of zlib")
    for key in sorted(count):
        print(f"rules:   {count[key]:7d}  {key}")
    for b in broken:
        print("rules: ERROR broken:", b[:300])
    if broken:
        return 1
    print(f"rules: passed: every rule held, in {len(scripts)} scripts and {calls} calls of zlib")
    return 0


if __name__ == "__main__":
    sys.exit(main())
