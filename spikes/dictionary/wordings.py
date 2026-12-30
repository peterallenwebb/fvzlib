#!/usr/bin/env python3
"""Three wordings of a rule that are false of zlib, run on pristine zlib.

For KeptBackWordings.v, which says what the first two streams are.
This makes the same bytes, checks that they are the bytes of that file,
and runs them on zlib call by call.  The third is the wording of
rule 25 of ../streamobligations/InflateStream.v as first written, and
its stream is the run identifier_block of that spike's DeliveredRuns.v.

1. The bytes used, with an empty last stored block after them, are a
   whole stream for 23 bytes of data; and zlib, having used them with
   room, has written none.
2. The bytes used settle the eighth byte of the data, since the bit
   that follows is forced; and zlib, having used them with room, has
   written seven.  Each of the 256 bytes that can follow is tried: the
   stream is refused at once, or the eighth byte is the settled one.
3. The bytes after the first two of a zlib stream are Deflate,
   whatever its header says.  Here the header asks for a dictionary,
   and three bytes of the dictionary's identifier are, as Deflate, a
   whole block of one byte of data; and zlib, having used them with
   room, has written nothing, and then asks for the dictionary.

It uses the scripts' form and the program of rules.py."""
import argparse
import collections
import pathlib
import re
import sys

import rules as R

WRONG_RULES = ("the-wordings-hold",)
WRONG = ""
count = collections.Counter()
broken = []


def law(name, holds, why=""):
    count[name] += 1
    if not holds:
        count[name + " BROKEN"] += 1
        broken.append(f"{name}: {why}")


class Bits:
    def __init__(self): self.b = []
    def num(self, v, n):            # a number, least bit first
        for i in range(n): self.b.append((v >> i) & 1)
    def code(self, s):              # a Huffman code, as written, first bit first
        for ch in s: self.b.append(int(ch))
    def bytes(self):
        assert len(self.b) % 8 == 0, len(self.b)
        return bytes(sum(self.b[i + k] << k for k in range(8)) for i in range(0, len(self.b), 8))
def canon(lens):
    """Canonical codes: lens is {symbol: length}."""
    out = {}; code = 0; prev = 0
    for l, s in sorted((l, s) for s, l in lens.items() if l):
        code <<= (l - prev); out[s] = format(code, f"0{l}b"); code += 1; prev = l
    return out
ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]
def dyn_header(w, final, hlit, hdist, cl_lens, seq):
    """seq: list of (symbol, extra_value, extra_bits) in the code length alphabet."""
    w.num(final, 1); w.num(2, 2); w.num(hlit - 257, 5); w.num(hdist - 1, 5)
    last = max(i for i, s in enumerate(ORDER) if cl_lens.get(s, 0))
    w.num(last + 1 - 4, 4)
    for s in ORDER[:last + 1]: w.num(cl_lens.get(s, 0), 3)
    cc = canon(cl_lens)
    for s, v, n in seq:
        w.code(cc[s]); w.num(v, n)

# 1. The bytes used end inside a last block with codes of its own, and the
#    five bytes of an empty last stored block, 01 00 00 ff ff, read in its
#    codes as b, a x 22 and the end.
w = Bits()
w.num(0, 1); w.num(1, 2); w.code("0000000")          # a block of fixed codes, not the last, holding nothing
cl = {s: 4 for s in range(1, 16)}; cl[17] = 5; cl[18] = 5
seq = [(18, 97 - 11, 7)] + [(l, 0, 0) for l in range(1, 16)] + [(18, 138 - 11, 7), (17, 6 - 3, 3), (15, 0, 0), (1, 0, 0)]
dyn_header(w, 1, 257, 1, cl, seq)
U1 = w.bytes(); marker = bytes([1, 0, 0, 255, 255]); D1 = b"b" + b"a" * 22
# 2. The bytes used end after a length, and the distance code has one code:
#    the next bit is forced, so the next byte of data is settled.
w = Bits()
cl = {18: 1, 1: 2, 2: 2}
seq = [(18, 97 - 11, 7), (1, 0, 0), (18, 138 - 11, 7), (18, 20 - 11, 7), (2, 0, 0), (2, 0, 0), (1, 0, 0)]
dyn_header(w, 1, 258, 1, cl, seq)
lit = canon({97: 1, 256: 2, 257: 2})
for _ in range(7): w.code(lit[97])
w.code(lit[257])
U2 = w.bytes(); rest2 = bytes([0b00000010]); D2 = b"a" * 10
# 3. A header that asks for a dictionary, and the four bytes of its
#    identifier.  The first three of those are, as Deflate, a last block
#    of fixed codes holding one byte, a.
HEAD3 = bytes([0x78, 0xbb]); ID3 = bytes([0x4b, 0x04, 0x00, 0x00]); D3 = b"a"


def in_rocq(name):
    """The bytes of a definition of KeptBackWordings.v."""
    text = (pathlib.Path(__file__).parent / "KeptBackWordings.v").read_text()
    found = re.search(r"Definition " + name + r" : list Z :=\s*\[([0-9;\s]*)\]%Z\.", text)
    return bytes(int(x) for x in found.group(1).split(";"))


def main():
    global WRONG
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--zlib", required=True, help="dictcalls, built over pristine zlib")
    parser.add_argument("--wrong-rule", choices=WRONG_RULES,
                        help="check with the wordings taken as rules: the check has to break")
    args = parser.parse_args()
    WRONG = args.wrong_rule or ""
    law("the bytes made are the bytes of KeptBackWordings.v",
        U1 == in_rocq("used1") and marker == in_rocq("empty_last_stored") and U2 == in_rocq("used2"))
    scripts = [R.Script("one", "raw", U1 + marker,
                        [("i", len(U1), 64, "s"), ("i", 0, 64, "s"), ("i", 0, 64, "f"), ("i", 5, 64, "n")]),
               R.Script("two", "raw", U2 + rest2,
                        [("i", len(U2), 64, "s"), ("i", 0, 64, "s"), ("i", 0, 64, "f"), ("i", 1, 64, "n")])]
    for x in range(256):
        scripts.append(R.Script(f"next{x}", "raw", U2 + bytes([x, 0, 0, 0, 0]),
                                [("i", len(U2), 64, "s"), ("i", 1, 64, "n"), ("i", 4, 64, "n")]))
    three = len(scripts)
    for f in "nsf":
        scripts.append(R.Script(f"three-{f}", "zlib", HEAD3 + ID3,
                                [("i", 5, 64, f), ("i", 0, 64, f), ("i", 1, 64, "n")]))
    outs = R.run_all(args.zlib, [s.line() for s in scripts])
    res = [(R.parse(o)) for o in outs]
    # 1
    a, got = res[0]
    held = len(D1) if WRONG else 0
    law("1: the bytes used, with room and Z_SYNC_FLUSH: all used, Z_OK, and none of the data written",
        (a[0][1], a[0][2], a[0][3]) == (0, len(U1), held), f"{a[0]}")
    law("1: given nothing more, with room: Z_BUF_ERROR, nothing written",
        all((x[1], x[2], x[3]) == (-5, 0, 0) for x in a[1:3]), f"{a[1:3]}")
    law("1: then the empty last stored block: Z_STREAM_END, and the 23 bytes of data written",
        (a[3][1], a[3][2], a[3][3]) == (1, 5, len(D1)) and got == D1, f"{a[3]} {got}")
    # 2
    a, got = res[1]
    held = 8 if WRONG else 7
    law("2: the bytes used, with room and Z_SYNC_FLUSH: all used, Z_OK, and seven bytes written",
        (a[0][1], a[0][2], a[0][3]) == (0, len(U2), held), f"{a[0]}")
    law("2: given nothing more, with room: Z_BUF_ERROR, nothing written",
        all((x[1], x[2], x[3]) == (-5, 0, 0) for x in a[1:3]), f"{a[1:3]}")
    law("2: then the last byte: Z_STREAM_END, and ten bytes of a",
        (a[3][1], a[3][2], a[3][3]) == (1, 1, 3) and got == D2, f"{a[3]} {got}")
    for x in range(256):
        a, got = res[2 + x]
        refused = a[1][1] == -3 and a[1][3] == 0
        law("2: each byte that can follow: refused at once, or the eighth byte of the data is a",
            a[0][3] == 7 and (refused or got[7:8] == b"a"), f"{x}: {a} {got}")
        count["2:    of those, refused at once" if refused else "2:    of those, the eighth byte is a"] += 1
    # 3
    import zlib
    o = zlib.decompressobj(-15)
    law("3: the first three bytes of the identifier, as Deflate by themselves, are a whole stream for one byte",
        o.decompress(ID3[:3]) == D3 and o.eof)
    law("3: the header asks for a dictionary, and is a header",
        HEAD3[1] & 0x20 and (HEAD3[0] * 256 + HEAD3[1]) % 31 == 0 and HEAD3[0] & 15 == 8)
    for k, f in enumerate("nsf"):
        a, got = res[three + k]
        held = len(D3) if WRONG else 0
        law("3: the header and three bytes of the identifier, with room: all used, nothing written, "
            "Z_OK, or Z_BUF_ERROR with Z_FINISH",
            (a[0][1], a[0][2], a[0][3]) == (-5 if f == "f" else 0, 5, held), f"{f}: {a[0]}")
        law("3: given nothing more, with room: Z_BUF_ERROR, nothing written",
            (a[1][1], a[1][2], a[1][3]) == (-5, 0, 0), f"{f}: {a[1]}")
        law("3: then the last byte of the identifier: Z_NEED_DICT, and nothing written",
            (a[2][1], a[2][2], a[2][3]) == (2, 1, 0) and got == b"", f"{f}: {a[2]} {got}")
    if args.wrong_rule:
        if broken:
            print(f"wordings: with the wrong rule {args.wrong_rule} the check breaks, "
                  f"as it should: {len(broken)} times")
            return 0
        print(f"wordings: ERROR with the wrong rule {args.wrong_rule} every rule held")
        return 1
    for key in sorted(count):
        print(f"wordings:   {count[key]:5d}  {key}")
    for b in broken:
        print("wordings: ERROR broken:", b[:400])
    if broken:
        return 1
    print(f"wordings: passed: the three wordings are false of zlib, in {len(scripts)} scripts")
    return 0


if __name__ == "__main__":
    sys.exit(main())
