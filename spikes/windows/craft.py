#!/usr/bin/env python3
"""Make raw Deflate streams with a chosen distance, by hand.

Each is some stored blocks of data and then a last block with the fixed
codes: some literals, one copy of a chosen length from a chosen
distance, some literals, and the end.  So where the copy reaches is
exact, which zlib's own deflate does not let one choose.

Prints one line for each: a name and the bytes in hexadecimal.
"""
import sys

LENGTHS = [(257 + i, e, b) for i, (b, e) in enumerate([
    (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0),
    (11, 1), (13, 1), (15, 1), (17, 1), (19, 2), (23, 2), (27, 2), (31, 2),
    (35, 3), (43, 3), (51, 3), (59, 3), (67, 4), (83, 4), (99, 4), (115, 4),
    (131, 5), (163, 5), (195, 5), (227, 5), (258, 0)])]
DISTS = [(i, e, b) for i, (b, e) in enumerate([
    (1, 0), (2, 0), (3, 0), (4, 0), (5, 1), (7, 1), (9, 2), (13, 2),
    (17, 3), (25, 3), (33, 4), (49, 4), (65, 5), (97, 5), (129, 6), (193, 6),
    (257, 7), (385, 7), (513, 8), (769, 8), (1025, 9), (1537, 9),
    (2049, 10), (3073, 10), (4097, 11), (6145, 11), (8193, 12), (12289, 12),
    (16385, 13), (24577, 13)])]


class Bits:
    def __init__(self):
        self.out = bytearray()
        self.acc = 0
        self.n = 0

    def low_first(self, value, count):
        for i in range(count):
            self.acc |= ((value >> i) & 1) << self.n
            self.n += 1
            if self.n == 8:
                self.out.append(self.acc)
                self.acc, self.n = 0, 0

    def code(self, value, count):          # a Huffman code: high bit first
        for i in reversed(range(count)):
            self.low_first((value >> i) & 1, 1)

    def align(self):
        if self.n:
            self.out.append(self.acc)
            self.acc, self.n = 0, 0

    def symbol(self, s):                   # the fixed literal/length code
        if s < 144:
            self.code(0x30 + s, 8)
        elif s < 256:
            self.code(0x190 + s - 144, 9)
        elif s < 280:
            self.code(s - 256, 7)
        else:
            self.code(0xC0 + s - 280, 8)

    def copy(self, length, distance):
        sym, extra, base = [r for r in LENGTHS if r[2] <= length][-1]
        if length == 258:
            sym, extra, base = 285, 0, 258
        self.symbol(sym)
        self.low_first(length - base, extra)
        d, dextra, dbase = [r for r in DISTS if r[2] <= distance][-1]
        self.code(d, 5)
        self.low_first(distance - dbase, dextra)


def data(n, seed):
    s, out = seed, bytearray()
    for _ in range(n):
        s = (s * 1103515245 + 12345) & 0x7FFFFFFF
        out.append((s >> 16) & 0xFF)
    return bytes(out)


def stream(before, lits1, length, distance, lits2, seed=7, block=65535):
    """`before` bytes stored, then literals, a copy, literals, the end."""
    b = Bits()
    d = data(before, seed)
    at = 0
    while at < len(d) or (before == 0 and at == 0 and False):
        part = d[at:at + block]
        b.low_first(0, 1)
        b.low_first(0, 2)
        b.align()
        b.low_first(len(part), 16)
        b.low_first(len(part) ^ 0xFFFF, 16)
        b.out.extend(part)
        at += len(part)
    b.low_first(1, 1)
    b.low_first(1, 2)
    for i in range(lits1):
        b.symbol((65 + i) % 256)
    b.copy(length, distance)
    for i in range(lits2):
        b.symbol((97 + i) % 256)
    b.symbol(256)
    b.align()
    return bytes(b.out)


def all_streams():
    out = []
    for w in range(8, 16):
        W = 1 << w
        for d in (W - 1, W, W + 1):
            if d > 32768:
                continue
            for before in (d, d + 1, d + 300, W - 1 if W - 1 >= 1 else 1):
                for lits1 in (0, 1, 5):
                    if before + lits1 < d and before != W - 1:
                        continue
                    for length in (3, 258):
                        out.append((f"w{w}-d{d}-b{before}-l{lits1}-n{length}",
                                    stream(before, lits1, length, d, 2,
                                           seed=w * 31 + lits1)))
    # more than one stored block before, and a small block size
    for d in (300, 600, 5000):
        out.append((f"blocks-d{d}", stream(d + 50, 3, 100, d, 3, block=97)))
    return out


if __name__ == "__main__":
    for name, s in all_streams():
        print(name, s.hex() if s else "-")
