#!/usr/bin/env python3
"""Make the streams the test decodes.

Usage: gen.py OUT_FILE DAMAGED [small]

Valid streams, each with what it decodes to, and damaged ones, of which
the test asks only that nothing undefined is done and that the two ways
of feeding agree.  Python's zlib makes the valid ones, and checks the
three that are made by hand.  The same seed gives the same streams,
with the same Python and the same zlib under it: those of the
toolchain container.

With `small`, only the streams the damaged decoders are tried on.
"""
import pathlib
import random
import sys
import zlib

random.seed(20261222)
OUT = pathlib.Path(sys.argv[1])
NBAD = int(sys.argv[2])
SMALL = sys.argv[3:] == ['small']


def comp(data, level=9, strategy=zlib.Z_DEFAULT_STRATEGY, wbits=-15, mem=9):
    c = zlib.compressobj(level, zlib.DEFLATED, wbits, mem, strategy)
    return c.compress(data) + c.flush()


def skewed(n, p, alphabet=256):
    out = bytearray()
    for _ in range(n):
        k = 0
        while random.random() > p and k < alphabet - 1:
            k += 1
        out.append(k)
    return bytes(out)


def with_repeats(base, n):
    out = bytearray(base)
    while len(out) < n:
        if random.random() < 0.5 and len(out) > 8:
            dist = min(len(out), int(random.expovariate(1 / 300.0)) + 1)
            length = random.randrange(3, 40)
            for _ in range(length):
                out.append(out[-dist])
        else:
            out += skewed(random.randrange(1, 12), 0.08)
    return bytes(out[:n])


text = (b"It was the best of times, it was the worst of times, it was the age of wisdom, "
        b"it was the age of foolishness, it was the epoch of belief, it was the epoch of "
        b"incredulity, it was the season of Light, it was the season of Darkness. ")
rnd = bytes(random.randrange(256) for _ in range(3000))
valid = []


def add(name, data, wbits=-15, **kw):
    c = comp(data, wbits=wbits, **kw)
    assert zlib.decompressobj(wbits).decompress(c) == data
    valid.append((name, c, data, wbits))


add('stored', bytes(range(200)), level=0)
add('fixed', text[:120], strategy=zlib.Z_FIXED)
add('dynamic', text * 3)
add('zlib_dynamic', text * 2, wbits=15)
add('zlib_small_window', text * 4, wbits=9)
add('runs', b"a" * 600 + b"bc" * 300 + rnd[:200] + b"a" * 300)
add('one_byte_run', b"a" * 5000)
add('few_symbols', bytes(random.randrange(4) for _ in range(500)))
add('huffman_only', skewed(1500, 0.05), strategy=zlib.Z_HUFFMAN_ONLY)
add('one_symbol', b"z" * 50, strategy=zlib.Z_HUFFMAN_ONLY)
add('two_symbols', bytes(random.choice(b"xy") for _ in range(300)), strategy=zlib.Z_HUFFMAN_ONLY)
add('rle', b"q" * 300 + skewed(300, 0.1) + b"r" * 300, strategy=zlib.Z_RLE)
add('far_match', rnd[:40] + rnd[100:1300] + rnd[:40])
add('empty', b"")
add('one_byte', b"x")
for i, p in enumerate((0.02, 0.04, 0.08, 0.15, 0.3)):
    add('skewed%d' % i, skewed(4000, p))
for i, level in enumerate((1, 3, 6, 9)):
    add('repeats%d' % i, with_repeats(skewed(60, 0.05), 6000), level=level)
add('long_text', text * 30, level=1)
add('mem1', with_repeats(text, 5000), mem=1)
add('random', rnd)
c = zlib.compressobj(9, zlib.DEFLATED, -15)
many = b''.join(c.compress(with_repeats(text[:50], 400)) + c.flush(zlib.Z_FULL_FLUSH) for _ in range(6)) + c.flush()
plain = zlib.decompressobj(-15).decompress(many)
valid.append(('many_blocks', many, plain, -15))


# Streams made by hand.  zlib's own compressor never sends a block with
# no distance code, or with one code only, so the three places of
# inflate_table that fill a table for such a block are reached by no
# stream it makes.
class Bits:
    def __init__(self):
        self.bits = []

    def low(self, value, n):          # a field, lowest bit first
        for i in range(n):
            self.bits.append((value >> i) & 1)

    def code(self, value, n):         # a Huffman code, highest bit first
        for i in reversed(range(n)):
            self.bits.append((value >> i) & 1)

    def done(self):
        b = self.bits + [0] * (-len(self.bits) % 8)
        return bytes(sum(b[i + j] << j for j in range(8)) for i in range(0, len(b), 8))


def canonical(lengths):
    codes, code = {}, 0
    for n in range(1, 16):
        for sym, l in enumerate(lengths):
            if l == n:
                codes[sym] = (code, n)
                code += 1
        code <<= 1
    return codes


ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]


def block(litlen, dist, symbols):
    """A last, dynamic block.  litlen and dist give the code lengths;
    symbols is a list of ('lit', sym), ('raw', value, nbits)."""
    w = Bits()
    w.low(1, 1); w.low(2, 2)
    w.low(len(litlen) - 257, 5); w.low(len(dist) - 1, 5); w.low(18 - 4, 4)
    cl = [0] * 19
    for sym in (0, 1, 2, 18):
        cl[sym] = 2
    for sym in ORDER[:18]:
        w.low(cl[sym], 3)
    clc = canonical(cl)
    seq = litlen + dist
    i = 0
    while i < len(seq):
        if seq[i] == 0:
            run = 1
            while i + run < len(seq) and seq[i + run] == 0 and run < 138:
                run += 1
            if run >= 11:
                w.code(*clc[18]); w.low(run - 11, 7)
                i += run
                continue
        assert seq[i] in (0, 1, 2)
        w.code(*clc[seq[i]])
        i += 1
    lc, dc = canonical(litlen), canonical(dist)
    for item in symbols:
        if item[0] == 'lit':
            w.code(*lc[item[1]])
        elif item[0] == 'dist':
            w.code(*dc[item[1]])
        else:
            w.low(item[1], item[2])
    return w.done()


def lens(n, given):
    out = [0] * n
    for sym, l in given.items():
        out[sym] = l
    return out


hand_bad = []
A = 97
# No distance code at all.
no_dist = block(lens(257, {A: 1, 98: 2, 256: 2}), [0],
                [('lit', A), ('lit', 98), ('lit', A), ('lit', A), ('lit', 256)])
assert zlib.decompressobj(-15).decompress(no_dist) == b'abaa'
valid.append(('no_distance_code', no_dist, b'abaa', -15))
# The same, and a length is sent all the same: the distance is looked up
# in a table that has no code.
for k in range(4):
    hand_bad.append(block(lens(258, {A: 1, 256: 2, 257: 2}), [0],
                          [('lit', A), ('lit', A), ('lit', A), ('lit', 257),
                           ('raw', k, 2), ('lit', 256)]))
# One distance code, of one bit.
one_dist = block(lens(258, {A: 1, 256: 2, 257: 2}), [1],
                 [('lit', A), ('lit', A), ('lit', A), ('lit', 257),
                  ('dist', 0), ('lit', 256)])
assert zlib.decompressobj(-15).decompress(one_dist) == b'aaaaaa'
valid.append(('one_distance_code', one_dist, b'aaaaaa', -15))
# The same, with the bit that is no code.
hand_bad.append(block(lens(258, {A: 1, 256: 2, 257: 2}), [1],
                      [('lit', A), ('lit', A), ('lit', A), ('lit', 257),
                       ('raw', 1, 1), ('lit', 256)]))
# One literal/length code, of one bit: the end of the block.
only_end = block(lens(257, {256: 1}), [0], [('lit', 256)])
assert zlib.decompressobj(-15).decompress(only_end) == b''
valid.append(('only_end_of_block', only_end, b'', -15))
hand_bad.append(block(lens(257, {256: 1}), [0], [('raw', 1, 1), ('raw', 0, 7)]))
hand_bad.append(block(lens(257, {256: 1}), [1], [('raw', 1, 1), ('raw', 1, 7)]))

bad = [('hand%d' % i, b, b'', -15) for i, b in enumerate(hand_bad)]
if SMALL:
    keep = ('fixed', 'dynamic', 'skewed0', 'repeats3', 'no_distance_code',
            'one_distance_code', 'only_end_of_block')
    valid = [v for v in valid if v[0] in keep]
NBAD += len(bad)
while len(bad) < NBAD:
    name, c, data, wbits = random.choice(valid)
    if len(c) < 4:
        continue
    b = bytearray(c)
    kind = random.randrange(5)
    if kind == 0:
        for _ in range(random.randrange(1, 4)):
            i = random.randrange(min(len(b), 40))
            b[i] ^= 1 << random.randrange(8)
    elif kind == 1:
        i = random.randrange(len(b))
        b[i] ^= 1 << random.randrange(8)
    elif kind == 2:
        b = b[:random.randrange(1, len(b))]
    elif kind == 3:
        i = random.randrange(len(b))
        b[i:i + random.randrange(1, 6)] = bytes(random.randrange(256) for _ in range(random.randrange(1, 6)))
    else:
        b = bytearray([5 | (random.randrange(32) << 3)]) + bytes(random.randrange(256) for _ in range(random.randrange(4, 80)))
        wbits = -15
    bad.append(('bad%d' % len(bad), bytes(b), b'', wbits))


def arr(name, data):
    body = ','.join(str(x) for x in data) if data else '0'
    return 'static const unsigned char %s[%d] = {%s};\n' % (name, max(1, len(data)), body)


out = ['/* Made by gen.py. */\n']
for name, c, data, wbits in valid + bad:
    out.append(arr('in_' + name, c))
    if (name, c, data, wbits) in valid:
        out.append(arr('want_' + name, data))
out.append('struct tcase { const char *name; const unsigned char *in; unsigned inlen; '
           'const unsigned char *want; unsigned wantlen; int wbits; int strict; };\n')
out.append('static const struct tcase cases[%d] = {\n' % (len(valid) + len(bad)))
for name, c, data, wbits in valid:
    out.append('  {"%s", in_%s, %d, want_%s, %d, %d, 1},\n' % (name, name, len(c), name, len(data), wbits))
for name, c, data, wbits in bad:
    out.append('  {"%s", in_%s, %d, 0, 0, %d, 0},\n' % (name, name, len(c), wbits))
out.append('};\n#define NCASES %d\n' % (len(valid) + len(bad)))
OUT.write_text(''.join(out))
print('gen: %d valid streams and %d damaged, %d bytes; the valid decode to %d bytes'
      % (len(valid), len(bad), sum(len(c) for _, c, _, _ in valid + bad),
         sum(len(d) for _, _, d, _ in valid)))
